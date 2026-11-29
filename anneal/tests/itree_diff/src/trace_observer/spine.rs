// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Observable trace events and spines, and scheduled environment actions.

use super::*;

/// Observable interaction events forming the ITree trace spine.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ObservableEvent {
    /// Entry into a callee boundary with layout-aware argument bytes.
    CallEnter { callee: String, arg_bytes: Vec<Vec<Option<u8>>>, arg_reprs: Vec<String> },
    /// Normal return from a callee boundary with layout-aware return bytes.
    CallReturn { callee: String, ret_bytes: Vec<Option<u8>>, ret_repr: String },
    /// Unwind/panic propagation out of a callee boundary.
    CallUnwind { callee: String, reason: String },
    /// `switchInt` branch transition observed during execution.
    BranchTag { block: u32, discr: String, target: u32 },
    /// Caller-frame preservation checkpoint across call or cleanup boundaries.
    CallerFrameCheck {
        point: String,
        locals_preserved: bool,
        allocs_preserved: bool,
        preserved: bool,
    },
}

/// Ordered observable interaction spine collected during an authority run.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservableSpine {
    pub events: Vec<ObservableEvent>,
}

impl ObservableSpine {
    /// Return call-boundary events (`CallEnter`, `CallReturn`, `CallUnwind`),
    /// erasing internal `BranchTag` transitions while preserving call order.
    pub fn erased_call_spine(&self) -> Vec<ObservableEvent> {
        self.events
            .iter()
            .filter(|ev| {
                matches!(
                    ev,
                    ObservableEvent::CallEnter { .. }
                        | ObservableEvent::CallReturn { .. }
                        | ObservableEvent::CallUnwind { .. }
                )
            })
            .cloned()
            .collect()
    }

    /// Return all observable events except `BranchTag`, preserving relative
    /// interleaving order between call events and `CallerFrameCheck`
    /// checkpoints.
    pub fn erased_branch_spine(&self) -> Vec<ObservableEvent> {
        self.events
            .iter()
            .filter(|ev| !matches!(ev, ObservableEvent::BranchTag { .. }))
            .cloned()
            .collect()
    }

    /// Return only `BranchTag` transitions `(block, discr, target)`.
    pub fn branch_tags(&self) -> Vec<(u32, String, u32)> {
        self.events
            .iter()
            .filter_map(|ev| match ev {
                ObservableEvent::BranchTag { block, discr, target } => {
                    Some((*block, discr.clone(), *target))
                }
                _ => None,
            })
            .collect()
    }

    /// Return all caller-frame preservation checkpoints
    /// `(point, locals_preserved, allocs_preserved, preserved)`.
    pub fn caller_frame_checks(&self) -> Vec<(String, bool, bool, bool)> {
        self.events
            .iter()
            .filter_map(|ev| match ev {
                ObservableEvent::CallerFrameCheck {
                    point,
                    locals_preserved,
                    allocs_preserved,
                    preserved,
                } => Some((point.clone(), *locals_preserved, *allocs_preserved, *preserved)),
                _ => None,
            })
            .collect()
    }

    /// Deterministic SHA-256 hex digest of the canonical JSON spine.
    pub fn digest_hex(&self) -> String {
        let json = serde_json::to_string(&self.events).unwrap_or_default();
        let digest = Sha256::digest(json.as_bytes());
        let mut hex = String::with_capacity(64);
        for b in digest {
            let _ = write!(hex, "{b:02x}");
        }
        hex
    }
}

/// Scheduled environment response for an external call boundary (`MirCallE`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EnvAction {
    /// Return raw little-endian bytes decoded via [`FromScheduleBytes`].
    ReturnBytes(Vec<u8>),
    /// Unwind out of the callee with the given panic message.
    Unwind { message: String },
    /// Abort execution immediately via `std::process::abort()` at the boundary.
    Abort { reason: String },
}

#[derive(Serialize)]
#[serde(tag = "action", rename_all = "snake_case")]
enum EnvActionSerializeRef<'a> {
    ReturnBytes { bytes: &'a [u8] },
    Unwind { message: &'a str },
    Abort { reason: &'a str },
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "snake_case")]
enum EnvActionDeserializeOwned {
    ReturnBytes { bytes: Vec<u8> },
    Unwind { message: String },
    Abort { reason: String },
}

impl Serialize for EnvAction {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let repr = match self {
            Self::ReturnBytes(bytes) => EnvActionSerializeRef::ReturnBytes { bytes },
            Self::Unwind { message } => EnvActionSerializeRef::Unwind { message },
            Self::Abort { reason } => EnvActionSerializeRef::Abort { reason },
        };
        repr.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for EnvAction {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let repr = EnvActionDeserializeOwned::deserialize(deserializer)?;
        Ok(match repr {
            EnvActionDeserializeOwned::ReturnBytes { bytes } => Self::ReturnBytes(bytes),
            EnvActionDeserializeOwned::Unwind { message } => Self::Unwind { message },
            EnvActionDeserializeOwned::Abort { reason } => Self::Abort { reason },
        })
    }
}

/// Deterministic environment response schedule for multi-call ITree runs.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvSchedule {
    /// Optional per-callee FIFO queues; when empty for a callee, falls back to
    /// `global`.
    pub per_callee: BTreeMap<String, VecDeque<EnvAction>>,
    /// Global fallback FIFO queue consumed across any scheduled callee.
    pub global: VecDeque<EnvAction>,
}

impl EnvSchedule {
    pub fn push_callee(&mut self, callee: impl Into<String>, action: EnvAction) {
        self.per_callee.entry(callee.into()).or_default().push_back(action);
    }

    pub fn push_global(&mut self, action: EnvAction) {
        self.global.push_back(action);
    }

    pub fn pop_for(&mut self, callee: &str) -> Option<EnvAction> {
        if let Some(q) = self.per_callee.get_mut(callee)
            && let Some(action) = q.pop_front()
        {
            return Some(action);
        }
        self.global.pop_front()
    }

    pub fn is_empty(&self) -> bool {
        self.remaining_count() == 0
    }

    pub fn remaining_count(&self) -> usize {
        self.global.len() + self.per_callee.values().map(VecDeque::len).sum::<usize>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn observable_spine_projections_and_digest() {
        let enter = ObservableEvent::CallEnter {
            callee: "f".into(),
            arg_bytes: vec![vec![Some(1)]],
            arg_reprs: vec!["1u8".into()],
        };
        let branch = ObservableEvent::BranchTag { block: 1, discr: "0".into(), target: 2 };
        let check = ObservableEvent::CallerFrameCheck {
            point: "post".into(),
            locals_preserved: true,
            allocs_preserved: false,
            preserved: false,
        };
        let ret = ObservableEvent::CallReturn {
            callee: "f".into(),
            ret_bytes: vec![Some(2)],
            ret_repr: "2u8".into(),
        };
        let unwind = ObservableEvent::CallUnwind { callee: "f".into(), reason: "p".into() };
        let spine = ObservableSpine {
            events: vec![enter.clone(), branch, check.clone(), ret.clone(), unwind.clone()],
        };
        assert_eq!(spine.erased_call_spine(), vec![enter.clone(), ret.clone(), unwind]);
        assert_eq!(
            spine.erased_branch_spine(),
            vec![enter, check, ret.clone(), spine.events[4].clone()]
        );
        assert_eq!(spine.branch_tags(), vec![(1, "0".into(), 2)]);
        assert_eq!(spine.caller_frame_checks(), vec![("post".into(), true, false, false)]);
        let hex = spine.digest_hex();
        assert_eq!(hex.len(), 64);
        assert!(hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert_eq!(hex, spine.digest_hex());
        let other = ObservableSpine {
            events: vec![
                ret,
                ObservableEvent::CallUnwind { callee: "f".into(), reason: "q".into() },
            ],
        };
        assert_ne!(hex, other.digest_hex());
    }

    #[test]
    fn env_action_serde_and_schedule_routing() {
        for (act, tag) in [
            (EnvAction::ReturnBytes(vec![7, 8]), r#""action":"return_bytes""#),
            (EnvAction::Unwind { message: "u".into() }, r#""action":"unwind""#),
            (EnvAction::Abort { reason: "a".into() }, r#""action":"abort""#),
        ] {
            let s = serde_json::to_string(&act).unwrap();
            assert!(s.contains(tag), "{s}");
            assert_eq!(serde_json::from_str::<EnvAction>(&s).unwrap(), act);
        }

        let mut sched = EnvSchedule::default();
        assert!(sched.is_empty());
        assert_eq!(sched.remaining_count(), 0);
        sched.push_callee("f", EnvAction::ReturnBytes(vec![1]));
        assert_eq!(sched.remaining_count(), 1);
        assert!(!sched.is_empty());
        sched.push_callee("f", EnvAction::ReturnBytes(vec![2]));
        sched.push_global(EnvAction::Unwind { message: "g1".into() });
        sched.push_global(EnvAction::Abort { reason: "g2".into() });
        assert_eq!(sched.remaining_count(), 4);
        assert_eq!(sched.pop_for("other"), Some(EnvAction::Unwind { message: "g1".into() }));
        assert_eq!(sched.pop_for("f"), Some(EnvAction::ReturnBytes(vec![1])));
        assert_eq!(sched.pop_for("f"), Some(EnvAction::ReturnBytes(vec![2])));
        assert_eq!(sched.pop_for("f"), Some(EnvAction::Abort { reason: "g2".into() }));
        assert!(sched.is_empty());
        assert_eq!(sched.pop_for("f"), None);
    }
}
