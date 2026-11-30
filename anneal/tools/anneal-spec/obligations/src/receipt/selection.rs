// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Receipt `/census` scanning and `/selected` instantiation binding.

use super::{super::*, SelectedItem};

pub(super) struct Census<'a> {
    pub(super) functions: BTreeSet<String>,
    pub(super) duplicates: BTreeSet<String>,
    pub(super) by_def: BTreeMap<u64, (&'a str, &'a str, bool)>,
    pub(super) ty_aliases: BTreeSet<String>,
    pub(super) concrete_types: BTreeSet<String>,
    pub(super) generic_param_owners: BTreeSet<String>,
    pub(super) census_roots: BTreeSet<&'a str>,
}

pub(super) struct Selection {
    pub(super) selected: BTreeSet<String>,
    pub(super) instances: BTreeMap<String, BTreeSet<(String, Vec<String>)>>,
    pub(super) selected_items: Vec<SelectedItem>,
}

pub(super) fn scan_census<'a>(
    root: &'a Map<String, Value>,
    crate_scope: bool,
    declared_roots: &BTreeSet<String>,
) -> Result<Census<'a>, String> {
    // Census functions with bodies, by `def_id`, with their `selected`
    // flags. Other census kinds are neither tracked nor listed in
    // `selected`, although whole-crate capture flags them as selected.
    let mut functions = BTreeSet::new();
    let mut duplicates = BTreeSet::new();
    let mut by_def: BTreeMap<u64, (&str, &str, bool)> = BTreeMap::new();
    let mut ty_aliases = BTreeSet::new();
    let mut concrete_types = BTreeSet::new();
    let mut generic_param_owners = BTreeSet::new();
    for (i, entry) in array_field(root, "census", "")?.iter().enumerate() {
        let ptr = format!("/census/{i}");
        let entry = entry.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        let path = str_field(entry, "path", &ptr)?;
        let kind = str_field(entry, "kind", &ptr)?;
        let has_body = bool_field(entry, "has_body", &ptr)?;
        let census_selected = bool_field(entry, "selected", &ptr)?;
        if kind == "TyAlias" {
            ty_aliases.insert(path.to_owned());
        } else if matches!(kind, "Struct" | "Enum" | "Union") {
            concrete_types.insert(path.to_owned());
        } else if kind == "TyParam" || kind.starts_with("ConstParam") {
            if let Some((owner, _)) = split_callable_owner(path) {
                generic_param_owners.insert(owner.to_owned());
            }
        }
        if !(has_body && FUNCTION_KINDS.contains(&kind)) {
            continue;
        }
        if crate_scope && !census_selected {
            return Err(format!("crate receipt census leaves function `{path}` unselected"));
        }
        let def_id = u64_field(entry, "def_id", &ptr)?;
        if by_def.insert(def_id, (path, kind, census_selected)).is_some() {
            return Err(format!("receipt census lists def_id {def_id} twice"));
        }
        if !functions.insert(path.to_owned()) {
            duplicates.insert(path.to_owned());
        }
    }
    let census_roots: BTreeSet<&str> =
        by_def.values().filter(|(_, _, selected)| *selected).map(|(path, _, _)| *path).collect();
    if !crate_scope {
        let expected_roots: BTreeSet<&str> = declared_roots.iter().map(String::as_str).collect();
        if census_roots != expected_roots {
            return Err("receipt `/scope/roots` disagrees with the census `selected` flags".into());
        }
    }
    Ok(Census {
        functions,
        duplicates,
        by_def,
        ty_aliases,
        concrete_types,
        generic_param_owners,
        census_roots,
    })
}

pub(super) fn bind_selected(
    root: &Map<String, Value>,
    crate_name: &str,
    crate_scope: bool,
    instantiations: &[(String, Vec<String>)],
    census: &Census<'_>,
) -> Result<Selection, String> {
    let Census {
        duplicates,
        by_def,
        ty_aliases,
        concrete_types,
        generic_param_owners,
        census_roots,
        ..
    } = census;
    // Capture lists each selected root under its census path, and each
    // body instantiated from `scope.instantiations` under
    // `extract::instance_path` (which expands re-exported paths under
    // `with_no_visible_paths!`) and the `def_id` of the function it
    // instantiates. Monomorphic and lifetime-only census items normalize
    // to `census_path` so they share one item ID with census,
    // `scope.roots`, requests, and `--spec`; generic instances keep their
    // `instance_path` because proving `f::<u8>` says nothing about `f::<T>`
    // for other `T`.
    let match_ctx = MatchContext {
        crate_name: Some(crate_name),
        ty_aliases: Some(ty_aliases),
        concrete_types: Some(concrete_types),
    };
    let mut roots = BTreeSet::new();
    let mut selected = BTreeSet::new();
    let mut instances: BTreeMap<String, BTreeSet<(String, Vec<String>)>> = BTreeMap::new();
    let mut selected_items: Vec<SelectedItem> = Vec::new();
    let mut raw_selected_pairs: Vec<(&str, &str)> = Vec::new();
    let mut instantiated_selected = 0usize;
    for (i, entry) in array_field(root, "selected", "")?.iter().enumerate() {
        let ptr = format!("/selected/{i}");
        let entry = entry.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        let path = str_field(entry, "path", &ptr)?;
        let def_id = u64_field(entry, "def_id", &ptr)?;
        let &(census_path, census_kind, census_selected) =
            by_def.get(&def_id).ok_or_else(|| {
                format!("{ptr} names def_id {def_id}, which is not a census function with a body")
            })?;
        let item_path = if census_selected && path == census_path {
            roots.insert(path);
            census_path
        } else if matches_instantiation_with_ctx(census_path, path, instantiations, &match_ctx) {
            instantiated_selected += 1;
            // Only `AssocFn` items inherit generic parameters from their
            // enclosing `trait` or `impl` owner; nested `Fn` items
            // (`fn outer<T>() { fn inner() {} }`) never inherit outer
            // generics.
            let has_census_ty_or_const_param = generic_param_owners.contains(census_path)
                || (census_kind == "AssocFn"
                    && split_callable_owner(census_path)
                        .is_some_and(|(owner, _)| generic_param_owners.contains(owner)));
            let has_direct_generic_producer = instantiations.iter().any(|inst| {
                inst.0 == census_path
                    && !inst.1.is_empty()
                    && !is_region_only_args(&inst.1)
                    && matches_instantiation_with_ctx(
                        census_path,
                        path,
                        std::slice::from_ref(inst),
                        &match_ctx,
                    )
            });
            let is_generic_def = has_census_ty_or_const_param || has_direct_generic_producer;
            if is_generic_def && path == census_path {
                return Err(format!(
                    "{ptr} `{path}` collides with generic census function `{census_path}`"
                ));
            }
            let item_path = if !is_generic_def && same_monomorphic_def(census_path, path) {
                census_path
            } else {
                path
            };
            // Zero-argument and lifetime-only entries name monomorphic
            // functions, which a request covers as it covers a root.
            let producers: BTreeSet<(String, Vec<String>)> = instantiations
                .iter()
                .filter(|(_, args)| !args.is_empty() && !is_region_only_args(args))
                .filter(|inst| {
                    matches_instantiation_with_ctx(
                        census_path,
                        path,
                        std::slice::from_ref(*inst),
                        &match_ctx,
                    )
                })
                .cloned()
                .collect();
            if !producers.is_empty() {
                instances.entry(item_path.to_owned()).or_default().extend(producers);
            }
            item_path
        } else {
            return Err(format!(
                "{ptr} `{path}` is neither a selected census function nor an instantiation \
                 of `{census_path}`"
            ));
        };
        raw_selected_pairs.push((census_path, path));
        selected.insert(item_path.to_owned());
        selected_items.push(SelectedItem {
            item_path: item_path.to_owned(),
            census_path: census_path.to_owned(),
            selected_path: path.to_owned(),
        });
    }
    if roots != *census_roots {
        return Err("receipt `selected` disagrees with the census `selected` flags".into());
    }
    if instantiated_selected > instantiations.len() {
        return Err(
            "receipt `selected` lists more instantiations than `/scope/instantiations`".into()
        );
    }
    if !crate_scope
        && instantiations.iter().any(|inst| {
            !raw_selected_pairs.iter().any(|&(census_path, path)| {
                matches_instantiation_with_ctx(
                    census_path,
                    path,
                    std::slice::from_ref(inst),
                    &match_ctx,
                )
            })
        })
    {
        return Err("receipt `selected` omits `/scope/instantiations`".into());
    }
    // Capture refuses two captured functions with one identity, so this
    // only fires on a malformed receipt; unselected duplicates are merged.
    if let Some(path) = selected.intersection(duplicates).next() {
        return Err(format!("receipt census lists selected function `{path}` twice"));
    }
    Ok(Selection { selected, instances, selected_items })
}
