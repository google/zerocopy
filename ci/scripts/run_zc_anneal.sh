#!/usr/bin/env bash
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

set -euo pipefail

# Bound this check's wall-clock time: on first entry, re-execute under
# coreutils `timeout`, which at the limit sends SIGTERM to the process group
# and exits 124, then sends SIGKILL (exit status 137) 120 seconds later.
# Other exit statuses and signals pass through unchanged.
# All 19 proof units run in ~5 minutes at 4-way concurrency; 1800s (~6x)
# leaves headroom for hosted runner variance.
TIMEOUT_SECS=1800
if [[ -z "${CI_SCRIPT_TIMEOUT_ACTIVE:-}" ]]; then
  echo "$0: limit ${TIMEOUT_SECS}s; exit 124 or 137 means it timed out" >&2
  export CI_SCRIPT_TIMEOUT_ACTIVE=1
  exec /usr/bin/timeout --verbose --kill-after=120s "${TIMEOUT_SECS}s" \
    "$BASH" "$0" "$@"
fi
unset CI_SCRIPT_TIMEOUT_ACTIVE

ANNEAL_CLI="${ANNEAL_CLI:-/usr/local/bin/cargo-anneal}"
ANNEAL_CACHE="${ANNEAL_PREINSTALLED_CACHE:-/opt/anneal-cache}"
ANNEAL_JOBS="${ANNEAL_VERIFY_JOBS:-4}"

python3 -I -B ci/scripts/anneal_pin.py validate --pin ci/pins/anneal-pin.toml

python3 -I -B ci/scripts/anneal_pin.py verify \
  --proofs-dir zerocopy/proofs \
  --cli "$ANNEAL_CLI" \
  --cache-dir "$ANNEAL_CACHE" \
  --jobs "$ANNEAL_JOBS"
