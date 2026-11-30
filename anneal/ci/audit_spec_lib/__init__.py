# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Implementation of the `0`-TCB dual-polar `audit_spec.py` checker.

`ci/audit_spec.py` is the command-line entry point and re-exports every
top-level name defined here. Modules depend only on earlier modules in
this order: `constants`, `sandbox`, `request_lock`, `pole_a`,
`lean_source`, `lean_checks`, `case_audit`.
"""
