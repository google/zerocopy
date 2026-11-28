// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Target declarations that collide with `Init.Prelude` IR-helper names.

use super::*;

pub(super) fn rejects_model_ir_helper_collision() {
    // 8. A non-proof `.source` `.olean` (`Model`) injecting a `.thmInfo` under
    //    an `Init.Prelude` `extraConstNames` IR-helper name (`mixHash._boxed`)
    //    is rejected by `targetAudit`'s `.foundation` `extraConstNames` check.
    let f_extra_src = Fixture::new(PROOF);
    let mut c_extra_src = f_extra_src.accepted_checker();
    let model_extra_olean = c_extra_src.stage().join("lib/Model.olean");
    let extra_src_script = c_extra_src.stage().join("ForgeModelExtraCollide.lean");
    run_lean_script(
        &mut c_extra_src,
        "forge-model-extra-collide",
        &extra_src_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let badThm : ConstantInfo := .thmInfo {{\n    \
                 name := `mixHash._boxed, levelParams := [],\n    \
                 type := .const `False [], value := .const `True.intro [],\n    \
                 all := [`mixHash._boxed] }}\n  \
               saveModuleData p `Model {{ data with\n    \
                 constNames := data.constNames.push `mixHash._boxed,\n    \
                 constants := data.constants.push badThm }}\n",
            model_extra_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_extra_src,
        f_extra_src.request.clone(),
        "uninventoried kernel compiler helper mixHash._boxed",
    );
}

pub(super) fn rejects_proof_ir_helper_collision() {
    // 9. An exported `Proof` module declaring a constant under an
    //    `Init.Prelude` `extraConstNames` IR-helper name (`mixHash._boxed`) is
    //    rejected before `originOf` can misclassify it as `.foundation`.
    let f_extra_prf = Fixture::new(PROOF);
    let mut c_extra_prf = f_extra_prf.accepted_checker();
    let proof_extra_olean = c_extra_prf.stage().join("lib/Proof.olean");
    let extra_prf_script = c_extra_prf.stage().join("ForgeProofExtraCollide.lean");
    run_lean_script(
        &mut c_extra_prf,
        "forge-proof-extra-collide",
        &extra_prf_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let badThm : ConstantInfo := .thmInfo {{\n    \
                 name := `mixHash._boxed, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`mixHash._boxed] }}\n  \
               saveModuleData p `Proof {{ data with\n    \
                 constNames := data.constNames.push `mixHash._boxed,\n    \
                 constants := data.constants.push badThm }}\n",
            proof_extra_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_extra_prf,
        f_extra_prf.request.clone(),
        "target declaration mixHash._boxed collides with imported IR helper",
    );
}
