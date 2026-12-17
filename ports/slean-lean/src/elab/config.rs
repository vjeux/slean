//! Port of Lean v4.36.0's `src/Lean/Elab/Config.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the elaborator's `isDefEq` configuration.

use lean_types::lean::meta::basic::Config;
use lean_types::prelude::*;

/// `setElabConfig cfg`: every approximation but `quasiPatternApprox` (and `constApprox`).
#[lean_obj::lean_export("Lean.Elab.Term.setElabConfig")]
pub fn set_elab_config(cfg: Config) -> Config {
    cfg.with_fo_approx(true)
        .with_ctx_approx(true)
        .with_quasi_pattern_approx(false)
        .with_const_approx(false)
}
