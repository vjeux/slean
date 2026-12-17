//! Init/MetaTypes.lean (Lean 4, Apache 2.0): `Simp.neutralConfig` (spec 002 FR29), with the values
//! of Lean v4.36.0's compiled closed term. (The derived `Inhabited` defaults of `Simp.Config` and
//! `NameGenerator` are lean-derive's, spec 002 FR17.)

use lean_obj::{LeanLazy, Nat};
use lean_types::init::meta_types::{EtaStructMode, SimpConfig, SimpConfigApi};
use lean_types::prelude::*;

/// A `Simp.Config` with `maxSteps := 100000`, `maxDischargeDepth := 2`, no `maxSuggestions`,
/// and its 29 flags in declaration order (`etaStruct := .all` at index 6).
fn simp_config(flags: [u8; 29]) -> SimpConfig {
    let b = |i: usize| flags[i] != 0;
    SimpConfig::mk(
        Nat::small(100000),
        Nat::small(2),
        b(0),
        b(1),
        b(2),
        b(3),
        b(4),
        b(5),
        EtaStructMode::All,
        b(7),
        b(8),
        b(9),
        b(10),
        b(11),
        b(12),
        b(13),
        b(14),
        b(15),
        b(16),
        b(17),
        b(18),
        b(19),
        b(20),
        b(21),
        b(22),
        b(23),
        b(24),
        b(25),
        b(26),
        lean_types::Option::none(),
        b(27),
        b(28),
    )
}

static NEUTRAL_CONFIG: LeanLazy<SimpConfig> = LeanLazy::new(|| {
    simp_config([
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0,
    ])
});

/// `Lean.Meta.Simp.neutralConfig`: zeta, beta, eta, iota, proj, decide, arith, autoUnfold,
/// ground, zetaDelta, zetaUnused and letToHave off.
#[lean_obj::lean_export("Lean.Meta.Simp.neutralConfig", module = "Init.MetaTypes")]
pub fn simp_neutral_config() -> SimpConfig {
    NEUTRAL_CONFIG.get().clone()
}

/// `Meta.instCoeListNatOccurrences`'s `coe idxs` (`_lam_0`): `Occurrences.pos idxs`.
#[lean_obj::lean_export("Lean.Meta.instCoeListNatOccurrences._lam_0")]
pub fn inst_coe_list_nat_occurrences_lam(idxs: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
    Occurrences::pos(lean_types::List::<Nat>::from_obj(idxs)).into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{nat, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_instcoelistnatoccurrences_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instCoeListNatOccurrences___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instCoeListNatOccurrences", module = "Init.MetaTypes")] pub c_l_lean_meta_instcoelistnatoccurrences "Lean.Meta.instCoeListNatOccurrences" = { obj(p_l_lean_meta_instcoelistnatoccurrences_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.defaultMaxSteps", module = "Init.MetaTypes")] pub c_l_lean_meta_simp_defaultmaxsteps "Lean.Meta.Simp.defaultMaxSteps" = { nat(100000) } }
}
