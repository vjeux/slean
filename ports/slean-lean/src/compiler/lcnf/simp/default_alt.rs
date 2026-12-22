//! Port of `Lean.Compiler.LCNF.Simp.DefaultAlt` (`src/Lean/Compiler/LCNF/Simp/DefaultAlt.lean`,
//! Lean v4.35.0) at Lean's ABI: the alternatives alpha-equivalent to the one whose code the most
//! alternatives share folded into one `default` alternative, over Lean's `Simp.State` (the Rust
//! driver keeps its own, `simp.rs`).

use crate::compiler::lcnf::basic::alt_code;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{Alt, AltView, Param, Purity};
use lean_types::lean::exception::Exception;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `alt.getParams`.
fn alt_params(alt: &Alt) -> LArray<Param> {
    match alt.view() {
        AltView::Alt { params, .. } => params.clone(),
        _ => LArray::new(),
    }
}

/// `alts[i]!`: past the end, the runtime's out-of-bounds panic and `default`.
fn alt_get_bang(alts: &[Alt], i: usize) -> Alt {
    alts.get(i).cloned().unwrap_or_else(|| {
        crate::compiler_ir::array_get_bang_out_of_bounds(
            <Alt as lean_types::derive::Inhabited>::default_value(),
        )
    })
}

/// `Code.alphaEqv a.getCode b.getCode`.
fn codes_alpha_eqv(a: &Alt, b: &Alt) -> bool {
    crate::compiler::lcnf::alpha_eqv::code_alpha_eqv_entry(
        Purity::Pure,
        alt_code(a).clone(),
        alt_code(b).clone(),
    )
}

/// `getMaxOccs.getNumOccsOf alts i`: the number of occurrences of `alts[i]` in `alts` from `i` on
/// (alpha equivalence).
fn get_num_occs_of(alts: &[Alt], i: usize) -> usize {
    let alt = alt_get_bang(alts, i);
    1 + alts
        .iter()
        .skip(i.saturating_add(1))
        .filter(|a| codes_alpha_eqv(a, &alt))
        .count()
}

/// `getMaxOccs alts`: the first alternative whose body the most alternatives share, and that count.
fn get_max_occs(alts: &[Alt]) -> (Alt, usize) {
    let mut max_alt = alt_get_bang(alts, 0);
    let mut max = get_num_occs_of(alts, 0);
    for i in 1..alts.len() {
        let curr = get_num_occs_of(alts, i);
        if curr > max {
            max_alt = alts[i].clone();
            max = curr;
        }
    }
    (max_alt, max)
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.getMaxOccs",
        boxed
    )]
    pub fn get_max_occs(alts: &LArray<Alt>) -> lean_types::Prod<Alt, Nat> {
        let v: Vec<Alt> = alts.iter().cloned().collect();
        let (alt, n) = super::get_max_occs(&v);
        lean_types::Prod::new(alt, Nat::from_u64(n as u64))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.getMaxOccs.getNumOccsOf",
        boxed
    )]
    pub fn get_num_occs_of(alts: &LArray<Alt>, i: &Nat) -> Nat {
        let v: Vec<Alt> = alts.iter().cloned().collect();
        let i = i
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or(usize::MAX);
        Nat::from_u64(super::get_num_occs_of(&v, i) as u64)
    }
}
