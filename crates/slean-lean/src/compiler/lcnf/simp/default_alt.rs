//! Port of `Lean.Compiler.LCNF.Simp.DefaultAlt` (`src/Lean/Compiler/LCNF/Simp/DefaultAlt.lean`) at
//! Lean's ABI: alternatives equivalent to a root alternative folded into a `default` one, over
//! Lean's `Simp.State` (the Rust driver keeps its own, `simp.rs`).

use crate::compiler::lcnf::basic::alt_code;
use crate::compiler::lcnf::simp::simp_m::mark_simplified;
use crate::compiler::lcnf::simp::used::is_used;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{Alt, AltView, Param};
use lean_types::lean::exception::Exception;
use lean_types::monad::LcnfSimpM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `alt.getParams`.
fn alt_params(alt: &Alt) -> LArray<Param> {
    match alt.view() {
        AltView::Alt { params, .. } => params.clone(),
        _ => LArray::new(),
    }
}

/// `addDefaultAlt.hasNoUsedParams alt`.
pub fn has_no_used_params(s: &LcnfSimpM<'_>, alt: &Alt) -> bool {
    alt_params(alt).iter().all(|p| !is_used(s, p.fvar_id()))
}

/// `addDefaultAlt.chooseRootIdx alts`: the `default` alternative, or the first one whose
/// parameters are all unused.
pub fn choose_root_idx(s: &LcnfSimpM<'_>, alts: &LArray<Alt>) -> Option<usize> {
    if let Some(i) = alts
        .iter()
        .position(|a| matches!(a.view(), AltView::Default { .. }))
    {
        return Some(i);
    }
    alts.iter().position(|a| has_no_used_params(s, a))
}

/// `addDefaultAlt.chooseRootAlt alts`: the root alternative and the others, in order.
pub fn choose_root_alt(s: &LcnfSimpM<'_>, alts: &LArray<Alt>) -> Option<(Alt, Vec<Alt>)> {
    let root_idx = choose_root_idx(s, alts)?;
    let root = alts.iter().nth(root_idx)?.clone();
    let others = alts
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != root_idx)
        .map(|(_, a)| a.clone())
        .collect();
    Some((root, others))
}

/// `addDefaultAlt alts`: the alternatives alpha-equivalent to the root one (and without used
/// parameters) replaced by one `default` alternative.
pub fn add_default_alt(s: &mut LcnfSimpM<'_>, alts: LArray<Alt>) -> Res<LArray<Alt>> {
    // v4.36 rewrote it; before, the most shared alternative became the default.
    if slean_version::LEAN_MINOR <= 35 {
        return add_default_alt_v435(s, alts);
    }
    if alts.len() <= 1 {
        return Ok(alts);
    }
    let Some((root, others)) = choose_root_alt(s, &alts) else {
        return Ok(alts);
    };
    let mut different: Vec<Alt> = Vec::new();
    let mut eqv: Vec<Alt> = Vec::new();
    for alt in others {
        if has_no_used_params(s, &alt)
            && crate::compiler::lcnf::alpha_eqv::code_alpha_eqv_entry(
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                alt_code(&alt).clone(),
                alt_code(&root).clone(),
            )
        {
            eqv.push(alt);
        } else {
            different.push(alt);
        }
    }
    if eqv.is_empty() {
        return Ok(alts);
    }
    mark_simplified(s);
    let m = s.inner_mut().inner_mut();
    crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        &alt_params(&root),
    )?;
    for alt in &eqv {
        crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            &alt_params(alt),
        )?;
        crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            alt_code(alt),
        )?;
    }
    different.push(Alt::default(alt_code(&root).clone()));
    Ok(LArray::from_vec(different))
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.addDefaultAlt", boxed)]
    pub fn add_default_alt(s: &mut LcnfSimpM<'_>, alts: LArray<Alt>) -> Res<LArray<Alt>> {
        super::add_default_alt(s, alts)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.chooseRootAlt",
        boxed
    )]
    pub fn choose_root_alt(
        s: &mut LcnfSimpM<'_>,
        alts: &LArray<Alt>,
    ) -> Res<lean_types::Option<lean_types::Prod<Alt, LArray<Alt>>>> {
        Ok(lean_types::Option::from_option(
            super::choose_root_alt(s, alts)
                .map(|(r, o)| lean_types::Prod::new(r, LArray::from_vec(o))),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.chooseRootIdx",
        boxed
    )]
    pub fn choose_root_idx(
        s: &mut LcnfSimpM<'_>,
        alts: &LArray<Alt>,
    ) -> Res<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(
            super::choose_root_idx(s, alts).map(|i| Nat::from_u64(i as u64)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.hasNoUsedParams",
        boxed
    )]
    pub fn has_no_used_params(s: &mut LcnfSimpM<'_>, alt: &Alt) -> Res<bool> {
        Ok(super::has_no_used_params(s, alt))
    }
}

/// v4.35 and earlier's `addDefaultAlt alts` (`Simp/DefaultAlt.lean` before v4.36): unless there is
/// a `default` alternative already, the alternative whose code the most later arms share (alpha
/// equivalence, `getMaxOccs`) replaces them all by one `default` alternative.
fn add_default_alt_v435(s: &mut LcnfSimpM<'_>, alts: LArray<Alt>) -> Res<LArray<Alt>> {
    use lean_types::lean::compiler::lcnf::basic::Purity;
    if alts.len() <= 1
        || alts
            .iter()
            .any(|a| matches!(a.view(), AltView::Default { .. }))
    {
        return Ok(alts);
    }
    let v: Vec<Alt> = alts.iter().cloned().collect();
    let eqv = |a: &Alt, b: &Alt| {
        crate::compiler::lcnf::alpha_eqv::code_alpha_eqv_entry(
            Purity::Pure,
            alt_code(a).clone(),
            alt_code(b).clone(),
        )
    };
    // `getMaxOccs`: the first alternative with the most alpha-equivalent alternatives after it.
    let occs = |i: usize| 1 + v[i + 1..].iter().filter(|a| eqv(a, &v[i])).count();
    let (mut max_i, mut max) = (0, occs(0));
    for i in 1..v.len() {
        let c = occs(i);
        if c > max {
            (max_i, max) = (i, c);
        }
    }
    if max == 1 {
        return Ok(alts);
    }
    let max_alt = v[max_i].clone();
    mark_simplified(s);
    let m = s.inner_mut().inner_mut();
    let mut alts_new = Vec::new();
    let mut first = true;
    for alt in &v {
        if eqv(alt, &max_alt) {
            crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
                m,
                Purity::Pure,
                &alt_params(alt),
            )?;
            if !first {
                crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                    m,
                    Purity::Pure,
                    alt_code(alt),
                )?;
            }
            first = false;
        } else {
            alts_new.push(alt.clone());
        }
    }
    alts_new.push(Alt::default(alt_code(&max_alt).clone()));
    Ok(LArray::from_vec(alts_new))
}
