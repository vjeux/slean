//! Port of `Lean.Compiler.LCNF.SimpCase` (`src/Lean/Compiler/LCNF/SimpCase.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: the impure phase's `cases` simplification (unreachable
//! arms dropped, single arms inlined, the most common arm folded into a default).

use crate::compiler::lcnf::alpha_eqv::code_alpha_eqv;
use crate::compiler::lcnf::basic::{
    alt_code, alt_update_code, code_update_cont, code_update_fun, map_mono_m,
};
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Cases, CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValue,
    DeclValueView, FunDeclApi as _, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `getMaxOccs alts`: the alternative whose body appears in most arms (alpha equivalence), and
/// its number of occurrences.
pub fn get_max_occs(alts: &[Alt]) -> (Alt, usize) {
    let num_occs_of = |i: usize| {
        let code = alt_code(&alts[i]);
        1 + alts[i + 1..]
            .iter()
            .filter(|a| code_alpha_eqv(alt_code(a), code))
            .count()
    };
    let mut max_alt = alts[0].clone();
    let mut max = num_occs_of(0);
    for i in 1..alts.len() {
        let curr = num_occs_of(i);
        if curr > max {
            max_alt = alts[i].clone();
            max = curr;
        }
    }
    (max_alt, max)
}

/// `addDefaultAlt alts`.
pub fn add_default_alt(m: &mut CompilerM<'_>, alts: Vec<Alt>) -> Res<Vec<Alt>> {
    if alts.len() <= 1
        || alts
            .iter()
            .any(|a| matches!(a.view(), AltView::Default { .. }))
    {
        return Ok(alts);
    }
    let (max, noccs) = get_max_occs(&alts);
    if noccs == 1 {
        return Ok(alts);
    }
    let mut alts_new = Vec::new();
    let mut first = true;
    let max_code = alt_code(&max).clone();
    for alt in alts {
        if code_alpha_eqv(alt_code(&alt), &max_code) {
            // `let .ctorAlt _ k := alt | unreachable!`.
            let AltView::CtorAlt { code: k, .. } = alt.view() else {
                unreachable!("addDefaultAlt: not a `ctorAlt`")
            };
            if !first {
                crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                        Purity::Impure as u8,
                    ),
                    k,
                )?;
            }
            first = false;
        } else {
            alts_new.push(alt);
        }
    }
    alts_new.push(Alt::default(max_code));
    Ok(alts_new)
}

/// `filterUnreachable alts`.
pub fn filter_unreachable(alts: &LArray<Alt>) -> Vec<Alt> {
    alts.iter()
        .filter(|a| !matches!(alt_code(a).view(), CodeView::Unreach { .. }))
        .cloned()
        .collect()
}

/// `simplifyCases c`.
pub fn simplify_cases(m: &mut CompilerM<'_>, c: &Cases) -> Res<Code> {
    let alts = filter_unreachable(c.alts());
    let alts = add_default_alt(m, alts)?;
    match alts.len() {
        0 => Ok(Code::unreach(c.result_type().clone())),
        1 => Ok(alt_code(&alts[0]).clone()),
        _ => Ok(Code::cases(c.clone().with_alts(LArray::from_vec(alts)))),
    }
}

/// `Code.simpCase code`.
pub fn code_simp_case(m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
    match code.view() {
        CodeView::Cases { cases } => {
            let alts = map_mono_m(cases.alts(), |a| -> Res<Alt> {
                let k = code_simp_case(m, alt_code(a))?;
                Ok(alt_update_code(a, k))
            })?;
            simplify_cases(m, &cases.clone().with_alts(alts))
        }
        CodeView::Jp { decl, k } => {
            let v = code_simp_case(m, decl.value())?;
            let decl = crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_value(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::Impure,
                decl.clone(),
                v,
            )?;
            let k = code_simp_case(m, k)?;
            Ok(code_update_fun(code, decl, k))
        }
        CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => {
            Ok(code.clone())
        }
        CodeView::Let { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Del { k, .. }
        | CodeView::Oset { k, .. } => {
            let k = code_simp_case(m, k)?;
            Ok(code_update_cont(code, k))
        }
        _ => unreachable!("`.fun` in impure code"),
    }
}

/// `Decl.simpCase decl`.
pub fn decl_simp_case(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(code_simp_case(m, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `ensureHasDefault alts`.
pub fn ensure_has_default(alts: &LArray<Alt>) -> LArray<Alt> {
    if alts
        .iter()
        .any(|a| matches!(a.view(), AltView::Default { .. }))
        || alts.len() < 2
    {
        return alts.clone();
    }
    let mut v: Vec<Alt> = alts.iter().cloned().collect();
    let last = v.pop().unwrap();
    v.push(Alt::default(alt_code(&last).clone()));
    LArray::from_vec(v)
}

/// Port entries of `Lean.Compiler.LCNF.SimpCase`.
pub mod entries {
    use super::*;

    /// `Code.simpCase`.
    pub fn code_simp_case(m: &mut CompilerM<'_>, code: Code) -> Res<Code> {
        super::code_simp_case(m, &code)
    }
    /// `Decl.simpCase`.
    pub fn decl_simp_case(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        super::decl_simp_case(m, decl)
    }
    /// `ensureHasDefault`.
    pub fn ensure_has_default(alts: LArray<Alt>) -> LArray<Alt> {
        super::ensure_has_default(&alts)
    }
    /// `filterUnreachable`.
    pub fn filter_unreachable(alts: &LArray<Alt>) -> LArray<Alt> {
        LArray::from_vec(super::filter_unreachable(alts))
    }
}
