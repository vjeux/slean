//! Port of `Lean.Compiler.LCNF.Bind` (`src/Lean/Compiler/LCNF/Bind.lean`): `Code.bind` with a
//! Rust continuation (Simp's continuations run on Simp's own state), `mkNewParams`, and
//! eta-expansion of local functions.

use crate::lcnf::basic::{FKey, alt_code};
use crate::lcnf::compiler_m::throw_error;
use lean_calls::lean::compiler::lcnf::{compiler_m, infer_type, types};
use lean_obj::{LArray, LString};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Cases, Code, CodeView, FunDecl, LetValue, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

type Res<T> = Result<T, Exception>;

/// `CompilerM.codeBind`: `c >>= f`, `f` applied to the variable each `return` returns. The
/// rebuilt nodes are new objects, as Lean's constructors make them; a jump to a join point not
/// declared in `c` is an error.
pub(crate) fn code_bind(
    m: &mut CompilerM<'_>,
    pu: Purity,
    c: &Code,
    f: &mut dyn FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code>,
) -> Res<Code> {
    let mut jps = FxHashSet::default();
    bind_go(m, pu, c, f, &mut jps)
}

fn bind_go(
    m: &mut CompilerM<'_>,
    pu: Purity,
    c: &Code,
    f: &mut dyn FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code>,
    jps: &mut FxHashSet<FKey>,
) -> Res<Code> {
    match c.view() {
        CodeView::Let { decl, k } => Ok(Code::r#let(decl.clone(), bind_go(m, pu, k, f, jps)?)),
        CodeView::Fun { decl, k } => Ok(Code::fun(decl.clone(), bind_go(m, pu, k, f, jps)?)),
        CodeView::Jp { decl, k } => {
            let value = bind_go(m, pu, decl.value(), f, jps)?;
            let ty =
                infer_type::infer_param_type(m, pu as u8, decl.params().clone(), value.clone())?;
            let decl = compiler_m::update_prime(m, pu as u8, decl.clone(), ty, value)?;
            // `withReader (·.insert decl.fvarId)`.
            let key = FKey(decl.fvar_id().clone());
            let added = jps.insert(key.clone());
            let k = bind_go(m, pu, k, f, jps);
            if added {
                jps.remove(&key);
            }
            Ok(Code::jp(decl, k?))
        }
        CodeView::Cases { cases } => {
            let mut alts = Vec::with_capacity(cases.alts().len());
            for alt in cases.alts().iter() {
                let k = bind_go(m, pu, alt_code(alt), f, jps)?;
                alts.push(match alt.view() {
                    AltView::Alt {
                        ctor_name, params, ..
                    } => Alt::alt(ctor_name.clone(), params.clone(), k),
                    AltView::Default { .. } => Alt::default(k),
                    AltView::CtorAlt { info, .. } => Alt::ctor_alt(info.clone(), k),
                });
            }
            // `mapM` keeps an empty array itself.
            let alts = if alts.is_empty() {
                cases.alts().clone()
            } else {
                LArray::from_vec(alts)
            };
            if alts.is_empty() {
                return throw_error(m, "`Code.bind` failed, empty `cases` found");
            }
            let result_type = infer_type::mk_cases_result_type(m, pu as u8, alts.clone())?;
            Ok(Code::cases(Cases::mk(
                cases.type_name().clone(),
                result_type,
                cases.discr().clone(),
                alts,
            )))
        }
        CodeView::Return { fvar_id } => f(m, fvar_id.clone()),
        CodeView::Jmp { fvar_id, .. } => {
            if !jps.contains(&FKey(fvar_id.clone())) {
                return throw_error(
                    m,
                    "`Code.bind` failed, it contains an out-of-scope join point",
                );
            }
            Ok(c.clone())
        }
        CodeView::Unreach { r#type } => {
            // An auxiliary parameter gives `f`'s result a type.
            let aux = compiler_m::mk_aux_param(m, pu as u8, r#type.clone(), false)?;
            let k = f(m, aux.fvar_id().clone())?;
            let type_new = infer_type::code_infer_type(m, pu as u8, k.clone())?;
            compiler_m::erase_code(m, pu as u8, &k)?;
            compiler_m::erase_param(m, pu as u8, &aux)?;
            Ok(Code::unreach(type_new))
        }
        _ => unreachable!("Code.bind: impure code in a pure pass"),
    }
}

/// `mkNewParams`: a parameter per arrow of `type` (head-beta-reducing the codomain).
pub(crate) fn mk_new_params(m: &mut CompilerM<'_>, pu: Purity, ty: &Expr) -> Res<Vec<Param>> {
    let mut ty = ty.clone();
    let mut xs: Vec<Expr> = Vec::new();
    let mut ps: Vec<Param> = Vec::new();
    loop {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        {
            let d =
                lean_calls::lean::expr::instantiate_rev(binder_type, &LArray::from_vec(xs.clone()));
            let borrowed = lean_calls::lean::compiler::borrowed_annotation::is_marked_borrowed(&d);
            let p = compiler_m::mk_aux_param(m, pu as u8, d, borrowed)?;
            xs.push(Expr::fvar(p.fvar_id().clone()));
            ps.push(p);
            let b = body.clone();
            ty = b;
            continue;
        }
        let t = lean_calls::lean::expr::instantiate_rev(&ty, &LArray::from_vec(xs.clone()));
        let t2 = lean_calls::lean::expr::head_beta(t.clone());
        if !lean_containers::key::Key::key_eq(&t2, &t) {
            ty = t2;
            xs.clear();
            continue;
        }
        return Ok(ps);
    }
}

/// `isEtaExpandCandidateCore`.
pub(crate) fn is_eta_expand_candidate(ty: &Expr, params: &LArray<Param>) -> bool {
    let arity = types::get_arrow_arity(ty.clone());
    arity.to_u64().map_or(true, |a| a as usize > params.len())
}

/// `FunDecl.etaExpand`.
pub(crate) fn fun_decl_eta_expand(m: &mut CompilerM<'_>, decl: FunDecl) -> Res<FunDecl> {
    if !is_eta_expand_candidate(decl.r#type(), decl.params()) {
        return Ok(decl);
    }
    // `etaExpandCore`.
    let xs0: LArray<Expr> = decl
        .params()
        .iter()
        .map(|p| Expr::fvar(p.fvar_id().clone()))
        .collect();
    let value_type = types::instantiate_forall(m.inner_mut(), decl.r#type().clone(), &xs0)?;
    let ps_new = mk_new_params(m, Purity::Pure, &value_type)?;
    let params: LArray<Param> = decl
        .params()
        .iter()
        .cloned()
        .chain(ps_new.iter().cloned())
        .collect();
    let xs: LArray<lean_types::lean::compiler::lcnf::basic::Arg> = ps_new
        .iter()
        .map(|p| lean_types::lean::compiler::lcnf::basic::Arg::fvar(p.fvar_id().clone()))
        .collect();
    let value = code_bind(m, Purity::Pure, decl.value(), &mut |m, fvar_id| {
        let value = LetValue::fvar(fvar_id, xs.clone());
        let aux = infer_type::mk_aux_let_decl(m, Purity::Pure as u8, value, eta_prefix())?;
        Ok(Code::r#let(
            aux.clone(),
            Code::r#return(aux.fvar_id().clone()),
        ))
    })?;
    let ty = decl.r#type().clone();
    compiler_m::update_fun_decl_imp(m, Purity::Pure as u8, decl, ty, params, value)
}

/// The `_x` prefix of `etaExpandCore`'s `mkAuxLetDecl`.
pub(crate) fn eta_prefix() -> lean_types::init::prelude::Name {
    crate::closed!(
        lean_types::init::prelude::Name,
        lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            LString::new("_x")
        )
    )
}
