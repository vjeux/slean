//! Shared helpers of the LCNF backend ports (not a port file): `CompilerM`'s local context
//! lookups and message context (`Lean.Compiler.LCNF.CompilerM`, `src/Lean/Compiler/LCNF/
//! CompilerM.lean`) and the impure types' predicates (`src/Lean/Compiler/LCNF/Types.lean`), on
//! the safe API.

use crate::to_ir_type::{ImpureType, impure_type};
use lean_containers::hash_map::HashMapExt;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{FunDecl, LetDecl, Param, Purity};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_core::rt::trace::TraceM;

/// `getPurity`: the purity of the current phase.
pub(crate) fn get_purity(m: &CompilerM<'_>) -> Purity {
    match m.ctx().phase() {
        Phase::Base | Phase::Mono => Purity::Pure,
        Phase::Impure => Purity::Impure,
    }
}

/// `findParam?`.
pub(crate) fn find_param(m: &CompilerM<'_>, pu: Purity, fvar_id: &FVarId) -> Option<Param> {
    m.with_state(|s| {
        let lctx = s.lctx();
        let params = match pu {
            Purity::Pure => lctx.params_pure(),
            Purity::Impure => lctx.params_impure(),
        };
        params.get(fvar_id).cloned()
    })
}

/// `findLetDecl?`.
pub(crate) fn find_let_decl(m: &CompilerM<'_>, pu: Purity, fvar_id: &FVarId) -> Option<LetDecl> {
    m.with_state(|s| {
        let lctx = s.lctx();
        let decls = match pu {
            Purity::Pure => lctx.let_decls_pure(),
            Purity::Impure => lctx.let_decls_impure(),
        };
        decls.get(fvar_id).cloned()
    })
}

/// `findFunDecl?`.
pub(crate) fn find_fun_decl(m: &CompilerM<'_>, pu: Purity, fvar_id: &FVarId) -> Option<FunDecl> {
    m.with_state(|s| {
        let lctx = s.lctx();
        let decls = match pu {
            Purity::Pure => lctx.fun_decls_pure(),
            Purity::Impure => lctx.fun_decls_impure(),
        };
        decls.get(fvar_id).cloned()
    })
}

/// The `binderName` and `type` of a local declaration (let, then parameter, then function: the
/// order of `getType` and `getBinderName`).
fn local_binder(m: &CompilerM<'_>, fvar_id: &FVarId) -> Option<(Name, Expr)> {
    let pu = get_purity(m);
    if let Some(d) = find_let_decl(m, pu, fvar_id) {
        let v = d.view();
        return Some((v.binder_name.clone(), v.r#type.clone()));
    }
    if let Some(p) = find_param(m, pu, fvar_id) {
        let v = p.view();
        return Some((v.binder_name.clone(), v.r#type.clone()));
    }
    if let Some(d) = find_fun_decl(m, pu, fvar_id) {
        let v = d.view();
        return Some((v.binder_name.clone(), v.r#type.clone()));
    }
    None
}

/// `throwError s!"unknown free variable {fvarId.name}"` (the missing case of `getType` and
/// `getBinderName`).
fn unknown_fvar<T>(m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Result<T, Exception> {
    let msg = slean_core::m!("unknown free variable ", fvar_id.name().clone());
    let msg = CompilerTrace(m).add_message_context(msg)?;
    Err(Exception::error(
        slean_core::rt::core_m::CoreOps::ref_(m.inner()),
        msg,
    ))
}

/// `getType`.
pub(crate) fn get_type(m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Result<Expr, Exception> {
    match local_binder(m, fvar_id) {
        Some((_, t)) => Ok(t),
        None => unknown_fvar(m, fvar_id),
    }
}

/// `getBinderName`.
pub(crate) fn get_binder_name(m: &mut CompilerM<'_>, fvar_id: &FVarId) -> Result<Name, Exception> {
    match local_binder(m, fvar_id) {
        Some((n, _)) => Ok(n),
        None => unknown_fvar(m, fvar_id),
    }
}

/// `CompilerM` as a traced monad (`instance : AddMessageContext CompilerM`): a message gets the
/// environment, the LCNF local context as a `LocalContext` of the current purity, the options and
/// an empty metavariable context.
pub(crate) struct CompilerTrace<'m, 'a>(pub(crate) &'m mut CompilerM<'a>);

impl<'a> TraceM<'a> for CompilerTrace<'_, 'a> {
    fn trace_core(&self) -> &CoreM<'a> {
        self.0.inner()
    }
    fn trace_core_mut(&mut self) -> &mut CoreM<'a> {
        self.0.inner_mut()
    }
    fn add_message_context(&mut self, msg: MessageData) -> Result<MessageData, Exception> {
        let env = self.0.inner().with_state(|s| s.env().clone());
        let pu = get_purity(self.0);
        let lctx = self.0.with_state(|s| {
            crate::lcnf::l_ctx::entries::to_local_context(
                s.lctx(),
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
            )
        });
        let opts = self.0.inner().ctx().to_cold().options().clone();
        Ok(slean_core::rt::trace::with_context(
            env,
            slean_core::rt::imports::metavar_context_default(),
            lctx,
            opts,
            msg,
        ))
    }
}

/// `e.isAppOf n` for a one-component name `n`.
pub(crate) fn is_app_of1(e: &Expr, n: &str) -> bool {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Const { decl_name, .. } => {
                return matches!(decl_name.view(), NameView::Str { pre, str }
                    if matches!(pre.view(), NameView::Anonymous) && str.as_str() == n);
            }
            _ => return false,
        }
    }
}

/// `Lean.Expr.isVoid` (`e.isAppOf ``lcVoid`).
pub(crate) fn expr_is_void(e: &Expr) -> bool {
    is_app_of1(e, "lcVoid")
}

/// `Lean.Expr.isErased` (`e.isAppOf ``lcErased`).
pub(crate) fn expr_is_erased(e: &Expr) -> bool {
    is_app_of1(e, "lcErased")
}

/// `Lean.Expr.isScalar` (the impure scalar types).
pub(crate) fn expr_is_scalar(e: &Expr) -> bool {
    matches!(
        impure_type(e),
        Some(
            ImpureType::Float
                | ImpureType::Float32
                | ImpureType::Uint8
                | ImpureType::Uint16
                | ImpureType::Uint32
                | ImpureType::Uint64
                | ImpureType::Usize
        )
    )
}

/// `Lean.Expr.isObj` (`object`, `tagged`, `tobject`, `void`).
pub(crate) fn expr_is_obj(e: &Expr) -> bool {
    matches!(
        impure_type(e),
        Some(ImpureType::Object | ImpureType::Tagged | ImpureType::Tobject | ImpureType::Void)
    )
}

/// `Lean.Expr.isPossibleRef` (`object`, `tobject`).
pub(crate) fn expr_is_possible_ref(e: &Expr) -> bool {
    matches!(
        impure_type(e),
        Some(ImpureType::Object | ImpureType::Tobject)
    )
}

/// `Lean.Expr.isDefiniteRef` (`object`).
#[allow(dead_code)]
pub(crate) fn expr_is_definite_ref(e: &Expr) -> bool {
    matches!(impure_type(e), Some(ImpureType::Object))
}

/// `modifyLCtx f`: the local context taken out of the state (so `f` updates it in place when
/// nothing else holds it) and put back.
pub(crate) fn modify_lctx(
    m: &mut CompilerM<'_>,
    f: impl FnOnce(
        lean_types::lean::compiler::lcnf::l_ctx::LCtx,
    ) -> lean_types::lean::compiler::lcnf::l_ctx::LCtx,
) {
    let placeholder = lean_calls::lean::compiler::lcnf::l_ctx::DEFAULT
        .get()
        .clone();
    m.state().update(|s| {
        let lctx = s.lctx().clone();
        let s = s.with_lctx(placeholder);
        s.with_lctx(f(lctx))
    });
}

// ----- `ptrEq`-preserving updates (`Lean.Compiler.LCNF.Basic`, `CompilerM`) -----

use lean_types::lean::compiler::lcnf::basic::{Arg, Code, CodeView, LetValue};

fn same<T: lean_obj::Value>(a: &T, b: &T) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
}

/// `LetDecl.update`: a new declaration (added to the local context) unless nothing changed.
pub(crate) fn let_decl_update(
    m: &mut CompilerM<'_>,
    decl: &LetDecl,
    t: Expr,
    value: LetValue,
) -> LetDecl {
    if same(&t, decl.r#type()) && same(&value, decl.value()) {
        return decl.clone();
    }
    let d = decl.clone().with_type(t).with_value(value);
    let pu = get_purity(m);
    modify_lctx(m, |l| {
        crate::lcnf::l_ctx::entries::add_let_decl(
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
            l,
            d.clone(),
        )
    });
    d
}

/// `FunDecl.update`.
pub(crate) fn fun_decl_update(
    m: &mut CompilerM<'_>,
    decl: &FunDecl,
    t: Expr,
    params: lean_obj::LArray<Param>,
    value: Code,
) -> FunDecl {
    if same(&t, decl.r#type()) && same(&params, decl.params()) && same(&value, decl.value()) {
        return decl.clone();
    }
    let v = decl.view();
    let d = FunDecl::mk(v.fvar_id.clone(), v.binder_name.clone(), params, t, value);
    let pu = get_purity(m);
    modify_lctx(m, |l| {
        crate::lcnf::l_ctx::entries::add_fun_decl(
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
            l,
            d.clone(),
        )
    });
    d
}

/// `Code.updateLet!`.
pub(crate) fn code_update_let(code: &Code, decl: LetDecl, k: Code) -> Code {
    match code.view() {
        CodeView::Let { decl: d0, k: k0 } if same(&decl, d0) && same(&k, k0) => code.clone(),
        _ => Code::r#let(decl, k),
    }
}

/// `Code.updateFun!` (of a join point).
pub(crate) fn code_update_jp(code: &Code, decl: FunDecl, k: Code) -> Code {
    match code.view() {
        CodeView::Jp { decl: d0, k: k0 } if same(&decl, d0) && same(&k, k0) => code.clone(),
        CodeView::Fun { decl: d0, k: k0 } if same(&decl, d0) && same(&k, k0) => code.clone(),
        CodeView::Fun { .. } => Code::fun(decl, k),
        _ => Code::jp(decl, k),
    }
}

/// `Code.updateReturn!`.
pub(crate) fn code_update_return(code: &Code, f: FVarId) -> Code {
    match code.view() {
        CodeView::Return { fvar_id } if same(&f, fvar_id) => code.clone(),
        _ => Code::r#return(f),
    }
}

/// `Code.updateJmp!`.
pub(crate) fn code_update_jmp(code: &Code, f: FVarId, args: lean_obj::LArray<Arg>) -> Code {
    match code.view() {
        CodeView::Jmp { fvar_id, args: a0 } if same(&f, fvar_id) && same(&args, a0) => code.clone(),
        _ => Code::jmp(f, args),
    }
}

/// `Code.updateUnreach!`.
pub(crate) fn code_update_unreach(code: &Code, t: Expr) -> Code {
    match code.view() {
        CodeView::Unreach { r#type } if same(&t, r#type) => code.clone(),
        _ => Code::unreach(t),
    }
}

/// `LetValue.updateArgs!` (of a constructor, reuse, application or variable application).
pub(crate) fn let_value_update_args(v: &LetValue, args: lean_obj::LArray<Arg>) -> LetValue {
    use lean_types::lean::compiler::lcnf::basic::LetValueView as V;
    match v.view() {
        V::Ctor { args: a0, .. }
        | V::Fap { args: a0, .. }
        | V::Pap { args: a0, .. }
        | V::Fvar { args: a0, .. }
        | V::Reuse { args: a0, .. }
        | V::Const { args: a0, .. }
            if same(&args, a0) =>
        {
            v.clone()
        }
        V::Ctor { i, .. } => LetValue::ctor(i.clone(), args),
        V::Fap { r#fn, .. } => LetValue::fap(r#fn.clone(), args),
        V::Pap { r#fn, .. } => LetValue::pap(r#fn.clone(), args),
        V::Fvar { fvar_id, .. } => LetValue::fvar(fvar_id.clone(), args),
        V::Reuse {
            var,
            i,
            update_header,
            ..
        } => LetValue::reuse(var.clone(), i.clone(), update_header, args),
        V::Const { decl_name, us, .. } => LetValue::r#const(decl_name.clone(), us.clone(), args),
        _ => v.clone(),
    }
}

/// `Code.updateCont!`: the instruction with its continuation replaced (the same object when
/// unchanged).
pub(crate) fn code_update_cont(code: &Code, k: Code) -> Code {
    use CodeView as V;
    match code.view() {
        V::Let { decl, k: k0 } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::r#let(decl.clone(), k)
            }
        }
        V::Fun { decl, k: k0 } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::fun(decl.clone(), k)
            }
        }
        V::Jp { decl, k: k0 } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::jp(decl.clone(), k)
            }
        }
        V::Oset {
            fvar_id,
            i,
            y,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::oset(fvar_id.clone(), i.clone(), y.clone(), k)
            }
        }
        V::Uset {
            fvar_id,
            i,
            y,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::uset(fvar_id.clone(), i.clone(), y.clone(), k)
            }
        }
        V::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::sset(
                    fvar_id.clone(),
                    i.clone(),
                    offset.clone(),
                    y.clone(),
                    ty.clone(),
                    k,
                )
            }
        }
        V::SetTag {
            fvar_id,
            cidx,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::set_tag(fvar_id.clone(), cidx.clone(), k)
            }
        }
        V::Inc {
            fvar_id,
            n,
            check,
            persistent,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::inc(fvar_id.clone(), n.clone(), check, persistent, k)
            }
        }
        V::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
            k: k0,
        } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::dec(
                    fvar_id.clone(),
                    n.clone(),
                    check,
                    persistent,
                    objs_q.clone(),
                    k,
                )
            }
        }
        V::Del { fvar_id, k: k0 } => {
            if same(&k, k0) {
                code.clone()
            } else {
                Code::del(fvar_id.clone(), k)
            }
        }
        _ => code.clone(),
    }
}

/// `Code.updateAlts!`.
pub(crate) fn code_update_alts(
    code: &Code,
    alts: lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
) -> Code {
    match code.view() {
        CodeView::Cases { cases } => {
            let cv = cases.view();
            if same(&alts, cv.alts) {
                code.clone()
            } else {
                Code::cases(lean_types::lean::compiler::lcnf::basic::Cases::mk(
                    cv.type_name.clone(),
                    cv.result_type.clone(),
                    cv.discr.clone(),
                    alts,
                ))
            }
        }
        _ => code.clone(),
    }
}

/// `alts.mapMonoM (·.mapCodeM f)`: the same array when no alternative's code changed.
pub(crate) fn map_alts_code(
    m: &mut CompilerM<'_>,
    alts: &lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
    mut f: impl FnMut(&mut CompilerM<'_>, &Code) -> Result<Code, Exception>,
) -> Result<lean_obj::LArray<lean_types::lean::compiler::lcnf::basic::Alt>, Exception> {
    use lean_types::lean::compiler::lcnf::basic::{Alt, AltView};
    let mut out = Vec::with_capacity(alts.len());
    let mut changed = false;
    for alt in alts.iter() {
        let c0 = crate::lcnf::impure::emit_util::alt_code(alt);
        let c1 = f(m, c0)?;
        if same(&c1, c0) {
            out.push(alt.clone());
        } else {
            changed = true;
            out.push(match alt.view() {
                AltView::Alt {
                    ctor_name, params, ..
                } => Alt::alt(ctor_name.clone(), params.clone(), c1),
                AltView::CtorAlt { info, .. } => Alt::ctor_alt(info.clone(), c1),
                _ => Alt::default(c1),
            });
        }
    }
    Ok(if changed {
        lean_obj::LArray::from_vec(out)
    } else {
        alts.clone()
    })
}

/// `Param.updateBorrow`.
pub(crate) fn param_update_borrow(m: &mut CompilerM<'_>, p: &Param, borrow: bool) -> Param {
    if borrow == p.borrow() {
        return p.clone();
    }
    let p = p.clone().with_borrow(borrow);
    let pu = get_purity(m);
    modify_lctx(m, |l| {
        crate::lcnf::l_ctx::entries::add_param(
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
            l,
            p.clone(),
        )
    });
    p
}

/// `mkFreshFVarId` (CoreM's name generator: its current name, then advanced).
pub(crate) fn mk_fresh_fvar_id(m: &mut CompilerM<'_>) -> FVarId {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    // The generator moved out of the state (field 2), so that `next` updates it in place when
    // nothing else holds it, as slean-meta's `mkFreshId` does (spec 021 FR10).
    let mut out = None;
    m.inner_mut().state().update(|s| {
        let mut o = lean_obj::Value::into_obj(s);
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let g = <lean_types::init::meta_types::NameGenerator as lean_obj::Value>::from_obj(
                sm.take(2),
            );
            out = Some(Name::num(g.name_prefix().clone(), g.idx().clone()));
            let next = g.idx().add(&lean_obj::Nat::small(1));
            sm.set(2, lean_obj::Value::into_obj(g.with_idx(next)));
        }
        <lean_types::lean::core_m::State as lean_obj::Value>::from_obj(o)
    });
    FVarId::mk(out.expect("set by the update"))
}
