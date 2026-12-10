//! Shared helpers of the LCNF backend ports (not a port file): `CompilerM`'s local context
//! lookups and message context (`Lean.Compiler.LCNF.CompilerM`, `src/Lean/Compiler/LCNF/
//! CompilerM.lean`) and the impure types' predicates (`src/Lean/Compiler/LCNF/Types.lean`), on
//! the safe API.

use crate::compiler::ir::to_ir_type::{ImpureType, impure_type};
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
            lean_calls::lean::compiler::lcnf::l_ctx::to_local_context(s.lctx(), pu as u8)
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

/// `throwError msg` in `CompilerM` (its message context, CoreM's reference).
pub(crate) fn throw_error<T>(m: &mut CompilerM<'_>, msg: MessageData) -> Result<T, Exception> {
    let msg = CompilerTrace(m).add_message_context(msg)?;
    Err(Exception::error(
        slean_core::rt::core_m::CoreOps::ref_(m.inner()),
        msg,
    ))
}
