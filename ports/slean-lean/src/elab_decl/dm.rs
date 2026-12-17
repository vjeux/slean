//! The `DoElabM` monad's runtime (`Lean.Elab.Do.DoElabM := ReaderT Do.Context TermElabM`,
//! `src/Lean/Elab/Do/Basic.lean`): the layers under the `Do` context, the context changes a
//! `DoElabM` continuation runs under, and the closures the `do` elaborator stores in its data
//! (`DoElemCont.k`, `ReturnCont.k`) or hands to `TermElabM` combinators (`runInBase`).
//!
//! Lean lifts the `MetaM` and `CoreM` combinators through the `ReaderT`/`StateRefT` layers by
//! `MonadControlT`, which only passes the outer contexts and state cells on: a context change
//! below the `Do` layer is the same change seen from it ([`with_meta_ctx`], [`with_core_ctx`]).

use lean_obj::closure::Closure;
use lean_obj::monad::{MonadHandle, ReaderLayer};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::Context as CoreContext;
use lean_types::lean::elab::r#do::basic::Context;
use lean_types::lean::elab::term::term_elab_m::Context as TermContext;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::lean::metavar_context::LocalInstance;
use lean_types::monad::{CoreM, DoElabFamily, MetaM, TermFamily, TermM};
use lean_types::prelude::*;

pub use lean_types::monad::DoElabM;

/// The result of a `DoElabM` (or `TermElabM`, `MetaM`) computation.
pub type R<T> = Result<T, Exception>;

/// The `TermElabM` layer under the `Do` context.
pub fn term<'b, 'a>(m: &'b mut DoElabM<'a>) -> &'b mut TermM<'a> {
    m.inner_mut()
}

/// The `MetaM` layer.
pub fn meta<'b, 'a>(m: &'b mut DoElabM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut()
}

/// The `CoreM` layer.
pub fn core<'b, 'a>(m: &'b mut DoElabM<'a>) -> &'b mut CoreM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// The `Do` context (`read`).
pub fn ctx<'a>(m: &DoElabM<'a>) -> &'a Context {
    m.ctx()
}

/// The term context (`readThe Term.Context`).
pub fn term_ctx<'a>(m: &DoElabM<'a>) -> &'a TermContext {
    m.inner().ctx()
}

/// The `MetaM` context.
pub fn meta_ctx<'a>(m: &DoElabM<'a>) -> &'a MetaContext {
    m.inner().inner().ctx()
}

/// The `CoreM` context.
pub fn core_ctx<'a>(m: &DoElabM<'a>) -> &'a CoreContext {
    m.inner().inner().inner().ctx()
}

/// `getLCtx`.
pub fn lctx(m: &DoElabM<'_>) -> LocalContext {
    meta_ctx(m).lctx().clone()
}

/// `getRef`.
pub fn get_ref(m: &DoElabM<'_>) -> Syntax {
    core_ctx(m).r#ref().clone()
}

/// `getEnv`.
pub fn env(m: &DoElabM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.inner().inner().inner().with_state(|s| s.env().clone())
}

/// `getOptions`.
pub fn options(m: &DoElabM<'_>) -> lean_types::lean::data::options::Options {
    core_ctx(m).to_cold().options().clone()
}

/// `withReader (fun _ => ctx) k` at the `Do` layer.
pub fn with_do_ctx<T>(
    m: &mut DoElabM<'_>,
    ctx: &Context,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    m.with_ctx(ctx, |m| k(m))
}

/// A term context change seen from `DoElabM`.
pub fn with_term_ctx<T>(
    m: &mut DoElabM<'_>,
    ctx: &TermContext,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let mut d = m.map_inner(|t| t.rebind(ctx));
    k(&mut d)
}

/// A `MetaM` context change seen from `DoElabM` (`mapMetaM`).
pub fn with_meta_ctx<T>(
    m: &mut DoElabM<'_>,
    ctx: &MetaContext,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let mut d = m.map_inner(|t| t.map_inner(|meta| meta.rebind(ctx)));
    k(&mut d)
}

/// A `CoreM` context change seen from `DoElabM`.
pub fn with_core_ctx<T>(
    m: &mut DoElabM<'_>,
    ctx: &CoreContext,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let mut d = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|core| core.rebind(ctx))));
    k(&mut d)
}

/// `withRef ref k`: the reference replaced (`replaceRef ref (← getRef)`).
pub fn with_ref<T>(m: &mut DoElabM<'_>, r: &Syntax, k: impl FnOnce(&mut DoElabM<'_>) -> T) -> T {
    let r = slean_init::core_data::init::prelude::replace_ref(r, core_ctx(m).r#ref());
    let ctx = crate::core::rt::core_m::copy_of(core_ctx(m)).with_ref(r);
    with_core_ctx(m, &ctx, k)
}

/// `withLCtx' lctx k`: the local context replaced, the local instances kept.
pub fn with_lctx_prime<T>(
    m: &mut DoElabM<'_>,
    lctx: LocalContext,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let ctx = crate::core::rt::core_m::copy_of(meta_ctx(m)).with_lctx(lctx);
    with_meta_ctx(m, &ctx, k)
}

/// `withLCtx lctx localInsts k` (`withLocalContextImp`): both replaced.
pub fn with_lctx<T>(
    m: &mut DoElabM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let ctx = crate::core::rt::core_m::copy_of(meta_ctx(m))
        .with_lctx(lctx)
        .with_local_instances(local_insts);
    with_meta_ctx(m, &ctx, k)
}

/// `withReader (fun ctx => { ctx with … }) k` at the `Do` layer, from the current context.
pub fn with_do_ctx_map<T>(
    m: &mut DoElabM<'_>,
    f: impl FnOnce(Context) -> Context,
    k: impl FnOnce(&mut DoElabM<'_>) -> T,
) -> T {
    let ctx = f(crate::core::rt::core_m::copy_of(ctx(m)));
    with_do_ctx(m, &ctx, k)
}

/// `withFreshMacroScope k` (`Core.withFreshMacroScope`, lifted): the next macro scope taken
/// from the `CoreM` state, current while `k` runs.
pub fn with_fresh_macro_scope<T>(m: &mut DoElabM<'_>, k: impl FnOnce(&mut DoElabM<'_>) -> T) -> T {
    let fresh = {
        let c = core(m);
        let mut st = c.state();
        let fresh = st.next_macro_scope().clone();
        let next = Nat::add(&fresh, &Nat::small(1));
        st.update(|s| s.with_next_macro_scope(next));
        fresh
    };
    let c = core_ctx(m);
    let cold = c.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = crate::core::rt::core_m::copy_of(c).with_to_cold(cold);
    with_core_ctx(m, &ctx, k)
}

/// `withIncRecDepth k` (`Lean.withIncRecDepth`, `MonadRecDepth` lifted from `CoreM`): the
/// maximum recursion depth error at the current reference when the depth is at the maximum.
pub fn with_inc_rec_depth<T>(
    m: &mut DoElabM<'_>,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    let c = core_ctx(m);
    let curr = c.curr_rec_depth().clone();
    let max = c.to_cold().max_rec_depth().clone();
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if !max.is_zero() && curr == max {
        return Err(crate::core::rt::core_m::max_rec_depth_error(get_ref(m)));
    }
    let ctx =
        crate::core::rt::core_m::copy_of(c).with_curr_rec_depth(Nat::add(&curr, &Nat::small(1)));
    with_core_ctx(m, &ctx, k)
}

/// `checkSystem module` (`Core.checkSystem`, lifted).
pub fn check_system(m: &mut DoElabM<'_>, module: &str) -> R<()> {
    use crate::core::rt::core_m::CoreOps;
    core(m).check_system(module)
}

/// `trace[cls] msg`: `msg` built only when the class is enabled.
pub fn trace(
    m: &mut DoElabM<'_>,
    cls: &Name,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> R<()> {
    crate::core::rt::trace::trace(m, cls, msg)
}

/// A `DoElabM` action of `arity` own arguments running `f` (a `DoElemCont.k`, a `ReturnCont.k`):
/// Lean may run it any number of times, so `f` keeps what it captures.
pub fn do_fn(arity: usize, f: impl Fn(&mut DoElabM<'_>, Vec<Obj>) -> R<Obj> + 'static) -> Closure {
    Closure::from_monadic_fn_local::<DoElabFamily>(arity, move |m, args| {
        f(m, args).map_err(|e| e.into_obj())
    })
}

/// `runInBase` (`controlAtTermElabM`): a `TermElabM` action of `arity` own arguments running `f`
/// under the `Do` context `ctx`.
pub fn term_fn(
    ctx: Context,
    arity: usize,
    f: impl Fn(&mut DoElabM<'_>, Vec<Obj>) -> R<Obj> + 'static,
) -> Closure {
    Closure::from_monadic_fn_local::<TermFamily>(arity, move |t, args| {
        let mut d = ReaderLayer::new(&ctx, t.reborrow());
        f(&mut d, args).map_err(|e| e.into_obj())
    })
}

/// `x args`: a `DoElabM` action (a closure of `DoElabM α` or of `β → DoElabM α`) run here.
pub fn run(m: &mut DoElabM<'_>, x: &Obj, args: Vec<Obj>) -> R<Obj> {
    Closure::cast_ref(x)
        .call(m, args)
        .map_err(Exception::from_obj)
}

/// `x args` for a `TermElabM` action, from `DoElabM` (`liftM`).
pub fn run_term(m: &mut DoElabM<'_>, x: &Obj, args: Vec<Obj>) -> R<Obj> {
    Closure::cast_ref(x)
        .call(term(m), args)
        .map_err(Exception::from_obj)
}

/// `x args` for a `MetaM` action, from `DoElabM` (`liftM`).
pub fn run_meta(m: &mut DoElabM<'_>, x: &Obj, args: Vec<Obj>) -> R<Obj> {
    Closure::cast_ref(x)
        .call(meta(m), args)
        .map_err(Exception::from_obj)
}

/// `Unit`'s value, `()`.
pub fn unit() -> Obj {
    Obj::boxed(0)
}

/// `try x catch ex => h ex` in `DoElabM` (`Core.tryCatch`, lifted): interrupts and runtime
/// exceptions are not caught.
pub fn try_catch<T>(
    m: &mut DoElabM<'_>,
    x: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
    h: impl FnOnce(&mut DoElabM<'_>, Exception) -> R<T>,
) -> R<T> {
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                h(m, ex)
            }
        }
    }
}

/// A name from its components (`` `a.b.c ``).
pub use crate::core::rt::names::name as name_of;

/// `n == m` on names (`Name.beq`).
pub fn name_eq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `toMessageData s` of a string: `stringToMessageData`.
pub use crate::core::rt::message::of_str as text;

/// `a ++ b` on messages (`MessageData.compose`).
pub fn compose(
    a: lean_types::lean::message::MessageData,
    b: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::MessageData {
    lean_types::lean::message::MessageData::compose(a, b)
}

/// `m!"…"`: the chunks in order, each `toMessageData`'d, appended left to right (`expandInterpolatedStr`).
pub fn msg(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    // An `m!` of no nonempty chunk is `toMessageData ""`.
    let mut it = parts.into_iter();
    let Some(first) = it.next() else {
        return text("");
    };
    it.fold(first, compose)
}

/// `toMessageData e` of an expression (`MessageData.ofExpr`).
pub fn of_expr(e: &Expr) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::of_expr_port(e.clone())
}

/// `toMessageData stx` of syntax (`MessageData.ofSyntax`).
pub fn of_syntax(s: &Syntax) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::of_syntax(s.clone())
}

/// `mkFreshFVarId` (from `Core.State.ngen`).
pub fn mk_fresh_fvar_id(m: &mut DoElabM<'_>) -> lean_types::lean::expr::FVarId {
    use crate::meta::basic::MetaOps;
    meta(m).mk_fresh_fvar_id()
}

/// `withNewFVar fvar fvarType k` (`Lean.Meta.Basic`, private): `k fvar`, with `fvar` a local
/// instance when its type is a class (`withNewLocalInstanceImp`: not for an implementation
/// detail).
fn with_new_fvar<T>(
    m: &mut DoElabM<'_>,
    fvar: Expr,
    ty: Expr,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<T>,
) -> R<T> {
    match crate::meta::basic_misc::exports::is_class_q(meta(m), ty)?.get() {
        Some(c) => {
            let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(meta(m), &fvar)?;
            if crate::data::vocab::local_context::is_implementation_detail(&decl) {
                k(m, fvar)
            } else {
                let insts = meta_ctx(m)
                    .local_instances()
                    .clone()
                    .push(LocalInstance::mk(c.clone(), fvar.clone()));
                let ctx = crate::core::rt::core_m::copy_of(meta_ctx(m)).with_local_instances(insts);
                with_meta_ctx(m, &ctx, |m| k(m, fvar))
            }
        }
        None => k(m, fvar),
    }
}

/// `withLocalDecl n bi type k kind` (`withLocalDeclImp`, lifted).
pub fn with_local_decl<T>(
    m: &mut DoElabM<'_>,
    n: Name,
    bi: u8,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<T>,
) -> R<T> {
    let fvar_id = mk_fresh_fvar_id(m);
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi),
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    );
    let fvar = crate::data::vocab::expr::mk_fvar(fvar_id);
    with_lctx_prime(m, lctx, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withLocalDeclD n type k`.
pub fn with_local_decl_d<T>(
    m: &mut DoElabM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<T>,
) -> R<T> {
    with_local_decl(m, n, 0, ty, 0, k)
}

/// `withLetDecl n type val k nondep kind` (`withLetDeclImp`, lifted).
pub fn with_let_decl<T>(
    m: &mut DoElabM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<T>,
) -> R<T> {
    let fvar_id = mk_fresh_fvar_id(m);
    let lctx = crate::data::vocab::local_context::mk_let_decl(
        lctx(m),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    );
    let fvar = crate::data::vocab::expr::mk_fvar(fvar_id);
    with_lctx_prime(m, lctx, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withLocalDecls declInfos k kind` (its `loop`), lifted: one local declaration per info, each
/// type computed from the variables before it.
pub fn with_local_decls<T>(
    m: &mut DoElabM<'_>,
    decl_infos: &[(Name, u8, &dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>)],
    kind: u8,
    k: impl FnOnce(&mut DoElabM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    fn go<T>(
        m: &mut DoElabM<'_>,
        decl_infos: &[(Name, u8, &dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>)],
        kind: u8,
        acc: Vec<Expr>,
        k: impl FnOnce(&mut DoElabM<'_>, Vec<Expr>) -> R<T>,
    ) -> R<T> {
        if acc.len() < decl_infos.len() {
            let (name, bi, type_ctor) = &decl_infos[acc.len()];
            let ty = type_ctor(m, &acc)?;
            with_local_decl(m, name.clone(), *bi, ty, kind, |m, x| {
                let mut acc = acc;
                acc.push(x);
                go(m, decl_infos, kind, acc, k)
            })
        } else {
            k(m, acc)
        }
    }
    go(m, decl_infos, kind, Vec::new(), k)
}

/// `withLocalDeclsDND declInfos k`: default binders of the given types, not depending on each
/// other.
pub fn with_local_decls_dnd<T>(
    m: &mut DoElabM<'_>,
    decl_infos: Vec<(Name, Expr)>,
    k: impl FnOnce(&mut DoElabM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let ctors: Vec<Box<dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>>> = decl_infos
        .iter()
        .map(|(_, t)| {
            let t = t.clone();
            Box::new(move |_: &mut DoElabM<'_>, _: &[Expr]| Ok(t.clone()))
                as Box<dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>>
        })
        .collect();
    let infos: Vec<(Name, u8, &dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>)> = decl_infos
        .iter()
        .zip(ctors.iter())
        .map(|((n, _), c)| (n.clone(), 0u8, c.as_ref()))
        .collect();
    with_local_decls(m, &infos, 0, k)
}

/// `mvarId.withContext x` (`withMVarContextImp`, lifted): `x` in the metavariable's local
/// context and local instances.
pub fn mvar_with_context<T>(
    m: &mut DoElabM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(meta(m), mvar_id.clone())?;
    with_lctx(m, decl.lctx().clone(), decl.local_instances().clone(), k)
}

/// `withNewMCtxDepth (allowLevelAssignments) x` (`withNewMCtxDepthImp`, lifted): `x` at a new
/// metavariable context depth with no postponed universe constraints; both put back however
/// `x` ends.
pub fn with_new_mctx_depth<T>(
    m: &mut DoElabM<'_>,
    allow_level_assignments: bool,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::StateApi as _;
    let (saved_mctx, saved_postponed) =
        meta(m).with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    meta(m).state().update(|s| {
        let mctx = s.mctx().clone();
        s.with_mctx(crate::data::vocab::metavar_context::inc_depth(
            mctx,
            allow_level_assignments,
        ))
        .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = k(m);
    meta(m)
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `withLCtx' lctx k` in `TermElabM`.
pub fn term_with_lctx_prime<T>(
    m: &mut TermM<'_>,
    lctx: LocalContext,
    k: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    let ctx = crate::core::rt::core_m::copy_of(m.inner().ctx()).with_lctx(lctx);
    let mut t = m.map_inner(|meta| meta.rebind(&ctx));
    k(&mut t)
}

/// `getLCtx` in `TermElabM`.
pub fn term_lctx(m: &TermM<'_>) -> LocalContext {
    m.inner().ctx().lctx().clone()
}

/// A `TermElabM` closure of `arity` own arguments.
pub fn term_closure(
    arity: usize,
    f: impl Fn(&mut TermM<'_>, Vec<Obj>) -> R<Obj> + 'static,
) -> Closure {
    Closure::from_monadic_fn_local::<TermFamily>(arity, move |t, args| {
        f(t, args).map_err(|e| e.into_obj())
    })
}

/// `withRef ref k` in `TermElabM`.
pub fn term_with_ref<T>(m: &mut TermM<'_>, r: &Syntax, k: impl FnOnce(&mut TermM<'_>) -> T) -> T {
    let r = slean_init::core_data::init::prelude::replace_ref(r, m.inner().inner().ctx().r#ref());
    let ctx = crate::core::rt::core_m::copy_of(m.inner().inner().ctx()).with_ref(r);
    let mut t = m.map_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)));
    k(&mut t)
}

/// `MonadQuotation.addMacroScope n`: `n` with the current macro scope, in the quotation context
/// (`Core.Context.quotContext`, `<module>.<uniq>._hygCtx` within a command).
pub fn add_macro_scope(m: &DoElabM<'_>, n: Name) -> Name {
    let cold = core_ctx(m).to_cold();
    slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        n,
        cold.curr_macro_scope().clone(),
    )
}

/// `withFreshMacroScope (MonadQuotation.addMacroScope n)`, the name `mkFreshBinderName` and
/// `mkFreshIdent` make.
pub fn fresh_macro_scoped_name(m: &mut DoElabM<'_>, n: Name) -> Name {
    with_fresh_macro_scope(m, |m| add_macro_scope(m, n))
}

/// `withFreshMacroScope k` in `TermElabM`.
pub fn term_with_fresh_macro_scope<T>(m: &mut TermM<'_>, k: impl FnOnce(&mut TermM<'_>) -> T) -> T {
    let fresh = {
        let c = m.inner_mut().inner_mut();
        let mut st = c.state();
        let fresh = st.next_macro_scope().clone();
        let next = Nat::add(&fresh, &Nat::small(1));
        st.update(|s| s.with_next_macro_scope(next));
        fresh
    };
    let c = m.inner().inner().ctx();
    let cold = c.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = crate::core::rt::core_m::copy_of(c).with_to_cold(cold);
    let mut t = m.map_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)));
    k(&mut t)
}
