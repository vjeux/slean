//! The calls of the ports into the rest of Lean (typed calls into compiled Lean from lean-calls,
//! adapted to the ports' Rust types), and the small helpers Lean's code gets from `Expr`,
//! `Name` and the containers.

use lean_calls::lean::core_m as core_calls;
use lean_calls::lean::expr as expr_calls;
use lean_calls::lean::meta::app_builder;
use lean_calls::lean::meta::basic as meta_basic;
use lean_calls::lean::metavar_context as mctx_calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_core::rt::trace::TraceM;
use slean_meta::basic::{LocalDeclExt, MetaM, MetaOps};
use slean_meta::imports::MetaResult;

pub type R<T> = MetaResult<T>;

/// An `Array` of `xs`.
pub fn larray<T: Value + Clone>(xs: &[T]) -> LArray<T> {
    LArray::from_vec(xs.to_vec())
}

/// The elements of a `List`.
pub fn vec_of<T: Value + Clone>(l: &List<T>) -> Vec<T> {
    l.iter().cloned().collect()
}

/// The elements of an `Array`.
pub fn vec_of_array<T: Value + Clone>(a: &LArray<T>) -> Vec<T> {
    a.iter().cloned().collect()
}

/// A `List` of `xs`.
pub fn list<T: Value>(xs: Vec<T>) -> List<T> {
    List::from_vec(xs)
}

/// `n` as a `Nat`.
pub fn nat(n: usize) -> Nat {
    Nat::small(n)
}

/// A `Nat` that is an index or a size (Lean's `Nat`s here are always small).
pub fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `mkAppN f args`.
pub fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `mkConst n us`.
pub fn mk_const(n: Name, us: List<Level>) -> Expr {
    Expr::r#const(n, us)
}

/// `mkConst n` (no universe levels).
pub fn mk_const0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `mkFVar fvarId`.
pub fn mk_fvar(id: &FVarId) -> Expr {
    Expr::fvar(id.clone())
}

/// `mkMVar mvarId`.
pub fn mk_mvar(id: &MVarId) -> Expr {
    Expr::mvar(id.clone())
}

/// `e.fvarId!`.
pub fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("fvarId!: a free variable expected"),
    }
}

/// `e.mvarId!`.
pub fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => panic!("mvarId!: a metavariable expected"),
    }
}

/// `e.isFVar`.
pub fn is_fvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Fvar { .. })
}

/// `e.isConst`.
pub fn is_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { .. })
}

/// `e.isApp`.
pub fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}

/// `e.constName?` of a constant.
pub fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

/// `e.constLevels!`.
pub fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `e.isConstOf n`.
pub fn is_const_of(e: &Expr, n: &Name) -> bool {
    const_name(e) == Some(n)
}

/// `e.getAppFn`.
pub fn get_app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// `e.getAppArgs`.
pub fn get_app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

/// `e.getAppNumArgs`.
pub fn get_app_num_args(e: &Expr) -> usize {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    n
}

/// `e.appArg!`.
pub fn app_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => panic!("appArg!: an application expected"),
    }
}

/// `e.appFn!`.
pub fn app_fn(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => panic!("appFn!: an application expected"),
    }
}

/// `e.getArg! i`.
pub fn get_arg(e: &Expr, i: usize) -> Expr {
    get_app_args(e).get(i).cloned().unwrap_or_else(default_expr)
}

/// `e.isAppOfArity n k`.
pub fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    is_const_of(get_app_fn(e), n) && get_app_num_args(e) == k
}

/// `e.isAppOf n`.
pub fn is_app_of(e: &Expr, n: &Name) -> bool {
    is_const_of(get_app_fn(e), n)
}

/// `e.consumeMData`.
pub fn consume_mdata(e: &Expr) -> &Expr {
    let mut e = e;
    while let ExprView::Mdata { expr, .. } = e.view() {
        e = expr;
    }
    e
}

/// `default : Expr` (`Expr.bvar 0`).
pub fn default_expr() -> Expr {
    Expr::bvar(Nat::small(0))
}

/// `e.hasExprMVar`.
pub fn has_expr_mvar(e: &Expr) -> bool {
    // `Expr.Data.hasExprMVar`: bit 41 of the cached data (Lean/Expr.lean).
    (e.data() >> 41) & 1 == 1
}

/// `e.hasMVar` (expression or level metavariables).
pub fn has_mvar(e: &Expr) -> bool {
    // `hasExprMVar || hasLevelMVar`: bits 41 and 42.
    (e.data() >> 41) & 3 != 0
}

/// `e.hasFVar`.
pub fn has_fvar(e: &Expr) -> bool {
    // `Expr.Data.hasFVar`: bit 40.
    (e.data() >> 40) & 1 == 1
}

/// `a == b` on expressions (`Expr.eqv`).
pub fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    a == b
}

/// `n.appendIndexAfter idx`.
pub fn append_index_after(n: &Name, idx: usize) -> Name {
    lean_calls::init::meta::defs::append_index_after(n.clone(), Nat::small(idx))
}

/// `Name.str p s`.
pub fn name_str(p: &Name, s: &str) -> Name {
    Name::str(p.clone(), LString::new(s))
}

/// `a ++ b` for names (`Name.append`).
pub fn name_append(a: &Name, b: &Name) -> Name {
    lean_calls::init::prelude::name_append(a.clone(), b.clone())
}

/// `n.eraseMacroScopes`.
pub fn erase_macro_scopes(n: &Name) -> Name {
    lean_calls::init::prelude::erase_macro_scopes(n)
}

/// `isPrivateName n`.
pub fn is_private_name(n: &Name) -> bool {
    lean_calls::lean::private_name::is_private_name(n)
}

/// `a.isSuffixOf b` on names.
pub fn name_is_suffix_of(a: &Name, b: &Name) -> bool {
    lean_calls::lean::data::name::is_suffix_of(a, b)
}

/// `n.getPrefix`.
pub fn name_get_prefix(n: &Name) -> Name {
    lean_calls::lean::data::name::get_prefix(n)
}

// ----- MetaM -----

/// Runs a `MetaM` action built by a generic compiled function at `MetaM`'s instances.
pub fn run_meta<T: Value>(m: &mut MetaM<'_>, act: Obj) -> R<T> {
    Closure::from_obj(act)
        .call(m, vec![])
        .map(T::from_obj)
        .map_err(Exception::from_obj)
}

/// `MetaM`'s `Monad` and `MonadMCtx` instances.
pub fn meta_instances() -> (
    lean_types::init::prelude::Monad<Obj>,
    lean_types::lean::metavar_context::MonadMCtx<Obj>,
) {
    (
        meta_basic::INST_MONAD_META_M.get().clone(),
        meta_basic::INST_MONAD_M_CTX_META_M.get().clone(),
    )
}

/// `throwError msg` at `MetaM`.
pub fn throw_error<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    slean_meta::imports::throw_error_meta(m, msg)
}

/// `withRef ref x` at `MetaM`: `x` with `replaceRef ref` as the reference.
pub fn with_ref<T>(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    f: impl FnOnce(&mut MetaM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::ContextApi;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

/// `throwErrorAt ref msg` at `MetaM` (`withRef ref (throwError msg)`).
pub fn throw_error_at<T>(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    msg: MessageData,
) -> R<T> {
    with_ref(m, r, |m| throw_error(m, msg))
}

/// `throwTacticEx tacticName mvarId msg?`.
pub fn throw_tactic_ex<T>(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    msg: Option<MessageData>,
) -> R<T> {
    let r: R<Obj> = lean_calls::lean::meta::tactic::util::throw_tactic_ex(
        m,
        tactic_name.clone(),
        mvar_id.clone(),
        lean_types::Option::from_option(msg),
    );
    match r {
        Ok(_) => unreachable!("throwTacticEx returned"),
        Err(e) => Err(e),
    }
}

/// The declarations of `lctx` in order, as `for localDecl in lctx` visits them (the `none`s of
/// deleted ones skipped): the root's leaves left to right, then the tail.
pub fn lctx_decls(lctx: &lean_types::lean::local_context::LocalContext) -> Vec<LocalDecl> {
    use lean_types::lean::data::persistent_array::{PersistentArrayNode, PersistentArrayNodeView};
    use lean_types::lean::local_context::LocalContextApi;
    fn node(n: &PersistentArrayNode<lean_types::Option<LocalDecl>>, out: &mut Vec<LocalDecl>) {
        match n.view() {
            PersistentArrayNodeView::Node { cs } => cs.iter().for_each(|c| node(c, out)),
            PersistentArrayNodeView::Leaf { vs } => leaves(vs, out),
            _ => unreachable!(),
        }
    }
    fn leaves(vs: &LArray<lean_types::Option<LocalDecl>>, out: &mut Vec<LocalDecl>) {
        out.extend(vs.iter().filter_map(|d| d.get().cloned()));
    }
    let decls = lctx.decls();
    let mut out = Vec::new();
    node(decls.root(), &mut out);
    leaves(decls.tail(), &mut out);
    out
}

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
pub fn fvar_id_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

/// `e.isRawNatLit`.
pub fn is_raw_nat_lit(e: &Expr) -> bool {
    match e.view() {
        ExprView::Lit { a0 } => matches!(
            a0.view(),
            lean_types::lean::expr::LiteralView::NatVal { .. }
        ),
        _ => false,
    }
}

/// An expression up to `Expr.eqv`, hashed by `Expr.hash` (`Std.HashMap Expr α`'s keys).
#[derive(Clone)]
pub struct ExprKey(pub Expr);

impl PartialEq for ExprKey {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for ExprKey {}

impl std::hash::Hash for ExprKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u32(self.0.data() as u32);
    }
}

/// `isTracingEnabledFor cls` at `MetaM`.
pub fn is_tracing(m: &MetaM<'_>, cls: &Name) -> bool {
    slean_core::rt::trace::is_tracing_enabled_for(m.inner(), cls)
}

/// `addTrace cls msg` at `MetaM`.
pub fn add_trace(m: &mut MetaM<'_>, cls: &Name, msg: MessageData) -> R<()> {
    slean_core::rt::trace::add_trace(m, cls, msg)
}

/// `trace[cls] msg` at `MetaM`, the message built only when the class is enabled.
pub fn trace(m: &mut MetaM<'_>, cls: &Name, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing(m, cls) {
        add_trace(m, cls, msg())?;
    }
    Ok(())
}

/// `trace[cls] msg` at `MetaM`, the message built in `MetaM` only when the class is enabled.
pub fn trace_m(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> R<MessageData>,
) -> R<()> {
    if is_tracing(m, cls) {
        let msg = msg(m)?;
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// `MessageData.ofGoal mvarId` (`toMessageData mvarId`).
pub fn of_goal(id: &MVarId) -> MessageData {
    MessageData::of_goal(id.clone())
}

/// `addMessageContext msg` at `MetaM`.
pub fn add_message_context(m: &mut MetaM<'_>, msg: MessageData) -> R<MessageData> {
    m.add_message_context(msg)
}

/// `instantiateMVars e`.
pub fn instantiate_mvars(m: &mut MetaM<'_>, e: Expr) -> Expr {
    m.instantiate_mvars(e)
}

/// `instantiateLocalDeclMVars localDecl`.
pub fn instantiate_local_decl_mvars(m: &mut MetaM<'_>, d: &LocalDecl) -> LocalDecl {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id,
            user_name,
            r#type,
            bi,
            kind,
        } => {
            let ty = m.instantiate_mvars(r#type.clone());
            LocalDecl::cdecl(
                index.clone(),
                fvar_id.clone(),
                user_name.clone(),
                ty,
                bi,
                kind,
            )
        }
        LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            r#type,
            value,
            nondep,
            kind,
        } => {
            let ty = m.instantiate_mvars(r#type.clone());
            let val = m.instantiate_mvars(value.clone());
            LocalDecl::ldecl(
                index.clone(),
                fvar_id.clone(),
                user_name.clone(),
                ty,
                val,
                nondep,
                kind,
            )
        }
        _ => unreachable!(),
    }
}

/// `inferType e`.
pub fn infer_type(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    m.infer_type(e.clone())
}

/// `whnf e`.
pub fn whnf(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    m.whnf(e.clone())
}

/// `whnfD e`.
pub fn whnf_d(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    m.whnf_d(e.clone())
}

/// `isDefEq a b`.
pub fn is_def_eq(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> R<bool> {
    m.is_def_eq(a.clone(), b.clone())
}

/// `isDefEqGuarded a b`.
pub fn is_def_eq_guarded(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> R<bool> {
    meta_basic::is_def_eq_guarded(m, a.clone(), b.clone())
}

/// `getLevel type`.
pub fn get_level(m: &mut MetaM<'_>, ty: &Expr) -> R<Level> {
    lean_calls::lean::meta::infer_type::get_level(m, ty.clone())
}

/// `dependsOn e fvarId`.
pub fn depends_on(m: &mut MetaM<'_>, e: &Expr, fvar: &FVarId) -> R<bool> {
    let (monad, mctx) = meta_instances();
    let act: Obj = mctx_calls::depends_on(monad, mctx, e.clone(), fvar.clone());
    Ok(run_meta::<Obj>(m, act)?.unbox() == Some(1))
}

/// `getConstInfo n` at `MetaM`.
pub fn get_const_info(m: &mut MetaM<'_>, n: &Name) -> R<ConstantInfo> {
    meta_basic::get_const_info_at_mk_const_with_fresh_mvar_levels(m, n.clone())
}

/// `(← getEnv).find? n`.
pub fn env_find(m: &MetaM<'_>, n: &Name) -> Option<ConstantInfo> {
    lean_calls::lean::environment::environment_find_q_(m.env(), n.clone(), false)
        .get()
        .cloned()
}

/// `mkFreshExprMVar type kind userName`.
pub fn mk_fresh_expr_mvar(
    m: &mut MetaM<'_>,
    ty: Option<Expr>,
    kind: MetavarKind,
    user_name: Name,
) -> R<Expr> {
    meta_basic::mk_fresh_expr_m_var(
        m,
        lean_types::Option::from_option(ty),
        kind as u8,
        user_name,
    )
}

/// `mkFreshExprSyntheticOpaqueMVar type tag`.
pub fn mk_fresh_expr_synthetic_opaque_mvar(m: &mut MetaM<'_>, ty: Expr, tag: Name) -> R<Expr> {
    mk_fresh_expr_mvar(m, Some(ty), MetavarKind::SyntheticOpaque, tag)
}

/// `mkFreshTypeMVar`.
pub fn mk_fresh_type_mvar(m: &mut MetaM<'_>) -> R<Expr> {
    meta_basic::mk_fresh_type_m_var(m, MetavarKind::Natural as u8, crate::names::anonymous())
}

/// `mkForallFVars xs e` (the defaults: `usedOnly := false`, `usedLetOnly := true`,
/// `generalizeNondepLet := true`, `binderInfoForMVars := .implicit`).
pub fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    meta_basic::mk_forall_f_vars(
        m,
        &larray(xs),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit as u8,
    )
}

/// `mkLambdaFVars xs e` (the defaults: `usedOnly := false`, `usedLetOnly := true`,
/// `etaReduce := false`, `generalizeNondepLet := true`, `binderInfoForMVars := .implicit`).
pub fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    meta_basic::mk_lambda_f_vars(
        m,
        &larray(xs),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit as u8,
    )
}

/// `mkArrow d b`.
pub fn mk_arrow(m: &mut MetaM<'_>, d: Expr, b: Expr) -> R<Expr> {
    core_calls::mk_arrow(m.inner_mut(), d, b)
}

/// `mkArrowN ds e`.
pub fn mk_arrow_n(m: &mut MetaM<'_>, ds: &[Expr], e: Expr) -> R<Expr> {
    core_calls::mk_arrow_n(m.inner_mut(), &larray(ds), e)
}

/// `mkEqHEq a b`.
pub fn mk_eq_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R<Expr> {
    app_builder::mk_eq_h_eq(m, a, b)
}

/// `mkEq a b`.
pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> R<Expr> {
    app_builder::mk_eq(m, a, b)
}

/// `mkEqRefl a`.
pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> R<Expr> {
    app_builder::mk_eq_refl(m, a)
}

/// `mkHEqRefl a`.
pub fn mk_heq_refl(m: &mut MetaM<'_>, a: Expr) -> R<Expr> {
    app_builder::mk_h_eq_refl(m, a)
}

/// `mkEqSymm h`.
pub fn mk_eq_symm(m: &mut MetaM<'_>, h: Expr) -> R<Expr> {
    app_builder::mk_eq_symm(m, h)
}

/// `mkAppM c args`.
pub fn mk_app_m(m: &mut MetaM<'_>, c: &Name, args: &[Expr]) -> R<Expr> {
    app_builder::mk_app_m(m, c.clone(), larray(args))
}

/// `mvarId.assign val`.
pub fn assign(m: &mut MetaM<'_>, id: &MVarId, val: Expr) {
    m.modify_mctx(|mctx| mctx_calls::assign_exp(mctx, id.clone(), val));
}

/// `mvarId.getType`.
pub fn get_mvar_type(m: &mut MetaM<'_>, id: &MVarId) -> R<Expr> {
    Ok(m.get_mvar_decl(id)?.r#type().clone())
}

/// `mvarId.getTag`.
pub fn get_tag(m: &mut MetaM<'_>, id: &MVarId) -> R<Name> {
    Ok(m.get_mvar_decl(id)?.user_name().clone())
}

/// `mvarId.isAssigned`.
pub fn is_assigned(m: &mut MetaM<'_>, id: &MVarId) -> R<bool> {
    let (monad, mctx) = meta_instances();
    let act: Obj = mctx_calls::is_assigned(monad, mctx, id.clone());
    Ok(run_meta::<Obj>(m, act)?.unbox() == Some(1))
}

/// `fvarId.getType`.
pub fn get_fvar_type(m: &mut MetaM<'_>, id: &FVarId) -> R<Expr> {
    Ok(m.get_fvar_decl(id)?.type_().clone())
}

/// `localDecl.userName`.
pub fn local_decl_user_name(d: &LocalDecl) -> Name {
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!(),
    }
}

/// `localDecl.toExpr` (`mkFVar localDecl.fvarId`).
pub fn local_decl_to_expr(d: &LocalDecl) -> Expr {
    Expr::fvar(d.fvar_id().clone())
}

/// `withLocalDeclD n type k`.
pub fn with_local_decl_d<T>(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> R<T>,
) -> R<T> {
    m.with_local_decl(n, BinderInfo::Default, ty, k)
}

/// `s.apply e` for a free-variable substitution (`FVarSubst.apply`).
pub fn subst_apply(s: &FVarSubst, e: &Expr) -> Expr {
    lean_calls::lean::meta::tactic::f_var_subst::apply(s.clone(), e)
}

/// `s.find? fvarId`.
pub fn subst_find(s: &FVarSubst, id: &FVarId) -> Option<Expr> {
    lean_calls::lean::meta::tactic::f_var_subst::find_q(s, id)
        .get()
        .cloned()
}

/// `s.get fvarId`.
pub fn subst_get(s: &FVarSubst, id: &FVarId) -> Expr {
    lean_calls::lean::meta::tactic::f_var_subst::get(s, id.clone())
}

/// `s.insert fvarId v`.
pub fn subst_insert(s: FVarSubst, id: FVarId, v: Expr) -> FVarSubst {
    lean_calls::lean::meta::tactic::f_var_subst::insert(s, id, v)
}

/// `{} : FVarSubst`.
pub fn subst_empty() -> FVarSubst {
    lean_calls::lean::meta::tactic::f_var_subst::EMPTY
        .get()
        .clone()
}

/// `localDecl.applyFVarSubst s`.
pub fn local_decl_apply_fvar_subst(s: &FVarSubst, d: &LocalDecl) -> LocalDecl {
    lean_calls::lean::meta::tactic::f_var_subst::local_decl_apply_f_var_subst(s.clone(), d.clone())
}

/// `e.applyFVarSubst s`.
pub fn expr_apply_fvar_subst(s: &FVarSubst, e: &Expr) -> Expr {
    lean_calls::lean::meta::tactic::f_var_subst::expr_apply_f_var_subst(s.clone(), e)
}

/// `e.replaceFVarId fvarId v`.
pub fn replace_fvar_id(e: &Expr, id: &FVarId, v: &Expr) -> Expr {
    expr_calls::replace_f_var_id(e, id.clone(), v)
}

/// `localDecl.replaceFVarId fvarId e`.
pub fn local_decl_replace_fvar_id(d: &LocalDecl, id: &FVarId, v: &Expr) -> LocalDecl {
    lean_calls::lean::local_context::local_decl_replace_f_var_id(id.clone(), v, d.clone())
}

/// `MessageData.ofConstName c`.
pub fn of_const_name(c: &Name) -> MessageData {
    lean_calls::lean::message::of_const_name(c.clone(), false)
}

/// `MessageData.joinSep msgs sep`.
pub fn join_sep(msgs: Vec<MessageData>, sep: MessageData) -> MessageData {
    lean_calls::lean::message::join_sep(List::from_vec(msgs), sep)
}

/// `MessageData.ofList msgs`.
pub fn of_list(msgs: Vec<MessageData>) -> MessageData {
    slean_core::rt::message::of_list(List::from_vec(msgs))
}

/// `toMessageData (xs : List Expr)` / `(xs : Array Expr)` (`MessageData.ofList`/`#[...]`).
pub fn of_expr_list(xs: &[Expr]) -> MessageData {
    of_list(xs.iter().map(slean_core::rt::message::of_expr).collect())
}

/// `MessageData.ofFormat Format.nil`.
pub fn format_nil() -> MessageData {
    slean_core::rt::message::of_format(lean_types::init::data::format::basic::Format::nil())
}

/// `Prod.mk a b`.
pub fn pair<A: Value, B: Value>(a: A, b: B) -> Prod<A, B> {
    Prod::new(a, b)
}

/// `panic! msg` at `modName`'s `declName`, line `line` column `col` (`panicWithPosWithDecl`):
/// Lean's panic message, then `default`.
pub fn lean_panic<T: Value>(
    default: T,
    mod_name: &str,
    decl_name: &str,
    line: usize,
    col: usize,
    msg: &str,
) -> T {
    let inst: lean_types::init::prelude::Inhabited<T> = Value::from_obj(default.into_obj());
    lean_calls::init::util::panic_with_pos_with_decl(
        &inst,
        &lean_obj::LString::new(mod_name),
        &lean_obj::LString::new(decl_name),
        nat(line),
        nat(col),
        &lean_obj::LString::new(msg),
    )
}

/// `toString n` for a `Name` (`Name.toString n (escape := true)`).
pub fn name_to_string(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `logAt ref msg severity` at `MetaM` (and the monads over it): `MetaM`'s `addMessageContext`
/// (the full context), then CoreM's `logAt` (which `MetaM` lifts) with the context already added.
/// `severity` is `MessageSeverity`'s index (0 information, 1 warning, 2 error).
pub fn log_at(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    msg: MessageData,
    severity: u8,
) -> R<()> {
    use lean_calls::lean::core_m as cm;
    use lean_obj::Value;
    let data = add_message_context(m, msg)?;
    let id_ctx = Value::from_obj(
        lean_obj::closure::Closure::from_fn(4, |a| {
            lean_obj::closure::est_out(Ok(a.into_iter().next().expect("the message")))
        })
        .into_obj(),
    );
    let act = lean_calls::lean::log::log_at::<lean_obj::Obj>(
        cm::INST_MONAD_CORE_M.get().clone(),
        cm::INST_MONAD_LOG_CORE_M.get().clone(),
        id_ctx,
        cm::INST_MONAD_OPTIONS_CORE_M.get().clone(),
        r.clone(),
        data,
        severity,
        false,
    );
    lean_obj::closure::Closure::from_obj(act)
        .call(m.inner_mut(), vec![])
        .map(drop)
        .map_err(Value::from_obj)
}
