//! The calls of slean-tactic's ports into the rest of Lean: typed calls into compiled Lean
//! (lean-calls, generated `import!` functions), adapted to the ports' Rust types, and a few
//! native helpers where Lean's definition is a traversal over views.

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::{PersistentArrayNode, PersistentArrayNodeView};
use lean_types::lean::expr::{BinderInfo, Expr, FVarId, MVarId};
use lean_types::lean::local_context::{LocalContext, LocalContextApi, LocalDecl, LocalDeclKind};
use lean_types::lean::message::MessageData;
use lean_types::lean::metavar_context::{LocalInstance, MetavarContext, MetavarKind};
use lean_types::prelude::*;
use lean_types::{List, Prod};

fn larray<T: Value + Clone>(xs: &[T]) -> LArray<T> {
    LArray::from_vec(xs.to_vec())
}

/// `stringToMessageData s` (a closed term's value, at initialization).
pub fn string_to_message_data(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `a == b` (`Expr.eqv`).
pub fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `Expr.equal a b` (binder names and annotations count).
pub fn expr_equal(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_equal(a, b)
}

/// `e.instantiate1 subst`.
pub fn instantiate1(e: &Expr, subst: &Expr) -> Expr {
    slean_leanobj::instantiate::instantiate1(e, subst)
}

/// `e.abstract xs` (`abstractRange xs.size xs`).
pub fn abstract_(e: &Expr, xs: &[Expr]) -> Expr {
    slean_leanobj::abstract_::abstract_range(e, &Nat::small(xs.len()), &larray(xs))
}

/// `lctx.contains fvarId`.
pub fn lctx_contains(lctx: &LocalContext, id: &FVarId) -> bool {
    crate::data::vocab::local_context::contains(lctx, id)
}

/// The declarations of `lctx` in order (`lctx.decls`, the `none`s of deleted ones skipped), as
/// `lctx.decls.forM` visits them: the root's leaves left to right, then the tail.
pub fn lctx_decls(lctx: &LocalContext) -> Vec<LocalDecl> {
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

/// `mkFreshUserName n`.
pub fn mk_fresh_user_name(m: &mut MetaM<'_>, n: Name) -> MetaResult<Name> {
    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), n)
}

/// `isProof e`.
pub fn is_proof(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
    crate::meta::infer_type::exports::is_proof(m, e)
}

/// `isType e`.
pub fn is_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
    crate::meta::infer_type::exports::is_type(m, e)
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
    crate::meta::infer_type::exports::is_prop(m, e)
}

/// `getLevel type`.
pub fn get_level(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<lean_types::lean::level::Level> {
    crate::meta::infer_type::exports::get_level(m, ty)
}

/// `(← instantiateForallWithParamInfos ty args).1.map (·.binderInfo.isExplicit)`: which of
/// `args` are explicit (`cleanupAnnotations := false`).
pub fn explicit_params(m: &mut MetaM<'_>, ty: Expr, args: &[Expr]) -> MetaResult<Vec<bool>> {
    let r = crate::meta::basic_misc::exports::instantiate_forall_with_param_infos(
        m,
        ty,
        &larray(args),
        false,
    )?;
    Ok(r.fst()
        .iter()
        .map(|p| p.binder_info() == BinderInfo::Default)
        .collect())
}

/// `mkFreshExprSyntheticOpaqueMVar ty tag`.
pub fn mk_fresh_expr_synthetic_opaque_mvar(
    m: &mut MetaM<'_>,
    ty: Expr,
    tag: Name,
) -> MetaResult<Expr> {
    mk_fresh_expr_mvar(m, ty, MetavarKind::SyntheticOpaque, tag)
}

/// `mkFreshExprMVar type kind userName`.
pub fn mk_fresh_expr_mvar(
    m: &mut MetaM<'_>,
    ty: Expr,
    kind: MetavarKind,
    user_name: Name,
) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        lean_types::Option::some(ty),
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        user_name,
    )
}

/// `mkFreshExprMVarAt lctx localInsts type kind userName` (`numScopeArgs := 0`).
pub fn mk_fresh_expr_mvar_at(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    kind: MetavarKind,
    user_name: Name,
) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        lctx,
        local_insts,
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        user_name,
        Nat::small(0),
    )
}

/// `mkLetFVars xs e usedLetOnly generalizeNondepLet binderInfoForMVars` (`mkLambdaFVars` with
/// `usedOnly := false`, `etaReduce := false`).
pub fn mk_let_fvars(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: Expr,
    used_let_only: bool,
    generalize_nondep_let: bool,
    bi: BinderInfo,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &larray(xs),
        e,
        false,
        used_let_only,
        false,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
    )
}

/// `mkLambdaFVars xs e` (the defaults: `usedOnly := false`, `usedLetOnly := true`,
/// `etaReduce := false`, `generalizeNondepLet := true`, `binderInfoForMVars := .implicit`).
pub fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &larray(xs),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `mvarId.assign val` (`modifyMCtx (·.assignExp mvarId val)`).
pub fn assign(m: &mut MetaM<'_>, id: &MVarId, val: Expr) {
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id.clone(), val));
}

/// `mctx.setMVarUserName mvarId userName`.
pub fn set_mvar_user_name(mctx: MetavarContext, id: &MVarId, user_name: Name) -> MetavarContext {
    crate::data::vocab::metavar_context::set_mvar_user_name(mctx, id.clone(), user_name)
}

/// `mvarId.setKind kind`.
pub fn set_kind(m: &mut MetaM<'_>, id: &MVarId, kind: MetavarKind) {
    // `setKind` only updates the metavariable context.
    m.modify_mctx(|mctx| {
        crate::data::vocab::metavar_context::set_mvar_kind(
            mctx,
            id.clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        )
    });
}

/// `mvarId.setType type`.
pub fn set_type(m: &mut MetaM<'_>, id: &MVarId, ty: Expr) {
    // `setType` only updates the metavariable context.
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::set_mvar_type(mctx, id.clone(), ty));
}

/// `n.eraseMacroScopes`.
pub fn erase_macro_scopes(n: &Name) -> Name {
    slean_init::core_data::init::prelude::name_erase_macro_scopes(n)
}

/// `n.modifyBase f` (Init/Meta/Defs.lean): `f` on the name under its macro scopes.
pub fn modify_base(n: &Name, f: impl Fn(&Name) -> Name) -> Name {
    use lean_types::init::prelude::MacroScopesViewApi;
    if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n.clone());
        let base = f(view.name());
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(base))
    } else {
        f(n)
    }
}

/// `a ++ b` for names (`Name.append`, macro scopes included).
pub fn name_append(a: &Name, b: &Name) -> Name {
    slean_init::core_data::init::prelude::name_append(a.clone(), b.clone())
}

/// `a == b` for names (`Name.beq`).
pub fn name_beq(a: &Name, b: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(a, b)
}

/// `MessageData.note msg`.
pub fn message_data_note(msg: MessageData) -> MessageData {
    crate::data::vocab::message::message_note(msg)
}

/// `ex.toMessageData`.
pub fn exception_to_message_data(ex: &lean_types::lean::exception::Exception) -> MessageData {
    crate::env::exception::to_message_data(ex.clone())
}

/// `mkLabeledSorry type synthetic unique`.
pub fn mk_labeled_sorry(
    m: &mut MetaM<'_>,
    ty: Expr,
    synthetic: bool,
    unique: bool,
) -> MetaResult<Expr> {
    crate::meta::sorry::exports::mk_labeled_sorry(m, ty, synthetic, unique)
}

/// `e.headBeta`.
pub fn head_beta(e: Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e)
}

/// `e.cleanupAnnotations`.
pub fn cleanup_annotations(e: Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e)
}

/// `e.instantiateRevRange beginIdx endIdx subst`.
pub fn instantiate_rev_range(e: &Expr, begin: usize, end: usize, subst: &[Expr]) -> Expr {
    slean_leanobj::instantiate::instantiate_rev_range(
        e,
        &Nat::small(begin),
        &Nat::small(end),
        &larray(subst),
    )
}

/// `e.replaceFVarId fvarId v`.
pub fn replace_fvar_id(e: &Expr, fvar: &FVarId, v: &Expr) -> Expr {
    crate::data::vocab::expr2::replace_fvar_id(e, fvar.clone(), v)
}

/// `synthInstance type`.
pub fn synth_instance(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
    // Through the compiled symbol: elaborator core's port when it is swapped in.
    crate::meta::synth_instance::exports::synth_instance(m, ty, lean_types::Option::none())
}

/// `mkAppM constName args`.
pub fn mk_app_m(m: &mut MetaM<'_>, c: &Name, args: &[Expr]) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_app_m(m, c.clone(), larray(args))
}

/// `mkEq a b`.
pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq(m, a, b)
}

/// `mkEqRefl a`.
pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_refl(m, a)
}

/// `mkEqMP eqProof pr`.
pub fn mk_eq_mp(m: &mut MetaM<'_>, eq: Expr, pr: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_mp(m, eq, pr)
}

/// `mkExpectedPropHint e expectedProp`.
pub fn mk_expected_prop_hint(e: Expr, expected: Expr) -> Expr {
    crate::meta::app_builder::exports::mk_expected_prop_hint_e(e, expected)
}

/// `mkExpectedTypeHint e expectedType`.
pub fn mk_expected_type_hint(m: &mut MetaM<'_>, e: Expr, expected: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_expected_type_hint(m, e, expected)
}

/// `matchEq? e`: the type and sides of an equality.
pub fn match_eq(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Option<(Expr, Expr, Expr)>> {
    Ok(crate::meta::match_util::exports::match_eq_q(m, e)?
        .get()
        .map(|p| {
            (
                p.fst().clone(),
                p.snd().fst().clone(),
                p.snd().snd().clone(),
            )
        }))
}

/// `isTypeCorrect e`.
pub fn is_type_correct(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
    crate::meta::check::exports::is_type_correct(m, e)
}

/// `Meta.letToHave e`.
pub fn let_to_have(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::let_to_have::exports::let_to_have(m, e)
}

/// `localDeclDependsOn localDecl fvarId` (`generalizeNondepLet := true`).
pub fn local_decl_depends_on(m: &mut MetaM<'_>, d: &LocalDecl, fvar: &FVarId) -> MetaResult<bool> {
    Ok(crate::meta::depends_on::local_decl_depends_on(
        m, d, fvar, true,
    ))
}

/// `exprDependsOn e fvarId`.
pub fn expr_depends_on(m: &mut MetaM<'_>, e: &Expr, fvar: &FVarId) -> MetaResult<bool> {
    crate::meta::expr_def_eq::expr_depends_on(m, e, fvar)
}

/// `lctx.erase fvarId`.
pub fn lctx_erase(lctx: LocalContext, fvar: &FVarId) -> LocalContext {
    crate::data::vocab::local_context::erase(lctx, fvar)
}

/// `lctx.setUserName fvarId userName`.
pub fn lctx_set_user_name(lctx: LocalContext, fvar: &FVarId, user_name: Name) -> LocalContext {
    crate::data::vocab::local_context::lctx_set_user_name(lctx, fvar.clone(), user_name)
}

/// `lctx.setType fvarId type`.
pub fn lctx_set_type(lctx: LocalContext, fvar: &FVarId, ty: Expr) -> LocalContext {
    crate::data::vocab::local_context::lctx_set_type(lctx, fvar.clone(), ty)
}

/// `lctx.setKind fvarId kind`.
pub fn lctx_set_kind(lctx: LocalContext, fvar: &FVarId, kind: LocalDeclKind) -> LocalContext {
    crate::data::vocab::local_context::lctx_set_kind(
        lctx,
        fvar.clone(),
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind as u8),
    )
}

/// `lctx.get! fvarId`.
pub fn lctx_get(lctx: &LocalContext, fvar: &FVarId) -> LocalDecl {
    crate::data::vocab::local_context::get_bang(lctx.clone(), fvar.clone())
}

/// `lctx.sortFVarsByContextOrder fvarIds`.
pub fn lctx_sort_fvars_by_context_order(lctx: &LocalContext, fvars: &[FVarId]) -> Vec<FVarId> {
    crate::data::vocab::local_context::sort_fvars_by_context_order(lctx, larray(fvars))
        .iter()
        .cloned()
        .collect()
}

/// `lctx.getUnusedName suggestion`.
pub fn lctx_get_unused_name(lctx: &LocalContext, n: &Name) -> Name {
    crate::data::vocab::local_context::odb_entries::get_unused_name(lctx, n)
}

/// `lctx.mkLetDecl fvarId userName type value` (`nondep := false`, `kind := .default`).
pub fn lctx_mk_let_decl(
    lctx: LocalContext,
    fvar: FVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
) -> LocalContext {
    crate::data::vocab::local_context::mk_let_decl(
        lctx,
        fvar,
        user_name,
        ty,
        val,
        false,
        LocalDeclKind::Default,
    )
}

/// `lctx.mkLocalDecl fvarId userName type bi` (`kind := .default`).
pub fn lctx_mk_local_decl(
    lctx: LocalContext,
    fvar: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
) -> LocalContext {
    crate::data::vocab::local_context::mk_local_decl(
        lctx,
        fvar,
        user_name,
        ty,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        lean_types::lean::local_context::LocalDeclKind::from_repr(
            LocalDeclKind::Default as u8 as u8,
        ),
    )
}

/// `opts.getBool name default`.
pub fn options_get_bool(
    opts: &lean_types::lean::data::options::Options,
    n: &Name,
    default: bool,
) -> bool {
    crate::data::data::options::get_bool(opts, n, default)
}

/// `collectForwardDeps fvars preserveOrder` (`generalizeNondepLet := true`).
pub fn collect_forward_deps(
    m: &mut MetaM<'_>,
    fvars: &[Expr],
    preserve_order: bool,
) -> MetaResult<Vec<Expr>> {
    Ok(
        crate::meta::binding::exports::collect_forward_deps(
            m,
            larray(fvars),
            preserve_order,
            true,
        )?
        .iter()
        .cloned()
        .collect(),
    )
}

/// `liftMkBindingM <| MetavarContext.revert toRevert mvarId preserveOrder`: the new goal's
/// application and the reverted free variables.
pub fn metavar_context_revert(
    m: &mut MetaM<'_>,
    to_revert: &[Expr],
    id: &MVarId,
    preserve_order: bool,
) -> MetaResult<(Expr, Vec<Expr>)> {
    let caps = vec![larray(to_revert).into_obj(), id.clone().into_obj()];
    // The `MkBindingM` action: applied by `liftMkBindingM` to its context and state.
    let x = Closure::from_fn_with(caps, 2, move |c, mut args: Vec<Obj>| {
        let st = args.pop().expect("two arguments");
        let ctx = args.pop().expect("two arguments");
        let ctx = lean_types::lean::metavar_context::MkBindingMContext::from_obj(ctx);
        let st = lean_types::lean::metavar_context::MkBindingState::from_obj(st);
        let (xs, id) = (LArray::<Expr>::cast_ref(&c[0]), MVarId::cast_ref(&c[1]));
        crate::data::vocab::mk_binding::mctx_revert(xs, id.clone(), preserve_order, &ctx, st)
            .into_obj()
    });
    let r: Prod<Expr, LArray<Expr>> = ::lean_obj::retype(
        crate::meta::binding::exports::lift_mk_binding_m_obj(m, x.into_obj())?,
    );
    Ok((r.fst().clone(), r.snd().iter().cloned().collect()))
}

/// `Elab.pushInfoLeaf (.ofFVarAliasInfo { id, baseId, userName })` in `MetaM`: the leaf is
/// pushed when the info state (in `Core.State`) is enabled.
pub fn push_fvar_alias_info(m: &mut MetaM<'_>, id: &FVarId, base_id: &FVarId, user_name: Name) {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::elab::info_tree::types::{
        FVarAliasInfo, FVarAliasInfoApi, Info, InfoApi, InfoState, InfoStateApi, InfoTree,
        InfoTreeApi,
    };
    let info = Info::of_f_var_alias_info(FVarAliasInfo::mk(user_name, id.clone(), base_id.clone()));
    let mut st = m.inner_mut().state();
    st.update(|s| {
        if !s.info_state().enabled() {
            return s;
        }
        let tree = InfoTree::node(
            info,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        );
        let is = s.info_state().clone();
        let trees = crate::data::data::persistent_array::push(is.trees().clone(), tree);
        s.with_info_state(InfoState::with_trees(is, trees))
    });
}

/// `mvarId.modifyLCtx f` (`modifyMCtx (·.modifyExprMVarLCtx mvarId f)`): `f` applied here to the
/// declared local context, which is what `modifyExprMVarLCtx` hands it; nothing happens for an
/// undeclared metavariable.
pub fn modify_lctx(m: &mut MetaM<'_>, id: &MVarId, f: impl FnOnce(LocalContext) -> LocalContext) {
    let Some(decl) = m.with_mctx_ref(|mctx| {
        crate::data::vocab::metavar_context::find_decl_q(mctx, id)
            .get()
            .cloned()
    }) else {
        return;
    };
    let new = f(decl.lctx().clone());
    let set = Closure::from_fn_with(vec![new.into_obj()], 1, |c, _| c[0].clone());
    m.modify_mctx(|mctx| {
        crate::data::vocab::metavar_context::modify_expr_mvar_lctx(mctx, id.clone(), set.into_obj())
    });
}

/// `mvarId.setFVarType fvarId type`.
pub fn set_fvar_type(m: &mut MetaM<'_>, id: &MVarId, fvar: &FVarId, ty: Expr) {
    m.modify_mctx(|mctx| {
        crate::data::vocab::metavar_context::set_fvar_type(mctx, id.clone(), fvar.clone(), ty)
    });
}

fn telescope(
    r: Prod<LArray<Expr>, Prod<LArray<lean_types::Boxed<BinderInfo>>, Expr>>,
) -> (Vec<Expr>, Vec<BinderInfo>, Expr) {
    (
        r.fst().iter().cloned().collect(),
        r.snd().fst().iter().map(|b| b.view()).collect(),
        r.snd().snd().clone(),
    )
}

/// `forallMetaTelescopeReducing e maxMVars?` (`kind := .natural`): the new metavariables, their
/// binder infos, and the instantiated body.
pub fn forall_meta_telescope_reducing(
    m: &mut MetaM<'_>,
    e: Expr,
    max_mvars: Option<usize>,
) -> MetaResult<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
    let max = match max_mvars {
        Some(n) => lean_types::Option::some(Nat::small(n)),
        None => lean_types::Option::none(),
    };
    Ok(telescope(
        crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m,
            e,
            max,
            MetavarKind::Natural,
        )?,
    ))
}

/// `forallMetaBoundedTelescope e maxMVars` (`kind := .natural`).
pub fn forall_meta_bounded_telescope(
    m: &mut MetaM<'_>,
    e: Expr,
    max_mvars: Nat,
) -> MetaResult<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
    Ok(telescope(
        crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(
            m,
            e,
            max_mvars,
            MetavarKind::Natural,
        )?,
    ))
}

/// `getMVarsNoDelayed e`.
pub fn get_mvars_no_delayed(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Vec<MVarId>> {
    Ok(
        crate::meta::collect_mvars::exports::get_mvars_no_delayed(m, e)?
            .iter()
            .cloned()
            .collect(),
    )
}

/// `mkConstWithFreshMVarLevels c`.
pub fn mk_const_with_fresh_mvar_levels(m: &mut MetaM<'_>, c: Name) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, c)
}

/// `.ofConstName c` (`fullNames := false`).
pub fn message_data_of_const_name(c: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(c.clone(), false)
}

/// `e.beta args`.
pub fn beta(e: Expr, args: &[Expr]) -> Expr {
    crate::data::vocab::expr2::beta(e, larray(args))
}

/// `n.appendIndexAfter idx`.
pub fn name_append_index_after(n: &Name, idx: usize) -> Name {
    slean_init::core_data::init::meta::defs::name_append_index_after(n.clone(), Nat::small(idx))
}

/// `toString n` (`Name.toString n (escape := true)`).
pub fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
}

/// `failure` in `MetaM` (`throwError "failed"`).
pub fn failure<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    crate::tactic::meta::tactic::util::throw_error(m, string_to_message_data("failed"))
}

/// The arguments of `e` when it is `c` applied to exactly `n` arguments (`Expr.appN? c`).
fn app_of(e: &Expr, c: &str, n: usize) -> Option<Vec<Expr>> {
    let (f, args) = crate::tactic::expr_util::app_fn_args(e);
    match f.view() {
        lean_types::lean::expr::ExprView::Const { decl_name, .. }
            if args.len() == n && name_beq(decl_name, &crate::tactic::names::simple(c)) =>
        {
            Some(args)
        }
        _ => None,
    }
}

/// `e.eq?`: the type and sides of `@Eq α a b`.
pub fn expr_eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let a = app_of(e, "Eq", 3)?;
    Some((a[0].clone(), a[1].clone(), a[2].clone()))
}

/// `e.heq?`: `@HEq α a β b`.
pub fn expr_heq_q(e: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    let a = app_of(e, "HEq", 4)?;
    Some((a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone()))
}

/// `(← getEnv).find? c`.
fn env_find(m: &mut MetaM<'_>, c: &Name) -> Option<lean_types::lean::declaration::ConstantInfo> {
    let env = m.env();
    crate::env::environment::find_q(env, c.clone(), false)
        .get()
        .cloned()
}

/// The constructors of the inductive type `c` (`matchConstInduct`'s `ival.ctors`), if it is one.
pub fn inductive_ctors(m: &mut MetaM<'_>, c: &Name) -> Option<Vec<Name>> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    match env_find(m, c)?.view() {
        ConstantInfoView::InductInfo { val } => Some(val.ctors().iter().cloned().collect()),
        _ => None,
    }
}

/// `matchConstStructure f`: the constructor, the universe levels, the number of parameters and
/// the number of fields, when `f` is an inductive type with exactly one constructor.
pub fn match_const_structure(
    m: &mut MetaM<'_>,
    f: &Expr,
) -> Option<(Name, List<lean_types::lean::level::Level>, usize, usize)> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
    let lean_types::lean::expr::ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    let ctors = inductive_ctors(m, decl_name)?;
    let [ctor] = ctors.as_slice() else {
        return None;
    };
    match env_find(m, ctor)?.view() {
        ConstantInfoView::CtorInfo { val } => Some((
            ctor.clone(),
            us.clone(),
            val.num_params().to_small()?,
            val.num_fields().to_small()?,
        )),
        _ => None,
    }
}

/// `checkApp f a`.
pub fn check_app(m: &mut MetaM<'_>, f: Expr, a: Expr) -> MetaResult<()> {
    crate::meta::check::exports::check_app(m, f, a).map(|_| ())
}

/// `(← getMCtx).findDecl? mvarId`.
pub fn find_mvar_decl(
    m: &MetaM<'_>,
    id: &MVarId,
) -> Option<lean_types::lean::metavar_context::MetavarDecl> {
    m.with_mctx_ref(|mctx| {
        crate::data::vocab::metavar_context::find_decl_q(mctx, id)
            .get()
            .cloned()
    })
}

/// `mvarId.checkedAssign val`: assigns unless the occurs check or the local context forbids it.
pub fn checked_assign(m: &mut MetaM<'_>, id: &MVarId, val: Expr) -> MetaResult<bool> {
    crate::meta::expr_def_eq::exports::checked_assign_impl(m, id.clone(), val)
}

/// `getMVars e`: the unassigned metavariables of `e`.
pub fn get_mvars(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LArray<MVarId>> {
    crate::meta::collect_mvars::exports::get_mvars(m, e)
}

/// `Term.logUnassignedUsingErrorInfos pendingMVarIds` (no extra message): whether any were
/// logged.
pub fn log_unassigned_using_error_infos(
    t: &mut lean_types::monad::TermM<'_>,
    pending: &LArray<MVarId>,
) -> MetaResult<bool> {
    crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        t,
        pending,
        lean_types::Option::none(),
    )
}

/// The `MetaM` context with `assignSyntheticOpaque := true` (`withAssignableSyntheticOpaque`:
/// `withConfig`, the key recomputed).
fn assignable_synthetic_opaque_ctx(
    ctx: &lean_types::lean::meta::basic::Context,
) -> lean_types::lean::meta::basic::Context {
    use lean_types::lean::meta::basic::{ConfigApi, ConfigWithKeyApi, ContextApi};
    let cfg = ctx
        .keyed_config()
        .config()
        .clone()
        .with_assign_synthetic_opaque(true);
    ctx.clone()
        .with_keyed_config(crate::meta::basic_state::exports::config_to_config_with_key(cfg))
}

/// `withAssignableSyntheticOpaque <| isDefEq a b`.
pub fn with_assignable_synthetic_opaque_is_def_eq(
    m: &mut MetaM<'_>,
    a: Expr,
    b: Expr,
) -> MetaResult<bool> {
    let ctx = assignable_synthetic_opaque_ctx(m.ctx());
    m.with_ctx(&ctx, |m| m.is_def_eq(a, b))
}

/// `withAssignableSyntheticOpaque x` at `TacticM`.
pub fn with_assignable_synthetic_opaque_tactic<R>(
    t: &mut lean_types::monad::TacticM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TacticM<'_>) -> R,
) -> R {
    use crate::tactic::runtime::TacticOps;
    let ctx = assignable_synthetic_opaque_ctx(t.inner().inner().ctx());
    t.with_meta_ctx(&ctx, x)
}

/// `(← getMCtx).getDecl mvarId` (the metavariable is declared).
pub fn mctx_get_decl(m: &MetaM<'_>, id: &MVarId) -> lean_types::lean::metavar_context::MetavarDecl {
    find_mvar_decl(m, id).expect("a declared metavariable")
}

/// `(← getMCtx).mvarCounter`.
pub fn mvar_counter(m: &MetaM<'_>) -> Nat {
    use lean_types::lean::metavar_context::MetavarContextApi;
    m.with_mctx_ref(|mctx| mctx.mvar_counter().clone())
}

/// `xs.qsort lt` for a strict total order (no ties, so every correct sort agrees with Lean's).
pub fn qsort<T>(mut xs: Vec<T>, lt: impl Fn(&T, &T) -> bool) -> Vec<T> {
    xs.sort_by(|a, b| {
        if lt(a, b) {
            std::cmp::Ordering::Less
        } else if lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    xs
}

/// `stx.toNat`: a numeral's value, 0 otherwise (sizes in tactic syntax always fit).
pub fn syntax_to_nat(stx: &lean_types::init::prelude::Syntax) -> usize {
    slean_init::core_data::init::meta::defs::syntax_to_nat(stx)
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `stx.isStrLit?`.
pub fn is_str_lit_q(stx: &lean_types::init::prelude::Syntax) -> Option<String> {
    slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(stx)
        .get()
        .map(|s| s.as_str().to_owned())
}

/// `withAssignableSyntheticOpaque x` in `MetaM`.
pub fn with_assignable_synthetic_opaque<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    let ctx = assignable_synthetic_opaque_ctx(m.ctx());
    m.with_ctx(&ctx, x)
}

/// `mvarId.contradiction` (the default configuration: `useDecide`, `emptyType`, search fuel 16,
/// no `genDiseq`).
pub fn contradiction(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<()> {
    use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
    let cfg = Config::mk(true, true, Nat::small(16), false);
    crate::tactic::meta::tactic::contradiction::exports::contradiction(m, g, cfg).map(drop)
}

/// `mvarId.refl` (`check := true`).
pub fn refl(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<()> {
    crate::tactic::meta::tactic::refl::exports::refl(m, g, true).map(drop)
}

/// `Term.addLocalVarInfo stx fvar`.
pub fn add_local_var_info(
    t: &mut lean_types::monad::TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
    fvar: Expr,
) -> MetaResult<()> {
    crate::elab::binders::add_local_var_info(t, stx, fvar).map(drop)
}

/// `sortFVarIds fvarIds`: by position in the local context.
pub fn sort_fvar_ids(m: &mut MetaM<'_>, fvars: &[FVarId]) -> MetaResult<Vec<FVarId>> {
    Ok(
        crate::meta::basic_misc::exports::sort_fvar_ids(m, larray(fvars))?
            .iter()
            .cloned()
            .collect(),
    )
}

/// `Meta.subst mvarId h`.
pub fn subst(m: &mut MetaM<'_>, g: MVarId, h: FVarId) -> MetaResult<MVarId> {
    crate::tactic::meta::tactic::subst::exports::subst(m, g, h)
}

/// `substVars mvarId`.
pub fn subst_vars(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
    crate::tactic::meta::tactic::subst::exports::subst_vars(m, g)
}

/// `pushInfoLeaf (.ofChoiceResolutionInfo { stx := choiceStx, chosenAltIdx := i })` (into the
/// info state of `Core.State`, when enabled).
pub fn push_choice_resolution_info(
    m: &mut MetaM<'_>,
    choice_stx: &lean_types::init::prelude::Syntax,
    i: usize,
) {
    let _ = (&m, choice_stx, i);

    use lean_types::lean::elab::info_tree::types::{
        ChoiceResolutionInfo, ChoiceResolutionInfoApi, Info, InfoApi,
    };
    let info = Info::of_choice_resolution_info(ChoiceResolutionInfo::mk(
        choice_stx.clone(),
        Nat::small(i),
    ));
    push_info_leaf(m, info);
}

/// `pushInfoLeaf info` in `MetaM` (the info state is in `Core.State`).
pub fn push_info_leaf(m: &mut MetaM<'_>, info: lean_types::lean::elab::info_tree::types::Info) {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::elab::info_tree::types::{
        InfoState, InfoStateApi, InfoTree, InfoTreeApi,
    };
    let mut st = m.inner_mut().state();
    st.update(|s| {
        if !s.info_state().enabled() {
            return s;
        }
        let tree = InfoTree::node(
            info,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        );
        let is = s.info_state().clone();
        let trees = crate::data::data::persistent_array::push(is.trees().clone(), tree);
        s.with_info_state(InfoState::with_trees(is, trees))
    });
}

/// `MessageData` of an array of names (`toMessageData (names : Array Name)`: `.ofList` of
/// `.ofName`s).
pub fn message_of_name_array(names: &[Name]) -> MessageData {
    let items: Vec<MessageData> = names
        .iter()
        .map(crate::core::rt::message::of_name)
        .collect();
    crate::core::rt::message::of_list(List::from_vec(items))
}

/// `mkEqSymm h`.
pub fn mk_eq_symm(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_symm(m, h)
}

/// `mkEqRec motive h1 h2`.
pub fn mk_eq_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_rec(m, motive, h1, h2)
}

/// `mkEqNDRec motive h1 h2`.
pub fn mk_eq_nd_rec(m: &mut MetaM<'_>, motive: Expr, h1: Expr, h2: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_nd_rec(m, motive, h1, h2)
}

/// `mkEqOfHEq h` (`check := true`).
pub fn mk_eq_of_heq(m: &mut MetaM<'_>, h: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_eq_of_heq(m, h, true)
}

/// `matchHEq? e`.
pub fn match_heq(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Option<(Expr, Expr, Expr, Expr)>> {
    Ok(crate::meta::match_util::exports::match_heq_q(m, e)?
        .get()
        .map(|p| {
            (
                p.fst().clone(),
                p.snd().fst().clone(),
                p.snd().snd().fst().clone(),
                p.snd().snd().snd().clone(),
            )
        }))
}

/// `commitIfNoEx x`: the state before `x` restored when it throws (then rethrown).
pub fn commit_if_no_ex<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(m, x, |m, ex| {
        m.restore(&s)?;
        Err(ex)
    })
}

/// `e.arrow?`: the domain and body of a non-dependent `∀`.
pub fn expr_arrow_q(e: &Expr) -> Option<(Expr, Expr)> {
    use lean_types::expr_data::ExprDataApi;
    match e.view() {
        lean_types::lean::expr::ExprView::ForallE {
            binder_type, body, ..
        } if body.loose_bvar_range() == 0 => Some((binder_type.clone(), body.clone())),
        _ => None,
    }
}

/// `default : Expr` (what `xs[i]!` returns out of bounds).
pub fn default_expr() -> Expr {
    Expr::bvar(Nat::small(0))
}

/// `isTracingEnabledFor cls`.
pub fn is_tracing_enabled_for(m: &MetaM<'_>, cls: &Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(m.inner(), cls)
}

/// `mkNoConfusion target h`.
pub fn mk_no_confusion(m: &mut MetaM<'_>, target: Expr, h: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_no_confusion(m, target, h)
}

/// `mkHEq a b`.
pub fn mk_heq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_heq(m, a, b)
}

/// `mkHEqRefl a`.
pub fn mk_heq_refl(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_heq_refl(m, a)
}

/// `mkForallFVars xs e` (the defaults: `usedOnly := false`, `usedLetOnly := true`,
/// `generalizeNondepLet := true`, `binderInfoForMVars := .implicit`).
pub fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &larray(xs),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

/// `mkFreshLevelMVar`.
pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> MetaResult<lean_types::lean::level::Level> {
    crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)
}

/// `a ++ b` on messages (`MessageData.compose`).
pub fn message_append(a: MessageData, b: MessageData) -> MessageData {
    use lean_types::lean::message::MessageDataApi;
    MessageData::compose(a, b)
}

/// `getOptions` in `MetaM`.
pub fn options(m: &MetaM<'_>) -> lean_types::lean::data::options::Options {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    m.inner().ctx().to_cold().options().clone()
}

/// `MessageData.ofConstName c` (`fullNames := false`).
pub fn of_const_name(c: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(c.clone(), false)
}

/// `MessageData` of a list of names (`toMessageData (names : List Name)`: `.ofList` of
/// `.ofName`s).
pub fn message_of_name_list(names: &[Name]) -> MessageData {
    message_of_name_array(names)
}

/// `dependsOnPred e (pf := (set.contains ·))`: whether `e` (through assigned and delayed
/// metavariables) mentions a free variable of `set`.
pub fn depends_on_fvar_set(
    m: &mut MetaM<'_>,
    e: &Expr,
    set: &std::collections::HashSet<FVarId>,
) -> MetaResult<bool> {
    Ok(crate::meta::depends_on::find_expr_depends_on(
        m,
        e,
        &|f: &FVarId| set.contains(f),
    ))
}

/// `mkAdd a b`.
pub fn mk_add(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_add(m, a, b)
}

/// `synthInstance? type`.
pub fn synth_instance_q(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Option<Expr>> {
    Ok(
        crate::meta::synth_instance::exports::synth_instance_q(m, ty, lean_types::Option::none())?
            .get()
            .cloned(),
    )
}

/// `u.isZero`.
pub fn level_is_zero(u: &lean_types::lean::level::Level) -> bool {
    crate::data::vocab::level::is_zero(u)
}

/// `findLocalDeclDependsOn localDecl pf`: whether the declaration's type (or value) mentions a
/// free variable satisfying `pf`, through assigned metavariables.
pub fn find_local_decl_depends_on(
    m: &mut MetaM<'_>,
    d: &LocalDecl,
    pf: &dyn Fn(&FVarId) -> bool,
) -> MetaResult<bool> {
    Ok(crate::meta::depends_on::find_local_decl_depends_on(
        m, d, pf, true,
    ))
}

/// `n.hasMacroScopes`.
pub fn has_macro_scopes(n: &Name) -> bool {
    slean_init::core_data::init::prelude::name_has_macro_scopes(n)
}

/// `(← getConstInfo c).type` for a constant known to exist.
pub fn const_type(m: &MetaM<'_>, c: &Name) -> MetaResult<Expr> {
    use lean_types::lean::declaration::ConstantInfoView;
    let info = crate::env::environment::find_q(m.env(), c.clone(), false);
    let info = info.get().cloned().expect("a declared constant");
    let cv = match info.view() {
        ConstantInfoView::AxiomInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::DefnInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::ThmInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::OpaqueInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::QuotInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::InductInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::CtorInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::RecInfo { val } => val.view().to_constant_val.clone(),
        _ => unreachable!(),
    };
    Ok(cv.view().r#type.clone())
}

/// `stx.isMissing`.
pub fn syntax_is_missing(stx: &lean_types::init::prelude::Syntax) -> bool {
    matches!(stx.view(), lean_types::init::prelude::SyntaxView::Missing)
}

/// `withAssignableSyntheticOpaque x` at `TermElabM`.
pub fn with_assignable_synthetic_opaque_term<R>(
    t: &mut lean_types::monad::TermM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R,
) -> R {
    let ctx = assignable_synthetic_opaque_ctx(t.inner().ctx());
    t.with_inner(|meta| meta.rebind(&ctx), x)
}

/// `mvarId.setKind kind`.
pub fn set_mvar_kind(m: &mut MetaM<'_>, g: &MVarId, kind: MetavarKind) {
    // `setKind` only modifies the metavariable context; it does not throw.
    m.modify_mctx(|mctx| {
        crate::data::vocab::metavar_context::set_mvar_kind(
            mctx,
            g.clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        )
    });
}

/// `isDefEqGuarded a b`: `isDefEq`, `false` on an exception.
pub fn is_def_eq_guarded(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
    lean_obj::except::try_catch(m, |m| m.is_def_eq(a, b), |_, _| Ok(false))
}

/// `withoutModifyingState x`: the state restored after `x`, whatever its outcome.
pub fn without_modifying_state<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let s = m.save_state()?;
    let r = x(m);
    m.restore(&s)?;
    r
}

/// `stx.raw` (a `TSyntax` is its syntax at runtime).
pub fn tsyntax_raw(stx: lean_types::init::prelude::TSyntax) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::TSyntaxApi;
    stx.raw().clone()
}

/// `panic! msg` (Lean's runtime panic: the message, then the default value).
pub fn lean_panic(msg: &str) {
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
    let _: Obj = lean_types::externs::init::prelude::panic_core(&inst, lean_obj::LString::new(msg));
}

/// `throwErrorAt ref msg`.
pub fn throw_error_at<T>(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    msg: MessageData,
) -> MetaResult<T> {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let core = m.inner().ctx();
    let r = crate::tactic::syntax::replace_ref(r, core.r#ref());
    let ctx = core.clone().with_ref(r);
    m.with_inner(
        |c| c.rebind(&ctx),
        |m| crate::tactic::meta::tactic::util::throw_error(m, msg),
    )
}

/// `e.isProp`: `Sort 0`.
pub fn expr_is_prop(e: &Expr) -> bool {
    use lean_types::lean::level::LevelView;
    matches!(e.view(), lean_types::lean::expr::ExprView::Sort { u } if matches!(u.view(), LevelView::Zero))
}

/// `e.isType`: `Sort (u+1)`.
pub fn expr_is_type(e: &Expr) -> bool {
    use lean_types::lean::level::LevelView;
    matches!(e.view(), lean_types::lean::expr::ExprView::Sort { u } if matches!(u.view(), LevelView::Succ { .. }))
}

/// `getConfig` in `MetaM`.
pub fn meta_config(m: &MetaM<'_>) -> lean_types::lean::meta::basic::Config {
    use lean_types::lean::meta::basic::{ConfigWithKeyApi, ContextApi};
    m.ctx().keyed_config().config().clone()
}

/// `withConfig (fun _ => config) x`.
pub fn with_meta_config<R>(
    m: &mut MetaM<'_>,
    config: &lean_types::lean::meta::basic::Config,
    x: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::meta::basic::ContextApi;
    let ctx = m.ctx().clone().with_keyed_config(
        crate::meta::basic_state::exports::config_to_config_with_key(config.clone()),
    );
    m.with_ctx(&ctx, x)
}

/// `e.eq?`: `some (α, a, b)` for `@Eq α a b`.
pub fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (f, args) = crate::tactic::expr_util::app_fn_args(e);
    match f.view() {
        lean_types::lean::expr::ExprView::Const { decl_name, .. }
            if args.len() == 3 && name_to_string(decl_name) == "Eq" =>
        {
            Some((args[0].clone(), args[1].clone(), args[2].clone()))
        }
        _ => None,
    }
}

/// `mvarId.getKind`.
pub fn mvar_kind(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<MetavarKind> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let d = m.get_mvar_decl(g)?;
    Ok(d.kind())
}

/// `occursCheck mvarId e`: whether `e` is free of `mvarId` (through assignments).
pub fn occurs_check(m: &mut MetaM<'_>, mvar_id: &MVarId, e: &Expr) -> MetaResult<bool> {
    Ok(crate::meta::expr_def_eq::occurs_check(m, mvar_id, e))
}

/// `e.hasLooseBVar i`.
pub fn has_loose_bvar(e: &Expr, i: usize) -> bool {
    slean_leanobj::loose_bvars::has_loose_bvar_at(e, &Nat::small(i))
}

/// `forallMetaTelescope e` (natural metavariables).
pub fn forall_meta_telescope(
    m: &mut MetaM<'_>,
    e: Expr,
) -> MetaResult<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
    Ok(telescope(
        crate::meta::meta_telescope::exports::forall_meta_telescope(m, e, MetavarKind::Natural)?,
    ))
}

/// `info.toConstantVal.name` for a constructor.
pub fn ctor_val_name(c: &lean_types::lean::declaration::ConstructorVal) -> Name {
    c.view().to_constant_val.view().name.clone()
}

/// `TransparencyMode.lt a b`.
pub fn transparency_lt(
    a: crate::meta::basic::TransparencyMode,
    b: crate::meta::basic::TransparencyMode,
) -> bool {
    use crate::meta::basic::TransparencyMode as T;
    match (a, b) {
        (_, T::None) => false,
        (T::None, _) => true,
        (_, T::Reducible) => false,
        (T::Reducible, _) => true,
        (_, T::Instances) => false,
        (T::Instances, _) => true,
        (_, T::Implicit) => false,
        (T::Implicit, _) => true,
        (T::Default, T::All) => true,
        _ => false,
    }
}

/// `withAtLeastTransparency mode x`.
pub fn with_at_least_transparency<R>(
    m: &mut MetaM<'_>,
    mode: crate::meta::basic::TransparencyMode,
    x: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    if transparency_lt(m.transparency(), mode) {
        m.with_transparency(mode, x)
    } else {
        x(m)
    }
}

/// The `ConstantVal` of any constant.
pub fn constant_info_val(
    info: &lean_types::lean::declaration::ConstantInfo,
) -> lean_types::lean::declaration::ConstantVal {
    use lean_types::lean::declaration::ConstantInfoView;
    match info.view() {
        ConstantInfoView::AxiomInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::DefnInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::ThmInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::OpaqueInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::QuotInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::InductInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::CtorInfo { val } => val.view().to_constant_val.clone(),
        ConstantInfoView::RecInfo { val } => val.view().to_constant_val.clone(),
        _ => unreachable!(),
    }
}

/// `findLocalDeclDependsOn localDecl fvarIds.contains`.
pub fn find_local_decl_depends_on_any(
    m: &mut MetaM<'_>,
    d: &LocalDecl,
    fvar_ids: &[FVarId],
) -> MetaResult<bool> {
    find_local_decl_depends_on(m, d, &|f: &FVarId| fvar_ids.contains(f))
}

/// `localDecl.fvarId`.
pub fn local_decl_fvar_id(d: &LocalDecl) -> FVarId {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            fvar_id.clone()
        }
        _ => unreachable!(),
    }
}

/// A small `Nat` as a `usize` (indices and counts).
pub fn nat_to_usize(n: &lean_obj::Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `default : FVarId`.
pub fn default_fvar_id() -> FVarId {
    use lean_types::lean::expr::FVarIdApi;
    FVarId::mk(crate::tactic::names::anonymous())
}

/// `{ pre, post : Simp.Methods }` with Lean's defaults for the fields not given: `pre := fun _ =>
/// return .continue`, `post := fun e => return .done { expr := e }`, `dpre := fun _ => return
/// .continue`, `dpost := fun e => return .done e`, `discharge? := fun _ => return none`,
/// `wellBehavedDischarge := true`.
pub fn simp_methods(
    pre: Option<Obj>,
    post: Option<Obj>,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    use lean_types::lean::meta::tactic::simp::types::{
        Methods, MethodsApi, Result as SimpResult, ResultApi, Step, StepApi,
    };
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    use lean_types::monad::MetaSimpFamily;
    let pre = pre.unwrap_or_else(|| {
        Closure::from_monadic_fn::<MetaSimpFamily>(1, |_, _| {
            Ok(Step::r#continue(lean_types::Option::none()).into_obj())
        })
        .into_obj()
    });
    let post = post.unwrap_or_else(|| {
        Closure::from_monadic_fn::<MetaSimpFamily>(1, |_, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            Ok(Step::done(SimpResult::mk(e, lean_types::Option::none(), true)).into_obj())
        })
        .into_obj()
    });
    let dpre = Closure::from_monadic_fn::<MetaSimpFamily>(1, |_, _| {
        Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj())
    })
    .into_obj();
    let dpost = Closure::from_monadic_fn::<MetaSimpFamily>(1, |_, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        Ok(TransformStep::done(e).into_obj())
    })
    .into_obj();
    let discharge = Closure::from_monadic_fn::<MetaSimpFamily>(1, |_, _| {
        Ok(lean_types::Option::<Expr>::none().into_obj())
    })
    .into_obj();
    Methods::mk(pre, post, dpre, dpost, discharge, true)
}

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean), the same steps: median of three into
/// `hi`, the Lomuto partition, then `sort lo mid` and `sort (mid+1) hi`. Not stable: equal
/// elements end where Lean's puts them (unlike [`qsort`], which needs a strict total order).
pub fn lean_qsort<T>(mut v: Vec<T>, lt: impl Fn(&T, &T) -> bool) -> Vec<T> {
    fn qpartition<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) -> usize {
        let mid = (lo + hi) / 2;
        if lt(&v[mid], &v[lo]) {
            v.swap(lo, mid);
        }
        if lt(&v[hi], &v[lo]) {
            v.swap(lo, hi);
        }
        if lt(&v[mid], &v[hi]) {
            v.swap(mid, hi);
        }
        let mut i = lo;
        for k in lo..hi {
            if lt(&v[k], &v[hi]) {
                v.swap(i, k);
                i += 1;
            }
        }
        v.swap(i, hi);
        i
    }
    fn sort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = qpartition(v, lt, lo, hi);
            if mid < hi {
                sort(v, lt, lo, mid);
                sort(v, lt, mid + 1, hi);
            }
        }
    }
    if v.len() > 1 {
        let hi = v.len() - 1;
        sort(&mut v, &lt, 0, hi);
    }
    v
}
