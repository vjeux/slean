//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, small helpers of the goal
//! and its E-graph: `isInterpreted`, `ENode.isRoot`, `ENode.isCongrRoot`, `ParentSet`'s
//! operations, the context flags (`isDebugEnabled`, `isEmatchDiagEnabled`), `getTarget?`, `throwNonInternalizedExpr`,
//! `MVarId.assignFalseProof`, `closeGoal`, `internalizeLocalDecl` and `getExtTheorems`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::goal_types::{goal_get_target_q, mark_as_inconsistent};
use crate::grind::handles::{Res, config, get_goal, meta, sym};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::Value;
use lean_obj::{LArray, Nat};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::ext::ExtTheorem;
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ENodeApi, GoalApi, GoalStateApi, ParentSet, ParentSetApi,
};
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::PersistentHashMapExt;

name! {
    TRUE = "True",
    FALSE = "False",
}

/// `isInterpreted e`: `True`, `False` or a literal value.
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.isInterpreted", boxed)]
pub fn is_interpreted(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    // spec 036 FR4: v4.37 rewrote this function (lit_kind_v437).

    if expr_is_true(&e) || expr_is_false(&e) {
        return Ok(true);
    }
    crate::meta::lit_values::exports::is_lit_value(m, e)
}

/// `ENode.isRoot n`.
#[lean_obj::lean_export("Lean.Meta.Grind.ENode.isRoot", boxed)]
pub fn enode_is_root(n: &ENode) -> bool {
    n.self_().ptr_eq(n.root())
}

/// `ENode.isCongrRoot n`.
#[lean_obj::lean_export("Lean.Meta.Grind.ENode.isCongrRoot", boxed)]
pub fn enode_is_congr_root(n: &ENode) -> bool {
    n.self_().ptr_eq(n.congr())
}

/// `ParentSet.insert ps p` (`List.insert`: `p` added unless an `Expr.eqv`-equal parent is there).
#[lean_obj::lean_export("Lean.Meta.Grind.ParentSet.insert")]
pub fn parent_set_insert(ps: ParentSet, p: Expr) -> ParentSet {
    let l = ps.parents();
    let ph = p.data() as u32;
    for q in l.iter() {
        if q.obj().ptr_eq(p.obj())
            || (q.data() as u32 == ph && lean_glue::instances::lean_expr_eqv(q.obj(), p.obj()))
        {
            return ps;
        }
    }
    ParentSet::mk(List::cons(p, l.clone()))
}

/// `ParentSet.isEmpty ps`.
#[lean_obj::lean_export("Lean.Meta.Grind.ParentSet.isEmpty", boxed)]
pub fn parent_set_is_empty(ps: &ParentSet) -> bool {
    ps.parents().is_nil()
}

/// `ParentSet.elems ps`.
#[lean_obj::lean_export("Lean.Meta.Grind.ParentSet.elems", boxed)]
pub fn parent_set_elems(ps: &ParentSet) -> List<Expr> {
    ps.parents().clone()
}

/// `isDebugEnabled`.
#[lean_obj::lean_export("Lean.Meta.Grind.isDebugEnabled", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn is_debug_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(m.inner().ctx().debug())
}

/// `isEmatchDiagEnabled`.
#[lean_obj::lean_export("Lean.Meta.Grind.isEmatchDiagEnabled", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn is_ematch_diag_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(m.inner().ctx().ematch_diag())
}

/// `getTarget? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getTarget?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_target_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    Ok(g.with_state(|goal| goal_get_target_q(goal, e)))
}

/// `throwNonInternalizedExpr e`.
pub fn throw_non_internalized_expr<T>(m: &mut MetaM<'_>, e: &Expr) -> Res<T> {
    crate::meta::synth_instance::throw_error(
        m,
        m!(
            "internal `grind` error, term has not been internalized",
            indent_expr(e)
        ),
    )
}

/// `MVarId.assignFalseProof mvarId falseProof`: the goal closed by a proof of `False` (marked
/// with an expected-type hint when the goal is `False`).
#[lean_obj::lean_export("Lean.MVarId.assignFalseProof", boxed)]
pub fn mvar_id_assign_false_proof(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    false_proof: Expr,
) -> Res<()> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let target = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
        if expr_is_false(&target) {
            let hint = crate::grind::meta_calls::mk_expected_prop_hint(
                false_proof,
                Expr::r#const(FALSE.get().clone(), List::nil()),
            );
            crate::meta::imports::mvar_id_assign(m, mvar_id, hint)
        } else {
            let v = crate::meta::app_builder::exports::mk_false_elim(m, target, false_proof)?;
            crate::meta::imports::mvar_id_assign(m, mvar_id, v)
        }
    })
}

/// `closeGoal falseProof`: the goal marked inconsistent and closed by `falseProof` (unless
/// already assigned).
#[lean_obj::lean_export("Lean.Meta.Grind.closeGoal", boxed)]
pub fn close_goal(g: &mut GoalM<'_>, false_proof: Expr) -> Res<()> {
    mark_as_inconsistent(g)?;
    let mvar_id = get_goal(g).mvar_id().clone();
    if meta(g).get_expr_mvar_assignment(&mvar_id).is_none() {
        mvar_id_assign_false_proof(meta(g), mvar_id, false_proof)?;
    }
    Ok(())
}

/// `internalizeLocalDecl localDecl`.
#[lean_obj::lean_export("Lean.Meta.Grind.internalizeLocalDecl", boxed)]
pub fn internalize_local_decl(g: &mut GoalM<'_>, local_decl: LocalDecl) -> Res<()> {
    let e = crate::data::vocab::local_context::to_expr(local_decl);
    let e = crate::sym::sym_m::share_common(sym(g), e)?;
    crate::grind::internalize::internalize_impl(g, e, Nat::small(0), LOption::none())?;
    crate::grind::core::process_new_facts(g)
}

/// `getExtTheorems type`: the extensionality theorems of `type` (cached per goal).
#[lean_obj::lean_export("Lean.Meta.Grind.getExtTheorems", boxed)]
pub fn get_ext_theorems(g: &mut GoalM<'_>, ty: Expr) -> Res<LArray<ExtTheorem>> {
    if !(config(g).ext() || config(g).ext_all()) {
        return Ok(LArray::new());
    }
    let key = ExprPtr::mk(ty.clone());
    let cached = g.with_state(|goal| {
        PersistentHashMap::<ExprPtr, LArray<ExtTheorem>>::cast_ref(goal.to_goal_state().ext_thms())
            .find(&key)
            .cloned()
    });
    if let Some(thms) = cached {
        return Ok(thms);
    }
    let thms = crate::tactic_meta::meta::tactic::ext::exports::get_ext_theorems(meta(g), ty)?;
    let thms = if config(g).ext_all() {
        thms
    } else {
        let mut v = Vec::new();
        for thm in thms.iter() {
            if crate::grind::grind_m::is_ext_theorem(
                crate::grind::handles::grind(g),
                thm.decl_name(),
            )? {
                v.push(thm.clone());
            }
        }
        LArray::from_vec(v)
    };
    let (k, t) = (key, thms.clone());
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| {
            let map =
                PersistentHashMap::<ExprPtr, LArray<ExtTheorem>>::cast_ref(gs.ext_thms()).clone();
            let gs = gs.with_ext_thms(lean_obj::Obj::boxed(0));
            let map = map.insert(k, t);
            gs.with_ext_thms(map.into_obj())
        })
    });
    Ok(thms)
}

/// `propagateUp e`: the `propagateUp` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateUp", boxed)]
pub fn propagate_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let f = g.inner().ctx().propagate_up().clone();
    lean_obj::closure::Closure::cast_ref(&f)
        .call(g, vec![e.into_obj()])
        .map(|_| ())
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `propagateDown e`: the `propagateDown` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateDown", boxed)]
pub fn propagate_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let f = g.inner().ctx().propagate_down().clone();
    lean_obj::closure::Closure::cast_ref(&f)
        .call(g, vec![e.into_obj()])
        .map(|_| ())
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `CongrTheoremCacheKey`'s `Hashable` and `BEq`: the function by address, the arity.
pub(crate) struct CongrKeyOps;

impl slean_rt::containers::key::KeyOps for CongrKeyOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        use lean_types::lean::meta::tactic::grind::types::{
            CongrTheoremCacheKey, CongrTheoremCacheKeyApi,
        };
        let k = CongrTheoremCacheKey::cast_ref(k);
        // `hash (n : Nat)` is `UInt64.ofNat n` (the value mod 2^64).
        let n = k.num_args().to_u64().unwrap_or_else(|| {
            let m = Nat::from_u64(u64::MAX).add(&Nat::small(1));
            k.num_args().modulo(&m).to_u64().unwrap_or(0)
        });
        crate::grind::types_ematch::mix_hash(crate::sym::expr_ptr::hash_ptr_expr(k.f()), n)
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use lean_types::lean::meta::tactic::grind::types::{
            CongrTheoremCacheKey, CongrTheoremCacheKeyApi,
        };
        let (a, b) = (
            CongrTheoremCacheKey::cast_ref(a),
            CongrTheoremCacheKey::cast_ref(b),
        );
        a.f().ptr_eq(b.f()) && a.num_args() == b.num_args()
    }
}

/// `mkHCongrWithArity f numArgs`: the congruence theorem for `numArgs`-ary applications of `f`
/// (cached per run, for a constant from its declaration when possible).
#[lean_obj::lean_export("Lean.Meta.Grind.mkHCongrWithArity", boxed, red_arg(x0, x1, x4 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn mk_hcongr_with_arity(
    m: &mut GrindM<'_>,
    f: Expr,
    num_args: Nat,
) -> Res<lean_types::lean::meta::congr_theorems::CongrTheorem> {
    use lean_types::lean::meta::tactic::grind::types::{
        CongrTheoremCacheKey, CongrTheoremCacheKeyApi, GrindStateApi,
    };
    use slean_rt::containers::key::KeyOps;
    let key = CongrTheoremCacheKey::mk(f.clone(), num_args.clone());
    let h = CongrKeyOps.hash(key.obj());
    let found = m.inner().with_state(|s| {
        slean_rt::containers::phash_map::raw::find_entry_aux(
            &CongrKeyOps,
            s.congr_thms(),
            h,
            key.obj(),
        )
        .map(|(_, v)| v.clone())
    });
    if let Some(v) = found {
        return Ok(lean_types::lean::meta::congr_theorems::CongrTheorem::from_obj(v));
    }
    let meta_m: &mut MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
    let ctx2 = meta_m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |mm| Ok(mm.ctx().clone()),
    )?;
    let result = {
        let mut mm = meta_m.rebind(&ctx2);
        let mut r = None;
        if let ExprView::Const { decl_name, us } = f.view() {
            r = crate::meta::congr_theorems::exports::mk_h_congr_with_arity_for_const_q(
                &mut mm,
                decl_name.clone(),
                us.clone(),
                num_args.clone(),
            )?
            .get()
            .cloned();
        }
        match r {
            Some(r) => r,
            None => crate::meta::congr_theorems::exports::mk_hcongr_with_arity(
                &mut mm,
                f.clone(),
                num_args.clone(),
            )?,
        }
    };
    let (k, v) = (key, result.clone());
    m.inner_mut().state().update(|s| {
        let map = s.congr_thms().clone();
        let s = s.with_congr_thms(lean_obj::Obj::boxed(0));
        let map = slean_rt::containers::phash_map::raw::insert_aux(
            &CongrKeyOps,
            map,
            h,
            1,
            k.into_obj(),
            v.into_obj(),
        );
        s.with_congr_thms(map)
    });
    Ok(result)
}

/// `SplitSource.toMessageData s`.
pub fn split_source_to_message_data(
    s: &lean_types::lean::meta::tactic::grind::types::SplitSource,
) -> lean_types::lean::message::MessageData {
    use crate::core::rt::message::indent_expr;
    use lean_types::lean::meta::tactic::grind::types::SplitSourceView as V;
    match s.view() {
        V::Ematch { origin } => m!(
            "E-matching `",
            crate::grind::theorems::pp(origin.clone()),
            "`"
        ),
        V::Guard { origin } => m!(
            "Theorem instantiation guard for `",
            crate::grind::theorems::pp(origin.clone()),
            "`"
        ),
        V::Ext { decl_name } => m!("Extensionality `", decl_name.clone(), "`"),
        V::Mbtc { a, b, i } => m!(
            "Model-based theory combination at argument #",
            crate::core::rt::message::of_text(&format!("{}", i)),
            " of",
            indent_expr(a),
            "\nand",
            indent_expr(b)
        ),
        V::Beta { e } => m!("Beta-reduction of", indent_expr(e)),
        V::ForallProp { e } => m!("Forall propagation at", indent_expr(e)),
        V::ExistsProp { e } => m!("Exists propagation at", indent_expr(e)),
        V::Input => m!("Initial goal"),
        V::Inj { origin } => m!(
            "Injectivity `",
            crate::grind::theorems::pp(origin.clone()),
            "`"
        ),
        _ => m!(""),
    }
}

/// `Goal.mkAuxMVar goal`: a fresh synthetic-opaque metavariable of the goal's type and tag.
pub fn goal_mk_aux_mvar(
    m: &mut MetaM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<MVarId> {
    let mvar_id = goal.mvar_id().clone();
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let ty = crate::meta::tactic_util::exports::get_type(m, mvar_id)?;
        let mv =
            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)?;
        Ok(crate::data::vocab::expr::mvar_id_bang(&mv))
    })
}

/// `Goal.admit goal`.
pub fn goal_admit(
    m: &mut MetaM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<()> {
    crate::meta::tactic_util::exports::admit(m, goal.mvar_id().clone(), true).map(|_| ())
}

/// `SplitSource.toMessageData`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitSource.toMessageData")]
pub fn entry_split_source_to_message_data(
    s: lean_types::lean::meta::tactic::grind::types::SplitSource,
) -> lean_types::lean::message::MessageData {
    split_source_to_message_data(&s)
}

/// `Goal.mkAuxMVar`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.mkAuxMVar", boxed)]
pub fn entry_goal_mk_aux_mvar(
    m: &mut MetaM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<MVarId> {
    goal_mk_aux_mvar(m, &goal)
}

/// `Goal.admit`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.admit", boxed)]
pub fn entry_goal_admit(
    m: &mut MetaM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<()> {
    goal_admit(m, &goal)
}

/// `Expr.isTrue e`: `e.cleanupAnnotations` is the constant `True`.
pub(crate) fn expr_is_true(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name == TRUE.get(),
        ExprView::App { .. } | ExprView::Mdata { .. } => {
            crate::data::vocab::expr2::is_true(e.clone())
        }
        _ => false,
    }
}

/// `Expr.isFalse e`: `e.cleanupAnnotations` is the constant `False`.
pub(crate) fn expr_is_false(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name == FALSE.get(),
        ExprView::App { .. } | ExprView::Mdata { .. } => {
            crate::data::vocab::expr2::is_false(e.clone())
        }
        _ => false,
    }
}

/// `withoutModifyingState x` (`Types.lean`): `x` with an empty `newFacts`, the goal restored
/// afterwards (`try … finally`).
pub fn without_modifying_state<R>(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::tactic::grind::types::GoalStateApi;
    let saved = get_goal(g);
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| gs.with_new_facts(LArray::from_vec(Vec::new())))
    });
    let r = x(g);
    g.state().update(move |_| saved);
    r
}

/// `withoutModifyingState`'s C entry signature (`x` a Lean `GoalM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.withoutModifyingState", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_without_modifying_state(g: &mut GoalM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    without_modifying_state(g, move |g| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(g, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `withCheapCasesOnly k` (`Types.lean`): `k` with `cheapCases := true` in the grind context.
#[lean_obj::lean_export("Lean.Meta.Grind.withCheapCasesOnly", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_with_cheap_cases_only(m: &mut GrindM<'_>, k: lean_obj::Obj) -> Res<lean_obj::Obj> {
    use lean_types::lean::meta::tactic::grind::types::ContextApi;
    let ctx = m.inner().ctx().clone().with_cheap_cases(true);
    let mut m2 = m.map_inner(|gctx| gctx.rebind(&ctx));
    lean_obj::closure::Closure::cast_ref(&k)
        .call(&mut m2, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

// ---------------------------------------------------------------------------------------------
// Types.lean's closed terms (spec 002 FR16): built once, shared.
// ---------------------------------------------------------------------------------------------

fn simple_const(s: &str) -> Expr {
    Expr::r#const(
        lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            lean_obj::LString::new(s),
        ),
        List::nil(),
    )
}

static CONGR_PLACEHOLDER_PROOF: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| simple_const("[congruence]"));
static EQ_CONGR_SYMM_PLACEHOLDER_PROOF: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| simple_const("[eq_congr_symm]"));

/// `congrPlaceholderProof`: `mkConst (Name.mkSimple "[congruence]")`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.congrPlaceholderProof",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn congr_placeholder_proof() -> Expr {
    CONGR_PLACEHOLDER_PROOF.get().clone()
}

/// `eqCongrSymmPlaceholderProof`: `mkConst (Name.mkSimple "[eq_congr_symm]")`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.eqCongrSymmPlaceholderProof",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn eq_congr_symm_placeholder_proof() -> Expr {
    EQ_CONGR_SYMM_PLACEHOLDER_PROOF.get().clone()
}

/// `MethodsRefPointed` (private opaque `NonemptyType`, `Types.lean`): a type witness, erased.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.MethodsRefPointed",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn methods_ref_pointed() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `MethodsRef.toMethods m` (private, `Types.lean`): `unsafe unsafeCast m`, the same object.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.MethodsRef.toMethods",
    boxed
)]
pub fn methods_ref_to_methods(
    m: &lean_obj::Obj,
) -> lean_types::lean::meta::tactic::grind::types::Methods {
    lean_types::lean::meta::tactic::grind::types::Methods::from_obj(m.clone())
}

/// `emptySC` (private, `Types.lean`): `ShareCommon.State.mk _` over `ShareCommon.objectFactory`
/// (`State.mk` is implemented by `mkStateImpl`), built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.emptySC",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn empty_sc() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        slean_init::system::init::share_common::mk_state_impl(
            crate::lean_globals::lean::util::share_common::OBJECT_FACTORY
                .get()
                .clone(),
        )
    });
    V.get().clone()
}

// The hand-written `BEq`/`Hashable` instances of `Types.lean` (pointer equality on the function,
// as the cache keys use), built as Lean builds them: paps over their functions.

lean_obj::import! {
    pap fn congr_key_beq_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instBEqCongrTheoremCacheKey___lam__0___boxed" / 2;
    pap fn congr_key_hash_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHashableCongrTheoremCacheKey___lam__0___boxed" / 1;
    pap fn split_info_beq_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_SplitInfo_beq___boxed" / 2;
    pap fn split_info_hash_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_SplitInfo_hash___boxed" / 1;
}

/// `instBEqCongrTheoremCacheKey`'s `beq a b := isSameExpr a.f b.f && a.numArgs == b.numArgs`.
#[lean_obj::lean_export("Lean.Meta.Grind.instBEqCongrTheoremCacheKey._lam_0", boxed, slot)]
pub fn congr_key_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
    use slean_rt::containers::key::KeyOps;
    CongrKeyOps.eq(a, b) as u8
}

/// `instHashableCongrTheoremCacheKey`'s `hash a := mixHash (hashPtrExpr a.f) (hash a.numArgs)`.
#[lean_obj::lean_export("Lean.Meta.Grind.instHashableCongrTheoremCacheKey._lam_0", boxed, slot)]
pub fn congr_key_hash(a: &lean_obj::Obj) -> u64 {
    use slean_rt::containers::key::KeyOps;
    CongrKeyOps.hash(a)
}

/// `instBEqCongrTheoremCacheKey`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instBEqCongrTheoremCacheKey",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_beq_congr_theorem_cache_key() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(congr_key_beq_closure()));
    V.get().clone()
}

/// `instHashableCongrTheoremCacheKey`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instHashableCongrTheoremCacheKey",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_hashable_congr_theorem_cache_key() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(congr_key_hash_closure()));
    V.get().clone()
}

/// `instBEqSplitInfo` (`beq := SplitInfo.beq`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instBEqSplitInfo",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_beq_split_info() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(split_info_beq_closure()));
    V.get().clone()
}

/// `instHashableSplitInfo` (`hash := SplitInfo.hash`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instHashableSplitInfo",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_hashable_split_info() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(split_info_hash_closure()));
    V.get().clone()
}
