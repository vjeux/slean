//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/AlphaShareCommon.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): hash-consing up to alpha-equivalence (`shareCommonAlpha`,
//! `shareCommonAlphaInc`), with `AlphaKey`'s hash and equality on the children's pointers.
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::sym::expr_ptr::{hash_ptr_expr, is_same_expr};
use lean_obj::{HashEq, Nat, Value};
use lean_types::init::prelude::{Name, Result as EResult};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView, kinds as expr_kinds};
use lean_types::lean::meta::sym::alpha_share_common::{
    AlphaKey, AlphaShareCommonState, Context, SymState,
};
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, Key, PersistentHashSetExt};
crate::name! {
    EQ_MATCH = "Lean.Grind.EqMatch",
    MATCH_COND = "Lean.Grind.MatchCond",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
}

type Cache = HashMap<ExprPtr, Expr>;
pub(crate) type Set = lean_types::lean::data::persistent_hash_set::PersistentHashSet<AlphaKey>;

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

fn expr_hash(e: &Expr) -> u64 {
    <expr_kinds::Expr as HashEq>::lean_hash(e.obj())
}

fn is_atom(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Bvar { .. }
            | ExprView::Mvar { .. }
            | ExprView::Const { .. }
            | ExprView::Fvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Lit { .. }
    )
}

/// `hashChild e` (private): an atom's structural hash, a compound's pointer hash.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.hashChild",
    boxed
)]
pub fn hash_child(e: &Expr) -> u64 {
    if is_atom(e) {
        expr_hash(e)
    } else {
        hash_ptr_expr(e)
    }
}

/// `alphaHash e` (private): `AlphaKey`'s hash, on the children's pointers.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaHash",
    boxed
)]
pub fn alpha_hash(e: &Expr) -> u64 {
    match e.view() {
        ExprView::App { r#fn, arg } => mix_hash(hash_child(r#fn), hash_child(arg)),
        ExprView::LetE {
            r#type,
            value,
            body,
            nondep,
            ..
        } => mix_hash(
            if nondep { 17 } else { 19 },
            // v4.37 also hashes the type (AlphaShareCommon.lean, spec 036 FR4).
            {
                let _ = r#type;
                mix_hash(hash_child(value), hash_child(body))
            },
        ),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => mix_hash(hash_child(binder_type), hash_child(body)),
        ExprView::Mdata { expr, .. } => mix_hash(13, hash_child(expr)),
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => mix_hash(
            mix_hash(type_name.key_hash(), nat_hash(idx)),
            hash_child(r#struct),
        ),
        _ => expr_hash(e),
    }
}

/// `instance : Hashable Nat` (`UInt64.ofNat n`).
fn nat_hash(n: &Nat) -> u64 {
    n.key_hash()
}

/// `alphaEq e₁ e₂` (private): `AlphaKey`'s equality, on the children's pointers.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq",
    boxed
)]
pub fn alpha_eq(e1: &Expr, e2: &Expr) -> bool {
    match (e1.view(), e2.view()) {
        (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
            is_same_expr(f1, f2) && is_same_expr(a1, a2)
        }
        (ExprView::App { .. }, _) => false,
        (
            ExprView::LetE {
                r#type: t1,
                value: v1,
                body: b1,
                nondep: n1,
                ..
            },
            ExprView::LetE {
                r#type: t2,
                value: v2,
                body: b2,
                nondep: n2,
                ..
            },
        ) => {
            // v4.37 also compares the types (AlphaShareCommon.lean, spec 036 FR4).
            let same_type = {
                let _ = (t1, t2);
                true
            };
            n1 == n2 && same_type && is_same_expr(v1, v2) && is_same_expr(b1, b2)
        }
        (ExprView::LetE { .. }, _) => false,
        (
            ExprView::ForallE {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        )
        | (
            ExprView::Lam {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => is_same_expr(d1, d2) && is_same_expr(b1, b2),
        (ExprView::ForallE { .. } | ExprView::Lam { .. }, _) => false,
        (
            ExprView::Mdata {
                data_0: d1,
                expr: b1,
            },
            ExprView::Mdata {
                data_0: d2,
                expr: b2,
            },
        ) => is_same_expr(b1, b2) && crate::data::data::kv_map::eqv(d1, d2),
        (ExprView::Mdata { .. }, _) => false,
        (
            ExprView::Proj {
                type_name: n1,
                idx: i1,
                r#struct: b1,
            },
            ExprView::Proj {
                type_name: n2,
                idx: i2,
                r#struct: b2,
            },
        ) => n1.key_eq(n2) && i1 == i2 && is_same_expr(b1, b2),
        (ExprView::Proj { .. }, _) => false,
        _ => <expr_kinds::Expr as HashEq>::lean_beq(e1.obj(), e2.obj()),
    }
}

/// `isGrindGadget declName`: the grind gadgets `unfoldReducible` keeps.
#[lean_obj::lean_export("Lean.Meta.Sym.isGrindGadget", boxed)]
pub fn is_grind_gadget(decl_name: &Name) -> bool {
    decl_name.key_eq(EQ_MATCH.get())
        || decl_name.key_eq(MATCH_COND.get())
        || decl_name.key_eq(NESTED_DECIDABLE.get())
}

/// `isUnfoldReducibleCandidate env declName`: a reducible constant, not a gadget nor a
/// projection function.
#[lean_obj::lean_export("Lean.Meta.Sym.isUnfoldReducibleCandidate", boxed)]
pub fn is_unfold_reducible_candidate(env: LeanEnvironment, decl_name: Name) -> bool {
    is_unfold_reducible_candidate_ref(&env, &decl_name)
}

/// [`is_unfold_reducible_candidate`] borrowed: the traversals ask it of every constant they
/// visit, so the reducibility status comes from slean-env's port directly (memoized per
/// environment and name) rather than through an owned crossing.
pub fn is_unfold_reducible_candidate_ref(env: &LeanEnvironment, decl_name: &Name) -> bool {
    crate::env::reducibility_attrs::get_reducibility_status_core(env, decl_name)
        == lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible
        && !is_grind_gadget(decl_name)
        // `Environment.isProjectionFn` has no hand port: the generated original, called owned
        && !crate::core::proj_fns::is_projection_fn(env.clone(), decl_name.clone())
}

/// `isReducible ctx declName` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.isReducible",
    boxed
)]
pub fn is_reducible(ctx: Context, decl_name: Name) -> bool {
    is_reducible_ref(&ctx, &decl_name)
}

pub(crate) fn is_reducible_ref(ctx: &Context, decl_name: &Name) -> bool {
    ctx.check_reducible() && is_unfold_reducible_candidate_ref(ctx.env(), decl_name)
}

pub(crate) fn key(e: &Expr) -> AlphaKey {
    AlphaKey::mk(e.clone())
}

/// `set.find? { expr := e }`'s stored expression (`findD … dummy` is "not found" exactly when it
/// returns the dummy). An `AlphaKey` is its one field, so `e` is the key borrowed.
pub(crate) fn find(set: &Set, e: &Expr) -> Option<Expr> {
    set.find(AlphaKey::cast_ref(e.as_obj()))
        .map(|k| k.expr().clone())
}

// ----- the updates, `e` itself when every child is pointer-equal

fn update_app(e: &Expr, f: Expr, a: Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } if is_same_expr(r#fn, &f) && is_same_expr(arg, &a) => e.clone(),
        _ => Expr::app(f, a),
    }
}

fn update_let(e: &Expr, t: Expr, v: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            if is_same_expr(r#type, &t) && is_same_expr(value, &v) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
        }
        _ => unreachable!("updateLetE!"),
    }
}

fn update_binder(e: &Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if is_same_expr(binder_type, &d) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::forall_e(binder_name.clone(), d, b, binder_info)
            }
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if is_same_expr(binder_type, &d) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::lam(binder_name.clone(), d, b, binder_info)
            }
        }
        _ => unreachable!("updateForallE!/updateLambdaE!"),
    }
}

fn update_mdata(e: &Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { data_0, expr } => {
            if is_same_expr(expr, &b) {
                e.clone()
            } else {
                Expr::mdata(data_0.clone(), b)
            }
        }
        _ => unreachable!("updateMData!"),
    }
}

fn update_proj(e: &Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if is_same_expr(r#struct, &b) {
                e.clone()
            } else {
                Expr::proj(type_name.clone(), idx.clone(), b)
            }
        }
        _ => unreachable!("updateProj!"),
    }
}

// ----- `go` (the private `M := ReaderT Context (EStateM Unit State)`)

/// The private `State`: the visited-pointer map and the shared set.
struct St {
    map: Cache,
    set: Set,
}

/// `save e r` (private).
fn save_st(st: &mut St, e: &Expr, r: Expr) -> Expr {
    match find(&st.set, &r) {
        None => {
            st.set = std::mem::replace(&mut st.set, Set::empty()).insert(key(&r));
            let map = std::mem::replace(&mut st.map, Cache::empty());
            st.map = map
                .insert(ExprPtr::mk(e.clone()), r.clone())
                .insert(ExprPtr::mk(r.clone()), r.clone());
            r
        }
        Some(r) => {
            let map = std::mem::replace(&mut st.map, Cache::empty());
            st.map = map.insert(ExprPtr::mk(e.clone()), r.clone());
            r
        }
    }
}

/// `visit e k` (private): the cached result, an already-shared term, or `k`'s result saved.
fn visit(
    ctx: &Context,
    st: &mut St,
    e: &Expr,
    k: impl FnOnce(&Context, &mut St) -> Option<Expr>,
) -> Option<Expr> {
    if let Some(r) = st.map.get(ExprPtr::cast_ref(e.as_obj())) {
        return Some(r.clone());
    }
    if let Some(prev) = find(&st.set, e) {
        return Some(prev);
    }
    let r = k(ctx, st)?;
    Some(save_st(st, e, r))
}

/// `go e` (private); `None` is the `throw ()` of a failed check.
fn go_st(ctx: &Context, st: &mut St, e: &Expr) -> Option<Expr> {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. } => {
            if let Some(r) = find(&st.set, e) {
                return Some(r);
            }
            st.set = std::mem::replace(&mut st.set, Set::empty()).insert(key(e));
            Some(e.clone())
        }
        ExprView::Const { decl_name, .. } => {
            if let Some(r) = find(&st.set, e) {
                return Some(r);
            }
            if is_reducible_ref(ctx, decl_name) {
                return None;
            }
            st.set = std::mem::replace(&mut st.set, Set::empty()).insert(key(e));
            Some(e.clone())
        }
        ExprView::App { r#fn, arg } => visit(ctx, st, e, |ctx, st| {
            let f = go_st(ctx, st, r#fn)?;
            let a = go_st(ctx, st, arg)?;
            Some(update_app(e, f, a))
        }),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => visit(ctx, st, e, |ctx, st| {
            let t = go_st(ctx, st, r#type)?;
            let v = go_st(ctx, st, value)?;
            let b = go_st(ctx, st, body)?;
            Some(update_let(e, t, v, b))
        }),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => visit(ctx, st, e, |ctx, st| {
            let d = go_st(ctx, st, binder_type)?;
            let b = go_st(ctx, st, body)?;
            Some(update_binder(e, d, b))
        }),
        ExprView::Mdata { expr, .. } => visit(ctx, st, e, |ctx, st| {
            let b = go_st(ctx, st, expr)?;
            Some(update_mdata(e, b))
        }),
        ExprView::Proj { r#struct, .. } => visit(ctx, st, e, |ctx, st| {
            if ctx.check_proj() {
                return None;
            }
            let b = go_st(ctx, st, r#struct)?;
            Some(update_proj(e, b))
        }),
    }
}

fn to_st(s: &SymState) -> St {
    St {
        map: s.map().clone(),
        set: Set::cast_ref(s.set()).clone(),
    }
}

fn of_st(st: St) -> SymState {
    SymState::mk(st.map, st.set.into_obj())
}

/// `go e` (private), on its `EStateM Unit State` result.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go", boxed)]
pub fn go(e: Expr, ctx: &Context, s: SymState) -> EResult<lean_obj::Obj, SymState, Expr> {
    let mut st = to_st(&s);
    drop(s);
    match go_st(ctx, &mut st, &e) {
        Some(r) => EResult::ok(r, of_st(st)),
        None => EResult::error(lean_obj::Obj::boxed(0), of_st(st)),
    }
}

/// `save e r` (private), on its `EStateM Unit State` result.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save",
    boxed,
    red_arg(x0, x1, x3)
)]
pub fn save(
    e: Expr,
    r: Expr,
    _ctx: &Context,
    s: SymState,
) -> EResult<lean_obj::Obj, SymState, Expr> {
    let mut st = to_st(&s);
    drop(s);
    let r = save_st(&mut st, &e, r);
    EResult::ok(r, of_st(st))
}

/// `shareCommonAlpha e cache`: `e` maximally shared up to alpha-equivalence; on a failed check,
/// the cache accumulated so far.
#[lean_obj::lean_export("Lean.Meta.Sym.shareCommonAlpha", boxed)]
pub fn share_common_alpha(
    e: Expr,
    cache: Cache,
    ctx: &Context,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    if let Some(opt) = crate::sym::sym_store::alpha_find_obj(s.set(), &e) {
        if let Some(r) = opt {
            return EResult::ok(r, s);
        }
        let mut set_obj = s.set().clone();
        drop(s);
        let res = crate::sym::sym_store::alpha_share_full_obj(&mut set_obj, ctx, cache, &e)
            .expect("checked AlphaShareToken above");
        let st = AlphaShareCommonState::mk(set_obj);
        return match res {
            Ok(r) => EResult::ok(r, st),
            Err(c) => EResult::error(c, st),
        };
    }
    if let Some(r) = find(Set::cast_ref(s.set()), &e) {
        return EResult::ok(r, s);
    }
    let mut st = St {
        map: cache,
        set: Set::cast_ref(s.set()).clone(),
    };
    drop(s);
    match go_st(ctx, &mut st, &e) {
        Some(r) => EResult::ok(r, AlphaShareCommonState::mk(st.set.into_obj())),
        None => EResult::error(st.map, AlphaShareCommonState::mk(st.set.into_obj())),
    }
}

// ----- the incremental variant (`AlphaShareCommonM`, without the pointer map)

/// `saveInc e` (private).
pub(crate) fn save_inc_set(set: &mut Set, e: Expr) -> Expr {
    match find(set, &e) {
        None => {
            *set = std::mem::replace(set, Set::empty()).insert(key(&e));
            e
        }
        Some(prev) => prev,
    }
}

/// `visitInc e k` (private).
fn visit_inc(
    ctx: &Context,
    set: &mut Set,
    e: &Expr,
    k: impl FnOnce(&Context, &mut Set) -> Option<Expr>,
) -> Option<Expr> {
    if let Some(prev) = find(set, e) {
        return Some(prev);
    }
    let r = k(ctx, set)?;
    Some(save_inc_set(set, r))
}

/// `shareCommonAlphaInc.go e`; `None` is the `throw {}` of a failed check.
fn go_inc(ctx: &Context, set: &mut Set, e: &Expr) -> Option<Expr> {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. } => Some(save_inc_set(set, e.clone())),
        ExprView::Const { decl_name, .. } => {
            if let Some(prev) = find(set, e) {
                return Some(prev);
            }
            if is_reducible_ref(ctx, decl_name) {
                return None;
            }
            *set = std::mem::replace(set, Set::empty()).insert(key(e));
            Some(e.clone())
        }
        ExprView::App { r#fn, arg } => visit_inc(ctx, set, e, |ctx, set| {
            let f = go_inc(ctx, set, r#fn)?;
            let a = go_inc(ctx, set, arg)?;
            Some(update_app(e, f, a))
        }),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => visit_inc(ctx, set, e, |ctx, set| {
            let t = go_inc(ctx, set, r#type)?;
            let v = go_inc(ctx, set, value)?;
            let b = go_inc(ctx, set, body)?;
            Some(update_let(e, t, v, b))
        }),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => visit_inc(ctx, set, e, |ctx, set| {
            let d = go_inc(ctx, set, binder_type)?;
            let b = go_inc(ctx, set, body)?;
            Some(update_binder(e, d, b))
        }),
        ExprView::Mdata { expr, .. } => visit_inc(ctx, set, e, |ctx, set| {
            let b = go_inc(ctx, set, expr)?;
            Some(update_mdata(e, b))
        }),
        ExprView::Proj { r#struct, .. } => visit_inc(ctx, set, e, |ctx, set| {
            if ctx.check_proj() {
                return None;
            }
            let b = go_inc(ctx, set, r#struct)?;
            Some(update_proj(e, b))
        }),
    }
}

fn run_inc(
    s: AlphaShareCommonState,
    f: impl FnOnce(&mut Set) -> Option<Expr>,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    let mut set = Set::cast_ref(s.set()).clone();
    drop(s);
    match f(&mut set) {
        Some(r) => EResult::ok(r, AlphaShareCommonState::mk(set.into_obj())),
        None => EResult::error(Cache::empty(), AlphaShareCommonState::mk(set.into_obj())),
    }
}

/// `saveInc e` (private), on its `AlphaShareCommonM` result.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.saveInc",
    boxed,
    red_arg(x0, x2)
)]
pub fn save_inc(
    e: Expr,
    _ctx: &Context,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    if crate::sym::sym_store::alpha_find_obj(s.set(), &e).is_some() {
        let mut set_obj = s.set().clone();
        drop(s);
        let r = crate::sym::sym_store::alpha_save_inc_obj(&mut set_obj, e)
            .expect("checked AlphaShareToken");
        return EResult::ok(r, AlphaShareCommonState::mk(set_obj));
    }
    run_inc(s, |set| Some(save_inc_set(set, e)))
}

/// `shareCommonAlphaInc.go e` (private), on its `AlphaShareCommonM` result.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.shareCommonAlphaInc.go",
    boxed
)]
pub fn share_common_alpha_inc_go(
    e: Expr,
    ctx: &Context,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    if let Some(opt) = crate::sym::sym_store::alpha_find_obj(s.set(), &e) {
        if let Some(r) = opt {
            return EResult::ok(r, s);
        }
        let mut set_obj = s.set().clone();
        drop(s);
        let res = crate::sym::sym_store::alpha_share_inc_obj(&mut set_obj, ctx, &e)
            .expect("checked AlphaShareToken");
        let st = AlphaShareCommonState::mk(set_obj);
        return match res {
            Some(r) => EResult::ok(r, st),
            None => EResult::error(Cache::empty(), st),
        };
    }
    run_inc(s, |set| go_inc(ctx, set, &e))
}

/// `shareCommonAlphaInc e`: incremental hash-consing for terms built around shared subterms.
#[lean_obj::lean_export("Lean.Meta.Sym.shareCommonAlphaInc", boxed)]
pub fn share_common_alpha_inc(
    e: Expr,
    ctx: &Context,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    share_common_alpha_inc_go(e, ctx, s)
}

// ----- `instHashableAlphaKey`, `instBEqAlphaKey` (`AlphaKey` is its one field, unboxed):
// closures of the exported `alphaHash` and `alphaEq`.

lean_obj::import! {
    pap fn alpha_hash_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed" / 1;
    pap fn alpha_eq_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed" / 2;
}

/// `instHashableAlphaKey`: `⟨fun k => alphaHash k.expr⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.instHashableAlphaKey",
    module = "Lean.Meta.Sym.AlphaShareCommon"
)]
pub fn inst_hashable_alpha_key() -> lean_obj::Obj {
    lean_obj::Value::into_obj(alpha_hash_pap())
}

/// `instBEqAlphaKey`: `⟨fun k₁ k₂ => alphaEq k₁.expr k₂.expr⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.instBEqAlphaKey",
    module = "Lean.Meta.Sym.AlphaShareCommon"
)]
pub fn inst_beq_alpha_key() -> lean_obj::Obj {
    lean_obj::Value::into_obj(alpha_eq_pap())
}

/// `dummy` (private): the sentinel key `{ expr := mkConst `__dummy__ }` (`AlphaKey` is its one
/// field, unboxed).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.dummy",
    module = "Lean.Meta.Sym.AlphaShareCommon"
)]
pub fn dummy() -> Expr {
    crate::data::vocab::expr::mk_const(
        slean_init::core_data::init::prelude::name_mk_str1(lean_obj::LString::new("__dummy__")),
        lean_types::List::nil(),
    )
}

/// `instHashableAlphaKey`'s private method body, `alphaHash k.expr` (`AlphaKey` unboxed).
#[lean_obj::lean_export("Lean.Meta.Sym.instHashableAlphaKey._private_1", boxed)]
pub fn inst_hashable_alpha_key_private_1(
    k: &lean_types::lean::meta::sym::alpha_share_common::AlphaKey,
) -> u64 {
    let e = Expr::cast_ref(lean_obj::Value::as_obj(k));
    alpha_hash(e)
}

/// `instBEqAlphaKey`'s private method body, `alphaEq k₁.expr k₂.expr` (`AlphaKey` unboxed).
#[lean_obj::lean_export("Lean.Meta.Sym.instBEqAlphaKey._private_1", boxed)]
pub fn inst_beq_alpha_key_private_1(
    k1: &lean_types::lean::meta::sym::alpha_share_common::AlphaKey,
    k2: &lean_types::lean::meta::sym::alpha_share_common::AlphaKey,
) -> bool {
    let (e1, e2) = (
        Expr::cast_ref(lean_obj::Value::as_obj(k1)),
        Expr::cast_ref(lean_obj::Value::as_obj(k2)),
    );
    alpha_eq(e1, e2)
}
