//! More of Lean v4.36.0's `src/Lean/Expr.lean` (Copyright Microsoft Corporation, Apache 2.0) on
//! lean-obj's safe API: literal hashing and order, the application spine helpers compiled callers
//! reach after inlining (`getAppArgsAux`, `getAppRevArgsAux`, `getAppArgsN`), `getArg!`, the
//! `ptrEq`-guarded `updateMData!`/`updateProj!` and the free/meta variable sets.

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::lean::expr::{Expr, ExprView, FVarId, Literal, LiteralView, MVarId};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::tree_set::TreeSetExt;

lean_obj::import! {
    fn string_hash(s: &LString) -> u64 = "lean_string_hash";
}

/// `Literal.natHash n` (`lean_nat_hash`, v4.37): `n.toUInt64` below 2^64, else a hash of all its
/// bits (`lean_nat_big_hash`), where `hash n` is `n % 2^64`.
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => slean_rt::nat::big_hash(n),
    }
}

/// `Literal.hash`.
pub fn literal_hash(l: &Literal) -> u64 {
    match l.view() {
        LiteralView::NatVal { val } => nat_hash(val),
        LiteralView::StrVal { val } => string_hash(val),
        LiteralView::ByteArrayVal { val } => {
            let ba = lean_obj::LByteArray::from_obj(val.obj().clone());
            slean_leanobj::statics::string_hash(ba.as_slice())
        }
    }
}

/// `Literal.lt`: numbers before strings before byte arrays, each in their own order.
pub fn literal_lt(a: &Literal, b: &Literal) -> bool {
    match (a.view(), b.view()) {
        (
            LiteralView::NatVal { .. },
            LiteralView::StrVal { .. } | LiteralView::ByteArrayVal { .. },
        ) => true,
        (LiteralView::StrVal { .. }, LiteralView::ByteArrayVal { .. }) => true,
        (LiteralView::NatVal { val: x }, LiteralView::NatVal { val: y }) => x < y,
        (LiteralView::StrVal { val: x }, LiteralView::StrVal { val: y }) => {
            x.as_str().as_bytes() < y.as_str().as_bytes()
        }
        (LiteralView::ByteArrayVal { val: x }, LiteralView::ByteArrayVal { val: y }) => {
            let bx = lean_obj::LByteArray::from_obj(x.obj().clone());
            let by = lean_obj::LByteArray::from_obj(y.obj().clone());
            bx.as_slice() < by.as_slice()
        }
        _ => false,
    }
}

/// `getAppArgsAux e as i`: the arguments of `e`'s spine written into `as` from index `i` down.
pub fn get_app_args_aux(e: Expr, as_: LArray<Expr>, i: Nat) -> LArray<Expr> {
    let mut v: Vec<Expr> = as_.iter().cloned().collect();
    let mut i = i.to_u64().map(|i| i as i128).unwrap_or(i128::MAX);
    let mut e = e;
    loop {
        let next = match e.view() {
            ExprView::App { r#fn, arg } => {
                // `as.set! i a` (out of range: unchanged); `i - 1` saturates at 0
                if i >= 0 && (i as usize) < v.len() {
                    v[i as usize] = arg.clone();
                }
                i = if i > 0 { i - 1 } else { 0 };
                r#fn.clone()
            }
            _ => break,
        };
        e = next;
    }
    LArray::from_vec(v)
}

/// `getAppRevArgsAux e as`: `as` with the arguments of `e`'s spine pushed, last first.
pub fn get_app_rev_args_aux(e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
    let mut v: Vec<Expr> = as_.iter().cloned().collect();
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        v.push(arg.clone());
        let f = r#fn.clone();
        e = f;
    }
    LArray::from_vec(v)
}

/// `getAppArgsN.loop i e as`: the last `i` arguments of `e` written into `as`.
pub fn get_app_args_n_loop(i: Nat, e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
    let mut v: Vec<Expr> = as_.iter().cloned().collect();
    let mut i = i.to_u64().unwrap_or(u64::MAX);
    let mut e = e;
    while i > 0 {
        let ExprView::App { r#fn, arg } = e.view() else {
            // `| _, _, _ => panic! "too few arguments at"` (Expr.lean 1246:27): `#[]`
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Expr"),
                &LString::new("_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop"),
                Nat::small(1289),
                Nat::small(27),
                &LString::new("too few arguments at"),
            );
            let inst = lean_types::init::prelude::Inhabited::<LArray<Expr>>::from_obj(
                LArray::<Expr>::new().into_obj(),
            );
            return lean_types::externs::init::prelude::panic_core(&inst, msg);
        };
        i -= 1;
        if (i as usize) < v.len() {
            v[i as usize] = arg.clone();
        }
        let f = r#fn.clone();
        e = f;
    }
    LArray::from_vec(v)
}

/// `getAppArgsN e n`: the last `n` arguments of `e`.
pub fn get_app_args_n(e: Expr, n: Nat) -> LArray<Expr> {
    let dummy = Expr::sort(lean_types::lean::level::Level::zero());
    let k = n.to_u64().unwrap_or(0) as usize;
    get_app_args_n_loop(n, e, LArray::from_vec(vec![dummy; k]))
}

/// `FVarIdSet.insert s fvarId`.
pub fn fvar_id_set_insert(s: TreeSet<FVarId>, f: FVarId) -> TreeSet<FVarId> {
    s.insert(|a, b| quick_cmp(a.name(), b.name()), f)
}

/// `FVarIdSet.union vs₁ vs₂`: `vs₁`'s elements inserted into `vs₂`.
pub fn fvar_id_set_union(a: &TreeSet<FVarId>, b: TreeSet<FVarId>) -> TreeSet<FVarId> {
    a.foldl(b, |s, f| {
        s.insert(|x, y| quick_cmp(x.name(), y.name()), f.clone())
    })
}

/// `FVarIdSet.ofList l`.
pub fn fvar_id_set_of_list(l: &lean_types::List<FVarId>) -> TreeSet<FVarId> {
    l.iter().fold(TreeSet::<FVarId>::empty(), |s, f| {
        s.insert(|x, y| quick_cmp(x.name(), y.name()), f.clone())
    })
}

/// `MVarIdSet.insert s mvarId`.
pub fn mvar_id_set_insert(s: TreeSet<MVarId>, m: MVarId) -> TreeSet<MVarId> {
    s.insert(|a, b| quick_cmp(a.name(), b.name()), m)
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.Literal.hash`.
    #[lean_obj::lean_export("Lean.Literal.hash", boxed)]
    pub fn literal_hash(l: &Literal) -> u64 {
        super::literal_hash(l)
    }
    /// `Lean.Literal.lt`.
    #[lean_obj::lean_export("Lean.Literal.lt", boxed)]
    pub fn literal_lt(a: &Literal, b: &Literal) -> bool {
        super::literal_lt(a, b)
    }
    /// `Lean.Expr.getAppArgsAux` (private).
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.getAppArgsAux")]
    pub fn get_app_args_aux(e: Expr, as_: LArray<Expr>, i: Nat) -> LArray<Expr> {
        super::get_app_args_aux(e, as_, i)
    }
    /// `Lean.Expr.getAppRevArgsAux` (private).
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.getAppRevArgsAux")]
    pub fn get_app_rev_args_aux(e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
        super::get_app_rev_args_aux(e, as_)
    }
    /// `Lean.Expr.getAppArgsN`.
    #[lean_obj::lean_export("Lean.Expr.getAppArgsN")]
    pub fn get_app_args_n(e: Expr, n: Nat) -> LArray<Expr> {
        super::get_app_args_n(e, n)
    }
    /// `Lean.Expr.getAppArgsN.loop` (private).
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop")]
    pub fn get_app_args_n_loop(i: Nat, e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
        super::get_app_args_n_loop(i, e, as_)
    }
    /// `Lean.FVarIdSet.insert`.
    #[lean_obj::lean_export("Lean.FVarIdSet.insert")]
    pub fn fvar_id_set_insert(s: TreeSet<FVarId>, f: FVarId) -> TreeSet<FVarId> {
        super::fvar_id_set_insert(s, f)
    }
    /// `Lean.FVarIdSet.union`.
    #[lean_obj::lean_export("Lean.FVarIdSet.union")]
    pub fn fvar_id_set_union(a: TreeSet<FVarId>, b: TreeSet<FVarId>) -> TreeSet<FVarId> {
        super::fvar_id_set_union(&a, b)
    }
    /// `Lean.FVarIdSet.ofList`.
    #[lean_obj::lean_export("Lean.FVarIdSet.ofList", boxed)]
    pub fn fvar_id_set_of_list(l: &lean_types::List<FVarId>) -> TreeSet<FVarId> {
        super::fvar_id_set_of_list(l)
    }
    /// `Lean.MVarIdSet.insert`.
    #[lean_obj::lean_export("Lean.MVarIdSet.insert")]
    pub fn mvar_id_set_insert(s: TreeSet<MVarId>, m: MVarId) -> TreeSet<MVarId> {
        super::mvar_id_set_insert(s, m)
    }
}

/// `panic! msg` at `declName line:col` of `Lean.Expr`, returning `default : Expr`.
fn expr_panic(decl: &str, line: u64, col: u64, msg: &str) -> Expr {
    let m = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Expr"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    );
    lean_types::externs::init::prelude::panic_core(
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
        m,
    )
}

/// `updateMData!Impl e newExpr`: `e` itself when its body is `newExpr` (pointer-equal).
pub fn update_mdata_bang_impl(e: Expr, new_expr: Expr) -> Expr {
    match e.view() {
        ExprView::Mdata {
            data_0: data, expr, ..
        } => {
            if expr.ptr_eq(&new_expr) {
                e.clone()
            } else {
                Expr::mdata(data.clone(), new_expr)
            }
        }
        _ => expr_panic(
            "_private.Lean.Expr.0.Lean.Expr.updateMData!Impl",
            1951,
            17,
            "mdata expected",
        ),
    }
}

/// `updateProj!Impl e newExpr`.
pub fn update_proj_bang_impl(e: Expr, new_expr: Expr) -> Expr {
    match e.view() {
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if r#struct.ptr_eq(&new_expr) {
                e.clone()
            } else {
                Expr::proj(type_name.clone(), idx.clone(), new_expr)
            }
        }
        _ => expr_panic(
            "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl",
            1962,
            18,
            "proj expected",
        ),
    }
}

/// `getArg! e i n`: `getRevArg! e (n - i - 1)`.
pub fn get_arg_bang(e: &Expr, i: &Nat, n: &Nat) -> Expr {
    let (i, n) = (
        i.to_u64().unwrap_or(u64::MAX),
        n.to_u64().unwrap_or(u64::MAX),
    );
    let k = n.saturating_sub(i).saturating_sub(1);
    super::expr::get_rev_arg_bang(e, Nat::from_u64(k))
}

/// Port entries of the update/arg helpers.
pub mod more_entries {
    use super::*;

    /// `ptrEqList as bs`: the same objects, pairwise.
    fn ptr_eq_list(
        a: &lean_types::List<lean_types::lean::level::Level>,
        b: &lean_types::List<lean_types::lean::level::Level>,
    ) -> bool {
        let (mut x, mut y) = (a.iter(), b.iter());
        loop {
            match (x.next(), y.next()) {
                (None, None) => return true,
                (Some(p), Some(q)) if p.ptr_eq(q) => {}
                _ => return false,
            }
        }
    }

    /// `Lean.Expr.updateConst!Impl` (private): `e` when the levels are the same objects.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateConst!Impl")]
    pub fn update_const_bang_impl(
        e: Expr,
        new_levels: lean_types::List<lean_types::lean::level::Level>,
    ) -> Expr {
        match e.view() {
            ExprView::Const { decl_name, us } => {
                if ptr_eq_list(us, &new_levels) {
                    e.clone()
                } else {
                    Expr::r#const(decl_name.clone(), new_levels)
                }
            }
            _ => super::expr_panic(
                "_private.Lean.Expr.0.Lean.Expr.updateConst!Impl",
                1929,
                18,
                "constant expected",
            ),
        }
    }
    /// `Lean.Expr.updateSort!Impl` (private): `e` when the level is the same object.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateSort!Impl", boxed)]
    pub fn update_sort_bang_impl(e: &Expr, new_level: lean_types::lean::level::Level) -> Expr {
        match e.view() {
            ExprView::Sort { u } => {
                if u.ptr_eq(&new_level) {
                    e.clone()
                } else {
                    Expr::sort(new_level)
                }
            }
            _ => super::expr_panic(
                "_private.Lean.Expr.0.Lean.Expr.updateSort!Impl",
                1940,
                14,
                "level expected",
            ),
        }
    }
    /// `Lean.Expr.updateForall!Impl` (private): `e` when the domain and body are the same objects
    /// and the binder info is unchanged.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateForall!Impl", boxed, repr(x1 = u8))]
    pub fn update_forall_bang_impl(
        e: Expr,
        new_binfo: lean_types::lean::expr::BinderInfo,
        new_domain: Expr,
        new_body: Expr,
    ) -> Expr {
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                if binder_type.ptr_eq(&new_domain)
                    && body.ptr_eq(&new_body)
                    && binder_info == new_binfo
                {
                    e.clone()
                } else {
                    Expr::forall_e(binder_name.clone(), new_domain, new_body, new_binfo)
                }
            }
            _ => super::expr_panic(
                "_private.Lean.Expr.0.Lean.Expr.updateForall!Impl",
                1977,
                23,
                "forall expected",
            ),
        }
    }

    /// `Lean.Expr.updateMData!Impl` (private).
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateMData!Impl")]
    pub fn update_mdata_bang_impl(e: Expr, new_expr: Expr) -> Expr {
        super::update_mdata_bang_impl(e, new_expr)
    }
    /// `Lean.Expr.updateProj!Impl` (private).
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateProj!Impl")]
    pub fn update_proj_bang_impl(e: Expr, new_expr: Expr) -> Expr {
        super::update_proj_bang_impl(e, new_expr)
    }
    /// `Lean.Expr.getArg!`.
    #[lean_obj::lean_export("Lean.Expr.getArg!", boxed)]
    pub fn get_arg_bang(e: &Expr, i: &Nat, n: &Nat) -> Expr {
        super::get_arg_bang(e, i, n)
    }
}

/// `FVarIdSet.ofArray l` (src/Lean/Expr.lean): `Std.TreeSet.ofArray l _`, the ids inserted in order.
#[lean_obj::lean_export("Lean.FVarIdSet.ofArray", boxed)]
pub fn fvar_id_set_of_array(l: &lean_obj::LArray<FVarId>) -> TreeSet<FVarId> {
    use slean_rt::containers::TreeSetExt as _;
    l.iter()
        .fold(TreeSet::empty(), |s, f| fvar_id_set_insert(s, f.clone()))
}

/// Port entries of the tree insertions Lean's compiler specialized for `Lean.Expr`'s id sets.
pub mod spec_entries {
    use super::*;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;

    /// `Std.DTreeMap.Internal.Impl.insert k v t` at `MVarIdSet.insert`'s order (`MVarId`s by
    /// `Name.quickCmp` of their names).
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.insert._at_.Lean.MVarIdSet.insert.spec_1._redArg"
    )]
    pub fn dtree_insert_mvar_id(
        k: lean_obj::Obj,
        v: lean_obj::Obj,
        t: lean_obj::Obj,
    ) -> lean_obj::Obj {
        let k = MVarId::from_obj(k);
        TreeMap::<MVarId, lean_obj::Obj>::from_obj(t)
            .insert(|a, b| quick_cmp(a.name(), b.name()), k, v)
            .into_obj()
    }

    /// `Std.DTreeMap.Internal.Impl.insert k v t` at `FVarIdSet`'s order (`FVarId`s by
    /// `Name.quickCmp` of their names).
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg"
    )]
    pub fn dtree_insert_fvar_id(
        k: lean_obj::Obj,
        v: lean_obj::Obj,
        t: lean_obj::Obj,
    ) -> lean_obj::Obj {
        let k = FVarId::from_obj(k);
        TreeMap::<FVarId, lean_obj::Obj>::from_obj(t)
            .insert(|a, b| quick_cmp(a.name(), b.name()), k, v)
            .into_obj()
    }
}

/// `MVarIdSet.ofArray l` (src/Lean/Expr.lean): `Std.TreeSet.ofArray l _`, the ids inserted in order.
#[lean_obj::lean_export("Lean.MVarIdSet.ofArray", boxed)]
pub fn mvar_id_set_of_array(l: &lean_obj::LArray<MVarId>) -> TreeSet<MVarId> {
    use slean_rt::containers::TreeSetExt as _;
    l.iter()
        .fold(TreeSet::empty(), |s, m| mvar_id_set_insert(s, m.clone()))
}

/// Port entries of `Lean.Expr`'s application-spine helpers (src/Lean/Expr.lean).
pub mod app_spine_entries {
    use super::*;
    use lean_types::lean::expr::ExprView;

    /// `getAppNumArgsAux e n` (private): `n` plus the arguments `e` is applied to.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.getAppNumArgsAux", boxed)]
    pub fn get_app_num_args_aux(e: &Expr, n: lean_obj::Nat) -> lean_obj::Nat {
        let mut e = e.clone();
        let mut k: u64 = 0;
        while let ExprView::App { r#fn, .. } = e.view() {
            let f = r#fn.clone();
            e = f;
            k += 1;
        }
        n.add(&lean_obj::Nat::from_u64(k))
    }

    /// `getBoundedAppArgsAux e as i` (private): the last `i` arguments set into `as` from index
    /// `i - 1` down.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.getBoundedAppArgsAux")]
    pub fn get_bounded_app_args_aux(
        e: Expr,
        as_: lean_obj::LArray<Expr>,
        i: lean_obj::Nat,
    ) -> lean_obj::LArray<Expr> {
        let mut e = e;
        let mut as_ = as_;
        let mut i = i.to_u64().map_or(usize::MAX, |n| n as usize);
        while i > 0 {
            let ExprView::App { r#fn, arg } = e.view() else {
                break;
            };
            let (f, a) = (r#fn.clone(), arg.clone());
            i -= 1;
            // `as.set! i a`: out of bounds leaves `as` unchanged (after Lean's panic message)
            as_ = super::set_bang(as_, i, a);
            e = f;
        }
        as_
    }

    /// `withAppAux k e as i`: down the spine, each argument set at `i` (counting down), then
    /// `k f as` at the head.
    #[lean_obj::lean_export("Lean.Expr.withAppAux", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn with_app_aux(
        k: lean_obj::Obj,
        e: Expr,
        as_: lean_obj::LArray<Expr>,
        i: lean_obj::Nat,
    ) -> lean_obj::Obj {
        let mut e = e;
        let mut as_ = as_;
        let mut i = i;
        while let ExprView::App { r#fn, arg } = e.view() {
            let (f, a) = (r#fn.clone(), arg.clone());
            let idx = i.to_u64().map_or(usize::MAX, |n| n as usize);
            as_ = super::set_bang(as_, idx, a);
            // `i - 1` on `Nat` (truncated at 0)
            i = i.sub(&lean_obj::Nat::from_u64(1));
            e = f;
        }
        lean_obj::closure::Closure::from_obj(k).apply2(e.into_obj(), as_.into_obj())
    }

    /// `updateApp!Impl e newFn newArg` (private): `e` itself when both parts are pointer-equal,
    /// `mkApp newFn newArg` otherwise; a panic for a non-application.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateApp!Impl", boxed)]
    pub fn update_app_bang_impl(e: &Expr, new_fn: Expr, new_arg: Expr) -> Expr {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                if r#fn.ptr_eq(&new_fn) && arg.ptr_eq(&new_arg) {
                    e.clone()
                } else {
                    crate::data::vocab::expr::mk_app(new_fn, new_arg)
                }
            }
            _ => lean_types::externs::init::prelude::panic_core(
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                lean_obj::LString::new(
                    "PANIC at Lean.Expr.updateApp!Impl Lean.Expr:1913:18: application expected",
                ),
            ),
        }
    }

    /// `Expr.updateAppN e newFn newArgs` (v4.37): `mkAppN newFn newArgs`, with each application
    /// node of `e`'s spine reused where its function and argument are pointer-equal to the new
    /// ones (`updateApp!`).
    #[lean_obj::lean_export("Lean.Expr.updateAppN", boxed)]
    pub fn update_app_n(e: &Expr, new_fn: Expr, new_args: &lean_obj::LArray<Expr>) -> Expr {
        update_app_n_go(
            new_fn,
            new_args,
            e,
            &lean_obj::Nat::from_u64(new_args.len() as u64),
        )
    }

    /// `updateAppN.go e i` (private): `e@(app f _), i + 1 ↦ e.updateApp! (go f i) newArgs[i]!`,
    /// else `mkAppRange newFn 0 i newArgs`. The spine is walked in a loop, then rebuilt from its
    /// innermost node out, so a long application doesn't recurse.
    #[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateAppN.go", boxed)]
    pub fn update_app_n_go(
        new_fn: Expr,
        new_args: &lean_obj::LArray<Expr>,
        e: &Expr,
        i: &lean_obj::Nat,
    ) -> Expr {
        // `i` is at most the spine's length in every use that terminates; a bigger one only
        // reaches `mkAppRange`'s own out-of-bounds panics.
        let i = i.to_u64().map_or(usize::MAX, |i| i as usize);
        let mut spine = Vec::new();
        let mut cur = e;
        while spine.len() < i {
            match cur.view() {
                ExprView::App { r#fn, .. } => {
                    spine.push(cur);
                    cur = r#fn;
                }
                _ => break,
            }
        }
        let rest = i - spine.len();
        let mut r = crate::data::vocab::expr::mk_app_range(
            new_fn,
            lean_obj::Nat::from_u64(0),
            &lean_obj::Nat::from_u64(rest as u64),
            new_args,
        );
        for (k, node) in spine.iter().rev().enumerate() {
            let arg = match new_args.get(rest + k) {
                Some(a) => a.clone(),
                None => crate::data::vocab::expr::expr_out_of_bounds(),
            };
            r = update_app_bang_impl(node, r, arg);
        }
        r
    }
}

lean_obj::import! {
    /// `Array.set!` out of bounds (`lean_array_set`'s slow path): the panic, the array unchanged.
    fn lean_array_set_panic(a: lean_obj::Obj, v: lean_obj::Obj) -> lean_obj::Obj = "lean_array_set_panic";
}

/// `as.set! i a`.
fn set_bang(as_: lean_obj::LArray<Expr>, i: usize, a: Expr) -> lean_obj::LArray<Expr> {
    if i < as_.len() {
        return as_.set(i, a);
    }
    lean_obj::LArray::from_obj(lean_array_set_panic(as_.into_obj(), a.into_obj()))
}

/// `mkFreshFVarId : m FVarId` (src/Lean/Expr.lean): `return { name := (← mkFreshId) }` (an
/// `FVarId` is its name).
#[lean_obj::lean_export("Lean.mkFreshFVarId", erased = [0], red_arg(x1, x2))]
pub fn mk_fresh_fvar_id(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    ngen: lean_types::init::meta::defs::MonadNameGenerator<lean_obj::Obj>,
) -> lean_obj::Obj {
    let d = crate::data::monad::Dict::new(&inst);
    let x = slean_init::core_data::init::meta::defs::mk_fresh_id(inst.clone(), ngen);
    d.bind_with(x, vec![d.inst()], |c, n| {
        crate::data::monad::Dict::of(&c[0]).pure(n)
    })
}

// `Expr.dbgToString` (`@[extern "lean_expr_dbg_to_string"]`): Lean's `src/library/print.cpp`,
// ported in slean-leanobj's `print`; its C export (argument borrowed), which the boxed form of
// the declaration and compiled callers reach.
lean_obj::export! {
    native fn lean_expr_dbg_to_string(e: &slean_leanobj::obj::Expr) -> lean_obj::LString = slean_leanobj::print::dbg_to_string;
}

/// Port entries of Lean.Expr's hand-written instances and set constants (src/Lean/Expr.lean):
/// each closure is a pap of an exported function (spec 002 FR16).
pub mod inst_entries {
    use super::*;
    use lean_obj::closure::Closure;

    lean_obj::import! {
        pap fn expr_struct_eq_beq_pap() -> Closure = "l_Lean_ExprStructEq_beq___boxed" / 2;
        pap fn expr_struct_eq_hash_pap() -> Closure = "l_Lean_ExprStructEq_hash___boxed" / 1;
        pap fn expr_dbg_to_string_pap() -> Closure = "l_Lean_Expr_dbgToString___boxed" / 1;
        pap fn expr_eqv_pap() -> Closure = "l_Lean_Expr_eqv___boxed" / 2;
        pap fn singleton_fvar_id_set_lam_0_pap() -> Closure = "l_Lean_instSingletonFVarIdFVarIdSet___lam__0" / 1;
        pap fn uint64_dec_eq_pap() -> Closure = "l_UInt64_decEq___boxed" / 2;
    }

    /// `UInt64.decEq`'s closure (`instance : BEq Expr.Data`).
    pub fn uint64_dec_eq_closure() -> lean_obj::Obj {
        uint64_dec_eq_pap().into_obj()
    }
    /// `instance : BEq ExprStructEq := ⟨ExprStructEq.beq⟩`.
    #[lean_obj::lean_export("Lean.ExprStructEq.instBEq", module = "Lean.Expr")]
    pub fn expr_struct_eq_inst_beq() -> lean_obj::Obj {
        expr_struct_eq_beq_pap().into_obj()
    }
    /// `instance : Hashable ExprStructEq := ⟨ExprStructEq.hash⟩`.
    #[lean_obj::lean_export("Lean.ExprStructEq.instHashable", module = "Lean.Expr")]
    pub fn expr_struct_eq_inst_hashable() -> lean_obj::Obj {
        expr_struct_eq_hash_pap().into_obj()
    }
    /// `instance : ToString ExprStructEq := ⟨fun e => toString e.val⟩` (`Expr.dbgToString`).
    #[lean_obj::lean_export("Lean.ExprStructEq.instToString", module = "Lean.Expr")]
    pub fn expr_struct_eq_inst_to_string() -> lean_obj::Obj {
        expr_dbg_to_string_pap().into_obj()
    }
    /// `instance : BEq Expr where beq := Expr.eqv`.
    #[lean_obj::lean_export("Lean.Expr.instBEq", module = "Lean.Expr")]
    pub fn expr_inst_beq() -> lean_obj::Obj {
        expr_eqv_pap().into_obj()
    }
    /// `instance : ToString Expr := ⟨Expr.dbgToString⟩`.
    #[lean_obj::lean_export("Lean.Expr.instToString", module = "Lean.Expr")]
    pub fn expr_inst_to_string() -> lean_obj::Obj {
        expr_dbg_to_string_pap().into_obj()
    }

    /// `instance : Singleton FVarId FVarIdSet`: its function's closure (the `_lam_0` vocab::expr ports).
    #[lean_obj::lean_export("Lean.instSingletonFVarIdFVarIdSet", module = "Lean.Expr")]
    pub fn inst_singleton_fvar_id_set() -> lean_obj::Obj {
        singleton_fvar_id_set_lam_0_pap().into_obj()
    }

    /// The empty `FVarIdSet`/`MVarIdSet` (`Std.TreeSet`'s `.leaf`, constructor 1), the value of
    /// their `EmptyCollection` and `Inhabited` instances and those instances' `_aux_1`.
    #[lean_obj::lean_export("Lean.instInhabitedMVarIdSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instInhabitedMVarIdSet", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instInhabitedFVarIdSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instInhabitedFVarIdSet", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionMVarIdSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionMVarIdSet", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionFVarIdSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionFVarIdSet", module = "Lean.Expr")]
    pub fn empty_id_set() -> lean_obj::Obj {
        lean_obj::Obj::boxed(1)
    }
    /// The empty `FVarIdHashSet` (`Std.HashSet.empty`: size 0, 16 empty buckets), the value of
    /// its `EmptyCollection` and `Inhabited` instances and their `_aux_1`.
    #[lean_obj::lean_export("Lean.instInhabitedFVarIdHashSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instInhabitedFVarIdHashSet", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionFVarIdHashSet._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instEmptyCollectionFVarIdHashSet", module = "Lean.Expr")]
    pub fn empty_fvar_id_hash_set() -> lean_obj::Obj {
        let buckets: lean_obj::LArray<lean_obj::Obj> =
            lean_obj::LArray::from_vec(vec![lean_obj::Obj::boxed(0); 16]);
        lean_obj::Obj::new_ctor(
            0,
            [lean_obj::Nat::small(0).into_obj(), buckets.into_obj()],
            0,
        )
        .finish()
    }
}

/// Port entries of `Expr.Data`'s instances (src/Lean/Expr.lean).
pub mod data_inst_entries {
    /// `instance : Inhabited Expr.Data := inferInstanceAs (Inhabited UInt64)` (and its `_aux_1`): 0.
    #[lean_obj::lean_export("Lean.instInhabitedData_1._aux_1", module = "Lean.Expr")]
    #[lean_obj::lean_export("Lean.instInhabitedData_1", module = "Lean.Expr")]
    pub fn inst_inhabited_data() -> u64 {
        0
    }
    /// `instance : BEq Expr.Data where beq (a b : UInt64) := a == b`: `UInt64.decEq`'s closure.
    #[lean_obj::lean_export("Lean.instBEqData_1", module = "Lean.Expr")]
    pub fn inst_beq_data() -> lean_obj::Obj {
        super::inst_entries::uint64_dec_eq_closure()
    }
}

/// `updateLet!Impl e newType newVal newBody newNondep` (private, src/Lean/Expr.lean:1961): `e`
/// itself when its parts are pointer-equal to the new ones and its `nondep` flag is unchanged.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.updateLet!Impl", boxed)]
pub fn update_let_bang_impl(e: Expr, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    use lean_types::lean::expr::{ExprApi as _, ExprView};
    let same = |a: &Expr, b: &Expr| a.as_obj().ptr_eq(b.as_obj());
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep: nd,
        } => {
            if same(r#type, &t) && same(value, &v) && same(body, &b) && nd == nondep {
                e.clone()
            } else {
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
        }
        _ => expr_panic(
            "_private.Lean.Expr.0.Lean.Expr.updateLet!Impl",
            2017,
            22,
            "let expression expected",
        ),
    }
}
