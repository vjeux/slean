//! More of Lean v4.36.0's `src/Lean/Expr.lean` (Copyright Microsoft Corporation, Apache 2.0) on
//! lean-obj's safe API: literal hashing and order, the application spine helpers compiled callers
//! reach after inlining (`getAppArgsAux`, `getAppRevArgsAux`, `getAppArgsN`), `getArg!`, the
//! `ptrEq`-guarded `updateMData!`/`updateProj!` and the free/meta variable sets.

use lean_containers::name::quick_cmp;
use lean_containers::tree_set::TreeSetExt;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::lean::expr::{Expr, ExprView, FVarId, Literal, LiteralView, MVarId};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;

lean_obj::import! {
    fn uint64_of_big_nat(n: &Nat) -> u64 = "lean_uint64_of_big_nat";
    fn string_hash(s: &LString) -> u64 = "lean_string_hash";
}

/// `UInt64.ofNat n` (`hash` of a `Nat`).
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => uint64_of_big_nat(n),
    }
}

/// `Literal.hash`.
pub fn literal_hash(l: &Literal) -> u64 {
    match l.view() {
        LiteralView::NatVal { val } => nat_hash(val),
        LiteralView::StrVal { val } => string_hash(val),
    }
}

/// `Literal.lt`: numbers before strings, each in their own order.
pub fn literal_lt(a: &Literal, b: &Literal) -> bool {
    match (a.view(), b.view()) {
        (LiteralView::NatVal { .. }, LiteralView::StrVal { .. }) => true,
        (LiteralView::NatVal { val: x }, LiteralView::NatVal { val: y }) => x < y,
        (LiteralView::StrVal { val: x }, LiteralView::StrVal { val: y }) => {
            x.as_str().as_bytes() < y.as_str().as_bytes()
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
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Expr"),
                &LString::new("_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop"),
                Nat::small(1246),
                Nat::small(27),
                &LString::new("too few arguments at"),
            );
            let inst = lean_types::init::prelude::Inhabited::<LArray<Expr>>::from_obj(
                LArray::<Expr>::new().into_obj(),
            );
            return lean_calls::init::prelude::panic_core(&inst, msg);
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
    pub fn literal_hash(l: &Literal) -> u64 {
        super::literal_hash(l)
    }
    /// `Lean.Literal.lt`.
    pub fn literal_lt(a: &Literal, b: &Literal) -> bool {
        super::literal_lt(a, b)
    }
    /// `Lean.Expr.getAppArgsAux` (private).
    pub fn get_app_args_aux(e: Expr, as_: LArray<Expr>, i: Nat) -> LArray<Expr> {
        super::get_app_args_aux(e, as_, i)
    }
    /// `Lean.Expr.getAppRevArgsAux` (private).
    pub fn get_app_rev_args_aux(e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
        super::get_app_rev_args_aux(e, as_)
    }
    /// `Lean.Expr.getAppArgsN`.
    pub fn get_app_args_n(e: Expr, n: Nat) -> LArray<Expr> {
        super::get_app_args_n(e, n)
    }
    /// `Lean.Expr.getAppArgsN.loop` (private).
    pub fn get_app_args_n_loop(i: Nat, e: Expr, as_: LArray<Expr>) -> LArray<Expr> {
        super::get_app_args_n_loop(i, e, as_)
    }
    /// `Lean.FVarIdSet.insert`.
    pub fn fvar_id_set_insert(s: TreeSet<FVarId>, f: FVarId) -> TreeSet<FVarId> {
        super::fvar_id_set_insert(s, f)
    }
    /// `Lean.FVarIdSet.union`.
    pub fn fvar_id_set_union(a: TreeSet<FVarId>, b: TreeSet<FVarId>) -> TreeSet<FVarId> {
        super::fvar_id_set_union(&a, b)
    }
    /// `Lean.FVarIdSet.ofList`.
    pub fn fvar_id_set_of_list(l: &lean_types::List<FVarId>) -> TreeSet<FVarId> {
        super::fvar_id_set_of_list(l)
    }
    /// `Lean.MVarIdSet.insert`.
    pub fn mvar_id_set_insert(s: TreeSet<MVarId>, m: MVarId) -> TreeSet<MVarId> {
        super::mvar_id_set_insert(s, m)
    }
}

/// `panic! msg` at `declName line:col` of `Lean.Expr`, returning `default : Expr`.
fn expr_panic(decl: &str, line: u64, col: u64, msg: &str) -> Expr {
    let m = lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Expr"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    );
    lean_calls::init::prelude::panic_core(lean_calls::lean::expr::INST_INHABITED_EXPR.get(), m)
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
            1902,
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
            1913,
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

    /// `Lean.Expr.updateMData!Impl` (private).
    pub fn update_mdata_bang_impl(e: Expr, new_expr: Expr) -> Expr {
        super::update_mdata_bang_impl(e, new_expr)
    }
    /// `Lean.Expr.updateProj!Impl` (private).
    pub fn update_proj_bang_impl(e: Expr, new_expr: Expr) -> Expr {
        super::update_proj_bang_impl(e, new_expr)
    }
    /// `Lean.Expr.getArg!`.
    pub fn get_arg_bang(e: &Expr, i: &Nat, n: &Nat) -> Expr {
        super::get_arg_bang(e, i, n)
    }
}

/// `FVarIdSet.ofArray l` (src/Lean/Expr.lean): `Std.TreeSet.ofArray l _`, the ids inserted in order.
pub fn fvar_id_set_of_array(l: &lean_obj::LArray<FVarId>) -> TreeSet<FVarId> {
    use lean_containers::TreeSetExt as _;
    l.iter()
        .fold(TreeSet::empty(), |s, f| fvar_id_set_insert(s, f.clone()))
}

/// Port entries of the tree insertions Lean's compiler specialized for `Lean.Expr`'s id sets.
pub mod spec_entries {
    use super::*;
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;

    /// `Std.DTreeMap.Internal.Impl.insert k v t` at `MVarIdSet.insert`'s order (`MVarId`s by
    /// `Name.quickCmp` of their names).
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
