//! Port of Lake's `Lake.Util.RBArray` (`src/lake/Lake/Util/RBArray.lean`): an `Array` of values
//! with a `Std.TreeMap` index of their keys (a map that keeps insertion order).
//!
//! Layout: `RBArray.mk toTreeMap toArray`. The key order is the `cmp` closure (`α → α →
//! Ordering`, the boxed constructor index). The folds over the values call Init's compiled
//! array loops, with the `Monad` instance the caller passes (or `Id`'s for the pure ones).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use slean_rt::containers::tree_map::raw as tree;
use std::cmp::Ordering;

/// The `cmp` closure as a Rust comparison.
fn order(cmp: &Obj) -> impl Fn(&Obj, &Obj) -> Ordering + '_ {
    move |a, b| match Closure::cast_ref(cmp).apply2(a.clone(), b.clone()).unbox() {
        Some(0) => Ordering::Less,
        Some(1) => Ordering::Equal,
        _ => Ordering::Greater,
    }
}

fn mk(map: Obj, arr: Obj) -> Obj {
    Obj::new_ctor(0, [map, arr], 0).finish()
}

fn tree_map(a: &Obj) -> &Obj {
    a.ctor().expect("an RBArray").field(0)
}

fn values(a: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(a.ctor().expect("an RBArray").field(1))
}

fn size_nat(a: &LArray<Obj>) -> Nat {
    Nat::from_u64(a.len() as u64)
}

lean_obj::import! {
    pap fn for_in_step_pap(f: Obj) -> Closure = "l_Lake_RBArray_forIn___redArg___lam__0" / 4;
    pap fn inst_for_in_step_pap(f: Obj) -> Closure = "l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__0" / 4;
    pap fn inst_for_in_pap(inst: Obj) -> Closure = "l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__1" / 5;
}

// ----- Construction and lookup

/// `Lake.RBArray.empty`: `⟨.empty, .empty⟩`.
#[lean_obj::lean_export("Lake.RBArray.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_cmp: &Obj) -> Obj {
    mk(tree::empty(), LArray::<Obj>::new().into_obj())
}

/// `Lake.RBArray.instEmptyCollection` (private): `⟨empty⟩`.
#[lean_obj::lean_export("_private.Lake.Util.RBArray.0.Lake.RBArray.instEmptyCollection", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_empty_collection(cmp: &Obj) -> lean_types::init::core::EmptyCollection<Obj> {
    lean_types::init::core::EmptyCollection::from_obj(empty(cmp))
}

/// `Lake.RBArray.mkEmpty size`: `⟨.empty, .mkEmpty size⟩`.
#[lean_obj::lean_export("Lake.RBArray.mkEmpty", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn mk_empty(_cmp: &Obj, size: &Nat) -> Obj {
    // the capacity is not observable
    let _ = size;
    mk(tree::empty(), LArray::<Obj>::new().into_obj())
}

/// `Lake.RBArray.isEmpty self` (new in v4.37): whether it holds no values (`self.toArray.isEmpty`).
#[lean_obj::lean_export("Lake.RBArray.isEmpty", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn is_empty(_cmp: &Obj, self_: &Obj) -> bool {
    values(self_).is_empty()
}

/// `Lake.RBArray.find? self a`: the index's value of `a`.
#[lean_obj::lean_export("Lake.RBArray.find?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_q(cmp: Obj, self_: Obj, a: Obj) -> lean_types::Option<Obj> {
    let o = match tree::get_entry(&order(&cmp), tree_map(&self_), &a) {
        Some((_, v)) => Obj::new_ctor(1, [v.clone()], 0).finish(),
        None => Obj::boxed(0),
    };
    lean_types::Option::from_obj(o)
}

/// `Lake.RBArray.contains self a`.
#[lean_obj::lean_export("Lake.RBArray.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
pub fn contains(cmp: Obj, self_: Obj, a: Obj) -> bool {
    tree::get_entry(&order(&cmp), tree_map(&self_), &a).is_some()
}

/// `Lake.RBArray.insert self a b`: `self` if `a` is indexed, else `b` indexed by `a` and
/// appended.
#[lean_obj::lean_export("Lake.RBArray.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn insert(cmp: Obj, self_: Obj, a: Obj, b: Obj) -> Obj {
    let ord = order(&cmp);
    if tree::get_entry(&ord, tree_map(&self_), &a).is_some() {
        return self_;
    }
    let mut s = self_;
    let mut m = s.make_mut().expect("an RBArray");
    let t = m.take(0);
    let arr = LArray::<Obj>::from_obj(m.take(1));
    m.set(0, tree::insert(&ord, t, a, b.clone()));
    m.set(1, arr.push(b).into_obj());
    drop(m);
    s
}

/// `Lake.mkRBArray f vs`: the values `vs`, each indexed by `f v` (the first of equal keys
/// kept).
#[lean_obj::lean_export("Lake.mkRBArray", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn mk_rb_array(cmp: Obj, f: Obj, vs: LArray<Obj>) -> Obj {
    let mut acc = mk_empty(&cmp, &size_nat(&vs));
    for v in vs.iter() {
        let k = Closure::cast_ref(&f).apply1(v.clone());
        acc = insert(cmp.clone(), acc, k, v.clone());
    }
    acc
}

/// `Lake.mkRBArray._redArg._lam_0`: `fun m v => m.insert (f v) v`.
#[lean_obj::lean_export("Lake.mkRBArray._redArg._lam_0")]
pub fn mk_rb_array_lam_0(f: Obj, cmp: Obj, m: Obj, v: Obj) -> Obj {
    let k = Closure::from_obj(f).into_apply1(v.clone());
    insert(cmp, m, k, v)
}

// ----- Folds over the values

/// `Lake.RBArray.all f self`.
#[lean_obj::lean_export("Lake.RBArray.all", erased = [0, 1], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn all(_cmp: &Obj, f: Obj, self_: Obj) -> bool {
    values(&self_)
        .iter()
        .all(|v| Closure::cast_ref(&f).apply1(v.clone()).unbox() == Some(1))
}

/// `Lake.RBArray.all._redArg._lam_0` (the step of `all` through `any`: `false` when `f v` holds,
/// else `acc`).
#[lean_obj::lean_export("Lake.RBArray.all._redArg._lam_0", boxed)]
pub fn all_lam_0(f: Obj, acc: u8, v: Obj) -> u8 {
    if Closure::from_obj(f).into_apply1(v).unbox() == Some(1) {
        0
    } else {
        acc
    }
}

/// `Lake.RBArray.any f self`.
#[lean_obj::lean_export("Lake.RBArray.any", erased = [0, 1], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn any(_cmp: &Obj, f: Obj, self_: Obj) -> bool {
    values(&self_)
        .iter()
        .any(|v| Closure::cast_ref(&f).apply1(v.clone()).unbox() == Some(1))
}

/// `Lake.RBArray.any._redArg._lam_0`: `f v`.
#[lean_obj::lean_export("Lake.RBArray.any._redArg._lam_0", boxed)]
pub fn any_lam_0(f: Obj, v: Obj) -> u8 {
    (Closure::from_obj(f).into_apply1(v).unbox() == Some(1)) as u8
}

/// `Lake.RBArray.foldl f init self`.
#[lean_obj::lean_export("Lake.RBArray.foldl", erased = [0, 1, 2], boxed, red_arg(x4, x5, x6))]
pub fn foldl(_cmp: &Obj, f: Obj, init: Obj, self_: Obj) -> Obj {
    let g = Closure::cast_ref(&f);
    values(&self_)
        .iter()
        .fold(init, |acc, v| g.apply2(acc, v.clone()))
}

/// `Lake.RBArray.foldl._redArg._lam_0`: `f acc v` (also `foldr`'s step).
#[lean_obj::lean_export("Lake.RBArray.foldl._redArg._lam_0")]
pub fn foldl_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}

/// `Lake.RBArray.foldr f init self`.
#[lean_obj::lean_export("Lake.RBArray.foldr", erased = [0, 1, 2], boxed, red_arg(x4, x5, x6))]
pub fn foldr(_cmp: &Obj, f: Obj, init: Obj, self_: Obj) -> Obj {
    let g = Closure::cast_ref(&f);
    let vs: Vec<Obj> = values(&self_).iter().cloned().collect();
    vs.into_iter().rev().fold(init, |acc, v| g.apply2(v, acc))
}

/// `Lake.RBArray.foldlM f init self`: `self.toArray.foldlM f init` in the instance's monad.
#[lean_obj::lean_export("Lake.RBArray.foldlM", erased = [0, 1, 2, 3], boxed, red_arg(x5, x6, x7, x8))]
pub fn foldl_m(
    _cmp: &Obj,
    inst: lean_types::init::prelude::Monad<Obj>,
    f: Obj,
    init: Obj,
    self_: Obj,
) -> Obj {
    let xs = self_.ctor().expect("an RBArray").field(1).clone();
    let n = LArray::<Obj>::cast_ref(&xs).len();
    if n == 0 {
        let pure = inst
            .as_obj()
            .ctor()
            .expect("a Monad")
            .field(0)
            .ctor()
            .expect("an Applicative")
            .field(1)
            .clone();
        return Closure::from_obj(pure).into_apply2(Obj::boxed(0), init);
    }
    slean_init::core_data::init::data::array::basic::array_foldl_m_unsafe_fold(
        inst,
        f,
        LArray::<Obj>::from_obj(xs),
        0,
        n,
        init,
    )
}

/// `Lake.RBArray.foldrM f init self`: `self.toArray.foldrM f init` in the instance's monad.
#[lean_obj::lean_export("Lake.RBArray.foldrM", erased = [0, 1, 2, 3], boxed, red_arg(x5, x6, x7, x8))]
pub fn foldr_m(
    _cmp: &Obj,
    inst: lean_types::init::prelude::Monad<Obj>,
    f: Obj,
    init: Obj,
    self_: Obj,
) -> Obj {
    let xs = self_.ctor().expect("an RBArray").field(1).clone();
    let n = LArray::<Obj>::cast_ref(&xs).len();
    if n == 0 {
        let pure = inst
            .as_obj()
            .ctor()
            .expect("a Monad")
            .field(0)
            .ctor()
            .expect("an Applicative")
            .field(1)
            .clone();
        return Closure::from_obj(pure).into_apply2(Obj::boxed(0), init);
    }
    slean_init::core_data::init::data::array::basic::array_foldr_m_unsafe_fold(
        inst,
        f,
        LArray::<Obj>::from_obj(xs),
        n,
        0,
        init,
    )
}

/// `Lake.RBArray.forM f self`: `self.toArray.forM f`.
#[lean_obj::lean_export("Lake.RBArray.forM", erased = [0, 1, 2], boxed, red_arg(x4, x5, x6))]
pub fn for_m(_cmp: &Obj, inst: lean_types::init::prelude::Monad<Obj>, f: Obj, self_: Obj) -> Obj {
    let xs = LArray::<Obj>::from_obj(self_.ctor().expect("an RBArray").field(1).clone());
    let n = size_nat(&xs);
    slean_init::core_data::init::data::array::basic::array_for_m(inst, f, xs, &Nat::from_u64(0), &n)
}

/// `Lake.RBArray.forM._redArg._lam_0`: `fun _ v => f v` (`forM`'s step through `foldlM`).
#[lean_obj::lean_export("Lake.RBArray.forM._redArg._lam_0")]
pub fn for_m_lam_0(f: Obj, _acc: Obj, v: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(v)
}

/// `for x in self.toArray` with the step `f x b` (the membership proof dropped).
fn for_in_values(
    inst: lean_types::init::prelude::Monad<Obj>,
    xs: LArray<Obj>,
    init: Obj,
    step: Closure,
) -> Obj {
    slean_init::core_data::init::data::array::basic::array_for_in_prime_unsafe(
        inst,
        xs,
        init,
        step.into_obj(),
    )
}

/// `Lake.RBArray.forIn self init f`: `ForIn.forIn self.toArray init f`.
#[lean_obj::lean_export("Lake.RBArray.forIn", erased = [0, 1, 2, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn for_in(
    _cmp: &Obj,
    inst: lean_types::init::prelude::Monad<Obj>,
    self_: Obj,
    init: Obj,
    f: Obj,
) -> Obj {
    let xs = LArray::<Obj>::from_obj(self_.ctor().expect("an RBArray").field(1).clone());
    for_in_values(inst, xs, init, for_in_step_pap(f))
}

/// `Lake.RBArray.forIn._redArg._lam_0`: `fun a _ b => f a b`.
#[lean_obj::lean_export("Lake.RBArray.forIn._redArg._lam_0", erased = [2])]
pub fn for_in_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}

/// `Lake.RBArray.instForInOfMonad` (private): `⟨RBArray.forIn⟩`.
#[lean_obj::lean_export("_private.Lake.Util.RBArray.0.Lake.RBArray.instForInOfMonad", erased = [0, 1, 2], boxed, red_arg(x4))]
pub fn inst_for_in_of_monad(
    _cmp: &Obj,
    inst: lean_types::init::prelude::Monad<Obj>,
) -> lean_types::init::core::ForIn<Obj, Obj> {
    lean_types::init::core::ForIn::from_obj(inst_for_in_pap(inst.into_obj()).into_obj())
}

/// `Lake.RBArray.instForInOfMonad._redArg._lam_1`: `RBArray.forIn`.
#[lean_obj::lean_export("_private.Lake.Util.RBArray.0.Lake.RBArray.instForInOfMonad._redArg._lam_1", erased = [1])]
pub fn inst_for_in_of_monad_lam_1(inst: Obj, self_: Obj, init: Obj, f: Obj) -> Obj {
    let xs = LArray::<Obj>::from_obj(self_.ctor().expect("an RBArray").field(1).clone());
    for_in_values(
        lean_types::init::prelude::Monad::from_obj(inst),
        xs,
        init,
        inst_for_in_step_pap(f),
    )
}

/// `Lake.RBArray.instForInOfMonad._redArg._lam_0`: `fun a _ b => f a b`.
#[lean_obj::lean_export("_private.Lake.Util.RBArray.0.Lake.RBArray.instForInOfMonad._redArg._lam_0", erased = [2])]
pub fn inst_for_in_of_monad_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}
