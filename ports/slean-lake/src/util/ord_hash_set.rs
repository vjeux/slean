//! Port of Lake's `Lake.Util.OrdHashSet` (`src/lake/Lake/Util/OrdHashSet.lean`): a `Std.HashSet`
//! that also keeps its elements in insertion order.
//!
//! Layout: `OrdHashSet.mk toHashSet toArray`; a `HashSet α` is its `HashMap α Unit`. The keys
//! hash and compare through the `BEq` and `Hashable` instances the caller passes (each a
//! one-field structure, compiled as its function). The folds over the elements call Init's
//! compiled array loops, with the `Monad` instance the caller passes.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Monad};
use slean_rt::containers::hash_map::raw as hmap;
use slean_rt::containers::key::Instances;

fn mk(set: Obj, arr: Obj) -> Obj {
    Obj::new_ctor(0, [set, arr], 0).finish()
}

fn elems(s: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(s.ctor().expect("an OrdHashSet").field(1))
}

lean_obj::import! {
    pap fn coe_hash_set_pap() -> Closure = "l_Lake_OrdHashSet_instCoeHashSet___redArg___lam__0___boxed" / 1;
    pap fn append_pap(erased: Obj, hash: Obj, beq: Obj) -> Closure = "l_Lake_OrdHashSet_append" / 5;
    pap fn append_array_pap(erased: Obj, hash: Obj, beq: Obj) -> Closure = "l_Lake_OrdHashSet_appendArray" / 5;
    pap fn inst_for_in_step_pap(f: Obj) -> Closure = "l_Lake_OrdHashSet_instForInOfMonad___redArg___lam__0" / 4;
    pap fn for_in_step_pap(f: Obj) -> Closure = "l_Lake_OrdHashSet_forIn___redArg___lam__0" / 4;
    pap fn inst_for_in_pap(inst: Obj) -> Closure = "l_Lake_OrdHashSet_instForInOfMonad___redArg___lam__1" / 5;
}

// ----- Construction

/// `Lake.OrdHashSet.empty`: `⟨∅, .empty⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.empty", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_hash: &Hashable<Obj>, _beq: &BEq<Obj>) -> Obj {
    mk(hmap::empty(8), LArray::<Obj>::new().into_obj())
}

/// `Lake.OrdHashSet.instEmptyCollection`: `⟨empty⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.instEmptyCollection", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_empty_collection(
    hash: &Hashable<Obj>,
    beq: &BEq<Obj>,
) -> lean_types::init::core::EmptyCollection<Obj> {
    lean_types::init::core::EmptyCollection::from_obj(empty(hash, beq))
}

/// `Lake.OrdHashSet.mkEmpty size`: `⟨∅, .mkEmpty size⟩` (the capacity is not observable).
#[lean_obj::lean_export("Lake.OrdHashSet.mkEmpty", erased = [0], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn mk_empty(hash: &Hashable<Obj>, beq: &BEq<Obj>, _size: &Nat) -> Obj {
    empty(hash, beq)
}

/// `Lake.OrdHashSet.instCoeHashSet`: `⟨toHashSet⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.instCoeHashSet", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_coe_hash_set(_hash: &Hashable<Obj>, _beq: &BEq<Obj>) -> Obj {
    coe_hash_set_pap().into_obj()
}

/// `Lake.OrdHashSet.instCoeHashSet._redArg._lam_0`: `OrdHashSet.toHashSet`.
#[lean_obj::lean_export("Lake.OrdHashSet.instCoeHashSet._redArg._lam_0", boxed)]
pub fn inst_coe_hash_set_lam_0(s: &Obj) -> Obj {
    s.ctor().expect("an OrdHashSet").field(0).clone()
}

/// `Lake.OrdHashSet.insert self a`: `self` if it contains `a`, else `a` added and appended.
#[lean_obj::lean_export("Lake.OrdHashSet.insert", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn insert(hash: Hashable<Obj>, beq: BEq<Obj>, self_: Obj, a: Obj) -> Obj {
    let ops = Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    };
    let set = self_.ctor().expect("an OrdHashSet").field(0);
    if hmap::find_entry(&ops, set, &a).is_some() {
        return self_;
    }
    let mut s = self_;
    let mut m = s.make_mut().expect("an OrdHashSet");
    let set = m.take(0);
    let arr = LArray::<Obj>::from_obj(m.take(1));
    m.set(0, hmap::insert(&ops, set, a.clone(), Obj::boxed(0), false));
    m.set(1, arr.push(a).into_obj());
    drop(m);
    s
}

/// `Lake.OrdHashSet.appendArray self arr`: each element of `arr` inserted in order.
#[lean_obj::lean_export("Lake.OrdHashSet.appendArray", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn append_array(hash: Hashable<Obj>, beq: BEq<Obj>, self_: Obj, arr: LArray<Obj>) -> Obj {
    arr.iter().fold(self_, |s, a| {
        insert(hash.clone(), beq.clone(), s, a.clone())
    })
}

/// `Lake.OrdHashSet.appendArray._redArg._lam_0`: `(·.insert ·)`.
#[lean_obj::lean_export("Lake.OrdHashSet.appendArray._redArg._lam_0")]
pub fn append_array_lam_0(hash: Obj, beq: Obj, s: Obj, a: Obj) -> Obj {
    insert(Hashable::from_obj(hash), BEq::from_obj(beq), s, a)
}

/// `Lake.OrdHashSet.instHAppendArray`: `⟨appendArray⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.instHAppendArray", erased = [0], red_arg(x1, x2))]
pub fn inst_h_append_array(hash: Hashable<Obj>, beq: BEq<Obj>) -> Obj {
    append_array_pap(Obj::boxed(0), hash.into_obj(), beq.into_obj()).into_obj()
}

/// `Lake.OrdHashSet.append self other`: `self.appendArray other.toArray`.
#[lean_obj::lean_export("Lake.OrdHashSet.append", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn append(hash: Hashable<Obj>, beq: BEq<Obj>, self_: Obj, other: Obj) -> Obj {
    let arr = elems(&other).clone();
    append_array(hash, beq, self_, arr)
}

/// `Lake.OrdHashSet.instAppend`: `⟨OrdHashSet.append⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.instAppend", erased = [0], red_arg(x1, x2))]
pub fn inst_append(hash: Hashable<Obj>, beq: BEq<Obj>) -> Obj {
    append_pap(Obj::boxed(0), hash.into_obj(), beq.into_obj()).into_obj()
}

/// `Lake.OrdHashSet.ofArray arr`: `mkEmpty arr.size |>.appendArray arr`.
#[lean_obj::lean_export("Lake.OrdHashSet.ofArray", erased = [0], red_arg(x1, x2, x3))]
pub fn of_array(hash: Hashable<Obj>, beq: BEq<Obj>, arr: LArray<Obj>) -> Obj {
    let e = empty(&hash, &beq);
    append_array(hash, beq, e, arr)
}

// ----- Folds over the elements

/// `Lake.OrdHashSet.all f self`.
#[lean_obj::lean_export("Lake.OrdHashSet.all", erased = [0], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn all(_hash: &Hashable<Obj>, _beq: &BEq<Obj>, f: Obj, self_: Obj) -> bool {
    elems(&self_)
        .iter()
        .all(|v| Closure::cast_ref(&f).apply1(v.clone()).unbox() == Some(1))
}

/// `Lake.OrdHashSet.all._redArg._lam_0` (the step of `all` through `any`: `false` when `f v`
/// holds, else `acc`).
#[lean_obj::lean_export("Lake.OrdHashSet.all._redArg._lam_0", boxed)]
pub fn all_lam_0(f: Obj, acc: u8, v: Obj) -> u8 {
    if Closure::from_obj(f).into_apply1(v).unbox() == Some(1) {
        0
    } else {
        acc
    }
}

/// `Lake.OrdHashSet.any f self`.
#[lean_obj::lean_export("Lake.OrdHashSet.any", erased = [0], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn any(_hash: &Hashable<Obj>, _beq: &BEq<Obj>, f: Obj, self_: Obj) -> bool {
    elems(&self_)
        .iter()
        .any(|v| Closure::cast_ref(&f).apply1(v.clone()).unbox() == Some(1))
}

/// `Lake.OrdHashSet.any._redArg._lam_0`: `f v`.
#[lean_obj::lean_export("Lake.OrdHashSet.any._redArg._lam_0", boxed)]
pub fn any_lam_0(f: Obj, v: Obj) -> u8 {
    (Closure::from_obj(f).into_apply1(v).unbox() == Some(1)) as u8
}

/// `Lake.OrdHashSet.foldl f init self`.
#[lean_obj::lean_export("Lake.OrdHashSet.foldl", erased = [0, 3], boxed, red_arg(x4, x5, x6))]
pub fn foldl(_hash: &Hashable<Obj>, _beq: &BEq<Obj>, f: Obj, init: Obj, self_: Obj) -> Obj {
    let g = Closure::cast_ref(&f);
    elems(&self_)
        .iter()
        .fold(init, |acc, v| g.apply2(acc, v.clone()))
}

/// `Lake.OrdHashSet.foldl._redArg._lam_0`: `f acc v` (also `foldr`'s step).
#[lean_obj::lean_export("Lake.OrdHashSet.foldl._redArg._lam_0")]
pub fn foldl_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}

/// `Lake.OrdHashSet.foldr f init self`.
#[lean_obj::lean_export("Lake.OrdHashSet.foldr", erased = [0, 3], boxed, red_arg(x4, x5, x6))]
pub fn foldr(_hash: &Hashable<Obj>, _beq: &BEq<Obj>, f: Obj, init: Obj, self_: Obj) -> Obj {
    let g = Closure::cast_ref(&f);
    let vs: Vec<Obj> = elems(&self_).iter().cloned().collect();
    vs.into_iter().rev().fold(init, |acc, v| g.apply2(v, acc))
}

/// `pure init` in the instance's monad.
fn pure_in(inst: &Monad<Obj>, init: Obj) -> Obj {
    let applicative = inst.as_obj().ctor().expect("a Monad").field(0);
    let pure = applicative.ctor().expect("an Applicative").field(1);
    Closure::cast_ref(pure).apply2(Obj::boxed(0), init)
}

/// `Lake.OrdHashSet.foldlM f init self`: `self.toArray.foldlM f init`.
#[lean_obj::lean_export("Lake.OrdHashSet.foldlM", erased = [0, 3, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn foldl_m(
    _hash: &Hashable<Obj>,
    _beq: &BEq<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    self_: Obj,
) -> Obj {
    let xs = elems(&self_).clone();
    let n = xs.len();
    if n == 0 {
        return pure_in(&inst, init);
    }
    slean_init::core_data::init::data::array::basic::array_foldl_m_unsafe_fold(
        inst, f, xs, 0, n, init,
    )
}

/// `Lake.OrdHashSet.foldrM f init self`: `self.toArray.foldrM f init`.
#[lean_obj::lean_export("Lake.OrdHashSet.foldrM", erased = [0, 3, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn foldr_m(
    _hash: &Hashable<Obj>,
    _beq: &BEq<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    self_: Obj,
) -> Obj {
    let xs = elems(&self_).clone();
    let n = xs.len();
    if n == 0 {
        return pure_in(&inst, init);
    }
    slean_init::core_data::init::data::array::basic::array_foldr_m_unsafe_fold(
        inst, f, xs, n, 0, init,
    )
}

/// `Lake.OrdHashSet.forM f self`: `self.toArray.forM f`.
#[lean_obj::lean_export("Lake.OrdHashSet.forM", erased = [0, 3], boxed, red_arg(x4, x5, x6))]
pub fn for_m(_hash: &Hashable<Obj>, _beq: &BEq<Obj>, inst: Monad<Obj>, f: Obj, self_: Obj) -> Obj {
    let xs = elems(&self_).clone();
    let n = Nat::from_u64(xs.len() as u64);
    slean_init::core_data::init::data::array::basic::array_for_m(inst, f, xs, &Nat::from_u64(0), &n)
}

/// `Lake.OrdHashSet.forM._redArg._lam_0`: `fun _ v => f v`.
#[lean_obj::lean_export("Lake.OrdHashSet.forM._redArg._lam_0")]
pub fn for_m_lam_0(f: Obj, _acc: Obj, v: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(v)
}

/// `Lake.OrdHashSet.forIn self init f`: `ForIn.forIn self.toArray init f`.
#[lean_obj::lean_export("Lake.OrdHashSet.forIn", erased = [0, 3, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn for_in(
    _hash: &Hashable<Obj>,
    _beq: &BEq<Obj>,
    inst: Monad<Obj>,
    self_: Obj,
    init: Obj,
    f: Obj,
) -> Obj {
    let xs = elems(&self_).clone();
    let step = for_in_step_pap(f).into_obj();
    slean_init::core_data::init::data::array::basic::array_for_in_prime_unsafe(inst, xs, init, step)
}

/// `Lake.OrdHashSet.forIn._redArg._lam_0`: `fun a _ b => f a b`.
#[lean_obj::lean_export("Lake.OrdHashSet.forIn._redArg._lam_0", erased = [2])]
pub fn for_in_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}

/// `Lake.OrdHashSet.instForInOfMonad`: `⟨OrdHashSet.forIn⟩`.
#[lean_obj::lean_export("Lake.OrdHashSet.instForInOfMonad", erased = [0, 3], boxed, red_arg(x4))]
pub fn inst_for_in_of_monad(
    _hash: &Hashable<Obj>,
    _beq: &BEq<Obj>,
    inst: Monad<Obj>,
) -> lean_types::init::core::ForIn<Obj, Obj> {
    lean_types::init::core::ForIn::from_obj(inst_for_in_pap(inst.into_obj()).into_obj())
}

/// `Lake.OrdHashSet.instForInOfMonad._redArg._lam_1`: `OrdHashSet.forIn`.
#[lean_obj::lean_export("Lake.OrdHashSet.instForInOfMonad._redArg._lam_1", erased = [1])]
pub fn inst_for_in_of_monad_lam_1(inst: Obj, self_: Obj, init: Obj, f: Obj) -> Obj {
    let xs = elems(&self_).clone();
    let step = inst_for_in_step_pap(f).into_obj();
    slean_init::core_data::init::data::array::basic::array_for_in_prime_unsafe(
        Monad::from_obj(inst),
        xs,
        init,
        step,
    )
}

/// `Lake.OrdHashSet.instForInOfMonad._redArg._lam_0`: `fun a _ b => f a b`.
#[lean_obj::lean_export("Lake.OrdHashSet.instForInOfMonad._redArg._lam_0", erased = [2])]
pub fn inst_for_in_of_monad_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}
