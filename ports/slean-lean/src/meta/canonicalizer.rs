//! `src/Lean/Meta/Canonicalizer.lean` (Lean v4.36.0; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0) on Lean's terms, for compiled code
//! that calls it by name: slean's one `canon` is `slean_meta_arena::canonicalizer`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::form::MetaObjects;
use crate::meta::imports::MetaResult;
use lean_obj::monad::LeanRef;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::canonicalizer::State;
use lean_types::monad::MetaCanonM;
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::canonicalizer;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::{Key as _, KeyOps};

type R<T> = MetaResult<T>;

/// `ExprVisited`'s unsafe `BEq`/`Hashable`: the expression's address.
struct PtrOps;

impl KeyOps for PtrOps {
    fn hash(&self, k: &Obj) -> u64 {
        k.addr() as u64
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

/// `UInt64` keys (boxed in a polymorphic map): `hash n = n`, equality by value.
struct U64Ops;

fn unbox_u64(o: &Obj) -> u64 {
    lean_types::Boxed::<u64>::cast_ref(o).get()
}

impl KeyOps for U64Ops {
    fn hash(&self, k: &Obj) -> u64 {
        unbox_u64(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        unbox_u64(a) == unbox_u64(b)
    }
}

fn boxed_u64(v: u64) -> Obj {
    lean_types::Boxed::new(v).into_obj()
}

/// The state, in the reference where Lean's code has it.
struct InPlace(LeanRef<State>);

impl InPlace {
    /// `f` of the state's two maps, which are changed in place where nobody else holds them.
    fn update(&self, f: impl FnOnce(Obj, Obj) -> (Obj, Obj)) {
        self.0.modify(|s| {
            let mut o = s.into_obj();
            let (cache, seen) = match o.make_mut() {
                Some(mut c) => (c.take(0), c.take(1)),
                None => {
                    let s = State::from_obj(o);
                    (
                        s.cache().clone().into_obj(),
                        s.key_to_exprs().clone().into_obj(),
                    )
                }
            };
            let (cache, seen) = f(cache, seen);
            State::mk(Value::from_obj(cache), Value::from_obj(seen))
        });
    }
}

impl<'a> canonicalizer::State<MetaObjects<'a, '_, '_>> for InPlace {
    fn key(&self, e: Term<'a>) -> Option<u64> {
        let s = self.0.get();
        let k = raw::find_entry(&PtrOps, s.cache().as_obj(), e.0.as_obj());
        k.map(|(_, k)| unbox_u64(k))
    }

    fn keep_key(&mut self, e: Term<'a>, k: u64) {
        self.update(|cache, seen| {
            let e = e.0.clone().into_obj();
            let cache = raw::insert(&PtrOps, cache, e, boxed_u64(k), true);
            (cache, seen)
        });
    }

    fn seen(&self, m: &mut MetaObjects<'a, '_, '_>, k: u64) -> Vec<Term<'a>> {
        let s = self.0.get();
        let seen = raw::find_entry(&U64Ops, s.key_to_exprs().as_obj(), &boxed_u64(k));
        let seen = seen.map(|(_, l)| List::<Expr>::cast_ref(l).iter());
        seen.into_iter()
            .flatten()
            .map(|e| m.keep(e.clone()))
            .collect()
    }

    fn add(&mut self, k: u64, e: Term<'a>) {
        self.update(|cache, seen| {
            let l = raw::find_entry(&U64Ops, &seen, &boxed_u64(k));
            let l = l.map_or_else(List::nil, |(_, l)| List::cast_ref(l).clone());
            let l = List::cons(e.0.clone(), l).into_obj();
            let seen = raw::insert(&U64Ops, seen, boxed_u64(k), l, true);
            (cache, seen)
        });
    }

    fn hash(_: &MetaObjects<'a, '_, '_>, e: Term<'a>) -> u64 {
        e.0.hash()
    }

    fn hash_name(_: &MetaObjects<'a, '_, '_>, c: &'a Name) -> u64 {
        c.key_hash()
    }

    fn hash_index(i: &'a Nat) -> u64 {
        i.low_u64()
    }
}

/// `canon e`.
pub fn canon(m: &mut MetaCanonM<'_>, e: &Expr) -> R<Expr> {
    let t = crate::meta::arena::to_arena_transparency(TransparencyMode::from_repr(m.val()));
    let mut s = InPlace(m.inner().state_ref());
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m.inner_mut().inner_mut());
    canonicalizer::canon(&mut m, &mut s, Term(e), t).map(|e| e.0.clone())
}

// The compiled entries.

/// `CanonM.run' x transparency s`: `x transparency` run over a fresh `IO.Ref` holding `s`
/// (`StateRefT'.run'`), the state dropped.
pub fn canon_m_run_prime(
    m: &mut crate::meta::basic::MetaM<'_>,
    x: Obj,
    transparency: u8,
    s: Obj,
) -> R<Obj> {
    let r: lean_types::init::system::st::Ref<Obj, Obj> =
        lean_types::externs::init::system::st::prim_mk_ref(s);
    lean_obj::closure::Closure::from_obj(x)
        .into_call(m, vec![Obj::boxed(transparency as usize), r.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}
pub mod exports {

    /// `instance : Inhabited State where default := {}`: the one-field class is the empty state
    /// (both maps `∅`: `Std.HashMap.Raw.empty`, the key type immaterial for an empty map).
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instInhabitedState",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_inhabited_state() -> State {
        use slean_rt::containers::HashMapExt as _;
        let empty = || {
            lean_obj::Value::into_obj(lean_types::lean_std::data::hash_map::basic::HashMap::<
                lean_types::init::prelude::Name,
                lean_obj::Obj,
            >::empty())
        };
        State::mk(
            lean_obj::Value::from_obj(empty()),
            lean_obj::Value::from_obj(empty()),
        )
    }

    /// `unsafe instance : BEq ExprVisited`'s `beq` (`instBEqExprVisited._lam_0`):
    /// `ptrAddrUnsafe a == ptrAddrUnsafe b` (`ExprVisited` is unboxed to its expression).
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.instBEqExprVisited._lam_0", boxed, slot)]
    pub fn expr_visited_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
        (a.addr() == b.addr()) as u8
    }

    /// `unsafe instance : Hashable ExprVisited`'s `hash` (`instHashableExprVisited._lam_0`):
    /// `USize.toUInt64 (ptrAddrUnsafe a)`.
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.instHashableExprVisited._lam_0", boxed, slot)]
    pub fn expr_visited_hash(a: &lean_obj::Obj) -> u64 {
        a.addr() as u64
    }

    lean_obj::import! {
        // The instances' functions (Rust exports once switched on), as the instances' closures.
        pap fn expr_visited_beq_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0___boxed" / 2;
        pap fn expr_visited_hash_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0___boxed" / 1;
    }

    /// `instBEqExprVisited`: `⟨beq⟩`.
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instBEqExprVisited",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_beq_expr_visited() -> lean_obj::Obj {
        lean_obj::Value::into_obj(expr_visited_beq_pap())
    }

    /// `instHashableExprVisited`: `⟨hash⟩`.
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instHashableExprVisited",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_hashable_expr_visited() -> lean_obj::Obj {
        lean_obj::Value::into_obj(expr_visited_hash_pap())
    }

    /// `CanonM.run' x transparency s`.
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.CanonM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed, repr(x2 = u8))]
    pub fn canon_m_run_prime(
        m: &mut crate::meta::basic::MetaM<'_>,
        x: Obj,
        transparency: TransparencyMode,
        s: State,
    ) -> R<Obj> {
        super::canon_m_run_prime(m, x, transparency as u8, s.into_obj())
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.canon", boxed)]
    pub fn canon(m: &mut MetaCanonM<'_>, e: Expr) -> R<Expr> {
        super::canon(m, &e)
    }
}

/// `mkKey._boxed_const_1` (v4.33.1, Lean/Meta/Canonicalizer.lean): `1723`, `Name.anonymous`'s
/// hash (the key of a constant named `.anonymous`), boxed. v4.33.1 computes it with
/// `UInt64.ofNatLT 1723` (`mkKey._closed_2`), so it is a computed constant of the module's
/// initializer.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey._boxed_const_1",
    module = "Lean.Meta.Canonicalizer"
)]
pub fn mk_key_boxed_const_1() -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<u64>::new(1723))
}
