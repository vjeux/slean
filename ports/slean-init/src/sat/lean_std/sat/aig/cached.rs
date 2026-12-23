//! Std/Sat/AIG/Cached.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec
//! 028): the AIG's hash-consing builders, on Lean's own AIG. The rules are slean-sat's ([`AigOps`]); here is
//! where a node is looked up and added: the AIG's cache (a `HashMap (Decl α) Nat`, kept in Lean's
//! own layout, so compiled code reads the same map) and its array of declarations.
//!
//! [`Builder`] holds an AIG's two fields while a batch of builders runs (CachedGates.lean's and
//! If.lean's composites build several gates in a row), the AIG object taken apart so that an
//! exclusive AIG's arrays and map are updated in place, as Lean's compiled code does.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    self as lean, AIG, AIGApi, BinaryInput, BinaryInputApi, Decl, DeclApi, DeclView, Entrypoint,
    EntrypointApi, Ref, RefApi,
};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;
use slean_sat::aig::{AigOps, Fanin, Node, Nodes};

/// `Hashable (Decl α)` and `instBEqOfDecidableEq` over `DecidableEq (Decl α)`, from `α`'s
/// instances: the cache map's key operations.
struct DeclKeys<'a> {
    hash: &'a Obj,
    deq: &'a Obj,
}

impl KeyOps for DeclKeys<'_> {
    fn hash(&self, k: &Obj) -> u64 {
        lean_types::derive_hand::aig_decl_hash_by_inst(
            Hashable::cast_ref(self.hash),
            Decl::cast_ref(k),
        )
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        lean_types::derive_hand::aig_decl_dec_eq_by_inst(
            self.deq,
            Decl::cast_ref(a),
            Decl::cast_ref(b),
        )
    }
}

/// `Ref`: a reference into an AIG. (Its node is one of the AIG's, by Lean's proof `hgate`.)
pub(crate) fn of_ref<T: Value>(r: &Ref<T>) -> Fanin {
    let gate = r.gate().to_u64();
    Fanin::new(
        gate.expect("an AIG reference is an array index"),
        r.invert(),
    )
}

pub(crate) fn to_ref<T: Value>(r: Fanin) -> Ref<T> {
    Ref::mk(Nat::from_u64(r.gate()), r.invert())
}

/// `Fanin`, which is its number, the same as slean-sat's.
pub(crate) fn of_fanin(f: &lean::Fanin) -> Fanin {
    let val = f.view().to_u64();
    Fanin(val.expect("an AIG fanin is an array index"))
}

pub(crate) fn to_fanin(f: Fanin) -> lean::Fanin {
    lean::Fanin::from_obj(Nat::from_u64(f.0).into_obj())
}

/// `aig.decls`, to be read. An atom's number is its node's.
pub(crate) struct Decls<'a>(pub &'a LArray<Decl<Obj>>);

impl Nodes for Decls<'_> {
    fn node(&self, i: u64) -> Node {
        let decl = self.0.get(i as usize);
        match decl.expect("an AIG node index is in the AIG").view() {
            DeclView::False => Node::False,
            DeclView::Atom { .. } => Node::Atom(i),
            DeclView::Gate { l, r } => Node::Gate(of_fanin(l), of_fanin(r)),
            DeclView::_Phantom(never, _) => match never {},
        }
    }

    fn size(&self) -> usize {
        self.0.len()
    }
}

/// An AIG taken apart for a batch of cached builders.
pub(crate) struct Builder<'a> {
    keys: DeclKeys<'a>,
    /// `decls : Array (Decl α)`.
    decls: Obj,
    /// `cache : Cache α decls`, Lean's `HashMap (Decl α) Nat`.
    cache: Obj,
}

impl<'a> Builder<'a> {
    pub fn new(hash: &'a Hashable<Obj>, deq: &'a Obj, aig: AIG<Obj>) -> Builder<'a> {
        let mut aig = aig.into_obj();
        let (decls, cache) = {
            let mut m = aig.make_mut().expect("an AIG is a structure");
            (m.take(0), m.take(1))
        };
        Builder {
            keys: DeclKeys {
                hash: hash.as_obj(),
                deq,
            },
            decls,
            cache,
        }
    }

    pub fn finish(self) -> AIG<Obj> {
        AIG::mk(LArray::from_obj(self.decls), self.cache)
    }

    fn decls(&self) -> Decls<'_> {
        Decls(LArray::cast_ref(&self.decls))
    }

    /// `cache.get? decl`'s index.
    fn lookup(&self, decl: &Decl<Obj>) -> Option<u64> {
        raw::find_entry(&self.keys, &self.cache, decl.as_obj()).map(|(_, idx)| {
            Nat::cast_ref(idx)
                .to_u64()
                .expect("a cached index is an array index")
        })
    }

    /// `cache.insert decls decl` then `decls.push decl`: the new node's index.
    fn add(&mut self, decl: Decl<Obj>) -> u64 {
        let g = self.size() as u64;
        let cache = std::mem::replace(&mut self.cache, Obj::boxed(0));
        self.cache = raw::insert(
            &self.keys,
            cache,
            decl.clone().into_obj(),
            Nat::from_u64(g).into_obj(),
            true,
        );
        let decls = std::mem::replace(&mut self.decls, Obj::boxed(0));
        self.decls = LArray::<Decl<Obj>>::from_obj(decls).push(decl).into_obj();
        g
    }
}

impl Nodes for Builder<'_> {
    fn node(&self, i: u64) -> Node {
        self.decls().node(i)
    }

    fn size(&self) -> usize {
        self.decls().size()
    }
}

impl AigOps for Builder<'_> {
    type Atom = Obj;

    fn mk_atom(&mut self, n: Obj) -> Fanin {
        let decl = Decl::atom(n);
        let hit = self.lookup(&decl);
        Fanin::new(hit.unwrap_or_else(|| self.add(decl)), false)
    }

    fn find_gate(&self, lhs: Fanin, rhs: Fanin) -> Option<u64> {
        self.lookup(&Decl::gate(to_fanin(lhs), to_fanin(rhs)))
    }

    fn add_gate(&mut self, lhs: Fanin, rhs: Fanin) -> u64 {
        self.add(Decl::gate(to_fanin(lhs), to_fanin(rhs)))
    }
}

/// `f`, a builder of `AIG.mk*Cached`'s, on `aig`: the AIG with what it added, and the reference it gives.
pub(crate) fn build(
    inst1: &Hashable<Obj>,
    inst2: &Obj,
    aig: AIG<Obj>,
    f: impl FnOnce(&mut Builder<'_>) -> Fanin,
) -> Entrypoint<Obj> {
    let mut b = Builder::new(inst1, inst2, aig);
    let r = f(&mut b);
    Entrypoint::mk(b.finish(), to_ref(r))
}

/// `BinaryInput`'s two references.
pub(crate) fn binary(input: &BinaryInput<Obj>) -> (Fanin, Fanin) {
    (of_ref(input.lhs()), of_ref(input.rhs()))
}

/// `mkAtomCached aig n`: the atom `n`'s node, added unless the cache has it.
#[lean_obj::lean_export("Std.Sat.AIG.mkAtomCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_atom_cached(inst1: Hashable<Obj>, inst2: Obj, aig: AIG<Obj>, n: Obj) -> Entrypoint<Obj> {
    build(&inst1, &inst2, aig, |b| b.mk_atom(n))
}

/// `mkConstCached aig val`.
#[lean_obj::lean_export("Std.Sat.AIG.mkConstCached", erased = [0], boxed, red_arg(x4), red_arg_boxed)]
pub fn mk_const_cached(
    _inst1: &Hashable<Obj>,
    _inst2: &Obj,
    _aig: &AIG<Obj>,
    val: bool,
) -> Ref<Obj> {
    to_ref(Fanin::constant(val))
}

/// `mkGateCached aig input`: an and gate of the two references (in node order).
#[lean_obj::lean_export("Std.Sat.AIG.mkGateCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_gate_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_gate(l, r))
}

/// `mkGateCached.go aig input`: the and gate of the references in the order given.
#[lean_obj::lean_export("Std.Sat.AIG.mkGateCached.go", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn go(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_gate_go(l, r))
}
