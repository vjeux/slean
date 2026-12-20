//! Std/Sat/AIG/Cached.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec
//! 028): the AIG's hash-consing builders. A node is looked up in the AIG's cache (a
//! `HashMap (Decl α) Nat`, kept in Lean's own layout through lean-containers so compiled code
//! reads the same map) before it is added; `mkGateCached` folds constant and duplicate inputs
//! after that lookup, as Lean's one-level subset of Brummayer and Biere's table does.
//!
//! [`Builder`] holds an AIG's two fields while a batch of builders runs (CachedGates.lean's and
//! If.lean's composites build several gates in a row), the AIG object taken apart so that an
//! exclusive AIG's arrays and map are updated in place, as Lean's compiled code does.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::internal::sat::aig::basic::{
    AIG, AIGApi, BinaryInput, BinaryInputApi, Decl, DeclApi, DeclView, Entrypoint, EntrypointApi,
    Fanin, Ref, RefApi,
};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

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

/// A reference into the AIG being built: a node index and whether it is inverted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct R {
    pub gate: u64,
    pub invert: bool,
}

impl R {
    /// `mkConstCached aig val`: node 0 is the constant false.
    pub const fn constant(val: bool) -> R {
        R {
            gate: 0,
            invert: val,
        }
    }

    pub fn of(r: &Ref<Obj>) -> R {
        R {
            // An AIG's references index its declarations (Lean's proof `hgate`).
            gate: r
                .gate()
                .to_u64()
                .expect("an AIG reference is an array index"),
            invert: r.invert(),
        }
    }

    pub fn to_ref(self) -> Ref<Obj> {
        Ref::mk(Nat::from_u64(self.gate), self.invert)
    }

    /// `Ref.not`.
    pub fn not(self) -> R {
        self.flip(true)
    }

    /// `Ref.flip ref inv`: `invert := inv ^^ ref.invert`.
    pub fn flip(self, inv: bool) -> R {
        R {
            gate: self.gate,
            invert: inv ^ self.invert,
        }
    }

    /// `Fanin.mk gate invert`: the packed `gate * 2 + invert`.
    fn fanin(self) -> Fanin {
        let packed = Nat::from_u64(self.gate)
            .mul(&Nat::from_u64(2))
            .lor(&Nat::from_u64(u64::from(self.invert)));
        Fanin::from_obj(packed.into_obj())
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

    /// `aig.decls.size`.
    pub fn size(&self) -> u64 {
        LArray::<Decl<Obj>>::cast_ref(&self.decls).len() as u64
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
        let g = self.size();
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

    /// `getConstant aig ref`: `some ref.invert` for a reference to the constant node.
    pub(crate) fn constant(&self, r: R) -> Option<bool> {
        let decls = LArray::<Decl<Obj>>::cast_ref(&self.decls);
        match decls
            .get(r.gate as usize)
            .expect("an AIG reference is in the AIG")
            .view()
        {
            DeclView::False => Some(r.invert),
            _ => None,
        }
    }

    /// `mkAtomCached aig n`.
    pub fn atom(&mut self, n: Obj) -> R {
        let decl = Decl::atom(n);
        let gate = match self.lookup(&decl) {
            Some(hit) => hit,
            None => self.add(decl),
        };
        R {
            gate,
            invert: false,
        }
    }

    /// `mkGateCached aig ⟨lhs, rhs⟩`: the inputs ordered by node index, then [`Builder::go`].
    pub fn gate(&mut self, lhs: R, rhs: R) -> R {
        if lhs.gate < rhs.gate {
            self.go(lhs, rhs)
        } else {
            self.go(rhs, lhs)
        }
    }

    /// `mkGateCached.go aig ⟨lhs, rhs⟩`.
    pub fn go(&mut self, lhs: R, rhs: R) -> R {
        let decl = Decl::gate(lhs.fanin(), rhs.fanin());
        if let Some(hit) = self.lookup(&decl) {
            return R {
                gate: hit,
                invert: false,
            };
        }
        match (self.constant(lhs), self.constant(rhs)) {
            (Some(false), _) | (_, Some(false)) => R::constant(false),
            (Some(true), _) => rhs,
            (_, Some(true)) => lhs,
            _ if lhs.gate == rhs.gate => {
                if lhs.invert == rhs.invert {
                    lhs
                } else {
                    R::constant(false)
                }
            }
            _ => R {
                gate: self.add(decl),
                invert: false,
            },
        }
    }
}

/// An `Entrypoint` of a finished batch.
pub(crate) fn entry(b: Builder<'_>, r: R) -> Entrypoint<Obj> {
    Entrypoint::mk(b.finish(), r.to_ref())
}

/// `BinaryInput`'s two references.
pub(crate) fn binary(input: &BinaryInput<Obj>) -> (R, R) {
    (R::of(input.lhs()), R::of(input.rhs()))
}

/// `mkAtomCached aig n`: the atom `n`'s node, added unless the cache has it.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkAtomCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_atom_cached(inst1: Hashable<Obj>, inst2: Obj, aig: AIG<Obj>, n: Obj) -> Entrypoint<Obj> {
    let mut b = Builder::new(&inst1, &inst2, aig);
    let r = b.atom(n);
    entry(b, r)
}

/// `mkConstCached aig val`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkConstCached", erased = [0], boxed, red_arg(x4), red_arg_boxed)]
pub fn mk_const_cached(
    _inst1: &Hashable<Obj>,
    _inst2: &Obj,
    _aig: &AIG<Obj>,
    val: bool,
) -> Ref<Obj> {
    R::constant(val).to_ref()
}

/// `mkGateCached aig input`: an and gate of the two references (in node order).
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkGateCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_gate_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    let mut b = Builder::new(&inst1, &inst2, aig);
    let g = b.gate(l, r);
    entry(b, g)
}

/// `mkGateCached.go aig input`: the and gate of the references in the order given.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkGateCached.go", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn go(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    let mut b = Builder::new(&inst1, &inst2, aig);
    let g = b.go(l, r);
    entry(b, g)
}
