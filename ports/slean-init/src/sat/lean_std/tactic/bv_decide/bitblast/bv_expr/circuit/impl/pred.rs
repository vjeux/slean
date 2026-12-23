//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Pred.lean (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0; spec 002 FR29, spec 028 FR9): `BVPred.bitblast`, by slean-sat's bitblaster over the
//! AIG and the term-level cache that compiled code holds. slean-sat's circuits are Lean's
//! (Circuit/Impl/*.lean and Operations/*.lean, gate by gate in their order), generic over
//! [`AigOps`]: here they add their gates to the Lean AIG through slean-init's cached builders
//! (Std/Sat/AIG/Cached.lean), and their expression cache is Lean's `BVExpr.Cache` map
//! (Circuit/Impl/Expr.lean), looked up before an expression's operands and extended after them,
//! as `goCache` does. So `bitblastWithCache` (CEGAR's incremental bitblasting) builds Lean's AIG
//! and cache with no compiled circuit of Std's.

use crate::sat::lean_std::sat::aig::cached::{Builder, to_ref};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Fin, Hashable};
use lean_types::lean_std::sat::aig::basic::{AIG, Entrypoint, EntrypointApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVBitApi, BVPred};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::{
    Cache, WithCache, WithCacheApi,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::{
    Return, ReturnApi,
};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;
use slean_sat::aig::{AigOps, Fanin, Node, Nodes};
use slean_sat::bitblast::{BvBit, BvId, ExprCache};
use slean_sat_lean::bitblast::Reader;

/// Lean's AIG, as slean-sat's circuits extend it.
pub(super) struct LeanAig<'a> {
    b: Builder<'a>,
    /// Who read the predicate: its variables' indices ([`Reader::number_of`]).
    reader: &'a Reader,
}

impl Nodes for LeanAig<'_> {
    fn node(&self, i: u64) -> Node {
        self.b.node(i)
    }

    fn size(&self) -> usize {
        self.b.size()
    }
}

impl AigOps for LeanAig<'_> {
    type Atom = BvBit;

    /// `mkAtomCached aig ⟨var, idx⟩` (`blastVar`'s atoms: `BVBit.mk var w idx`, `idx : Fin w`).
    fn mk_atom(&mut self, a: BvBit) -> Fanin {
        let bit = BVBit::mk(
            self.reader.number_of(a.var),
            Nat::from_u64(a.w),
            Fin::from_obj(Nat::from_u64(a.idx).into_obj()),
        );
        self.b.mk_atom(bit.into_obj())
    }

    fn find_gate(&self, lhs: Fanin, rhs: Fanin) -> Option<u64> {
        self.b.find_gate(lhs, rhs)
    }

    fn add_gate(&mut self, lhs: Fanin, rhs: Fanin) -> u64 {
        self.b.add_gate(lhs, rhs)
    }
}

/// A `BVExpr`'s computed `hashCode`: the word at scalar offset 0 of its constructor object.
fn hash_code(e: &Obj) -> u64 {
    e.ctor().expect("a BVExpr constructor").u64(0)
}

fn nat_eq(a: &Obj, b: &Obj) -> bool {
    Nat::cast_ref(a).cmp(Nat::cast_ref(b)) == std::cmp::Ordering::Equal
}

/// `BVUnOp`'s derived equality: the same constructor, and the same distance for the three that
/// carry one.
fn un_op_eq(a: &Obj, b: &Obj) -> bool {
    match (a.ctor(), b.ctor()) {
        (Some(x), Some(y)) => x.tag() == y.tag() && nat_eq(x.field(0), y.field(0)),
        (None, None) => a.unbox() == b.unbox(),
        _ => false,
    }
}

/// `BVExpr`'s derived equality, structurally (constructor by constructor, its numbers and its
/// operands), a different `hashCode` deciding at once.
pub(crate) fn bv_expr_eq(a: &Obj, b: &Obj) -> bool {
    let mut stack: Vec<(Obj, Obj)> = vec![(a.clone(), b.clone())];
    while let Some((x, y)) = stack.pop() {
        if x.addr() == y.addr() {
            continue;
        }
        let (cx, cy) = (
            x.ctor().expect("a BVExpr constructor"),
            y.ctor().expect("a BVExpr constructor"),
        );
        if cx.tag() != cy.tag() || cx.u64(0) != cy.u64(0) {
            return false;
        }
        // Each constructor's numbers (object fields), then its operands.
        let (nats, ops): (&[usize], &[usize]) = match cx.tag() {
            // var w idx, const w val (a `BitVec`: its number)
            0 | 1 => (&[0, 1], &[]),
            // extract w start len expr
            2 => (&[0, 1, 2], &[3]),
            // bin w lhs rhs, the operator at scalar offset 8
            3 => {
                if cx.u8(8) != cy.u8(8) {
                    return false;
                }
                (&[0], &[1, 2])
            }
            // un w op operand
            4 => {
                if !un_op_eq(cx.field(1), cy.field(1)) {
                    return false;
                }
                (&[0], &[2])
            }
            // append l r w lhs rhs
            5 => (&[0, 1, 2], &[3, 4]),
            // replicate w w' n expr
            6 => (&[0, 1, 2], &[3]),
            // shiftLeft, shiftRight, arithShiftRight: m n lhs rhs
            _ => (&[0, 1], &[2, 3]),
        };
        if nats.iter().any(|&i| !nat_eq(cx.field(i), cy.field(i))) {
            return false;
        }
        for &i in ops {
            stack.push((cx.field(i).clone(), cy.field(i).clone()));
        }
    }
    true
}

/// `Cache.Key`'s operations: `hash key := hash key.expr` (the expression's `hashCode`, the width
/// mixed in already) and the derived equality (the width, then the expression).
struct Keys;

impl KeyOps for Keys {
    fn hash(&self, k: &Obj) -> u64 {
        hash_code(k.ctor().expect("a Cache.Key").field(1))
    }

    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (ka, kb) = (
            a.ctor().expect("a Cache.Key"),
            b.ctor().expect("a Cache.Key"),
        );
        nat_eq(ka.field(0), kb.field(0)) && bv_expr_eq(ka.field(1), kb.field(1))
    }
}

/// Lean's `BVExpr.Cache` (its map, `Std.DHashMap Cache.Key (fun k => Vector Fanin k.w)`), as
/// slean-sat's bitblaster reads and extends it: an expression's key is its first object read.
pub(super) struct LeanCache<'r> {
    reader: &'r Reader,
    map: Obj,
}

impl<'r> LeanCache<'r> {
    /// `cache`, for what `reader` has read.
    pub(super) fn of(reader: &'r Reader, cache: Cache) -> Self {
        LeanCache {
            reader,
            map: cache.into_obj(),
        }
    }

    /// Lean's cache with all that was added to it.
    pub(super) fn finish(self) -> Cache {
        Cache::from_obj(self.map)
    }

    /// `⟨w, expr⟩`.
    fn key(&self, id: BvId) -> Obj {
        let w = self.reader.problem().bv_node(id).width();
        Obj::new_ctor(
            0,
            [
                Nat::from_u64(w).into_obj(),
                self.reader.bv_obj(id).clone().into_obj(),
            ],
            0,
        )
        .finish()
    }
}

impl ExprCache for LeanCache<'_> {
    /// `cache.get? expr`: the vector of `Fanin`s (each its number, `gate * 2 + invert`).
    fn get(&mut self, id: BvId) -> Option<Vec<Fanin>> {
        let key = self.key(id);
        raw::find_entry(&Keys, &self.map, &key).map(|(_, v)| {
            LArray::<Nat>::cast_ref(v)
                .iter()
                .map(|f| Fanin(f.to_u64().expect("a Fanin indexes the AIG")))
                .collect()
        })
    }

    /// `cache.insert expr refs`.
    fn insert(&mut self, id: BvId, refs: &[Fanin]) {
        let key = self.key(id);
        let vec = LArray::from_vec(refs.iter().map(|f| Nat::from_u64(f.0)).collect());
        let map = std::mem::replace(&mut self.map, Obj::boxed(0));
        self.map = raw::insert(&Keys, map, key, vec.into_obj(), true);
    }
}

/// `BVPred.bitblast aig ⟨pred, cache⟩`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVPred.bitblast")]
pub fn bitblast(aig: AIG<BVBit>, input: WithCache<BVPred>) -> Return {
    bitblast_pred(aig, input.val(), input.cache().clone())
}

/// `BVPred.bitblast aig ⟨pred, cache⟩`, its input apart: the predicate's reference into the
/// extended AIG, and the extended cache.
pub fn bitblast_pred(aig: AIG<BVBit>, pred: &BVPred, cache: Cache) -> Return {
    let mut reader = Reader::default();
    let p = reader.pred(pred);
    let p = p.unwrap_or_else(|| slean_sat_lean::bitblast::too_long());
    let mut cache = LeanCache::of(&reader, cache);
    let entry = extend(&reader, aig, |g| {
        slean_sat::bitblast::bitblast_pred(reader.problem(), p, g, &mut cache)
    });
    Return::mk(entry.into_obj(), cache.finish())
}

/// `aig` with what `blast` adds of what `reader` has read, and the reference it gives.
pub(super) fn extend(
    reader: &Reader,
    aig: AIG<BVBit>,
    blast: impl FnOnce(&mut LeanAig<'_>) -> Fanin,
) -> Entrypoint<BVBit> {
    use crate::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic as bv;
    let hash = Hashable::from_obj(bv::inst_hashable_bv_bit());
    let deq = bv::inst_decidable_eq_bv_bit().into_obj();
    let mut g = LeanAig {
        b: Builder::new(&hash, &deq, lean_obj::retype(aig)),
        reader,
    };
    let out = blast(&mut g);
    let aig: AIG<BVBit> = lean_obj::retype(g.b.finish());
    Entrypoint::mk(aig, to_ref(out))
}
