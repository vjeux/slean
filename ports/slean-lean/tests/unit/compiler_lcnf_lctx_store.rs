//! Unit tests of `slean_lean::compiler::lcnf::lctx_store`, moved from `src/compiler/lcnf/lctx_store.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, CasesApi as _, Code, CodeView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _,
    Param, ParamApi as _, Purity,
};
use lean_types::lean::compiler::lcnf::compiler_m::StateApi as _;
use lean_types::lean::compiler::lcnf::l_ctx::LCtx;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use slean_lean::compiler::lcnf::lctx_store::*;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key as _;
use std::cell::RefCell;

mod tests {
    use super::*;

    fn fvar(i: u64) -> FVarId {
        use lean_types::init::prelude::NameApi as _;
        use lean_types::lean::expr::FVarIdApi as _;
        FVarId::mk(lean_types::init::prelude::Name::num(
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("_uniq"),
            ),
            Nat::from_u64(i),
        ))
    }

    /// The Lean map's buckets, each from its head, as `(key index, value)` pairs.
    fn cells(m: &Obj) -> (usize, Vec<Vec<(Obj, Obj)>>) {
        let c = m.ctor().expect("a map");
        let [size, buckets] = c.fields() else {
            panic!("a map")
        };
        let size = Nat::cast_ref(size).to_small().expect("small");
        let out = LArray::<Obj>::cast_ref(buckets)
            .iter()
            .map(|b| {
                let mut v = Vec::new();
                let mut l = b;
                while l.unbox() != Some(0) {
                    let c = l.ctor().expect("a cell");
                    let [k, x, tail] = c.fields() else {
                        panic!("a cell")
                    };
                    v.push((k.clone(), x.clone()));
                    l = tail;
                }
                v
            })
            .collect();
        (size, out)
    }

    fn same(a: &Obj, b: &Obj) {
        let (sa, ca) = cells(a);
        let (sb, cb) = cells(b);
        assert_eq!(sa, sb, "sizes");
        assert_eq!(ca.len(), cb.len(), "bucket counts");
        for (i, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
            assert_eq!(x.len(), y.len(), "bucket {i}'s length");
            for ((k1, v1), (k2, v2)) in x.iter().zip(y.iter()) {
                assert!(k1.ptr_eq(k2) && v1.ptr_eq(v2), "bucket {i}'s cells");
            }
        }
    }

    /// spec 023 FR73: a mirror and the Lean map agree, bucket for bucket and cell for cell, after
    /// any sequence of inserts (new keys, existing keys) and erases (present keys, absent ones),
    /// across the expansions; and a mirror read back from the Lean map builds it again.
    #[test]
    fn mirror_map_builds_leans_map() {
        let keys: Vec<FVarId> = (0..300).map(fvar).collect();
        let mut lean: HashMap<FVarId, Obj> = HashMapExt::empty();
        let mut mirror = MirrorMap::of_lean(lean.obj());
        // A fixed pseudo-random walk (an LCG): inserts twice as likely as erases.
        let mut x: u64 = 12345;
        for step in 0..5000u64 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let k = &keys[((x >> 33) % keys.len() as u64) as usize];
            if (x >> 20) % 3 == 0 {
                lean = lean.erase(k);
                mirror.erase(k);
            } else {
                let v = Nat::from_u64(step).into_obj();
                lean = lean.insert(k.clone(), v.clone());
                mirror.insert(k.clone(), v);
            }
            if step % 997 == 0 {
                same(lean.obj(), &mirror.to_lean());
                same(lean.obj(), &MirrorMap::of_lean(lean.obj()).to_lean());
            }
        }
        same(lean.obj(), &mirror.to_lean());
        let imported = MirrorMap::of_lean(lean.obj());
        for k in &keys {
            let want = lean.get(k).map(|v| v.addr());
            assert_eq!(want, mirror.get(k).map(|v| v.addr()), "lookups agree");
            assert_eq!(
                want,
                imported.get(k).map(|v| v.addr()),
                "an imported mirror's too"
            );
        }
    }

    /// spec 023 FR75: an empty mirror is Lean's `{}`, and the inserts the dead-branch pass makes (new
    /// keys, then existing ones replaced) build the map Lean's inserts build, across the expansions.
    #[test]
    fn an_empty_mirror_builds_leans_map_by_inserts() {
        let mut lean: HashMap<FVarId, Obj> = HashMapExt::empty();
        let mut mirror = MirrorMap::empty();
        same(lean.obj(), &mirror.to_lean());
        for round in 0..3u64 {
            for i in 0..200 {
                let k = fvar(i * 7 % 200);
                let v = Nat::from_u64(round * 1000 + i).into_obj();
                lean = lean.insert(k.clone(), v.clone());
                mirror.insert(k, v);
            }
            same(lean.obj(), &mirror.to_lean());
        }
    }

    /// spec 023 FR75: the dead-branch pass's final maps. A mirror given each key once, in the order
    /// the keys first entered, with its last value, is the map Lean's inserts build when each key
    /// is inserted again and again, across the expansions (an insert of a key already there keeps
    /// its place).
    #[test]
    fn first_inserts_with_last_values_build_leans_map() {
        let keys: Vec<FVarId> = (0..300).map(fvar).collect();
        let mut lean: HashMap<FVarId, Obj> = HashMapExt::empty();
        let mut order: Vec<usize> = Vec::new();
        let mut last: Vec<Option<Obj>> = vec![None; keys.len()];
        let mut x: u64 = 777;
        for step in 0..4000u64 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let i = ((x >> 33) % keys.len() as u64) as usize;
            let v = Nat::from_u64(step).into_obj();
            lean = lean.insert(keys[i].clone(), v.clone());
            if last[i].is_none() {
                order.push(i);
            }
            last[i] = Some(v);
        }
        let mut mirror = MirrorMap::empty();
        for &i in &order {
            mirror.insert(keys[i].clone(), last[i].clone().expect("inserted"));
        }
        same(lean.obj(), &mirror.to_lean());
    }
}
