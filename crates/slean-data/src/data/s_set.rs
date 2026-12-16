//! Lean/Data/SSet.lean: an `SSet α` is an `SMap α Unit`.

use super::s_map;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{BEq, Hashable, Monad};
use lean_types::lean::data::s_map::SMap;
use lean_types::prelude::*;

type Map = SMap<Obj, Obj>;

/// `empty`.
pub fn empty(beq: &BEq<Obj>, hash: &Hashable<Obj>) -> Obj {
    s_map::empty(beq, hash).into_obj()
}
/// `insert s a`.
pub fn insert(beq: BEq<Obj>, hash: Hashable<Obj>, s: Obj, a: Obj) -> Obj {
    s_map::insert(beq, hash, Map::from_obj(s), a, Obj::boxed(0)).into_obj()
}
/// `contains s a`.
pub fn contains(beq: BEq<Obj>, hash: Hashable<Obj>, s: Obj, a: Obj) -> bool {
    s_map::contains(beq, hash, Map::from_obj(s), a)
}
/// `forM s f`.
pub fn for_m(beq: &BEq<Obj>, hash: &Hashable<Obj>, inst: Monad<Obj>, s: Obj, f: Obj) -> Obj {
    let g = Closure::from_fn_with(vec![f], 2, |c, mut args| {
        args.pop();
        Closure::cast_ref(&c[0]).apply1(args.pop().unwrap())
    });
    s_map::for_m(beq, hash, inst, Map::from_obj(s), g.into_obj())
}
/// `switch s`.
pub fn switch(beq: &BEq<Obj>, hash: &Hashable<Obj>, s: Obj) -> Obj {
    s_map::switch(beq, hash, Map::from_obj(s)).into_obj()
}
/// `fold f init s`.
pub fn fold(beq: &BEq<Obj>, hash: &Hashable<Obj>, f: Obj, init: Obj, s: Obj) -> Obj {
    let g = Closure::from_fn_with(vec![f], 3, |c, mut args| {
        args.pop();
        let a = args.pop().unwrap();
        let d = args.pop().unwrap();
        Closure::cast_ref(&c[0]).apply2(d, a)
    });
    s_map::fold(beq, hash, g.into_obj(), init, Map::from_obj(s))
}
/// `toList m`: the elements consed in `fold`'s order.
pub fn to_list(beq: &BEq<Obj>, hash: &Hashable<Obj>, m: Obj) -> List<Obj> {
    let l = s_map::to_list(beq, hash, Map::from_obj(m));
    List::from_vec(l.iter().map(|p| p.fst().clone()).collect())
}
/// `List.toSSet es`.
pub fn list_to_s_set(beq: BEq<Obj>, hash: Hashable<Obj>, es: List<Obj>) -> Obj {
    let mut s = s_map::empty(&beq, &hash);
    for a in es.iter() {
        s = s_map::insert(beq.clone(), hash.clone(), s, a.clone(), Obj::boxed(0));
    }
    s.into_obj()
}

/// `SSet.instInhabited`: `inferInstanceAs (Inhabited (SMap ..))`, the empty map (`SMap`'s `{}`,
/// a closed term in compiled Lean: built once, persistent).
pub fn inst_inhabited(beq: &BEq<Obj>, hash: &Hashable<Obj>) -> Obj {
    static EMPTY: std::sync::OnceLock<lean_obj::Shared<Obj>> = std::sync::OnceLock::new();
    EMPTY
        .get_or_init(|| lean_obj::Shared::new(empty(beq, hash)))
        .get()
        .clone()
}

/// `SSet.instInhabited._aux_1`, the instance's value.
pub fn inst_inhabited_aux_1(beq: &BEq<Obj>, hash: &Hashable<Obj>) -> Obj {
    inst_inhabited(beq, hash)
}
