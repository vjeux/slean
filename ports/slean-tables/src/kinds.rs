//! The extensions whose tables are made here: how `addEntry` of each puts an entry into them, by Lean's own source.

use super::{Kind, Known, Place, TakesOut, simp};
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances, InstancesApi};
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginView, SimpEntry, SimpEntryView, SimpTheorem, SimpTheoremApi, SimpTheorems,
    SimpTheoremsApi,
};
use lean_types::prelude::*;
use slean_rt::containers::key::Key as _;
use slean_rt::containers::phash_map::empty_map;

fn same_name(a: &Obj, b: &Obj) -> bool {
    Name::cast_ref(a) == Name::cast_ref(b)
}

/// `==` of `SimpTheorem`s: `e₁.proof == e₂.proof` (`Expr.eqv`).
pub fn same_lemma(a: &Obj, b: &Obj) -> bool {
    SimpTheorem::cast_ref(a).proof() == SimpTheorem::cast_ref(b).proof()
}

/// `==` of `InstanceEntry`s: `e₁.val == e₂.val` (`Expr.eqv`).
pub fn same_instance(a: &Obj, b: &Obj) -> bool {
    InstanceEntry::cast_ref(a).val() == InstanceEntry::cast_ref(b).val()
}

/// The `simp` lemmas of an import.
pub static SIMP_LEMMAS: Kind = simp_lemmas(same_lemma);
/// The instances of an import.
pub static INSTANCES: Kind = instances(same_instance);

/// `SimpTheorems`: two trees and three maps to which `SimpTheorems.addSimpEntry` adds (`Lean/Meta/Tactic/Simp/SimpTheorems.lean`).
pub(crate) const fn simp_lemmas(same: fn(&Obj, &Obj) -> bool) -> Kind {
    Kind {
        trees: 2,
        maps: &[
            |a, b| Origin::cast_ref(a) == Origin::cast_ref(b),
            same_name,
            same_name,
        ],
        hash: |map, k| match map {
            0 => Origin::cast_ref(k).key_hash(),
            _ => Name::cast_ref(k).key_hash(),
        },
        place: |e| {
            let mut place = Place::default();
            match SimpEntry::cast_ref(e).view() {
                SimpEntryView::Thm { a0: t } => {
                    let o = t.origin().clone();
                    // (`h` takes out `← h` just as well, but where an import has both, `← h` finds `h` among the names of the finished table,
                    // whichever came first: so that's asked of the whole table, never of a module by itself)
                    place.may_take_out = matches!(o.view(), OriginView::Decl { inv: true, .. });
                    place.map = Some((0, o.key_hash(), o.into_obj(), Obj::boxed(0)));
                    place.tree = Some((t.post().into(), t.keys().clone(), t.clone().into_obj()));
                }
                SimpEntryView::ToUnfold { a0: n } => {
                    place.map = Some((1, n.key_hash(), n.clone().into_obj(), Obj::boxed(0)));
                }
                SimpEntryView::ToUnfoldThms { a0: n, a1 } => {
                    let thms = a1.clone().into_obj();
                    place.map = Some((2, n.key_hash(), n.clone().into_obj(), thms));
                }
                _ => return None,
            }
            Some(place)
        },
        same,
        takes_out: Some(TakesOut {
            // (`eraseFwdIfBwd`: a lemma `← h` takes out `h`, and `h` takes out `← h`, so where an import has both, one is taken out)
            does: |e, state| match SimpEntry::cast_ref(e).view() {
                SimpEntryView::Thm { a0: t } => {
                    let other = simp::converse(t.origin());
                    other.is_some_and(|o| simp::is_lemma(SimpTheorems::cast_ref(state), &o))
                }
                _ => false,
            },
            state: |state, entries| {
                let state = SimpTheorems::cast_ref(state);
                let trees = [state.pre(), state.post()].map(|t| t.as_obj().clone());
                let none = lemmas(trees, [(); 3].map(|()| empty_map()));
                let add = |d, e: &Obj| simp::add_entry(d, SimpEntry::cast_ref(e));
                entries.fold(none, add).into_obj()
            },
        }),
        state: |trees, maps| {
            let trees = <[_; 2]>::try_from(trees).unwrap_or_else(|_| unreachable!());
            let maps = <[Obj; 3]>::try_from(maps).unwrap_or_else(|_| unreachable!());
            lemmas(trees.map(|t| t.into_obj()), maps).into_obj()
        },
        known: Known::new(),
    }
}

/// `SimpTheorems` of these trees and maps, from which nothing was taken out.
fn lemmas(trees: [Obj; 2], [names, unfold, unfold_thms]: [Obj; 3]) -> SimpTheorems {
    let [pre, post] = trees.map(lean_obj::Value::from_obj);
    SimpTheorems::mk(pre, post, names, unfold, empty_map(), unfold_thms)
}

/// `Instances`: a tree and a map to which `addInstanceEntry` adds (`Lean/Meta/Instances.lean`).
pub(crate) const fn instances(same: fn(&Obj, &Obj) -> bool) -> Kind {
    Kind {
        trees: 1,
        maps: &[same_name],
        hash: |_, k| Name::cast_ref(k).key_hash(),
        place: |e| {
            let entry = InstanceEntry::cast_ref(e);
            let named = |n: &Name| (0, n.key_hash(), n.clone().into_obj(), e.clone());
            Some(Place {
                tree: Some((0, entry.keys().clone(), e.clone())),
                map: entry.global_name_q().get().map(named),
                may_take_out: false,
            })
        },
        same,
        takes_out: None,
        state: |trees, maps| {
            let [tree] = <[_; 1]>::try_from(trees).unwrap_or_else(|_| unreachable!());
            let [names] = <[Obj; 1]>::try_from(maps).unwrap_or_else(|_| unreachable!());
            let tree = lean_obj::Value::from_obj(tree.into_obj());
            Instances::mk(tree, names, empty_map()).into_obj()
        },
        known: Known::new(),
    }
}
