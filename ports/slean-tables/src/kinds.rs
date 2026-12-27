//! The extensions whose tables are made here: how `addEntry` of each puts an entry into them, by Lean's own source.

use super::{Kind, Known, Place};
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances, InstancesApi};
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginApi, OriginView, SimpEntry, SimpEntryView, SimpTheorem, SimpTheoremApi,
    SimpTheorems, SimpTheoremsApi,
};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashSetExt as _;
use slean_rt::containers::key::Key as _;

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
        // (`eraseFwdIfBwd`: a lemma `← h` takes out `h`, and `h` takes out `← h`, so where an import has both, one is taken out)
        takes_out: |e, maps| match SimpEntry::cast_ref(e).view() {
            SimpEntryView::Thm { a0: t } => match t.origin().view() {
                OriginView::Decl {
                    decl_name,
                    post,
                    inv,
                } => {
                    let other = Origin::decl(decl_name.clone(), post, !inv);
                    PersistentHashSet::<Origin>::cast_ref(&maps[0]).contains(&other)
                }
                _ => false,
            },
            _ => false,
        },
        state: |trees, maps| {
            let [pre, post] = <[_; 2]>::try_from(trees).unwrap_or_else(|_| unreachable!());
            let [names, unfold, unfold_thms] =
                <[Obj; 3]>::try_from(maps).unwrap_or_else(|_| unreachable!());
            let erased = PersistentHashSet::<Origin>::empty().into_obj();
            let (pre, post) = (pre.into_obj(), post.into_obj());
            SimpTheorems::mk(
                lean_obj::Value::from_obj(pre),
                lean_obj::Value::from_obj(post),
                names,
                unfold,
                erased,
                unfold_thms,
            )
            .into_obj()
        },
        known: Known::new(),
    }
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
        takes_out: |_, _| false,
        state: |trees, maps| {
            let [tree] = <[_; 1]>::try_from(trees).unwrap_or_else(|_| unreachable!());
            let [names] = <[Obj; 1]>::try_from(maps).unwrap_or_else(|_| unreachable!());
            let erased = PersistentHashSet::<Name>::empty().into_obj();
            Instances::mk(lean_obj::Value::from_obj(tree.into_obj()), names, erased).into_obj()
        },
        known: Known::new(),
    }
}
