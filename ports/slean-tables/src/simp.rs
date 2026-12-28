//! What an entry does to a set of `simp` lemmas beside its trees: the names of the lemmas, the definitions to unfold and by what, and what was
//! taken out (Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/SimpTheorems.lean`, Copyright Microsoft Corporation, Apache 2.0).

use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginApi, OriginView, SimpEntry, SimpEntryView, SimpTheoremApi, SimpTheorems,
    SimpTheoremsApi,
};
use slean_rt::containers::{PersistentHashMapExt as _, PersistentHashSetExt as _};

/// The fields of `SimpTheorems`, in its order.
#[derive(Clone, Copy)]
pub enum Field {
    Pre,
    Post,
    LemmaNames,
    ToUnfold,
    Erased,
    ToUnfoldThms,
}

/// `{ d with f := change d.f }`. The field moves out of `d` before it's changed, so that a `d` that nobody else has hands over one that nobody
/// else has, which is changed in place as in Lean's compiled code.
pub fn with<T: Value>(d: SimpTheorems, f: Field, change: impl FnOnce(T) -> T) -> SimpTheorems {
    let mut d = d.into_obj();
    {
        let mut fields = d.make_mut().unwrap_or_else(|| unreachable!("a structure"));
        let field = T::from_obj(fields.take(f as usize));
        fields.set(f as usize, change(field).into_obj());
    }
    SimpTheorems::from_obj(d)
}

/// `Origin.converse`.
pub fn converse(o: &Origin) -> Option<Origin> {
    match o.view() {
        OriginView::Decl {
            decl_name,
            post,
            inv,
        } => Some(Origin::decl(decl_name.clone(), post, !inv)),
        _ => None,
    }
}

/// `SimpTheorems.isLemma d o`.
pub fn is_lemma(d: &SimpTheorems, o: &Origin) -> bool {
    PersistentHashSet::<Origin>::cast_ref(d.lemma_names()).contains(o)
}

/// `SimpTheorems.eraseCore d o`.
pub fn erase_core(d: SimpTheorems, o: &Origin) -> SimpTheorems {
    type Origins = PersistentHashSet<Origin>;
    let d = with(d, Field::Erased, |all: Origins| all.insert(o.clone()));
    let d = with(d, Field::LemmaNames, |all: Origins| all.erase(o));
    let OriginView::Decl { decl_name, .. } = o.view() else {
        return d;
    };
    let names = |all: PersistentHashSet<Name>| all.erase(decl_name);
    let d = with(d, Field::ToUnfold, names);
    let by = PersistentHashMap::<Name, LArray<Name>>::cast_ref(d.to_unfold_thms());
    let Some(its) = by.find(decl_name).cloned() else {
        return d;
    };
    its.iter().fold(d, |d, n| {
        erase_core(d, &Origin::decl(n.clone(), true, false))
    })
}

/// What `SimpTheorems.addSimpEntry d e` does beside putting a lemma into a tree.
pub fn add_entry(d: SimpTheorems, e: &SimpEntry) -> SimpTheorems {
    match e.view() {
        SimpEntryView::Thm { a0: t } => add_lemma(d, t.origin()),
        SimpEntryView::ToUnfold { a0: n } => add_to_unfold(d, n),
        SimpEntryView::ToUnfoldThms { a0: n, a1: by } => add_to_unfold_by(d, n, by.clone()),
        _ => d,
    }
}

/// The same of `SimpTheorems.addSimpTheorem` with a lemma `o`: `eraseFwdIfBwd`, and its name.
pub fn add_lemma(d: SimpTheorems, o: &Origin) -> SimpTheorems {
    let d = match converse(o).filter(|c| is_lemma(&d, c)) {
        Some(c) => erase_core(d, &c),
        None => d,
    };
    with(d, Field::LemmaNames, |all: PersistentHashSet<Origin>| {
        all.insert(o.clone())
    })
}

/// `SimpTheorems.addDeclToUnfoldCore d n`.
pub fn add_to_unfold(d: SimpTheorems, n: &Name) -> SimpTheorems {
    with(d, Field::ToUnfold, |all: PersistentHashSet<Name>| {
        all.insert(n.clone())
    })
}

/// `SimpTheorems.registerDeclToUnfoldThms d n by`.
pub fn add_to_unfold_by(d: SimpTheorems, n: &Name, by: LArray<Name>) -> SimpTheorems {
    let add = |all: PersistentHashMap<Name, LArray<Name>>| all.insert(n.clone(), by);
    with(d, Field::ToUnfoldThms, add)
}
