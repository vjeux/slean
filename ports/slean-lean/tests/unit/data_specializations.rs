//! Unit tests of `slean_lean::data::specializations`, moved from `src/data/specializations.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::MVarId;
use slean_lean::data::specializations::*;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

mod tests {
    use super::*;
    use lean_obj::LString;
    use lean_types::init::prelude::{NameApi as _, NameView};
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;

    /// spec 016: `generalizeVars`'s `s.toArray` specialization pushes the set's ids onto the
    /// array it is given, in the set's order (`Name.quickCmp`), after what the array holds; it
    /// takes an array, not a second set (Dec 16: ported as a union, it panicked on industry20).
    #[test]
    fn fvar_id_set_to_array_appends_the_ids_in_order() {
        let name = |s: &str| Name::str(Name::anonymous(), LString::new(s));
        let set = ["x", "h", "a", "y"]
            .iter()
            .fold(TreeMap::<Name, Obj>::empty(), |t, s| {
                t.insert(
                    slean_rt::containers::name::quick_cmp,
                    name(s),
                    Obj::boxed(0),
                )
            });
        let mut want: Vec<Name> = ["x", "h", "a", "y"].iter().map(|s| name(s)).collect();
        want.sort_by(slean_rt::containers::name::quick_cmp);
        let start = lean_obj::LArray::<Obj>::new().push(name("first").into_obj());
        let out = fvar_id_set_to_array(start.into_obj(), set.into_obj());
        let out = lean_obj::LArray::<Obj>::from_obj(out);
        let text = |n: &Name| match n.view() {
            NameView::Str { str, .. } => str.as_str().to_string(),
            _ => String::new(),
        };
        let got: Vec<String> = out.iter().map(|o| text(Name::cast_ref(o))).collect();
        let mut expected = vec!["first".to_string()];
        expected.extend(want.iter().map(text));
        assert_eq!(got, expected);
        let empty = fvar_id_set_to_array(
            lean_obj::LArray::<Obj>::new().into_obj(),
            TreeMap::<Name, Obj>::empty().into_obj(),
        );
        assert!(lean_obj::LArray::<Obj>::from_obj(empty).is_empty());
    }
}
