//! Lean/Hygiene.lean: the declarations that do not use the global state or a generic monad.

use lean_containers::TreeMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;

/// `getSanitizeNames o`: `pp.sanitizeNames.get o`, `true` by default.
pub fn get_sanitize_names(o: &Options) -> bool {
    let k = Name::str(
        Name::str(Name::anonymous(), LString::new("pp")),
        LString::new("sanitizeNames"),
    );
    match TreeMap::<Name, DataValue>::cast_ref(o.map())
        .get(quick_cmp, &k)
        .map(|v| v.view())
    {
        Some(DataValueView::OfBool { v }) => v,
        _ => true,
    }
}
