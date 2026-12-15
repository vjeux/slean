//! Port of Lake's `Lake.Build.Data` (`src/lake/Lake/Build/Data.lean`): the anonymous optional
//! data kind. The `*_data` declaration commands, their macros and the instances are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! An `OptDataKind α` is its name (its other field is a proof).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};

/// `Lake.OptDataKind.anonymous`: the anonymous name.
pub fn anonymous() -> Obj {
    Name::anonymous().into_obj()
}

/// `Lake.OptDataKind.isAnonymous self`.
pub fn is_anonymous(k: &Obj) -> bool {
    matches!(Name::cast_ref(k).view(), NameView::Anonymous)
}

// ----- `OptDataKind`'s instances (a trivial structure over the kind's name).

/// `Lake.OptDataKind.instOfDataKind`: the `DataKind`'s name as the optional kind.
pub fn inst_of_data_kind(inst: &Obj) -> Obj {
    inst.clone()
}

/// `Lake.OptDataKind.instInhabited`: `anonymous`.
pub fn inst_inhabited() -> Obj {
    Obj::boxed(0)
}

/// `Lake.OptDataKind.instCoeOutName`: the kind's name (the kind itself).
pub fn inst_coe_out_name() -> Obj {
    lean_obj::closure::Closure::from_fn(1, |args| args[0].clone()).into_obj()
}

/// `Lake.OptDataKind.instToString`: the kind's name, escaped.
pub fn inst_to_string() -> Obj {
    lean_obj::closure::Closure::from_fn(1, |args| {
        let n = lean_types::init::prelude::Name::cast_ref(&args[0]).clone();
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true).into_obj()
    })
    .into_obj()
}
