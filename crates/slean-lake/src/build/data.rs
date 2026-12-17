//! Port of Lake's `Lake.Build.Data` (`src/lake/Lake/Build/Data.lean`): the anonymous optional
//! data kind. The `*_data` declaration commands, their macros and the instances are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! An `OptDataKind α` is its name (its other field is a proof).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};

/// `Lake.OptDataKind.anonymous`: the anonymous name.
#[lean_obj::lean_export("Lake.OptDataKind.anonymous", erased = [0])]
pub fn anonymous() -> Obj {
    Name::anonymous().into_obj()
}

/// `Lake.OptDataKind.isAnonymous self`.
#[lean_obj::lean_export("Lake.OptDataKind.isAnonymous", erased = [0], boxed)]
pub fn is_anonymous(k: &Obj) -> bool {
    matches!(Name::cast_ref(k).view(), NameView::Anonymous)
}

// ----- `OptDataKind`'s instances (a trivial structure over the kind's name).

/// `Lake.OptDataKind.instOfDataKind`: the `DataKind`'s name as the optional kind.
#[lean_obj::lean_export("Lake.OptDataKind.instOfDataKind._redArg", boxed)]
#[lean_obj::lean_export("Lake.OptDataKind.instOfDataKind", erased = [0], boxed)]
pub fn inst_of_data_kind(inst: &Obj) -> Obj {
    inst.clone()
}

/// `Lake.OptDataKind.instInhabited`: `anonymous`.
#[lean_obj::lean_export("Lake.OptDataKind.instInhabited._redArg", world, boxed)]
#[lean_obj::lean_export("Lake.OptDataKind.instInhabited", erased = [0])]
pub fn inst_inhabited() -> Obj {
    Obj::boxed(0)
}

/// `Lake.OptDataKind.instCoeOutName`: the kind's name (the kind itself).
#[lean_obj::lean_export("Lake.OptDataKind.instCoeOutName._redArg", world, boxed)]
#[lean_obj::lean_export("Lake.OptDataKind.instCoeOutName", erased = [0])]
pub fn inst_coe_out_name() -> Obj {
    lean_obj::closure::Closure::from_fn(1, |args| args[0].clone()).into_obj()
}

/// `Lake.OptDataKind.instToString`: the kind's name, escaped.
#[lean_obj::lean_export("Lake.OptDataKind.instToString._redArg", world, boxed)]
#[lean_obj::lean_export("Lake.OptDataKind.instToString", erased = [0])]
pub fn inst_to_string() -> Obj {
    lean_obj::closure::Closure::from_fn(1, |args| {
        let n = lean_types::init::prelude::Name::cast_ref(&args[0]).clone();
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true).into_obj()
    })
    .into_obj()
}
