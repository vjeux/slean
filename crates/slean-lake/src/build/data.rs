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
