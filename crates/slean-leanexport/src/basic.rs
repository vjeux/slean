//! Port of lean4 `src/LeanExport/Basic.lean` (v4.36.0; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the lean4export NDJSON writer.

use lean_obj::{LString, Nat};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::declaration::{
    DefinitionSafety, QuotKind, ReducibilityHints, ReducibilityHintsView,
};
use lean_types::lean::expr::BinderInfo;
use lean_types::prelude::*;

fn str_json(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `BinderInfo.toJson`.
pub fn binder_info_to_json(bi: BinderInfo) -> Json {
    str_json(match bi {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    })
}

/// `ReducibilityHints.toJson`.
pub fn reducibility_hints_to_json(h: &ReducibilityHints) -> Json {
    match h.view() {
        ReducibilityHintsView::Opaque => str_json("opaque"),
        ReducibilityHintsView::Abbrev => str_json("abbrev"),
        ReducibilityHintsView::Regular { a0 } => {
            let n = Json::num(lean_calls::lean::data::json::basic::from_nat(
                Nat::from_u64(a0 as u64),
            ));
            let field = lean_types::Prod::new(LString::new("regular"), n);
            let fields = lean_types::List::cons(field, lean_types::List::nil());
            lean_calls::lean::data::json::basic::mk_obj(&fields)
        }
        ReducibilityHintsView::_Phantom(..) => unreachable!(),
    }
}

/// `QuotKind.toJson`.
pub fn quot_kind_to_json(k: QuotKind) -> Json {
    str_json(match k {
        QuotKind::Type => "type",
        QuotKind::Ctor => "ctor",
        QuotKind::Lift => "lift",
        QuotKind::Ind => "ind",
    })
}

/// `DefinitionSafety.toJson`.
pub fn definition_safety_to_json(s: DefinitionSafety) -> Json {
    str_json(match s {
        DefinitionSafety::Unsafe => "unsafe",
        DefinitionSafety::Safe => "safe",
        DefinitionSafety::Partial => "partial",
    })
}
