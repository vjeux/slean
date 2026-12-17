//! `Lean.SubExpr` (`src/Lean/SubExpr.lean`): the lambdas of its hand-written `Repr`, `ToJson` and
//! `FromJson` instances of `SubExpr.Pos` and `FVarId`, as exported entries (spec 002 FR26). Ported
//! by kernel perf for olean/db (the all-Rust finish line's unresolved symbols).

use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView, Name};
use lean_types::lean::data::json::basic::{Json, JsonApi as _};

/// `instance : Repr Pos where reprPrec p _ := f!"Pos.fromString! {repr p.toString}"` (`_lam_0`).
#[lean_obj::lean_export("Lean.SubExpr.Pos.instRepr._lam_0", boxed)]
pub fn pos_inst_repr_lam_0(p: &Obj, _prec: &Obj) -> Obj {
    let s = super::sub_expr::to_string(Nat::cast_ref(p));
    Format::append(
        Format::text(LString::new("Pos.fromString! ")),
        Format::text(slean_init::core_data::init::data::repr::string_quote(s)),
    )
    .into_obj()
}

/// `instance : ToJson Pos := ⟨toJson ∘ Pos.toString⟩`: the `toJson` of the string (`_lam_0`).
#[lean_obj::lean_export("Lean.SubExpr.Pos.instToJson._lam_0")]
pub fn pos_inst_to_json_lam_0(s: Obj) -> Obj {
    Json::str(LString::from_obj(s)).into_obj()
}

/// `instance : FromJson Pos := ⟨fun j => fromJson? j >>= Pos.fromString?⟩` (`_lam_0`).
#[lean_obj::lean_export("Lean.SubExpr.Pos.instFromJson._lam_0")]
pub fn pos_inst_from_json_lam_0(j: Obj) -> Obj {
    let r: Except<LString, Nat> = match crate::data::data::json::get_str_q(Json::from_obj(j)).view()
    {
        ExceptView::Error { a0 } => Except::error(a0.clone()),
        ExceptView::Ok { a0 } => super::sub_expr::from_string_q(a0.clone()),
    };
    r.into_obj()
}

/// `instance : ToJson FVarId := ⟨fun f => toJson f.name⟩` (`_lam_0`; `FVarId` is its name).
#[lean_obj::lean_export("Lean.SubExpr.instToJsonFVarId._lam_0")]
pub fn inst_to_json_fvar_id_lam_0(f: Obj) -> Obj {
    Json::str(
        slean_init::core_data::init::data::to_string::name::name_to_string(Name::from_obj(f), true),
    )
    .into_obj()
}

/// `instance : FromJson FVarId := ⟨fun j => FVarId.mk <$> fromJson? j⟩` (`_lam_0`; `FVarId.mk`
/// is the identity on the name).
#[lean_obj::lean_export("Lean.SubExpr.instFromJsonFVarId._lam_0")]
pub fn inst_from_json_fvar_id_lam_0(j: Obj) -> Obj {
    crate::data::data::json_from_to::name_from_json_q(Json::from_obj(j)).into_obj()
}
