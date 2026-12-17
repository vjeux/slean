//! Lean module `Lean.Data.Html.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Html")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited, LeanToExpr)]
#[lean(default = <Html as HtmlApi>::text(lean_obj::LString::new("")))]
pub enum Html {
    Element {
        tag: lean_obj::LString,
        attrs: lean_obj::LArray<crate::Prod<lean_obj::LString, lean_obj::LString>>,
        children: Html,
    },
    Text(lean_obj::LString),
    Raw(lean_obj::LString),
    Seq(lean_obj::LArray<Html>),
}

/// `Hash`/`Eq` of [`Html`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Html {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Html as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Html as lean_obj::Value>::cast_ref(a),
            <Html as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Html;
}
