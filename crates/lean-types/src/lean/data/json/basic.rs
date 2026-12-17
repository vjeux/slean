//! Lean module `Lean.Data.Json.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Json")]
#[derive(LeanInhabited)]
#[lean(default = <Json as JsonApi>::null())]
pub enum Json {
    Null,
    Bool {
        b: bool,
    },
    Num {
        n: JsonNumber,
    },
    Str {
        s: lean_obj::LString,
    },
    Arr {
        elems: lean_obj::LArray<Json>,
    },
    #[lean(fn = obj_)]
    Obj {
        kv_pairs: crate::lean_std::data::tree_map::raw::basic::Raw<lean_obj::LString, Json>,
    },
}

#[lean_obj::lean_enum("Lean.Json.Structured")]
pub enum Structured {
    Arr {
        elems: lean_obj::LArray<Json>,
    },
    #[lean(fn = obj_)]
    Obj {
        kv_pairs: crate::lean_std::data::tree_map::raw::basic::Raw<lean_obj::LString, Json>,
    },
}

#[lean_obj::lean_struct("Lean.JsonNumber")]
#[derive(LeanHashable, LeanDecidableEq)]
pub struct JsonNumber {
    mantissa: lean_obj::Int,
    exponent: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Json;
    pub struct Structured;
    pub struct JsonNumber;
}
