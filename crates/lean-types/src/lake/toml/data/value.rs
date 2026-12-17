//! Lean module `Lake.Toml.Data.Value`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.Toml.Value")]
#[derive(LeanInhabited)]
#[lean(default = <Value as ValueApi>::string(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::LString::new("")))]
pub enum Value {
    String {
        r#ref: crate::init::prelude::Syntax,
        s: lean_obj::LString,
    },
    Integer {
        r#ref: crate::init::prelude::Syntax,
        n: lean_obj::Int,
    },
    Float {
        r#ref: crate::init::prelude::Syntax,
        n: f64,
    },
    Boolean {
        r#ref: crate::init::prelude::Syntax,
        b: bool,
    },
    DateTime {
        r#ref: crate::init::prelude::Syntax,
        dt: crate::lake::toml::data::date_time::DateTime,
    },
    Array {
        r#ref: crate::init::prelude::Syntax,
        xs: lean_obj::LArray<Value>,
    },
    #[lean("table'", fn = table_prime)]
    Table {
        r#ref: crate::init::prelude::Syntax,
        xs: crate::lake::toml::data::dict::RBDict<crate::init::prelude::Name, Value>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Value;
}
