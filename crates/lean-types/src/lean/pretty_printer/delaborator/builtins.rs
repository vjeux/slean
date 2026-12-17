//! Lean module `Lean.PrettyPrinter.Delaborator.Builtins`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.PrettyPrinter.Delaborator.AppImplicitArg")]
#[derive(LeanInhabited)]
#[lean(default = <AppImplicitArg as AppImplicitArgApi>::skip())]
pub enum AppImplicitArg {
    Skip,
    Regular {
        s: crate::init::prelude::TSyntax,
    },
    Optional {
        name: crate::init::prelude::Name,
        s: crate::init::prelude::TSyntax,
    },
    Named {
        s: crate::init::prelude::TSyntax,
    },
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.ParamKind")]
#[derive(LeanInhabited)]
#[lean(default = <ParamKind as ParamKindApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::BinderInfo as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), false))]
pub struct ParamKind {
    name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    b_info: crate::lean::expr::BinderInfo,
    def_val: crate::Option<crate::lean::expr::Expr>,
    is_auto_param: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AppImplicitArg;
    pub struct ParamKind;
}
