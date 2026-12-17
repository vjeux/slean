//! Lean module `Lake.Util.Binder`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.BinderSyntaxView")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <BinderSyntaxView as BinderSyntaxViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::lean::expr::BinderInfo as crate::derive::Inhabited>::default_value(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none()))]
pub struct BinderSyntaxView {
    r#ref: crate::init::prelude::Syntax,
    id: crate::init::prelude::TSyntax,
    r#type: crate::init::prelude::TSyntax,
    #[lean(scalar = u8)]
    info: crate::lean::expr::BinderInfo,
    #[lean("modifier?")]
    modifier_q: crate::Option<crate::init::prelude::TSyntax>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BinderSyntaxView;
}
