//! Lean module `Lean.Elab.RawTerm.Parser`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.AppSeg")]
#[derive(LeanInhabited)]
#[lean(default =<AppSeg as AppSegApi>:: mk (lean_obj::Nat::from_u64 (0) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<lean_obj::LArray<crate::lean::expr::Expr>>:: new ()))]
pub struct AppSeg {
    pos: lean_obj::Nat,
    r#fn: crate::lean::expr::Expr,
    args: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.Binder")]
#[derive(LeanInhabited)]
#[lean(default =<Binder as BinderApi>:: mk (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>:: none (), false, crate::lean::expr::BinderInfo::Default ,<crate::Option<lean_obj::Nat> as crate::OptionApi<_>>:: none ()))]
pub struct Binder {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    #[lean("value?")]
    value_q: crate::Option<crate::lean::expr::Expr>,
    nondep: bool,
    #[lean(scalar = u8)]
    bi: crate::lean::expr::BinderInfo,
    #[lean("shadowed?")]
    shadowed_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.HoleTeleEntry")]
#[derive(LeanInhabited)]
#[lean(default =<HoleTeleEntry as HoleTeleEntryApi>:: mk (< crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::Option<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>> as crate::OptionApi<_>>:: none ()))]
pub struct HoleTeleEntry {
    r#type: crate::lean::expr::Expr,
    #[lean("letTypeValue?")]
    let_type_value_q: crate::Option<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AppSeg;
    pub struct Binder;
    pub struct HoleTeleEntry;
}
