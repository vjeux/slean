//! Ports of Lean v4.38.0-rc2's `Lean.Fmt.Formatters` (`src/Lean/Fmt/Formatters/`, Copyright Lean
//! FRO, Apache 2.0): the formatters of Lean's builtin syntax (`@[builtin_fmt]` and its siblings).
//!
//! A syntax quotation pattern ports to the checks its compiled code makes (`Lean/Elab/Quotation.lean`,
//! `getHeadInfo`): a node checks its kind only (`isOfKind`; a null node its arity,
//! `matchesNull`), an atom is never checked, and `$x:k` checks the kind `k` unless `k` is a syntax
//! category. Every check runs before the right-hand side.

pub mod init;
pub mod lean;
pub mod lean_std;

/// What the formatter files share.
pub(crate) mod prelude {
    pub(crate) use crate::elab::quot::{
        arg, args, get_optional, is_none, is_of_kind, matches_null,
    };
    pub(crate) use lean_obj::Obj;
    pub(crate) use lean_types::init::prelude::{Name, Syntax};
    pub(crate) use lean_types::lean::fmt::fmt_m::attribute::{Context, State, TaggedDoc};
    pub(crate) use lean_types::lean::fmt::fmt_m::error::Error;
    pub(crate) use lean_types::monad::FmtM;

    /// A formatter's result.
    pub(crate) type R<T> = Result<T, Error>;

    /// Runs `f` on a handle over `ctx` and `st`: the `EStateM.Result` a compiled caller of a
    /// formatter gets.
    pub(crate) fn run(
        ctx: &Context,
        st: State,
        f: impl FnOnce(&mut FmtM<'_>) -> R<TaggedDoc>,
    ) -> Obj {
        let mut m = FmtM::new(ctx, st);
        let r = f(&mut m);
        m.result(r)
    }
}
