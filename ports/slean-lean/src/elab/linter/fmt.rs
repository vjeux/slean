//! Port of Lean v4.38.0-rc2's `src/Lean/Linter/Fmt.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): `linter.fmt.missing` and
//! `linter.fmt.missing.ignorePrivate` options and `fmtMissing` linter registration.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Syntax;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::elab::command::{Linter, LinterApi as _};

crate::builtin_options! {
    namespace "Lean.Linter";
    #[lean_obj::lean_export("_private.Lean.Linter.Fmt.0.Lean.Linter.initFn._@.Lean.Linter.Fmt.2648254671._hygCtx._hyg.4", io, boxed)]
    init_fn_linter_fmt_missing = "linter.fmt.missing": Bool = false,
        "enable the 'missing formatter' linter";
    #[lean_obj::lean_export("_private.Lean.Linter.Fmt.0.Lean.Linter.initFn._@.Lean.Linter.Fmt.2307285549._hygCtx._hyg.4", io, boxed)]
    init_fn_linter_fmt_missing_ignore_private = "linter.fmt.missing.ignorePrivate": Bool = false,
        "make the 'missing formatter' linter ignore syntax with a private node kind, which is what `local syntax`, `local macro` and `local notation` produce";
}

/// `Lean.Linter.fmtMissing : Linter`.
#[lean_obj::lean_export("Lean.Linter.fmtMissing", module = "Lean.Linter.Fmt")]
pub fn fmt_missing() -> Linter {
    let run = Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(1, |_m, mut args| {
        let _stx = Syntax::from_obj(args.pop().expect("one argument"));
        Ok(Obj::boxed(0))
    });
    Linter::mk(run.into_obj(), name(&["Lean", "Linter", "fmtMissing"]))
}

/// `builtin_initialize addLinter fmtMissing`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Fmt.0.Lean.Linter.initFn._@.Lean.Linter.Fmt.830761699._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_fmt_missing() -> Result<(), IoError> {
    crate::elab::command::add_linter(fmt_missing()).map(drop)
}
