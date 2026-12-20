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
    pub(crate) use crate::elab::quot::{arg, args, is_none, is_of_kind, matches_null};
    pub(crate) use crate::fmt::basic::{
        fmt, fmt_array, fmt_atomic, fmt_opt, fmt_sep_array, fmt_tsep_array,
    };
    pub(crate) use crate::fmt::error::{R, partial_formatter};
    pub(crate) use crate::fmt::layouts as l;
    pub(crate) use crate::fmt::primitives as p;
    pub(crate) use lean_obj::Obj;
    pub(crate) use lean_types::init::prelude::{Name, Syntax};
    pub(crate) use lean_types::lean::fmt::fmt_m::attribute::{
        Context, InfixOperation, InfixOperationApi as _, InfixOperationPrecs,
        InfixOperationPrecsApi as _, State, TaggedDoc,
    };
    pub(crate) use lean_types::monad::FmtM;

    /// Runs `f` on a handle over `ctx` and `st`: the `EStateM.Result` a compiled caller of a
    /// formatter (`TaggedDoc`) or of a conditional formatter (`Option Conditional`) gets.
    pub(crate) fn run<T: lean_obj::Value>(
        ctx: &Context,
        st: State,
        f: impl FnOnce(&mut FmtM<'_>) -> R<T>,
    ) -> Obj {
        let mut m = FmtM::new(ctx, st);
        let r = f(&mut m);
        m.result(r)
    }

    /// Calls the exported formatter `f` on `stx` from a FmtM body: how a formatter is passed where
    /// Lean passes a `Fmt` value (`&|m, stx| call_fmt(m, fmt_x, stx)`).
    pub(crate) fn call_fmt(
        m: &mut FmtM<'_>,
        f: fn(Syntax, &Context, State) -> Obj,
        stx: Syntax,
    ) -> R<TaggedDoc> {
        let st = m.take_state();
        let r = f(stx, m.ctx(), st);
        m.finish(r)
    }

    /// `throw .partialFormatter` unless `ok`: a quotation pattern that does not match.
    pub(crate) fn check(ok: bool) -> R<()> {
        if ok { Ok(()) } else { Err(partial_formatter()) }
    }

    /// `$x:k` at argument `i` of `stx`, `k` a node kind: the argument, of kind `k`.
    pub(crate) fn arg_of(stx: &Syntax, i: usize, k: &Name) -> R<Syntax> {
        let a = arg(stx, i);
        check(is_of_kind(&a, k))?;
        Ok(a)
    }

    /// `$[...]?` at argument `i` of `stx` with `n` syntax inside: `None` for an empty null node,
    /// else the null node, which must have `n` arguments.
    pub(crate) fn opt_group(stx: &Syntax, i: usize, n: usize) -> R<Option<Syntax>> {
        let a = arg(stx, i);
        if is_none(&a) {
            return Ok(None);
        }
        check(matches_null(&a, n))?;
        Ok(Some(a))
    }

    /// `$[$x]?` (`k` none, or a category) or `$[$x:k]?` (`k` a node kind) at argument `i`.
    pub(crate) fn opt_of(stx: &Syntax, i: usize, k: Option<&Name>) -> R<Option<Syntax>> {
        let Some(g) = opt_group(stx, i, 1)? else {
            return Ok(None);
        };
        let x = arg(&g, 0);
        if let Some(k) = k {
            check(is_of_kind(&x, k))?;
        }
        Ok(Some(x))
    }

    /// A `Fmt.InfixOperation` literal: `sparse` and `precs?` (`prec`, `lhsPrec`, `rhsPrec`), the
    /// other fields Lean's defaults.
    pub(crate) fn infix_operation(sparse: bool, precs: Option<(u64, u64, u64)>) -> InfixOperation {
        use lean_types::OptionApi as _;
        let default = <InfixOperation as lean_types::derive::Inhabited>::default_value();
        let precs = match precs {
            Some((prec, lhs, rhs)) => lean_types::Option::some(InfixOperationPrecs::mk(
                lean_obj::Nat::from_u64(prec),
                lean_obj::Nat::from_u64(lhs),
                lean_obj::Nat::from_u64(rhs),
            )),
            None => lean_types::Option::none(),
        };
        InfixOperation::mk(sparse, false, precs, default.extended_chain_kinds().clone())
    }
}
