//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Time/Notation/Spec.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DATESPEC = "Std.Time.termDatespec(_)";
    K_DATESPEC_WITH_CONFIG = "Std.Time.termDatespec(_,_)";
    K_STR = "str";
}

/// `name(%$lbTk $spec:str )%$rbTk`, after its kind check: a meta application of the spec (the
/// body shared by this module's and `Std.Time.Notation`'s formatters).
pub(crate) fn fmt_spec_application(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let spec = arg_of(stx, 1, K_STR.get())?;
    let lb_tk = fmt(m, arg(stx, 0))?;
    let spec = fmt(m, spec)?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    Ok(l::meta_application(
        lb_tk,
        &[l::MetaApplicationTerm::Elems(vec![spec])],
        rb_tk,
    ))
}

/// `name(%$lbTk $spec:str ,%$commaTk $arg:term )%$rbTk`, after its kind check: a meta
/// application of the spec and the argument.
pub(crate) fn fmt_spec_application_with_arg(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let spec = arg_of(stx, 1, K_STR.get())?;
    let lb_tk = fmt(m, arg(stx, 0))?;
    let spec = fmt(m, spec)?;
    let comma_tk = fmt(m, arg(stx, 2))?;
    let arg_ = fmt(m, arg(stx, 3))?;
    let rb_tk = fmt(m, arg(stx, 4))?;
    Ok(l::meta_application(
        lb_tk,
        &[
            l::MetaApplicationTerm::Elems(vec![spec]),
            l::MetaApplicationTerm::Sep(comma_tk),
            l::MetaApplicationTerm::Elems(vec![arg_]),
        ],
        rb_tk,
    ))
}

#[lean_obj::builtin_fmt(
    "Std.Time.termDatespec(_)",
    decl = "Lean.Fmt.fmtDatespec",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation/Spec.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDatespec", boxed)]
pub fn fmt_datespec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DATESPEC.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termDatespec(_,_)",
    decl = "Lean.Fmt.fmtDatespecWithConfig",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation/Spec.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDatespecWithConfig", boxed)]
pub fn fmt_datespec_with_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DATESPEC_WITH_CONFIG.get()))?;
        fmt_spec_application_with_arg(m, &stx)
    })
}
