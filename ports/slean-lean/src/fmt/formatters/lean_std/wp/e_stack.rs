//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/WP/EStack.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the `EStack⟨…⟩` and `estack⟨…⟩` notations of `Std.WP`.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ESTACK_TYPE = "Std.WP.termEStack⟨_⟩";
    K_ESTACK_VALUE = "Std.WP.termEstack⟨_⟩";
}

/// `lb $elems,* rb`: the elements as the arguments of a meta application.
fn meta_application_of_sep_array(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, arg(stx, 0))?;
    let elems = fmt_tsep_array(m, &args(&arg(stx, 1)))?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    let elems = l::MetaApplicationTerm::of_sep_array(&elems);
    Ok(l::meta_application(lb_tk, &elems, rb_tk))
}

#[lean_obj::builtin_fmt(
    "Std.WP.termEStack⟨_⟩",
    decl = "Lean.Fmt.fmtEStackType",
    lean_src = "Lean/Fmt/Formatters/Std/WP/EStack.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEStackType", boxed)]
pub fn fmt_e_stack_type(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ESTACK_TYPE.get()))?;
        meta_application_of_sep_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.WP.termEstack⟨_⟩",
    decl = "Lean.Fmt.fmtEStackValue",
    lean_src = "Lean/Fmt/Formatters/Std/WP/EStack.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEStackValue", boxed)]
pub fn fmt_e_stack_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ESTACK_VALUE.get()))?;
        meta_application_of_sep_array(m, &stx)
    })
}
