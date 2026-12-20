//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Data/Options.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{fmt_decl_with_decl_modifiers, fmt_decl_with_modifiers};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REGISTER_BUILTIN_OPTION = "Lean.Option.registerBuiltinOption";
    K_REGISTER_OPTION = "Lean.Option.registerOption";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers";
    K_IDENT = "ident";
}

/// `fmtOptionRegistration`: formats `<keyword> <name> : <type> := <decl>`, the shared shape of the
/// option registrations.
pub fn fmt_option_registration(
    m: &mut FmtM<'_>,
    register_tk: Syntax,
    name: Syntax,
    colon_tk: Syntax,
    type_: Syntax,
    colon_eq_tk: Syntax,
    decl: Syntax,
) -> R<TaggedDoc> {
    let register_tk = fmt(m, register_tk)?;
    let name = fmt(m, name)?;
    let colon_tk = fmt(m, colon_tk)?;
    let type_ = fmt(m, type_)?;
    let colon_eq_tk = fmt(m, colon_eq_tk)?;
    let decl = fmt(m, decl)?;
    let signature = l::global_signature(&[register_tk, name], &[], colon_tk, type_);
    Ok(l::assignment_declaration(
        signature,
        colon_eq_tk,
        decl,
        false,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Option.registerBuiltinOption",
    decl = "Lean.Fmt.fmtRegisterBuiltinOption",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Options.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterBuiltinOption", boxed)]
pub fn fmt_register_builtin_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_BUILTIN_OPTION.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let visibility = opt_of(&stx, 1, None)?;
        let name = arg_of(&stx, 3, K_IDENT.get())?;
        let option = fmt_option_registration(
            m,
            arg(&stx, 2),
            name,
            arg(&stx, 4),
            arg(&stx, 5),
            arg(&stx, 6),
            arg(&stx, 7),
        )?;
        fmt_decl_with_modifiers(m, doc_comment, None, &[visibility], option)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Option.registerOption",
    decl = "Lean.Fmt.fmtRegisterOption",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Options.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterOption", boxed)]
pub fn fmt_register_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_OPTION.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let name = arg_of(&stx, 2, K_IDENT.get())?;
        let option = fmt_option_registration(
            m,
            arg(&stx, 1),
            name,
            arg(&stx, 3),
            arg(&stx, 4),
            arg(&stx, 5),
            arg(&stx, 6),
        )?;
        fmt_decl_with_decl_modifiers(m, decl_modifiers, option)
    })
}
