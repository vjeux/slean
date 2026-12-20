//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Extra.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the syntax of `Lean.Parser.Extra`.

use crate::fmt::common_formatters::fmt_named_argument_term_q;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REGISTER_PARSER_ALIAS = "Lean.termRegister_parser_alias(Kind:=_)______";
    K_GROUP = "group";
    K_IDENT = "ident";
    K_STR = "str";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

#[lean_obj::builtin_fmt(
    "hygieneInfo",
    decl = "Lean.Fmt.fmtHygieneInfo",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Extra.lean:20"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHygieneInfo", boxed, red_arg(x2))]
pub fn fmt_hygiene_info(_stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |_| Ok(p::empty()))
}

#[lean_obj::builtin_fmt(
    "hexnum",
    decl = "Lean.Fmt.fmtHexnum",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Extra.lean:23"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHexnum", boxed)]
pub fn fmt_hexnum(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.termRegister_parser_alias(Kind:=_)______",
    decl = "Lean.Fmt.fmtRegisterParserAlias",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Extra.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterParserAlias", boxed)]
pub fn fmt_register_parser_alias(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_PARSER_ALIAS.get()))?;
        // `$[(%$lbTk? kind%$kindTk? :=%$colonEqTk? $kind?:term )%$rbTk?]?`: a `group` node.
        let (lb_tk, kind_tk, colon_eq_tk, kind, rb_tk) = match opt_of(&stx, 1, Some(K_GROUP.get()))?
        {
            Some(g) => (
                Some(arg(&g, 0)),
                Some(arg(&g, 1)),
                Some(arg(&g, 2)),
                Some(arg(&g, 3)),
                Some(arg(&g, 4)),
            ),
            None => (None, None, None, None, None),
        };
        let alias_name = opt_of(&stx, 2, Some(K_STR.get()))?;
        let decl_name = arg_of(&stx, 3, K_IDENT.get())?;
        let info = opt_of(&stx, 4, None)?;
        let register_tk = fmt(m, arg(&stx, 0))?;
        let named_kind = fmt_named_argument_term_q(m, lb_tk, kind_tk, colon_eq_tk, kind, rb_tk)?;
        let alias_name = fmt_opt(m, alias_name)?;
        let decl_name = fmt(m, decl_name)?;
        let info = fmt_opt(m, info)?;
        let registration = pseudo_app(&[register_tk, named_kind]);
        Ok(pseudo_app(&[registration, alias_name, decl_name, info]))
    })
}
