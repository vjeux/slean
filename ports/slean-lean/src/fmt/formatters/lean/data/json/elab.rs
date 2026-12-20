//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_array_lit;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_JSON_TERM = "Lean.Json.termJson%_";
    K_JSON_OBJECT = "Lean.Json.json{_}";
    K_JSON_FIELD = "Lean.Json.jsonField";
    K_JSON_IDENT = "Lean.Json.jsonIdent";
    K_JSON_ARRAY = "Lean.Json.json[_]";
    K_JSON_NUM = "Lean.Json.json-_";
    K_JSON_SCIENTIFIC = "Lean.Json.json-__1";
    K_JSON_STR = "Lean.Json.json_";
    K_IDENT = "ident";
    K_STR = "str";
    K_NUM = "num";
    K_SCIENTIFIC = "scientific";
}

#[lean_obj::builtin_fmt(
    "Lean.Json.termJson%_",
    decl = "Lean.Fmt.fmtJsonTerm",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonTerm", boxed)]
pub fn fmt_json_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_TERM.get()))?;
        let json_tk = fmt(m, arg(&stx, 0))?;
        let json = fmt(m, arg(&stx, 1))?;
        Ok(l::pseudo_application(
            &[json_tk, json],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.json{_}",
    decl = "Lean.Fmt.fmtJsonObject",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonObject", boxed)]
pub fn fmt_json_object(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_OBJECT.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let fields = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        let format = l::SepArrayFormat::JoinUsingSep {
            after_elem: None,
            after_sep: Some(p::nl()),
            trailing_sep: l::TrailingSep::ExcludeTrailingSep,
        };
        let fields = l::sep_array(",", fields, &format);
        Ok(l::bracketed(
            lb_tk,
            fields,
            rb_tk,
            l::BracketFormat::sparse(p::nl()),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.jsonField",
    decl = "Lean.Fmt.fmtJsonField",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonField", boxed)]
pub fn fmt_json_field(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_FIELD.get()))?;
        let key = arg_of(&stx, 0, K_JSON_IDENT.get())?;
        let key = fmt(m, key)?;
        let colon_tk = fmt(m, arg(&stx, 1))?;
        let value = fmt(m, arg(&stx, 2))?;
        let lhs = l::atomic(&[p::hard_nested(key), colon_tk]);
        Ok(p::maybe_flattened(p::sticky_combine(
            lhs,
            p::nl(),
            p::nested,
            value,
            true,
        )))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.jsonIdent",
    decl = "Lean.Fmt.fmtJsonIdent",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonIdent", boxed)]
pub fn fmt_json_ident(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_IDENT.get()))?;
        let key = arg(&stx, 0);
        check(is_of_kind(&key, K_IDENT.get()) || is_of_kind(&key, K_STR.get()))?;
        fmt(m, key)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.json[_]",
    decl = "Lean.Fmt.fmtJsonArray",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:52"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonArray", boxed)]
pub fn fmt_json_array(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_ARRAY.get()))?;
        fmt_array_lit(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}

/// `$[-%$minusTk?]? $n:k`: the number, prefixed by its optional minus sign.
fn signed_number(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    let minus_tk = opt_of(stx, 0, None)?;
    let n = arg_of(stx, 1, k)?;
    let minus_tk = fmt_opt(m, minus_tk)?;
    let n = fmt(m, n)?;
    Ok(l::prefix_operator(
        minus_tk,
        n,
        l::PrefixOperatorFormat::WithoutSpacing,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Json.json-_",
    decl = "Lean.Fmt.fmtJsonNum",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:57"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonNum", boxed)]
pub fn fmt_json_num(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_NUM.get()))?;
        signed_number(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.json-__1",
    decl = "Lean.Fmt.fmtJsonScientific",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:65"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonScientific", boxed)]
pub fn fmt_json_scientific(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_SCIENTIFIC.get()))?;
        signed_number(m, &stx, K_SCIENTIFIC.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Json.json_",
    decl = "Lean.Fmt.fmtJsonStr",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Json/Elab.lean:73"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtJsonStr", boxed)]
pub fn fmt_json_str(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_JSON_STR.get()))?;
        let s = arg_of(&stx, 0, K_STR.get())?;
        fmt(m, s)
    })
}
