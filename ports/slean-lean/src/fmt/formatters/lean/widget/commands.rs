//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Widget/Commands.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_WIDGET_CMD = "Lean.Widget.widgetCmd";
    K_WIDGET_INSTANCE_SPEC = "Lean.Widget.widgetInstanceSpec";
    K_ADD_WIDGET_SPEC = "Lean.Widget.addWidgetSpec";
    K_ERASE_WIDGET_SPEC = "Lean.Widget.eraseWidgetSpec";
    K_SHOW_WIDGET_SPEC = "Lean.Widget.showWidgetSpec";
    K_SHOW_PANEL_WIDGETS_CMD = "Lean.Widget.showPanelWidgetsCmd";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_IDENT = "ident";
}

/// `fmtWidgetInstanceSpec`: formats the `<mod> with <props>` widget instance specification,
/// prefixed by `head`.
pub fn fmt_widget_instance_spec(
    m: &mut FmtM<'_>,
    head: TaggedDoc,
    r#mod: Syntax,
    with_tk_q: Option<Syntax>,
    props_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let r#mod = fmt(m, r#mod)?;
    let with_tk_q = fmt_opt(m, with_tk_q)?;
    let props_q = fmt_opt(m, props_q)?;
    let lhs = l::pseudo_application(&[head, r#mod], l::PseudoApplicationFormat::default());
    let with = l::keyword_prefixed_term(with_tk_q, props_q, l::KeywordPrefixedTermFormat::Sticky);
    Ok(l::blocks(
        &[lhs.into(), with.into()],
        l::BlocksFormat::default(),
    ))
}

/// The `widgetInstanceSpec` node `$mod:ident $[with%$withTk? $props?:term]?` at argument 1 of
/// `stx`: the module and the optional `with` clause.
fn widget_instance_spec(stx: &Syntax) -> R<(Syntax, Option<Syntax>, Option<Syntax>)> {
    let spec = arg_of(stx, 1, K_WIDGET_INSTANCE_SPEC.get())?;
    let r#mod = arg_of(&spec, 0, K_IDENT.get())?;
    let (with_tk, props) = match opt_group(&spec, 1, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    };
    Ok((r#mod, with_tk, props))
}

#[lean_obj::builtin_fmt(
    "Lean.Widget.widgetCmd",
    decl = "Lean.Fmt.fmtWidgetCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Widget/Commands.lean:30"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWidgetCmd", boxed)]
pub fn fmt_widget_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WIDGET_CMD.get()))?;
        let (r#mod, with_tk, props) = widget_instance_spec(&stx)?;
        let widget_tk = fmt(m, arg(&stx, 0))?;
        fmt_widget_instance_spec(m, widget_tk, r#mod, with_tk, props)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Widget.addWidgetSpec",
    decl = "Lean.Fmt.fmtAddWidgetSpec",
    lean_src = "Lean/Fmt/Formatters/Lean/Widget/Commands.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAddWidgetSpec", boxed)]
pub fn fmt_add_widget_spec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ADD_WIDGET_SPEC.get()))?;
        let attr_kind = arg_of(&stx, 0, K_ATTR_KIND.get())?;
        let (r#mod, with_tk, props) = widget_instance_spec(&stx)?;
        let attr_kind = fmt(m, attr_kind)?;
        fmt_widget_instance_spec(m, attr_kind, r#mod, with_tk, props)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Widget.eraseWidgetSpec",
    decl = "Lean.Fmt.fmtEraseWidgetSpec",
    lean_src = "Lean/Fmt/Formatters/Lean/Widget/Commands.lean:42"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEraseWidgetSpec", boxed)]
pub fn fmt_erase_widget_spec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ERASE_WIDGET_SPEC.get()))?;
        let r#mod = arg_of(&stx, 1, K_IDENT.get())?;
        let minus_tk = fmt(m, arg(&stx, 0))?;
        let r#mod = fmt(m, r#mod)?;
        Ok(l::prefix_operator(
            minus_tk,
            r#mod,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Widget.showWidgetSpec",
    decl = "Lean.Fmt.fmtShowWidgetSpec",
    lean_src = "Lean/Fmt/Formatters/Lean/Widget/Commands.lean:50"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowWidgetSpec", boxed)]
pub fn fmt_show_widget_spec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_WIDGET_SPEC.get()))?;
        let spec = arg(&stx, 0);
        check(
            is_of_kind(&spec, K_ADD_WIDGET_SPEC.get())
                || is_of_kind(&spec, K_ERASE_WIDGET_SPEC.get()),
        )?;
        fmt(m, spec)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Widget.showPanelWidgetsCmd",
    decl = "Lean.Fmt.fmtShowPanelWidgetsCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Widget/Commands.lean:56"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowPanelWidgetsCmd", boxed)]
pub fn fmt_show_panel_widgets_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_PANEL_WIDGETS_CMD.get()))?;
        let show_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let specs = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let specs = l::collection(lb_tk, ",", specs, rb_tk, l::ArrayLitFormat::default());
        Ok(l::pseudo_application(
            &[show_tk, specs],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
