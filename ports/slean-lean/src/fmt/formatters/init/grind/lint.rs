//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Lint.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GRIND_LINT_CHECK = "Lean.Grind.grindLintCheck";
    K_GRIND_LINT_INSPECT = "Lean.Grind.grindLintInspect";
    K_GRIND_LINT_MUTE = "Lean.Grind.grindLintMute";
    K_GRIND_LINT_SKIP = "Lean.Grind.grindLintSkip";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `#[head] ++ tail`.
fn prepend(head: TaggedDoc, tail: Vec<TaggedDoc>) -> Vec<TaggedDoc> {
    let mut terms = vec![head];
    terms.extend(tail);
    terms
}

#[lean_obj::builtin_fmt(
    "Lean.Grind.grindLintCheck",
    decl = "Lean.Fmt.fmtGrindLintCheck",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Lint.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLintCheck", boxed)]
pub fn fmt_grind_lint_check(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LINT_CHECK.get()))?;
        let (in_tk, module_tk, ids) = match opt_group(&stx, 3, 3)? {
            Some(g) => (
                Some(arg(&g, 0)),
                opt_of(&g, 1, None)?,
                Some(args(&arg(&g, 2))),
            ),
            None => (None, None, None),
        };
        let grind_lint_tk = fmt(m, arg(&stx, 0))?;
        let check_tk = fmt(m, arg(&stx, 1))?;
        let cfg_items = fmt_array(m, &args(&arg(&stx, 2)))?;
        let in_tk = fmt_opt(m, in_tk)?;
        let module_tk = fmt_opt(m, module_tk)?;
        let ids = fmt_array(m, &ids.unwrap_or_default())?;
        let keyword = l::spaced_atomic(&[grind_lint_tk, check_tk]);
        let check = pseudo_app(&prepend(keyword, cfg_items));
        let in_keyword = l::spaced_atomic(&[in_tk, module_tk]);
        let in_ = pseudo_app(&prepend(in_keyword, ids));
        Ok(pseudo_app(&[check, in_]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Grind.grindLintInspect",
    decl = "Lean.Fmt.fmtGrindLintInspect",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Lint.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLintInspect", boxed)]
pub fn fmt_grind_lint_inspect(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LINT_INSPECT.get()))?;
        let grind_lint_tk = fmt(m, arg(&stx, 0))?;
        let inspect_tk = fmt(m, arg(&stx, 1))?;
        let cfg_items = fmt_array(m, &args(&arg(&stx, 2)))?;
        let ids = fmt_array(m, &args(&arg(&stx, 3)))?;
        let keyword = l::spaced_atomic(&[grind_lint_tk, inspect_tk]);
        let inspect = pseudo_app(&prepend(keyword, cfg_items));
        Ok(pseudo_app(&prepend(inspect, ids)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Grind.grindLintMute",
    decl = "Lean.Fmt.fmtGrindLintMute",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Lint.lean:49"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLintMute", boxed)]
pub fn fmt_grind_lint_mute(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LINT_MUTE.get()))?;
        let grind_lint_tk = fmt(m, arg(&stx, 0))?;
        let mute_tk = fmt(m, arg(&stx, 1))?;
        let ids = fmt_array(m, &args(&arg(&stx, 2)))?;
        let keyword = l::spaced_atomic(&[grind_lint_tk, mute_tk]);
        Ok(pseudo_app(&prepend(keyword, ids)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Grind.grindLintSkip",
    decl = "Lean.Fmt.fmtGrindLintSkip",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Lint.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLintSkip", boxed)]
pub fn fmt_grind_lint_skip(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LINT_SKIP.get()))?;
        let suffix_tk = opt_of(&stx, 2, None)?;
        let grind_lint_tk = fmt(m, arg(&stx, 0))?;
        let skip_tk = fmt(m, arg(&stx, 1))?;
        let suffix_tk = fmt_opt(m, suffix_tk)?;
        let ids = fmt_array(m, &args(&arg(&stx, 3)))?;
        let keyword = l::spaced_atomic(&[grind_lint_tk, skip_tk, suffix_tk]);
        Ok(pseudo_app(&prepend(keyword, ids)))
    })
}
