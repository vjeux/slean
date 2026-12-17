//! Port of Lean v4.36.0's `src/Lean/Meta/PPGoal.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `ppGoal`, the goal display (`case` tag, hypotheses grouped by
//! type, let-values under the `pp.showLetValues` thresholds, the `⊢`/`|` prefix).

#![forbid(unsafe_code)]

use crate::core::rt::options::{get_bool, get_nat};
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{Int, LString, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _, FormatView};
use lean_types::lean::hygiene::{NameSanitizerState, NameSanitizerStateApi as _};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::{MetavarDecl, MetavarDeclApi as _, MetavarKind};

type R<T> = MetaResult<T>;

crate::static_name! {
    O_AUX_DECLS = "pp.auxDecls";
    O_IMPL_DETAIL_HYPS = "pp.implementationDetailHyps";
    O_SHOW_LET_VALUES = "pp.showLetValues";
    O_SHOW_LET_VALUES_THRESHOLD = "pp.showLetValues.threshold";
    O_SHOW_LET_VALUES_TACTIC_THRESHOLD = "pp.showLetValues.tactic.threshold";
}

const INDENT: i64 = 2;

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

fn nest(f: Format) -> Format {
    Format::nest(Int::from_i64(INDENT), f)
}

fn group(f: Format) -> Format {
    Format::group(f, FlattenBehavior::AllOrNone)
}

/// `format n` for a name (`ToFormat Name`).
fn fmt_name(n: &Name) -> Format {
    let inst = crate::lean_globals::lean::data::format::INST_TO_FORMAT_NAME_LEAN
        .get()
        .clone()
        .into_obj();
    Format::from_obj(lean_obj::closure::Closure::from_obj(inst).apply1(n.clone().into_obj()))
}

/// `ppGoal.shouldShowLetValue tactic e`.
pub fn should_show_let_value(m: &mut MetaM<'_>, tactic: bool, e: &Expr) -> R<bool> {
    if crate::data::vocab::expr2::is_atomic(e) {
        return Ok(true);
    }
    let opts = m.options().clone();
    if get_bool(&opts, O_SHOW_LET_VALUES.get(), false) {
        return Ok(true);
    }
    let threshold = get_nat(&opts, O_SHOW_LET_VALUES_THRESHOLD.get(), 0);
    let threshold = threshold.max(if tactic {
        get_nat(&opts, O_SHOW_LET_VALUES_TACTIC_THRESHOLD.get(), 255)
    } else {
        0
    });
    let threshold = threshold.min(254);
    Ok((lean_types::expr_data::ExprDataApi::approx_depth(e) as usize) <= threshold)
}

/// `addLine fmt`.
fn add_line(fmt: Format) -> Format {
    if matches!(fmt.view(), FormatView::Nil) {
        fmt
    } else {
        app(fmt, text("\n"))
    }
}

/// `getGoalPrefix mvarDecl`.
pub fn get_goal_prefix(decl: &MetavarDecl) -> &'static str {
    if crate::data::vocab::expr3::is_lhs_goal_q(decl.r#type())
        .get()
        .is_some()
    {
        "| "
    } else {
        "⊢ "
    }
}

/// `pushPending ids type? fmt` at ppGoal's indentation.
fn push_pending(m: &mut MetaM<'_>, ids: &[Name], ty: Option<&Expr>, fmt: Format) -> R<Format> {
    push_pending_with(m, Int::from_i64(INDENT), ids, ty, fmt)
}

/// `pushPending ids type? fmt` with the type nested by `indent`.
fn push_pending_with(
    m: &mut MetaM<'_>,
    indent: Int,
    ids: &[Name],
    ty: Option<&Expr>,
    fmt: Format,
) -> R<Format> {
    if ids.is_empty() {
        return Ok(fmt);
    }
    let fmt = add_line(fmt);
    let Some(ty) = ty else {
        return Ok(fmt);
    };
    let type_fmt = crate::meta::basic_misc::exports::pp_expr(m, ty.clone())?;
    // `Format.joinSep ids.reverse (format " ")`.
    let mut joined: Option<Format> = None;
    for id in ids.iter().rev() {
        joined = Some(match joined {
            None => fmt_name(id),
            Some(acc) => app(app(acc, text(" ")), fmt_name(id)),
        });
    }
    let joined = joined.unwrap_or_else(Format::nil);
    let elem = group(app(
        app(joined, text(" :")),
        Format::nest(indent, app(Format::line(), type_fmt)),
    ));
    Ok(app(fmt, elem))
}

/// `ppGoal mvarId`.
pub fn pp_goal(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Format> {
    let mctx = m.mctx().clone();
    let Some(decl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, mvar_id)
        .get()
        .cloned()
    else {
        return Ok(text("unknown goal"));
    };
    let opts = m.options().clone();
    let pp_aux_decls = get_bool(&opts, O_AUX_DECLS.get(), false);
    let pp_impl_detail_hyps = get_bool(&opts, O_IMPL_DETAIL_HYPS.get(), false);
    let tactic = decl.kind() == MetavarKind::SyntheticOpaque;
    // `{ options := opts }`: both maps start as the empty NameMap, `box(1)` (`Impl.leaf`).
    let state = NameSanitizerState::mk(
        opts.clone(),
        slean_rt::containers::tree_map::raw::empty(),
        slean_rt::containers::tree_map::raw::empty(),
    );
    let r = ::lean_obj::retype(crate::data::vocab::local_context::sanitize_names(
        decl.lctx().clone(),
        state,
    ));
    let lctx = LocalContext::from_obj(
        lean_types::Prod::<LocalContext, lean_obj::Obj>::from_obj(r)
            .fst()
            .clone()
            .into_obj(),
    );
    let local_insts = decl.local_instances().clone();
    m.with_local_context(lctx.clone(), local_insts, |m| {
        let mut var_names: Vec<Name> = Vec::new();
        let mut prev_type: Option<Expr> = None;
        let mut fmt = Format::nil();
        let decls: Vec<LocalDecl> = crate::meta::expr_def_eq::local_decls(&lctx);
        for local_decl in decls {
            if (!pp_aux_decls && crate::data::vocab::local_context::is_aux_decl(&local_decl))
                || (!pp_impl_detail_hyps
                    && crate::data::vocab::local_context::is_implementation_detail(&local_decl))
            {
                continue;
            }
            // `ppVars varNames prevType? fmt localDecl`.
            let (user_name, ty, value) = match local_decl.view() {
                LocalDeclView::Cdecl {
                    user_name, r#type, ..
                } => (user_name.clone(), r#type.clone(), None),
                LocalDeclView::Ldecl {
                    user_name,
                    r#type,
                    value,
                    nondep,
                    ..
                } => {
                    if nondep {
                        (user_name.clone(), r#type.clone(), None)
                    } else {
                        (user_name.clone(), r#type.clone(), Some(value.clone()))
                    }
                }
                _ => continue,
            };
            let var_name = slean_init::core_data::init::prelude::name_simp_macro_scopes(user_name);
            match value {
                None => {
                    let ty = m.instantiate_mvars(ty);
                    if prev_type
                        .as_ref()
                        .is_none_or(|p| slean_leanobj::expr_eq::expr_eqv(p, &ty))
                    {
                        var_names.insert(0, var_name);
                        prev_type = Some(ty);
                    } else {
                        let ids: Vec<Name> = var_names.iter().cloned().collect();
                        fmt = push_pending(m, &ids, prev_type.as_ref(), fmt)?;
                        var_names = vec![var_name];
                        prev_type = Some(ty);
                    }
                }
                Some(val) => {
                    let ids: Vec<Name> = var_names.iter().cloned().collect();
                    fmt = push_pending(m, &ids, prev_type.as_ref(), fmt)?;
                    fmt = add_line(fmt);
                    let ty = m.instantiate_mvars(ty);
                    let type_fmt = crate::meta::basic_misc::exports::pp_expr(m, ty)?;
                    let mut elem = app(app(fmt_name(&var_name), text(" : ")), type_fmt);
                    let val = m.instantiate_mvars(val);
                    if should_show_let_value(m, tactic, &val)? {
                        let val_fmt = crate::meta::basic_misc::exports::pp_expr(m, val)?;
                        elem = app(app(elem, text(" :=")), nest(app(Format::line(), val_fmt)));
                    } else {
                        elem = app(elem, text(" := ⋯"));
                    }
                    fmt = app(fmt, group(elem));
                    var_names = Vec::new();
                    prev_type = None;
                }
            }
        }
        let ids: Vec<Name> = var_names.iter().cloned().collect();
        let fmt = push_pending(m, &ids, prev_type.as_ref(), fmt)?;
        let fmt = add_line(fmt);
        let goal_type = m.instantiate_mvars(decl.r#type().clone());
        let type_fmt = crate::meta::basic_misc::exports::pp_expr(m, goal_type)?;
        let fmt = app(app(fmt, text(get_goal_prefix(&decl))), nest(type_fmt));
        match decl.user_name().view() {
            NameView::Anonymous => Ok(fmt),
            _ => {
                let n =
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(decl.user_name());
                Ok(app(app(app(text("case "), fmt_name(&n)), text("\n")), fmt))
            }
        }
    })
}

/// The compiled entries.
pub mod exports {
    /// `ppGoal.pushPending indent ids type? fmt` (private `where` helper of PPGoal.lean's ppGoal,
    /// over ppGoal's `indent`).
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.ppGoal.pushPending", boxed)]
    pub fn push_pending_e(
        m: &mut MetaM<'_>,
        indent: lean_obj::Int,
        ids: lean_types::List<Name>,
        ty: lean_types::Option<Expr>,
        fmt: Format,
    ) -> R<Format> {
        use lean_types::OptionApi as _;
        let ids: Vec<Name> = ids.iter().cloned().collect();
        super::push_pending_with(m, indent, &ids, ty.get(), fmt)
    }

    /// `getGoalPrefix mvarDecl`: `"| "` for a `conv` goal (`isLHSGoal?`), `"⊢ "` otherwise.
    #[lean_obj::lean_export("Lean.Meta.getGoalPrefix", boxed)]
    pub fn get_goal_prefix(
        mvar_decl: &lean_types::lean::metavar_context::MetavarDecl,
    ) -> lean_obj::LString {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        if crate::data::vocab::expr3::is_lhs_goal_q(mvar_decl.r#type())
            .get()
            .is_some()
        {
            lean_obj::LString::new("| ")
        } else {
            lean_obj::LString::new("⊢ ")
        }
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.ppGoal", boxed)]
    pub fn pp_goal(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Format> {
        super::pp_goal(m, mvar_id)
    }
    #[lean_obj::lean_export("Lean.Meta.ppGoal.shouldShowLetValue", boxed, red_arg(x0, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn should_show_let_value(m: &mut MetaM<'_>, tactic: bool, e: &Expr) -> R<bool> {
        super::should_show_let_value(m, tactic, e)
    }
}
