//! Port of Lean v4.38.0-rc2's `src/Lean/Linter/Fmt.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): `linter.fmt.missing` and
//! `linter.fmt.missing.ignorePrivate` options and `fmtMissing` linter.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _, PosRawApi as _, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::command::{ContextApi as _, Linter, LinterApi as _, StateApi as _};
use lean_types::lean::elab::info_tree::types::{
    ChoiceResolutionInfoApi as _, InfoStateApi as _, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::fmt::fmt_m::attribute::{
    FmtContext, FmtContextApi as _, MissingChoiceResolution, MissingChoiceResolutionApi as _,
    MissingFormatter, MissingFormatterApi as _, PartialFormatter, PartialFormatterApi as _,
    StateApi as _,
};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::monad::CommandM;
use lean_types::{List, ListApi as _, Option as LOption, OptionApi as _};

crate::builtin_options! {
    namespace "Lean.Linter";
    #[lean_obj::lean_export("_private.Lean.Linter.Fmt.0.Lean.Linter.initFn._@.Lean.Linter.Fmt.2648254671._hygCtx._hyg.4", io, boxed)]
    init_fn_linter_fmt_missing = "linter.fmt.missing": Bool = false,
        "enable the 'missing formatter' linter";
    #[lean_obj::lean_export("_private.Lean.Linter.Fmt.0.Lean.Linter.initFn._@.Lean.Linter.Fmt.2307285549._hygCtx._hyg.4", io, boxed)]
    init_fn_linter_fmt_missing_ignore_private = "linter.fmt.missing.ignorePrivate": Bool = false,
        "make the 'missing formatter' linter ignore syntax with a private node kind, which is what `local syntax`, `local macro` and `local notation` produce";
}

fn is_ignored_kind(opts: &Options, kind: &Name) -> bool {
    let null_k = name(&["null"]);
    if kind == &null_k {
        return true;
    }
    let ignore_priv = crate::data::data::options::get_bool(
        opts,
        &name(&["linter", "fmt", "missing", "ignorePrivate"]),
        false,
    );
    ignore_priv && crate::core::private_name::is_private_name(kind)
}

fn syntax_of_range(r: &Range) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, SyntaxApi as _};
    Syntax::atom(
        SourceInfo::synthetic(r.start().clone(), r.stop().clone(), false),
        LString::new(""),
    )
}

fn find_choice_in_tree(tree: &InfoTree, range: &Range) -> Option<Obj> {
    match tree.view() {
        InfoTreeView::Context { t, .. } => find_choice_in_tree(t, range),
        InfoTreeView::Node { i, children } => {
            if let InfoView::OfChoiceResolutionInfo { i: cr } = i.view() {
                if let Some(cr_range) = crate::fmt::primitives::syntax_range(cr.stx()) {
                    if cr_range.start().byte_idx() == range.start().byte_idx()
                        && cr_range.stop().byte_idx() == range.stop().byte_idx()
                    {
                        return Some(cr.clone().into_obj());
                    }
                }
            }
            let arr = crate::data::data::persistent_array::to_array(children);
            for child in arr.iter() {
                if let Some(found) = find_choice_in_tree(child, range) {
                    return Some(found);
                }
            }
            None
        }
        InfoTreeView::Hole { .. } => None,
    }
}

fn and_list_md(
    items: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    match items.len() {
        0 => crate::m!(""),
        1 => items.into_iter().next().unwrap(),
        2 => {
            let mut it = items.into_iter();
            let a = it.next().unwrap();
            let b = it.next().unwrap();
            crate::m!(a, " and ", b)
        }
        _ => {
            let last_idx = items.len() - 1;
            let mut acc = crate::m!("");
            for (i, item) in items.into_iter().enumerate() {
                if i == 0 {
                    acc = item;
                } else if i == last_idx {
                    acc = crate::m!(acc, ", and ", item);
                } else {
                    acc = crate::m!(acc, ", ", item);
                }
            }
            acc
        }
    }
}

fn check_missing_formatter(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    use lean_types::lean::linter::init::LinterOptionsApi as _;
    use slean_rt::containers::HashMapExt as _;
    let env = m.with_state(|s| s.env().clone());
    let text = m.ctx().file_map().clone();
    let opts = crate::core::rt::log::get_linter_options(m)
        .to_options()
        .clone();
    let info_state = m.with_state(|s| s.info_state().clone());
    let trees_arr = crate::data::data::persistent_array::to_array(info_state.trees());
    let line_infos = crate::fmt::line_info::collect_syntax_line_infos(&stx);
    let resolve_choice = Closure::from_fn_with(vec![trees_arr.into_obj()], 1, |caps, args| {
        let range = Range::cast_ref(&args[0]);
        let trees = lean_obj::LArray::<InfoTree>::cast_ref(&caps[0]);
        for tree in trees.iter() {
            if let Some(found) = find_choice_in_tree(tree, range) {
                return LOption::some(found).into_obj();
            }
        }
        LOption::<Obj>::none().into_obj()
    })
    .into_obj();
    let fmt_ctx = FmtContext::mk(env, text, resolve_choice, opts.clone(), line_infos);
    let resolved = crate::fmt::basic::resolve_choice_nodes(&fmt_ctx, &stx);
    let opt_name = name(&["linter", "fmt", "missing"]);
    let st = match crate::fmt::basic::fmt_m_run(&fmt_ctx, |fm| crate::fmt::basic::fmt(fm, resolved))
    {
        Ok((_doc, st)) => st,
        Err(e) => {
            let ref_stx = crate::fmt::error::error_ref_q(e.clone())
                .get()
                .cloned()
                .unwrap_or(stx);
            let e_str = crate::fmt::error::error_to_string(&e);
            let msg = crate::m!(
                "The auto-formatter failed, so this command was not checked for missing formatters:\n\n",
                e_str.as_str()
            );
            crate::core::rt::log::log_lint(m, &opt_name, &ref_stx, msg)?;
            return Ok(());
        }
    };
    let missing_list: Vec<(Range, MissingFormatter)> =
        st.missing_formatters().fold(Vec::new(), |mut acc, r, mf| {
            acc.push((r.clone(), mf.clone()));
            acc
        });
    for (range, mf) in missing_list {
        let k = mf.kind();
        if is_ignored_kind(&opts, k) {
            continue;
        }
        let msg = crate::m!(
            "no auto-formatter registered for syntax kind ",
            Expr::r#const(k.clone(), List::nil())
        );
        crate::core::rt::log::log_lint(m, &opt_name, &syntax_of_range(&range), msg)?;
    }
    let partial_list: Vec<(Range, PartialFormatter)> =
        st.partial_formatters().fold(Vec::new(), |mut acc, r, pf| {
            acc.push((r.clone(), pf.clone()));
            acc
        });
    for (range, pf) in partial_list {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(pf.stx().clone());
        if is_ignored_kind(&opts, &kind) {
            continue;
        }
        let fmt_name_md = if *pf.formatter_name() != Name::anonymous() {
            crate::m!(Expr::r#const(pf.formatter_name().clone(), List::nil()), " ")
        } else {
            crate::m!("")
        };
        let stx_fmt = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            pf.stx().clone(),
            LOption::none(),
            false,
        );
        let stx_s = slean_init::core_data::init::data::format::basic::pretty(
            stx_fmt,
            &lean_obj::Nat::small(120),
            lean_obj::Nat::small(0),
            lean_obj::Nat::small(0),
        );
        let msg = crate::m!(
            "Auto-formatter ",
            fmt_name_md,
            "for syntax kind ",
            Expr::r#const(kind, List::nil()),
            " is incomplete.\nThe syntax at the location has the following form:\n\n",
            stx_s.as_str()
        );
        crate::core::rt::log::log_lint(m, &opt_name, &syntax_of_range(&range), msg)?;
    }
    let choice_list: Vec<(Range, MissingChoiceResolution)> =
        st.missing_choice_resolutions()
            .fold(Vec::new(), |mut acc, r, mcr| {
                acc.push((r.clone(), mcr.clone()));
                acc
            });
    for (range, mcr) in choice_list {
        let kinds: Vec<Name> = mcr.alternative_kinds().iter().cloned().collect();
        if kinds.iter().all(|k| is_ignored_kind(&opts, k)) {
            continue;
        }
        let kind_mds: Vec<_> = kinds
            .into_iter()
            .map(|k| crate::m!(Expr::r#const(k, List::nil())))
            .collect();
        let kinds_md = and_list_md(kind_mds);
        let msg = crate::m!(
            "The parser reads the syntax at the location in several ways, with the syntax kinds ",
            kinds_md,
            ", and the elaborator did not record which of them it picked (`Lean.Elab.ChoiceResolutionInfo`). The auto-formatter keeps the layout of such syntax, unless all of its readings have an auto-formatter and are formatted in the same way."
        );
        crate::core::rt::log::log_lint(m, &opt_name, &syntax_of_range(&range), msg)?;
    }
    Ok(())
}

/// `Lean.Linter.fmtMissing._lam_0` (compactable `CommandElabM Unit` entry).
#[lean_obj::lean_export(
    "Lean.Linter.fmtMissing._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn fmt_missing_run(m: &mut CommandM<'_>, cmd_stx: Obj) -> Result<Obj, Exception> {
    use lean_types::lean::linter::init::LinterOptionsApi as _;
    let cmd_stx = Syntax::from_obj(cmd_stx);
    let opts = crate::core::rt::log::get_linter_options(m)
        .to_options()
        .clone();
    if !crate::data::data::options::get_bool(&opts, &name(&["linter", "fmt", "missing"]), false) {
        return Ok(Obj::boxed(0));
    }
    if crate::data::vocab::syntax::has_missing(&cmd_stx) {
        return Ok(Obj::boxed(0));
    }
    check_missing_formatter(m, cmd_stx)?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn fmt_missing_run_pap() -> Closure = "l_Lean_Linter_fmtMissing___lam__0___boxed" / 4;
}

/// `Lean.Linter.fmtMissing : Linter`.
#[lean_obj::lean_export("Lean.Linter.fmtMissing", module = "Lean.Linter.Fmt")]
pub fn fmt_missing() -> Linter {
    Linter::mk(
        fmt_missing_run_pap().into_obj(),
        name(&["Lean", "Linter", "fmtMissing"]),
    )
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
