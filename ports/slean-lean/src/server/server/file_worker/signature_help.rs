//! Port of `Lean/Server/FileWorker/SignatureHelp.lean` (candidate priorities and comments).

use lean_obj::{LString, Nat};
use lean_types::Option as LOption;
use lean_types::init::data::string::defs::StringPos;
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::server::file_worker::signature_help::CandidateKind;
use lean_types::prelude::*;

/// `Lean.Server.FileWorker.SignatureHelp.CandidateKind.prio k`.
#[lean_obj::lean_export("Lean.Server.FileWorker.SignatureHelp.CandidateKind.prio", boxed, repr(x0 = u8))]
pub fn candidate_kind_prio(k: CandidateKind) -> Nat {
    Nat::small(match k {
        CandidateKind::PipeArg => 0,
        CandidateKind::TermArg => 1,
        CandidateKind::AppArg => 2,
    })
}

/// `lineCommentPosition? s`: where `--` first occurs.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SignatureHelp.0.Lean.Server.FileWorker.SignatureHelp.lineCommentPosition?"
)]
pub fn line_comment_position_q(s: LString) -> LOption<StringPos> {
    match s.as_str().find("--") {
        Some(i) => LOption::some(StringPos::mk(PosRaw::mk(Nat::small(i)))),
        None => LOption::none(),
    }
}

/// `isPositionInLineComment text pos`: whether `pos` is after a `--` on its line.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SignatureHelp.0.Lean.Server.FileWorker.SignatureHelp.isPositionInLineComment",
    boxed
)]
pub fn is_position_in_line_comment(text: FileMap, pos: &PosRaw) -> bool {
    let line = crate::data::data::position::to_position(text.clone(), pos)
        .line()
        .clone();
    let line_start = crate::data::data::position::line_start(&text, &line);
    let line_end =
        crate::data::data::position::line_start(&text, &line.clone().add(&Nat::small(1)));
    let line_text = slean_rt::string::utf8_extract(
        text.source(),
        ::lean_obj::retype_ref(&line_start),
        ::lean_obj::retype_ref(&line_end),
    );
    let Some(comment) = line_comment_position_q(line_text).get().cloned() else {
        return false;
    };
    *pos.byte_idx()
        >= comment
            .offset()
            .byte_idx()
            .clone()
            .add(line_start.byte_idx())
}

use lean_types::init::prelude::{Syntax, SyntaxView};
use lean_types::lean::data::lsp::language_features::{
    SignatureHelpContext, SignatureHelpTriggerKind,
};
use lean_types::lean::server::file_worker::signature_help::SearchControl;
use lean_types::{Boxed, Prod};

type KindControl = Prod<LOption<Boxed<CandidateKind>>, Boxed<SearchControl>>;

fn kc(kind: Option<CandidateKind>, control: SearchControl) -> KindControl {
    Prod::new(
        LOption::from_option(kind.map(Boxed::new)),
        Boxed::new(control),
    )
}

/// `findSignatureHelp?.determineCandidateKind stx parent`: whether `stx` (with parent `parent`)
/// is a candidate for the signature help at `requestedPos`, and whether to keep searching.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SignatureHelp.0.Lean.Server.FileWorker.SignatureHelp.findSignatureHelp?.determineCandidateKind",
    boxed
)]
pub fn determine_candidate_kind(
    text: FileMap,
    ctx_q: &LOption<SignatureHelpContext>,
    requested_pos: &PosRaw,
    stx: Syntax,
    parent: Syntax,
) -> KindControl {
    let c = |k: Option<CandidateKind>| kc(k, SearchControl::Continue);
    let Some(tail_pos) = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&stx, true)
        .get()
        .cloned()
    else {
        return kc(None, SearchControl::Continue);
    };
    if requested_pos.byte_idx() < tail_pos.byte_idx() {
        return kc(None, SearchControl::Stop);
    }
    let is_manual_trigger = ctx_q
        .get()
        .is_some_and(|c| c.trigger_kind() == SignatureHelpTriggerKind::Invoked);
    let is_retrigger = ctx_q.get().is_some_and(|c| c.is_retrigger());
    let line = |pos: &PosRaw| {
        crate::data::data::position::to_position(text.clone(), pos)
            .line()
            .clone()
    };
    let is_cursor_after_tail_pos_line = line(requested_pos) != line(&tail_pos);
    if !is_manual_trigger && !is_retrigger && is_cursor_after_tail_pos_line {
        return kc(None, SearchControl::Continue);
    }
    let arg = |s: &Syntax, i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
    };
    let term = |k: &str| crate::server::support::name(&["Lean", "Parser", "Term", k]);
    let ident = crate::server::support::name(&["ident"]);
    let is_ident = |s: Syntax| slean_init::core_data::init::prelude::syntax_is_of_kind(s, &ident);
    // `($_ |>.$_:ident $_*)
    let pipe_proj = |s: &Syntax| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &term("pipeProj"))
            && is_ident(arg(s, 2))
            && slean_init::core_data::init::prelude::syntax_matches_null(arg(s, 3), &Nat::small(0))
    };
    // `($_.$_:ident)
    let proj = |s: &Syntax| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &term("proj"))
            && is_ident(arg(s, 2))
    };
    // `(.$_:ident)
    let dot_ident = |s: &Syntax| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &term("dotIdent"))
            && is_ident(arg(s, 1))
    };
    match stx.view() {
        SyntaxView::Ident { .. } => {
            // Not `f` of `_ |>.f`, `_.f` or `.f`: `f` has its own `TermInfo` there.
            if pipe_proj(&parent) || proj(&parent) || dot_ident(&parent) {
                return c(None);
            }
            c(Some(CandidateKind::TermArg))
        }
        SyntaxView::Node { kind, args, .. } => {
            // `nullKind` groups arguments: skip it.
            if *kind == crate::server::support::name(&["null"]) {
                return c(None);
            }
            if *kind == term("app") {
                return c(Some(CandidateKind::AppArg));
            }
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                &crate::server::support::name(&["term_<|_"]),
            ) || slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                &crate::server::support::name(&["term_$__"]),
            ) || pipe_proj(&stx)
            {
                return c(Some(CandidateKind::PipeArg));
            }
            if dot_ident(&stx) || proj(&stx) {
                return c(Some(CandidateKind::TermArg));
            }
            if args.len() <= 1 {
                return c(None);
            }
            c(Some(CandidateKind::TermArg))
        }
        _ => c(None),
    }
}

// ---------------------------------------------------------------------------------------------
// The rest of SignatureHelp.lean (meta-match's share).

pub mod search {
    //! `determineSignatureHelp` and `findSignatureHelp?`.
    use crate::server::server::file_worker::request_handling::handlers::*;

    /// `determineSignatureHelp tree appStx`: the signature of the application whose `TermInfo` has
    /// the same range (with trailing whitespace) as `appStx`.
    #[lean_obj::lean_export(
        "Lean.Server.FileWorker.SignatureHelp.determineSignatureHelp",
        io,
        boxed
    )]
    pub fn determine_signature_help(
        tree: InfoTree,
        app_stx: Syntax,
    ) -> Result<LOption<SignatureHelp>, IoError> {
        use lean_types::lean::elab::info_tree::types::{ElabInfoApi, InfoView, TermInfoApi};
        let target = Shared::new(app_stx);
        let pred = crate::server::support::closure_fn(1, move |args| {
            let i = Info::from_obj(support::arg1(args));
            let r = match i.view() {
                InfoView::OfTermInfo { i: ti } => {
                    let a = crate::data::vocab::syntax::get_range_with_trailing_q(
                        ti.to_elab_info().stx(),
                        false,
                    );
                    let b =
                        crate::data::vocab::syntax::get_range_with_trailing_q(target.get(), false);
                    ranges_eq(&a, &b)
                }
                _ => false,
            };
            support::of_bool(r)
        });
        let found = info_tree_util::smallest_info_q(pred.into_obj(), tree);
        let Some(found) = found.get() else {
            return Ok(LOption::none());
        };
        let (app_ctx, info) = (found.fst().clone(), found.snd().clone());
        let InfoView::OfTermInfo { i: app_info } = info.view() else {
            return Ok(LOption::none());
        };
        let app_info = app_info.clone();
        let app = Shared::new(app_info.expr().clone());
        let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let r = (|| -> Result<LOption<Format>, Exception> {
                    use crate::meta::basic::MetaOps;
                    let t = m.infer_type(app.get().clone())?;
                    let app_type = m.instantiate_mvars(t);
                    if !matches!(
                        app_type.view(),
                        lean_types::lean::expr::ExprView::ForallE { .. }
                    ) {
                        return Ok(LOption::none());
                    }
                    let delab = crate::server::support::closure_monadic_fn::<
                        lean_types::monad::DelabFamily,
                    >(0, |m, _| {
                        crate::pp::delab_builtins::entries23::delab_forall_with_signature(m)
                            .map(Value::into_obj)
                            .map_err(Value::into_obj)
                    });
                    let r: lean_types::Prod<Syntax, Obj> =
                        ::lean_obj::retype(crate::pp::delab_basic::entries7::delab_core(
                            m,
                            app_type,
                            // `optionsPerPos := {}` (an empty `Std.TreeMap`)
                            Value::from_obj(slean_rt::containers::tree_map::raw::empty()),
                            delab.into_obj(),
                        )?);
                    let stx = r.fst().clone();
                    let fmt = crate::pp::pretty_printer::entries2::pp_term(
                        m.inner_mut(),
                        Value::from_obj(stx.into_obj()),
                    )?;
                    Ok(LOption::some(fmt))
                })();
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        let fmt: LOption<Format> = info_tree_main::context_info_run_meta_m(
            app_ctx,
            app_info.lctx().clone(),
            act.into_obj(),
        )
        .map(lean_obj::retype)?;
        let Some(fmt) = fmt.get() else {
            return Ok(LOption::none());
        };
        let label = format_to_string(fmt.clone());
        let sig =
            SignatureInformation::mk(label, LOption::none(), LOption::none(), LOption::none());
        Ok(LOption::some(SignatureHelp::mk(
            LArray::from_vec(vec![sig]),
            LOption::some(Nat::small(0)),
            LOption::none(),
        )))
    }

    /// `findSignatureHelp? text ctx? cmdStx tree requestedPos`.
    #[lean_obj::lean_export("Lean.Server.FileWorker.SignatureHelp.findSignatureHelp?", io, boxed)]
    pub fn find_signature_help_q(
        text: FileMap,
        ctx_q: &LOption<SignatureHelpContext>,
        cmd_stx: Syntax,
        tree: InfoTree,
        requested_pos: PosRaw,
    ) -> Result<LOption<SignatureHelp>, IoError> {
        if super::is_position_in_line_comment(text.clone(), &requested_pos) {
            return Ok(LOption::none());
        }
        let rp = Shared::new(requested_pos.clone());
        let visit = crate::server::support::closure_fn(1, move |args| {
            let stx = Syntax::from_obj(support::arg1(args));
            let r = match crate::data::vocab::syntax::get_range_with_trailing_q(&stx, true).get() {
                None => false,
                Some(range) => range_contains(range, rp.get(), true),
            };
            support::of_bool(r)
        });
        let visit = visit.into_obj();
        // `accept` defaults to `fun stx => !stx.hasArgs`.
        let accept = crate::server::support::closure_fn(1, |args| {
            let stx = Syntax::from_obj(support::arg1(args));
            let has_args = match stx.view() {
                lean_types::init::prelude::SyntaxView::Node { args, .. } => !args.is_empty(),
                _ => false,
            };
            support::of_bool(!has_args)
        })
        .into_obj();
        let stack = crate::data::vocab::syntax::find_stack_q(cmd_stx, visit, accept);
        let Some(stack) = stack.get() else {
            return Ok(LOption::none());
        };
        let stack: Vec<Syntax> = stack.iter().map(|p| p.fst().clone()).collect();
        let mut candidates: Vec<(CandidateKind, Syntax)> = Vec::new();
        for i in 0..stack.len() {
            let stx = stack[i].clone();
            let parent = stack.get(i + 1).cloned().unwrap_or_else(Syntax::missing);
            let r = super::determine_candidate_kind(
                text.clone(),
                ctx_q,
                &requested_pos,
                stx.clone(),
                parent,
            );
            if let Some(kind) = r.fst().get() {
                candidates.push((kind.get(), stx));
            }
            if matches!(r.snd().get(), SearchControl::Stop) {
                break;
            }
        }
        // `List.mergeSort (fun c1 c2 => c1.kind.prio >= c2.kind.prio)`: stable, so equal to a stable
        // sort by descending priority.
        let mut candidates = candidates;
        candidates.sort_by(|c1, c2| prio_of(c2.0).cmp(&prio_of(c1.0)));
        let term_arg_prio = prio_of(CandidateKind::TermArg);
        let has_high_prio_candidate = candidates.iter().any(|c| prio_of(c.0) > term_arg_prio);
        for (kind, app_stx) in candidates {
            if matches!(kind, CandidateKind::TermArg) && has_high_prio_candidate {
                return Ok(LOption::none());
            }
            let r = determine_signature_help(tree.clone(), app_stx)?;
            if r.get().is_some() {
                return Ok(r);
            }
        }
        Ok(LOption::none())
    }

    /// `==` on `Option Syntax.Range` (derived `BEq`).
    pub(crate) fn ranges_eq(a: &LOption<SyntaxRange>, b: &LOption<SyntaxRange>) -> bool {
        match (a.get(), b.get()) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                x.start().byte_idx() == y.start().byte_idx()
                    && x.stop().byte_idx() == y.stop().byte_idx()
            }
            _ => false,
        }
    }

    /// `CandidateKind.prio k` as a machine number.
    pub(crate) fn prio_of(k: CandidateKind) -> usize {
        match k {
            CandidateKind::PipeArg => 0,
            CandidateKind::TermArg => 1,
            CandidateKind::AppArg => 2,
        }
    }
}
