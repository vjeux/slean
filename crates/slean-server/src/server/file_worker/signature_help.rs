//! Port of `Lean/Server/FileWorker/SignatureHelp.lean` (candidate priorities and comments).

use lean_obj::{LString, Nat};
use lean_types::Option as LOption;
use lean_types::init::data::string::defs::StringPos;
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::server::file_worker::signature_help::CandidateKind;
use lean_types::prelude::*;

/// `Lean.Server.FileWorker.SignatureHelp.CandidateKind.prio k`.
pub fn candidate_kind_prio(k: CandidateKind) -> Nat {
    Nat::small(match k {
        CandidateKind::PipeArg => 0,
        CandidateKind::TermArg => 1,
        CandidateKind::AppArg => 2,
    })
}

/// `lineCommentPosition? s`: where `--` first occurs.
pub fn line_comment_position_q(s: LString) -> LOption<StringPos> {
    match s.as_str().find("--") {
        Some(i) => LOption::some(StringPos::mk(PosRaw::mk(Nat::small(i)))),
        None => LOption::none(),
    }
}

/// `isPositionInLineComment text pos`: whether `pos` is after a `--` on its line.
pub fn is_position_in_line_comment(text: FileMap, pos: &PosRaw) -> bool {
    use lean_calls::lean::data::position as position_calls;
    let line = position_calls::to_position(text.clone(), pos)
        .line()
        .clone();
    let line_start = position_calls::line_start(&text, &line);
    let line_end = position_calls::line_start(&text, &line.clone().add(&Nat::small(1)));
    let line_text =
        lean_calls::init::data::string::basic::raw_extract(text.source(), &line_start, &line_end);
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
pub fn determine_candidate_kind(
    text: FileMap,
    ctx_q: &LOption<SignatureHelpContext>,
    requested_pos: &PosRaw,
    stx: Syntax,
    parent: Syntax,
) -> KindControl {
    use lean_calls::init::prelude as p;
    let c = |k: Option<CandidateKind>| kc(k, SearchControl::Continue);
    let Some(tail_pos) = p::syntax_get_tail_pos_q(&stx, true).get().cloned() else {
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
        lean_calls::lean::data::position::to_position(text.clone(), pos)
            .line()
            .clone()
    };
    let is_cursor_after_tail_pos_line = line(requested_pos) != line(&tail_pos);
    if !is_manual_trigger && !is_retrigger && is_cursor_after_tail_pos_line {
        return kc(None, SearchControl::Continue);
    }
    let arg = |s: &Syntax, i: usize| p::get_arg(s, &Nat::small(i));
    let term = |k: &str| crate::support::name(&["Lean", "Parser", "Term", k]);
    let ident = crate::support::name(&["ident"]);
    let is_ident = |s: Syntax| p::is_of_kind(s, &ident);
    // `($_ |>.$_:ident $_*)
    let pipe_proj = |s: &Syntax| {
        p::is_of_kind(s.clone(), &term("pipeProj"))
            && is_ident(arg(s, 2))
            && p::matches_null(arg(s, 3), &Nat::small(0))
    };
    // `($_.$_:ident)
    let proj = |s: &Syntax| p::is_of_kind(s.clone(), &term("proj")) && is_ident(arg(s, 2));
    // `(.$_:ident)
    let dot_ident = |s: &Syntax| p::is_of_kind(s.clone(), &term("dotIdent")) && is_ident(arg(s, 1));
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
            if *kind == crate::support::name(&["null"]) {
                return c(None);
            }
            if *kind == term("app") {
                return c(Some(CandidateKind::AppArg));
            }
            if p::is_of_kind(stx.clone(), &crate::support::name(&["term_<|_"]))
                || p::is_of_kind(stx.clone(), &crate::support::name(&["term_$__"]))
                || pipe_proj(&stx)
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
