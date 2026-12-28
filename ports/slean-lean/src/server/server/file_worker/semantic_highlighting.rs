//! Port of `Lean.Server.FileWorker.SemanticHighlighting`
//! (`src/Lean/Server/FileWorker/SemanticHighlighting.lean`): semantic tokens with LSP positions,
//! made non-overlapping and delta-encoded, and the semantic token requests. The token collectors,
//! the Markdown and Verso markup tokens and `dbgShowTokens` are here too; the derived instances
//! are lean-derive's.

use crate::server::server::async_list::{get_finished_prefix_with_timeout, wait_until};
use crate::server::server::request_cancellation::request_cancellation_token_cancellation_tasks;
use crate::server::server::requests::{request_m_check_cancelled, request_m_map_task_costly};
use crate::server::server::snapshots::{snapshot_end_pos, snapshot_info_tree_unforced};
use crate::server::support;
use lean_obj::closure::est_out;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::data::string::defs::SliceApi;
use lean_types::init::data::string::defs::SlicePosApi;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::lsp::basic_aux::Position;
use lean_types::lean::data::lsp::language_features::SemanticTokenModifiersApi;
use lean_types::lean::data::lsp::language_features::{
    SemanticTokenType, SemanticTokens, SemanticTokensApi, SemanticTokensParams,
    SemanticTokensRangeParams, SemanticTokensRangeParamsApi,
};
use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams;
use lean_types::lean::data::markdown::block::FenceInfoApi;
use lean_types::lean::data::markdown::block::VerbatimLineApi;
use lean_types::lean::data::markdown::inline::InlineCodeContentApi;
use lean_types::lean::data::markdown::inline::LinkDestinationApi;
use lean_types::lean::data::markdown::inline::LinkTitleApi;
use lean_types::lean::data::markdown::inline::RefDefApi;
use lean_types::lean::data::markdown::lines::LinesApi;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::server::async_list::AsyncList;
use lean_types::lean::server::file_worker::semantic_highlighting::HandleOverlapStateApi;
use lean_types::lean::server::file_worker::semantic_highlighting::{
    AbsoluteLspSemanticToken as Tok, AbsoluteLspSemanticTokenApi, HandleOverlapState,
    LeanSemanticToken, LeanSemanticTokenApi, SemanticTokensState,
};
use lean_types::lean::server::file_worker::utils::EditableDocument;
use lean_types::lean::server::requests::{
    LspResponse, LspResponseApi, RequestContext, RequestError,
};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use std::cmp::Ordering;

/// `compare` of LSP positions (derived `Ord`: line, then character).
fn cmp_pos(a: &Position, b: &Position) -> Ordering {
    a.line()
        .cmp(b.line())
        .then_with(|| a.character().cmp(b.character()))
}

fn lt_pos(a: &Position, b: &Position) -> bool {
    cmp_pos(a, b) == Ordering::Less
}

fn le_pos(a: &Position, b: &Position) -> bool {
    cmp_pos(a, b) != Ordering::Greater
}

fn byte(p: &PosRaw) -> &Nat {
    p.byte_idx()
}

/// `Lean.Server.FileWorker.computeAbsoluteLspSemanticTokens text beginPos endPos? tokens`: the
/// non-empty tokens starting in `[beginPos, endPos?)`, with LSP positions.
#[lean_obj::lean_export("Lean.Server.FileWorker.computeAbsoluteLspSemanticTokens", boxed, reads = file)]
pub fn compute_absolute_lsp_semantic_tokens(
    text: FileMap,
    begin_pos: &PosRaw,
    end_pos_q: &LOption<PosRaw>,
    tokens: &LArray<LeanSemanticToken>,
) -> LArray<Tok> {
    let mut out = Vec::new();
    let mut positions = crate::data::data::lsp_utf16::Positions::of(&text);
    for tok in tokens.iter() {
        let (pos, tail_pos) = (tok.range().start(), tok.range().stop());
        if !(byte(begin_pos) <= byte(pos) && end_pos_q.get().is_none_or(|e| byte(pos) < byte(e))) {
            continue;
        }
        // Every token should be non-empty.
        if !(byte(pos) < byte(tail_pos)) {
            continue;
        }
        out.push(Tok::mk(
            positions.at(pos),
            positions.at(tail_pos),
            tok.r#type(),
            tok.priority().clone(),
            tok.modifiers().clone(),
        ));
    }
    LArray::from_vec(out)
}

/// `HandleOverlapState`, its `surrounding` list a vector (front first).
struct State {
    non_overlapping: Vec<Tok>,
    current: Option<Tok>,
    surrounding: Vec<Tok>,
}

impl State {
    fn of(st: &HandleOverlapState) -> State {
        State {
            non_overlapping: st.non_overlapping().iter().cloned().collect(),
            current: st.current_q().get().cloned(),
            surrounding: st.surrounding().iter().cloned().collect(),
        }
    }

    fn into_lean(self) -> HandleOverlapState {
        HandleOverlapState::mk(
            LArray::from_vec(self.non_overlapping),
            LOption::from_option(self.current),
            List::from_vec(self.surrounding),
        )
    }

    /// `insertSurrounding s`: before the first token ending later than `s`.
    fn insert_surrounding(&mut self, s: Tok) {
        let i = self
            .surrounding
            .iter()
            .position(|x| lt_pos(s.tail_pos(), x.tail_pos()))
            .unwrap_or(self.surrounding.len());
        self.surrounding.insert(i, s);
    }

    /// `untilToken nextToken?`.
    fn until_token(&mut self, next_token: Option<&Tok>) {
        loop {
            if let Some(curr) = self.current.clone() {
                let drop = self
                    .surrounding
                    .iter()
                    .take_while(|t| le_pos(t.tail_pos(), curr.tail_pos()))
                    .count();
                self.surrounding.drain(..drop);
                let end_now = match next_token {
                    Some(t) => le_pos(curr.tail_pos(), t.pos()),
                    None => true,
                };
                if end_now {
                    self.non_overlapping.push(curr.clone());
                    self.current =
                        take_best(&self.surrounding).map(|t| t.with_pos(curr.tail_pos().clone()));
                } else {
                    break;
                }
            } else if let Some(best) = take_best(&self.surrounding) {
                self.current = Some(best);
            } else {
                break;
            }
        }
    }

    /// `token t`.
    fn token(&mut self, t: Tok) {
        self.until_token(Some(&t));
        let Some(curr) = self.current.clone() else {
            self.current = Some(t);
            return;
        };
        if curr.priority() > t.priority() {
            self.insert_surrounding(t);
            return;
        }
        if curr.priority() == t.priority()
            && cmp_pos(curr.pos(), t.pos()) == Ordering::Equal
            && lt_pos(curr.tail_pos(), t.tail_pos())
        {
            self.insert_surrounding(t);
            return;
        }
        let t_pos = t.pos().clone();
        let t_tail = t.tail_pos().clone();
        self.current = Some(t);
        let cut = curr.clone().with_tail_pos(t_pos);
        if lt_pos(cut.pos(), cut.tail_pos()) {
            self.non_overlapping.push(cut);
        }
        if lt_pos(&t_tail, curr.tail_pos()) {
            self.insert_surrounding(curr);
        }
    }
}

/// `untilToken.better t soFar`: higher priority, then ending earlier.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.untilToken.better",
    boxed
)]
pub fn better_(t: &Tok, so_far: &Tok) -> bool {
    t.priority() > so_far.priority()
        || (t.priority() == so_far.priority() && lt_pos(t.tail_pos(), so_far.tail_pos()))
}

/// `untilToken.takeBest toks`.
fn take_best(toks: &[Tok]) -> Option<Tok> {
    let mut best: Option<Tok> = None;
    for t in toks {
        best = match best {
            None => Some(t.clone()),
            Some(so_far) => {
                if better_(t, &so_far) {
                    Some(t.clone())
                } else {
                    Some(so_far)
                }
            }
        };
    }
    best
}

/// `HandleOverlapState.insertSurrounding st s`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.insertSurrounding"
)]
pub fn handle_overlap_state_insert_surrounding(
    st: HandleOverlapState,
    s: Tok,
) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.insert_surrounding(s);
    state.into_lean()
}

/// `HandleOverlapState.insertSurrounding.go s toks`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.insertSurrounding.go"
)]
pub fn handle_overlap_state_insert_surrounding_go(s: Tok, toks: List<Tok>) -> List<Tok> {
    let mut state = State {
        non_overlapping: Vec::new(),
        current: None,
        surrounding: toks.iter().cloned().collect(),
    };
    state.insert_surrounding(s);
    List::from_vec(state.surrounding)
}

/// `HandleOverlapState.untilToken st nextToken?`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.untilToken",
    boxed
)]
pub fn handle_overlap_state_until_token(
    st: HandleOverlapState,
    next_token_q: &LOption<Tok>,
) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.until_token(next_token_q.get());
    state.into_lean()
}

/// `HandleOverlapState.untilToken.takeBest toks`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.untilToken.takeBest",
    boxed
)]
pub fn handle_overlap_state_until_token_take_best(toks: &List<Tok>) -> LOption<Tok> {
    let v: Vec<Tok> = toks.iter().cloned().collect();
    LOption::from_option(take_best(&v))
}

/// `HandleOverlapState.token st t`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.token"
)]
pub fn handle_overlap_state_token(st: HandleOverlapState, t: Tok) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.token(t);
    state.into_lean()
}

/// `Lean.Server.FileWorker.handleOverlappingSemanticTokens tokens`: one best token per interval
/// between token boundaries.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleOverlappingSemanticTokens")]
pub fn handle_overlapping_semantic_tokens(tokens: LArray<Tok>) -> LArray<Tok> {
    let count = tokens.len();
    let sorted = slean_base::sort::merge_sort(tokens.iter().cloned().collect(), |a: &Tok, b| {
        cmp_pos(a.pos(), b.pos())
            .then_with(|| cmp_pos(a.tail_pos(), b.tail_pos()))
            .is_le()
    });
    let mut st = State {
        non_overlapping: Vec::with_capacity(count * 11 / 10),
        current: None,
        surrounding: Vec::new(),
    };
    for t in sorted {
        st.token(t);
    }
    st.until_token(None);
    LArray::from_vec(st.non_overlapping)
}

/// `Lean.Server.FileWorker.computeDeltaLspSemanticTokens tokens`: the LSP encoding (relative
/// line and start, length, type, modifier bits).
#[lean_obj::lean_export("Lean.Server.FileWorker.computeDeltaLspSemanticTokens")]
pub fn compute_delta_lsp_semantic_tokens(tokens: LArray<Tok>) -> SemanticTokens {
    let mut toks: Vec<Tok> = tokens.iter().cloned().collect();
    slean_base::sort::qsort(&mut toks, |a: &Tok, b: &Tok| {
        lt_pos(a.pos(), b.pos())
            || (cmp_pos(a.pos(), b.pos()) == Ordering::Equal && le_pos(a.tail_pos(), b.tail_pos()))
    });
    let mut data: Vec<Nat> = Vec::with_capacity(5 * toks.len());
    let mut last_line = Nat::small(0);
    let mut last_char = Nat::small(0);
    for t in &toks {
        let pos = t.pos();
        let delta_line = pos.line().sub(&last_line);
        let base = if *pos.line() == last_line {
            last_char.clone()
        } else {
            Nat::small(0)
        };
        let delta_start = pos.character().sub(&base);
        let length = t.tail_pos().character().sub(pos.character());
        let token_type = Nat::small(t.r#type() as usize);
        data.extend([
            delta_line,
            delta_start,
            length,
            token_type,
            t.modifiers().to_bits().clone(),
        ]);
        last_line = pos.line().clone();
        last_char = pos.character().clone();
    }
    SemanticTokens::mk(LOption::none(), LArray::from_vec(data))
}

/// `Lean.Server.FileWorker.computeSemanticTokens doc beginPos endPos? snaps` (RequestM).
#[lean_obj::lean_export("Lean.Server.FileWorker.computeSemanticTokens", io, boxed)]
pub fn compute_semantic_tokens(
    doc: EditableDocument,
    begin_pos: &PosRaw,
    end_pos_q: &LOption<PosRaw>,
    snaps: &List<Snapshot>,
    rc: &RequestContext,
) -> Result<SemanticTokens, RequestError> {
    let text = doc.to_editable_document_core().meta().text().clone();
    let mut lean_tokens: Vec<LeanSemanticToken> = Vec::new();
    for s in snaps.iter() {
        if byte(&snapshot_end_pos(s)) <= byte(begin_pos) {
            continue;
        }
        let syntax_based =
            crate::server::server::file_worker::semantic_highlighting::collect_syntax_based_semantic_tokens(
                text.clone(),
                s.stx().clone(),
            );
        let info_based =
            crate::server::server::file_worker::semantic_highlighting::collect_info_based_semantic_tokens(
                snapshot_info_tree_unforced(s.clone()),
            );
        lean_tokens.extend(syntax_based.iter().cloned());
        lean_tokens.extend(info_based.iter().cloned());
        request_m_check_cancelled(rc)?;
    }
    let absolute = compute_absolute_lsp_semantic_tokens(
        text,
        begin_pos,
        end_pos_q,
        &LArray::from_vec(lean_tokens),
    );
    request_m_check_cancelled(rc)?;
    let absolute = handle_overlapping_semantic_tokens(absolute);
    request_m_check_cancelled(rc)?;
    Ok(compute_delta_lsp_semantic_tokens(absolute))
}

fn cmd_snaps(doc: &EditableDocument) -> AsyncList<Obj, Obj> {
    AsyncList::from_obj(
        doc.to_editable_document_core()
            .cmd_snaps()
            .clone()
            .into_obj(),
    )
}

/// `Lean.Server.FileWorker.handleSemanticTokensFull _ _` (RequestM): the tokens of the finished
/// prefix of the document (incomplete until elaboration finishes).
#[lean_obj::lean_export("Lean.Server.FileWorker.handleSemanticTokensFull", io, boxed, red_arg(x2 borrowed, void), red_arg_boxed)]
pub fn handle_semantic_tokens_full(
    _params: &SemanticTokensParams,
    _st: SemanticTokensState,
    rc: &RequestContext,
) -> Result<Prod<LspResponse<SemanticTokens>, SemanticTokensState>, RequestError> {
    let doc = rc.doc().clone();
    let cancel_tks = request_cancellation_token_cancellation_tasks(rc.cancel_tk());
    let r = Prod::<List<Snapshot>, Prod<Obj, lean_types::Boxed<bool>>>::from_obj(
        get_finished_prefix_with_timeout(cmd_snaps(&doc), 3000, cancel_tks),
    );
    let (snaps, rest) = r.view();
    let is_complete = rest.view().1.get();
    let response =
        compute_semantic_tokens(doc, &PosRaw::mk(Nat::small(0)), &LOption::none(), snaps, rc)?;
    Ok(Prod::new(
        LspResponse::mk(response, is_complete),
        SemanticTokensState::from_obj(Obj::boxed(0)),
    ))
}

/// `Lean.Server.FileWorker.handleSemanticTokensDidChange _` (`StateT SemanticTokensState
/// RequestM Unit`): nothing.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.handleSemanticTokensDidChange",
    io,
    boxed,
    red_arg(x1, void),
    red_arg_boxed
)]
pub fn handle_semantic_tokens_did_change(
    _p: &DidChangeTextDocumentParams,
    st: SemanticTokensState,
    _rc: &RequestContext,
) -> Result<Prod<Obj, SemanticTokensState>, RequestError> {
    Ok(Prod::new(Obj::boxed(0), st))
}

/// `Lean.Server.FileWorker.handleSemanticTokensRange p`: the tokens of the range once the
/// snapshots up to its end are elaborated.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleSemanticTokensRange", io, boxed)]
pub fn handle_semantic_tokens_range(
    p: SemanticTokensRangeParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let begin_pos = crate::data::data::lsp_utf16::lsp_to_utf8(&text, &p.range().start());
    let end_pos = crate::data::data::lsp_utf16::lsp_to_utf8(&text, &p.range().end());
    let ep = Shared::new(end_pos.clone());
    let pred = crate::server::support::closure_fn(1, move |a| {
        let s = Snapshot::from_obj(support::arg1(a));
        support::of_bool(byte(&snapshot_end_pos(&s)) >= byte(ep.get()))
    });
    let t = wait_until(pred.into_obj(), cmd_snaps(&doc));
    let (doc_s, bp, ep) = (
        Shared::new(doc),
        Shared::new(begin_pos),
        Shared::new(end_pos),
    );
    let k = crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let (pr, rc) = (
            Prod::<List<Snapshot>, Obj>::from_obj(a.next().unwrap()),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let r = compute_semantic_tokens(
            doc_s.get().clone(),
            bp.get(),
            &LOption::some(ep.get().clone()),
            pr.view().0,
            &rc,
        );
        est_out(r.map(Value::into_obj).map_err(Value::into_obj))
    });
    request_m_map_task_costly(ServerTask::from_obj(t.into_obj()), k.into_obj(), rc)
}

// ---------------------------------------------------------------------------------------------
// Collecting tokens.

use crate::data::data::lsp_language_features::{
    modifiers_of, semantic_token_modifiers_empty as no_modifiers, semantic_token_modifiers_union,
};
use lean_types::init::data::string::defs::{Slice, StringPos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::prelude::{Syntax, SyntaxView, TSyntax};
use lean_types::lean::data::lsp::language_features::{
    SemanticTokenModifier as Stm, SemanticTokenModifiers,
};
use lean_types::lean::data::markdown::block::{Block, BlockView};
use lean_types::lean::data::markdown::inline::{
    Inline, InlineView, LinkDestination, LinkTarget, LinkTargetView, LinkTitle, RefDef,
    ReferenceLinkForm, ReferenceLinkFormView,
};
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::syntax::Range;
use slean_rt::containers::tree_map::TreeMapExt;

/// `LeanSemanticToken.ofSyntax? stx tokenType priority modifiers`: the token for the source range
/// of `stx`, if it has one.
pub fn token_of_syntax(
    stx: &Syntax,
    token_type: SemanticTokenType,
    priority: Nat,
    modifiers: SemanticTokenModifiers,
) -> Option<LeanSemanticToken> {
    let range = crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()?;
    Some(LeanSemanticToken::mk(
        range, token_type, priority, modifiers,
    ))
}

/// `Lean.Server.FileWorker.LeanSemanticToken.ofSyntax? stx tokenType priority modifiers`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.LeanSemanticToken.ofSyntax?",
    boxed,
    repr(x1 = u8)
)]
pub fn lean_semantic_token_of_syntax_q(
    stx: &Syntax,
    token_type: SemanticTokenType,
    priority: Nat,
    modifiers: SemanticTokenModifiers,
) -> LOption<LeanSemanticToken> {
    LOption::from_option(token_of_syntax(stx, token_type, priority, modifiers))
}

/// `emitSyntaxToken toks stx tokenType priority modifiers`: pushes the token for the source range
/// of `stx`, if it has one.
fn emit_syntax_token(
    toks: &mut Vec<LeanSemanticToken>,
    stx: &Syntax,
    token_type: SemanticTokenType,
    priority: usize,
    modifiers: SemanticTokenModifiers,
) {
    toks.extend(token_of_syntax(
        stx,
        token_type,
        Nat::small(priority),
        modifiers,
    ));
}

/// `emitSyntaxToken toks stx tokenType priority modifiers`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.emitSyntaxToken",
    boxed,
    repr(x2 = u8)
)]
pub fn emit_syntax_token_entry(
    toks: LArray<LeanSemanticToken>,
    stx: &Syntax,
    token_type: SemanticTokenType,
    priority: Nat,
    modifiers: SemanticTokenModifiers,
) -> LArray<LeanSemanticToken> {
    match token_of_syntax(stx, token_type, priority, modifiers) {
        Some(tok) => toks.push(tok),
        None => toks,
    }
}

/// `Lean.Server.FileWorker.collectSyntaxBasedSemanticTokens text stx`: the tokens that can be
/// deduced from `Syntax` alone.
#[lean_obj::lean_export("Lean.Server.FileWorker.collectSyntaxBasedSemanticTokens", reads = file)]
pub fn collect_syntax_based_semantic_tokens(
    text: FileMap,
    stx: Syntax,
) -> LArray<LeanSemanticToken> {
    let mut toks = Vec::new();
    collect_syntax_based(&text, &stx, &mut toks);
    LArray::from_vec(toks)
}

/// `collectSyntaxBasedSemanticTokens text stx`, pushed to `toks`: field projections as properties
/// and keywords by `keywordSemanticTokenMap`; a docstring's Markdown or Verso markup, and Verso
/// markup elsewhere; nothing in `noHighlightKinds`.
fn collect_syntax_based(text: &FileMap, stx: &Syntax, toks: &mut Vec<LeanSemanticToken>) {
    use slean_init::core_data::init::prelude::{syntax_get_kind, syntax_is_of_kind};
    let arg = |s: &Syntax, i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
    };
    let term = |k: &str| support::name(&["Lean", "Parser", "Term", k]);
    let command = |k: &str| support::name(&["Lean", "Parser", "Command", k]);
    let ident_kind = support::name(&["ident"]);
    // `($e.$id:ident)
    if syntax_is_of_kind(stx.clone(), &term("proj")) && syntax_is_of_kind(arg(stx, 2), &ident_kind)
    {
        collect_syntax_based(text, &arg(stx, 0), toks);
        emit_syntax_token(
            toks,
            &arg(stx, 2),
            SemanticTokenType::Property,
            5,
            no_modifiers(),
        );
        return;
    }
    // `($e |>.$field:ident)
    if syntax_is_of_kind(stx.clone(), &term("pipeProj"))
        && syntax_is_of_kind(arg(stx, 2), &ident_kind)
        && slean_init::core_data::init::prelude::syntax_matches_null(arg(stx, 3), &Nat::small(0))
        && slean_init::core_data::init::prelude::syntax_matches_null(arg(stx, 4), &Nat::small(0))
    {
        collect_syntax_based(text, &arg(stx, 0), toks);
        emit_syntax_token(
            toks,
            &arg(stx, 2),
            SemanticTokenType::Property,
            5,
            no_modifiers(),
        );
        return;
    }
    let kind = syntax_get_kind(stx.clone());
    if crate::lean_globals::lean::server::file_worker::semantic_highlighting::NO_HIGHLIGHT_KINDS
        .get()
        .iter()
        .any(|k| *k == kind)
    {
        return;
    }
    let get_tokens = |s: &Syntax| {
        let mut v = Vec::new();
        collect_syntax_based(text, s, &mut v);
        v
    };
    if crate::lean_globals::lean::server::file_worker::semantic_highlighting::DOC_KINDS
        .get()
        .iter()
        .any(|k| *k == kind)
    {
        let body = arg(stx, 1);
        if syntax_is_of_kind(body.clone(), &command("versoCommentBody")) {
            let base_column = match crate::doc::doc_string::add::doc_string_range(
                &TSyntax::from_obj(stx.clone().into_obj()),
            )
            .view()
            {
                lean_types::init::prelude::ExceptView::Ok { a0: r } => {
                    let (open_pos, rest) = r.view();
                    let (start_pos, end_pos) = rest.view();
                    crate::parser::safe::doc::doc_string_base_column(
                        text, open_pos, start_pos, end_pos,
                    )
                }
                _ => Nat::small(0),
            };
            let mut verso = VersoTokens {
                toks,
                get_tokens: &get_tokens,
                base_modifiers: modifiers_of(&[Stm::Documentation]),
                base_column,
            };
            verso.go(MarkupAttrs::default(), &body);
        } else if syntax_is_of_kind(body.clone(), &command("commentBody")) {
            // The text atom's range excludes the closing delimiter and the whitespace before it.
            let Some(range) = crate::data::vocab::syntax::get_range_q(&arg(&body, 0), false)
                .get()
                .cloned()
            else {
                return;
            };
            // The indentation is the least indentation of the non-blank lines after the first,
            // which `String.removeLeadingSpaces` strips while saving the docstring.
            let indent =
                crate::parser::safe::doc::min_content_indent(text, range.start(), range.stop())
                    .unwrap_or(0);
            toks.extend(markdown_tokens(
                text,
                range.start().clone(),
                range.stop().clone(),
                &Nat::small(indent),
            ));
        }
        return;
    }
    // Verso syntax outside a documentation comment, such as the body of a Verso document command,
    // gets the markup tokens too, without the `documentation` modifier. The kinds of Verso syntax
    // are in the `Lean.Doc.Parser` namespace; checking it first saves the view attempts.
    if crate::data::data::name::is_prefix_of(&support::name(&["Lean", "Doc", "Parser"]), &kind) {
        let ts = TSyntax::from_obj(stx.clone().into_obj());
        if crate::parser::safe::view::entries::block_view_of(ts.clone())
            .get()
            .is_some()
            || crate::parser::safe::view::entries::inline_view_of(ts)
                .get()
                .is_some()
        {
            let mut verso = VersoTokens {
                toks,
                get_tokens: &get_tokens,
                base_modifiers: no_modifiers(),
                base_column: Nat::small(0),
            };
            verso.go(MarkupAttrs::default(), stx);
            return;
        }
    }
    if syntax_is_of_kind(stx.clone(), &support::name(&["choice"])) {
        collect_syntax_based(text, &arg(stx, 0), toks);
    } else {
        for a in slean_init::core_data::init::prelude::syntax_get_args(stx).iter() {
            collect_syntax_based(text, a, toks);
        }
    }
    let SyntaxView::Atom { val, .. } = stx.view() else {
        return;
    };
    let id_first = |c: Option<char>| c.is_some_and(slean_base::chars::is_id_first);
    let is_regular_keyword = id_first(val.as_str().chars().next());
    let is_hash_keyword = id_first(
        val.as_str()
            .strip_prefix('#')
            .and_then(|r| r.chars().next()),
    );
    if !is_regular_keyword && !is_hash_keyword {
        return;
    }
    let ty = crate::lean_globals::lean::server::file_worker::semantic_highlighting::KEYWORD_SEMANTIC_TOKEN_MAP
        .get()
        .get(
            |a: &lean_obj::LString, b: &lean_obj::LString| a.as_bytes().cmp(b.as_bytes()),
            val,
        )
        .map(|t| t.get())
        .unwrap_or(SemanticTokenType::Keyword);
    emit_syntax_token(toks, stx, ty, 5, no_modifiers());
}

/// A raw position's byte index.
fn pos_usize(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(u64::MAX) as usize
}

/// `Lean.Server.FileWorker.collectInfoBasedSemanticTokens i`: local variables (and the binders of
/// recursive functions) and identifier projections of original syntax.
#[lean_obj::lean_export("Lean.Server.FileWorker.collectInfoBasedSemanticTokens")]
pub fn collect_info_based_semantic_tokens(
    i: lean_types::lean::elab::info_tree::types::InfoTree,
) -> LArray<LeanSemanticToken> {
    let p = crate::server::support::closure_fn(3, |args| {
        let mut a = args.into_iter();
        let _ctx = a.next();
        let info = lean_types::lean::elab::info_tree::types::Info::from_obj(a.next().unwrap());
        LOption::from_option(info_based_semantic_token(&info)).into_obj()
    });
    let nodes: lean_types::List<LeanSemanticToken> =
        lean_obj::retype(crate::elab::info_tree::util::deepest_nodes(p.into_obj(), i));
    LArray::from_vec(nodes.iter().cloned().collect())
}

/// The node function of `collectInfoBasedSemanticTokens`.
fn info_based_semantic_token(
    info: &lean_types::lean::elab::info_tree::types::Info,
) -> Option<LeanSemanticToken> {
    use lean_types::lean::elab::info_tree::types::InfoView;
    let InfoView::OfTermInfo { i: ti } = info.view() else {
        return None;
    };
    let stx = ti.to_elab_info().stx().clone();
    if !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view(),
        lean_types::init::prelude::SourceInfoView::Original { .. }
    ) {
        return None;
    }
    let token = |ty| token_of_syntax(&stx, ty, Nat::small(5), no_modifiers());
    if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &support::name(&["ident"]),
    ) && let lean_types::lean::expr::ExprView::Fvar { fvar_id } = ti.expr().view()
        && let Some(local_decl) =
            crate::data::vocab::local_context::find_q(ti.lctx().clone(), fvar_id.clone()).get()
    {
        // `isAuxDecl`: an auxiliary declaration for elaborating a recursive definition.
        if crate::data::vocab::local_context::is_aux_decl(local_decl) {
            if ti.is_binder() {
                return token(SemanticTokenType::Function);
            }
        } else if !crate::data::vocab::local_context::is_implementation_detail(local_decl) {
            return token(SemanticTokenType::Variable);
        }
    }
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
        == *crate::lean_globals::lean::parser::term::IDENT_PROJ_KIND.get()
    {
        return token(SemanticTokenType::Property);
    }
    None
}

// The module's constants and instances, built here (spec 002 FR16).

fn names(xs: &[&[&str]]) -> LArray<lean_types::init::prelude::Name> {
    LArray::from_vec(xs.iter().map(|n| support::name(n)).collect())
}

/// `Lean.Server.FileWorker.noHighlightKinds`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.noHighlightKinds",
    module = "Lean.Server.FileWorker.SemanticHighlighting"
)]
pub fn no_highlight_kinds() -> LArray<lean_types::init::prelude::Name> {
    names(&[
        &["Lean", "Parser", "Term", "sorry"],
        &["Lean", "Parser", "Term", "type"],
        &["Lean", "Parser", "Term", "prop"],
        &["antiquotName"],
    ])
}

/// `Lean.Server.FileWorker.docKinds`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.docKinds",
    module = "Lean.Server.FileWorker.SemanticHighlighting"
)]
pub fn doc_kinds() -> LArray<lean_types::init::prelude::Name> {
    names(&[
        &["Lean", "Parser", "Command", "plainDocComment"],
        &["Lean", "Parser", "Command", "docComment"],
        &["Lean", "Parser", "Command", "moduleDoc"],
    ])
}

/// `Lean.Server.FileWorker.keywordSemanticTokenMap`: `sorry`, `admit`, `stop` and `#exit` as
/// `leanSorryLike`, inserted in that order.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.keywordSemanticTokenMap",
    module = "Lean.Server.FileWorker.SemanticHighlighting"
)]
pub fn keyword_semantic_token_map() -> lean_types::lean_std::data::tree_map::basic::TreeMap<
    lean_obj::LString,
    lean_types::Boxed<SemanticTokenType>,
> {
    let cmp = |a: &lean_obj::LString, b: &lean_obj::LString| a.as_bytes().cmp(b.as_bytes());
    ["sorry", "admit", "stop", "#exit"].iter().fold(
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        |m, k| {
            m.insert(
                cmp,
                lean_obj::LString::new(k),
                lean_types::Boxed::new(SemanticTokenType::LeanSorryLike),
            )
        },
    )
}

// ---------------------------------------------------------------------------------------------
// Markup tokens, shared by Markdown and Verso (`MarkupTokens`).

/// `MarkupBlockCtxt`: the kind of the innermost heading, blockquote or list item that contains a
/// piece of text.
#[derive(Clone, Copy, Default)]
enum MarkupBlockCtxt {
    #[default]
    None,
    Heading,
    Quote,
    List,
}

/// `MarkupAttrs`: the formatting that applies to a piece of text, whether it is inside a bold or
/// italic region and the innermost heading, blockquote or list item around it. The block context
/// gives the text's token type and the emphasis its modifiers.
#[derive(Clone, Copy, Default)]
struct MarkupAttrs {
    bold: bool,
    italic: bool,
    block: MarkupBlockCtxt,
}

impl MarkupAttrs {
    fn with_bold(self) -> MarkupAttrs {
        MarkupAttrs { bold: true, ..self }
    }

    fn with_italic(self) -> MarkupAttrs {
        MarkupAttrs {
            italic: true,
            ..self
        }
    }

    fn with_block(self, block: MarkupBlockCtxt) -> MarkupAttrs {
        MarkupAttrs { block, ..self }
    }

    /// `MarkupAttrs.tokenType a`.
    fn token_type(self) -> SemanticTokenType {
        match self.block {
            MarkupBlockCtxt::None => SemanticTokenType::MarkupText,
            MarkupBlockCtxt::Heading => SemanticTokenType::MarkupHeading,
            MarkupBlockCtxt::Quote => SemanticTokenType::MarkupQuote,
            MarkupBlockCtxt::List => SemanticTokenType::MarkupList,
        }
    }

    /// `MarkupAttrs.modifiers a`: `markupBold` and `markupItalic` by the emphasis.
    fn modifiers(self) -> SemanticTokenModifiers {
        let mut ms = Vec::new();
        if self.bold {
            ms.push(Stm::MarkupBold);
        }
        if self.italic {
            ms.push(Stm::MarkupItalic);
        }
        modifiers_of(&ms)
    }
}

/// `markupPriority k`: code tokens are the default highlighting of code element contents, so
/// anything more specific that elaboration finds in the code, such as a variable name, takes
/// precedence over them; every other markup token has the default priority.
fn markup_priority(k: SemanticTokenType) -> usize {
    match k {
        SemanticTokenType::MarkupInlineCode | SemanticTokenType::MarkupCodeBlock => 3,
        _ => 5,
    }
}

/// The Markdown token emitters (`MarkupTokens.emit*`) over the parse of the slice of the source
/// that starts at byte `start`: the parse's subslices are relative to it.
struct MarkdownTokens {
    start: Nat,
    out: Vec<LeanSemanticToken>,
}

impl MarkdownTokens {
    /// `toSyntaxRange sub`: the raw source range of `sub` in the underlying string.
    fn range(&self, sub: &Subslice) -> Range {
        let at = |p: &lean_types::init::data::string::defs::SlicePos| {
            PosRaw::mk(self.start.add(p.offset().byte_idx()))
        };
        Range::mk(at(sub.start_inclusive()), at(sub.end_exclusive()))
    }

    /// `emitTok out sub tokenType modifiers`: a token for `sub`, which is on one source line,
    /// unless it is empty. The token has the `documentation` modifier too, because Markdown is
    /// parsed only in docstrings.
    fn tok(&mut self, sub: &Subslice, ty: SemanticTokenType, modifiers: SemanticTokenModifiers) {
        let range = self.range(sub);
        if range.start().byte_idx() == range.stop().byte_idx() {
            return;
        }
        self.out.push(LeanSemanticToken::mk(
            range,
            ty,
            Nat::small(markup_priority(ty)),
            semantic_token_modifiers_union(&modifiers, &modifiers_of(&[Stm::Documentation])),
        ));
    }

    /// `emitLines out lines tokenType`: one token per line.
    fn lines(&mut self, lines: &Lines, ty: SemanticTokenType) {
        for line in lines.to_array().iter() {
            self.tok(line, ty, no_modifiers());
        }
    }

    /// `emitMarkupSyntax out syn`: a `keyword` token with the `markupSyntax` modifier.
    fn syntax(&mut self, syn: &Subslice) {
        self.tok(
            syn,
            SemanticTokenType::Keyword,
            modifiers_of(&[Stm::MarkupSyntax]),
        );
    }

    /// `emitText out text a`: text with the type and modifiers of `a`.
    fn text(&mut self, text: &Subslice, a: MarkupAttrs) {
        self.tok(text, a.token_type(), a.modifiers());
    }

    /// `emitTitle out t`: a link title, its delimiters as markup syntax and each line of its text
    /// as a `string`.
    fn title(&mut self, t: &LinkTitle) {
        self.syntax(t.opener());
        self.lines(t.content(), SemanticTokenType::String);
        self.syntax(t.closer());
    }

    /// `emitDestination out d`: a destination, its angle brackets (if any) as markup syntax and
    /// its URL as `markupUrl`.
    fn destination(&mut self, d: &LinkDestination) {
        if let Some(angles) = d.angles_q().get() {
            let (o, c) = angles.view();
            self.syntax(o);
            self.syntax(c);
        }
        self.tok(d.url(), SemanticTokenType::MarkupUrl, no_modifiers());
    }

    /// `emitInlines a inlines out`.
    fn inlines(&mut self, a: MarkupAttrs, inlines: &LArray<Inline>) {
        for i in inlines.iter() {
            self.inline(a, i);
        }
    }

    /// `emitInlines.emitInline a i out`.
    fn inline(&mut self, a: MarkupAttrs, i: &Inline) {
        match i.view() {
            InlineView::Text { range } => self.text(range, a),
            InlineView::SoftBreak { .. } => {}
            InlineView::Escape { backslash, char } => {
                self.syntax(backslash);
                self.text(char, a);
            }
            InlineView::Entity { range, .. } => self.text(range, a),
            InlineView::Code {
                open_ticks,
                content,
                close_ticks,
            } => {
                self.syntax(open_ticks);
                self.syntax(close_ticks);
                self.lines(content.lines(), SemanticTokenType::MarkupInlineCode);
            }
            InlineView::Italic {
                open_delim,
                content,
                close_delim,
            } => {
                self.syntax(open_delim);
                self.syntax(close_delim);
                self.inlines(a.with_italic(), content);
            }
            InlineView::Bold {
                open_delim,
                content,
                close_delim,
            } => {
                self.syntax(open_delim);
                self.syntax(close_delim);
                self.inlines(a.with_bold(), content);
            }
            InlineView::Link {
                open_bracket,
                text,
                close_bracket,
                target,
            } => self.bracketed(a, None, open_bracket, text, close_bracket, target),
            InlineView::Image {
                bang,
                open_bracket,
                alt,
                close_bracket,
                target,
            } => self.bracketed(a, Some(bang), open_bracket, alt, close_bracket, target),
            InlineView::HardBreak { marker, .. } => self.syntax(marker),
            InlineView::Autolink {
                open_angle,
                url,
                close_angle,
                ..
            } => {
                self.syntax(open_angle);
                self.syntax(close_angle);
                self.tok(url, SemanticTokenType::MarkupUrl, no_modifiers());
            }
            // The server enables no extensions.
            InlineView::Math { .. } => {}
            InlineView::Html { lines } => self.lines(lines, SemanticTokenType::MarkupInlineCode),
            _ => unreachable!(),
        }
    }

    /// `emitInlines.emitReferenceForm a out inner label form`: a reference-style link's label,
    /// one `markupCrossReference` token per line, and its second brackets, if any, as markup
    /// syntax. In full form the link's text is ordinary inlines and the label is the interior of
    /// the second brackets; in collapsed and shortcut form the link's text *is* the label.
    fn reference_form(
        &mut self,
        a: MarkupAttrs,
        inner: &LArray<Inline>,
        label: &Lines,
        form: &ReferenceLinkForm,
    ) {
        match form.view() {
            ReferenceLinkFormView::Full {
                open_bracket,
                close_bracket,
            } => {
                self.inlines(a, inner);
                self.syntax(open_bracket);
                self.syntax(close_bracket);
            }
            ReferenceLinkFormView::Collapsed {
                open_bracket,
                close_bracket,
            } => {
                self.syntax(open_bracket);
                self.syntax(close_bracket);
            }
            ReferenceLinkFormView::Shortcut => {}
            _ => unreachable!(),
        }
        self.lines(label, SemanticTokenType::MarkupCrossReference);
    }

    /// `emitInlines.emitBracketed bang? openBracket inner closeBracket target out`: the tokens that
    /// `[…]…` links and `![…]…` images share.
    fn bracketed(
        &mut self,
        a: MarkupAttrs,
        bang: Option<&Subslice>,
        open_bracket: &Subslice,
        inner: &LArray<Inline>,
        close_bracket: &Subslice,
        target: &LinkTarget,
    ) {
        if let Some(bang) = bang {
            self.syntax(bang);
        }
        self.syntax(open_bracket);
        self.syntax(close_bracket);
        match target.view() {
            LinkTargetView::Inline {
                open_paren,
                destination,
                close_paren,
                title_q,
            } => {
                self.inlines(a, inner);
                self.syntax(open_paren);
                self.destination(destination);
                if let Some(t) = title_q.get() {
                    self.title(t);
                }
                self.syntax(close_paren);
            }
            LinkTargetView::Reference { label, form, .. } => {
                self.reference_form(a, inner, label, form)
            }
            _ => unreachable!(),
        }
    }

    /// `emitRefDef out r`: a link reference definition, its brackets, colon and title delimiters as
    /// markup syntax, its label as `markupCrossReference`, its destination as `markupUrl` and its
    /// title's text as `string`, the label and the title one token per source line.
    fn ref_def(&mut self, r: &RefDef) {
        self.syntax(r.open_bracket());
        self.lines(r.label(), SemanticTokenType::MarkupCrossReference);
        self.syntax(r.close_bracket());
        self.syntax(r.colon());
        self.destination(r.destination());
        if let Some(t) = r.title_q().get() {
            self.title(t);
        }
    }

    /// `emitBlocks a blocks out`.
    fn blocks(&mut self, a: MarkupAttrs, blocks: &LArray<Block>) {
        for b in blocks.iter() {
            self.block(a, b);
        }
    }

    /// `emitBlocks.emitBlock a b out`.
    fn block(&mut self, a: MarkupAttrs, b: &Block) {
        match b.view() {
            BlockView::Paragraph { content } => self.inlines(a, content),
            BlockView::AtxHeading {
                hashes,
                content,
                close_hashes_q,
                ..
            } => {
                self.syntax(hashes);
                if let Some(c) = close_hashes_q.get() {
                    self.syntax(c);
                }
                self.inlines(a.with_block(MarkupBlockCtxt::Heading), content);
            }
            BlockView::SetextHeading {
                content, underline, ..
            } => {
                self.inlines(a.with_block(MarkupBlockCtxt::Heading), content);
                self.syntax(underline);
            }
            BlockView::FencedCode {
                info,
                open_fence,
                close_fence_q,
                lines,
            } => {
                self.syntax(open_fence);
                if let Some(c) = close_fence_q.get() {
                    self.syntax(c);
                }
                if let Some(tag) = info.info_string_q().get() {
                    self.tok(tag, SemanticTokenType::Function, no_modifiers());
                }
                for line in lines.iter() {
                    self.tok(
                        line.source(),
                        SemanticTokenType::MarkupCodeBlock,
                        no_modifiers(),
                    );
                }
            }
            BlockView::IndentedCode { lines } | BlockView::Html { lines } => {
                for line in lines.iter() {
                    self.tok(
                        line.source(),
                        SemanticTokenType::MarkupCodeBlock,
                        no_modifiers(),
                    );
                }
            }
            BlockView::Blockquote { markers, children } => {
                for m in markers.iter() {
                    self.syntax(m);
                }
                self.blocks(a.with_block(MarkupBlockCtxt::Quote), children);
            }
            BlockView::List { items, .. } => {
                self.blocks(a.with_block(MarkupBlockCtxt::List), items)
            }
            BlockView::ListItem { marker, children } => {
                self.syntax(marker);
                self.blocks(a.with_block(MarkupBlockCtxt::List), children);
            }
            BlockView::LinkRefDef { m } => self.ref_def(m),
            BlockView::ThematicBreak { line } => self.syntax(line),
            _ => unreachable!(),
        }
    }
}

/// `Lean.Server.FileWorker.collectMarkdownTokens text startPos endPos indent`: the tokens of the
/// Markdown docstring between `startPos` and `endPos`. Markup syntax (emphasis delimiters, `#`,
/// `>`, list markers, fences) is `keyword` with the `markupSyntax` modifier, URLs `markupUrl`,
/// code block contents `markupCodeBlock`, and text `markupText`, `markupHeading`, `markupQuote`
/// or `markupList` by its block context, with `markupBold` and `markupItalic` for emphasis. Every
/// token has the `documentation` modifier.
#[lean_obj::lean_export("Lean.Server.FileWorker.collectMarkdownTokens", boxed, reads = file)]
pub fn collect_markdown_tokens(
    text: &FileMap,
    start_pos: PosRaw,
    end_pos: PosRaw,
    indent: &Nat,
) -> LArray<LeanSemanticToken> {
    LArray::from_vec(markdown_tokens(text, start_pos, end_pos, indent))
}

fn markdown_tokens(
    text: &FileMap,
    start_pos: PosRaw,
    end_pos: PosRaw,
    indent: &Nat,
) -> Vec<LeanSemanticToken> {
    let source = text.source();
    // `whole.pos? p`: a position of the whole source, on a character boundary.
    let valid = |p: &PosRaw| {
        p.byte_idx()
            .to_u64()
            .is_some_and(|i| source.as_str().is_char_boundary(i as usize))
    };
    if !valid(&start_pos) || !valid(&end_pos) || start_pos.byte_idx() > end_pos.byte_idx() {
        return Vec::new();
    }
    let slice = Slice::mk(
        source.clone(),
        StringPos::mk(start_pos.clone()),
        StringPos::mk(end_pos),
    );
    // `{}`: `emptyWithCapacity 8` (string keys hash through their instances, so the raw map).
    let external_refs = lean_types::lean_std::data::hash_map::basic::HashMap::<
        lean_obj::LString,
        lean_types::lean::data::markdown::inline::ExternalRef,
    >::from_obj(slean_rt::containers::hash_map::raw::empty(8));
    let blocks =
        crate::data::data::markdown::parser::parse_document(slice, indent, false, &external_refs);
    let mut tokens = MarkdownTokens {
        start: start_pos.byte_idx().clone(),
        out: Vec::new(),
    };
    tokens.blocks(MarkupAttrs::default(), &blocks);
    tokens.out
}

// ---------------------------------------------------------------------------------------------
// `collectVersoTokens`.

use lean_types::lean::data::lsp::language_features::SemanticTokenType as Stt;
use lean_types::lean::doc_string::view as dv;

/// The state of `collectVersoTokens stx getTokens baseModifiers baseColumn`: the tokens so far.
/// `getTokens` collects the tokens of the Lean syntax in Verso metadata elements, which are
/// emitted as they are; every markup token has the modifiers in `base_modifiers` besides its own
/// (`{documentation}` in a documentation comment, none elsewhere); `base_column` is the base column
/// of the documentation comment, whose indentation stays out of the lines of a token split at its
/// newlines.
struct VersoTokens<'a> {
    toks: &'a mut Vec<LeanSemanticToken>,
    get_tokens: &'a dyn Fn(&Syntax) -> Vec<LeanSemanticToken>,
    base_modifiers: SemanticTokenModifiers,
    base_column: Nat,
}

/// The syntax of a `TSyntaxArray`.
fn ts_array(a: &Obj) -> LArray<Syntax> {
    Value::from_obj(a.clone())
}

impl VersoTokens<'_> {
    /// `collectVersoTokens.tok tk k modifiers`: a markup token of type `k` for `tk`, with the
    /// modifiers in `modifiers` and the base ones.
    fn tok(&mut self, tk: &Syntax, k: Stt, modifiers: SemanticTokenModifiers) {
        let modifiers = semantic_token_modifiers_union(&modifiers, &self.base_modifiers);
        emit_syntax_token(self.toks, tk, k, markup_priority(k), modifiers);
    }

    /// `collectVersoTokens.tokLines lit k modifiers`: a token for each real source line of the
    /// literal `lit`, which may contain an escaped newline; the indentation of each line after the
    /// first, up to `baseColumn`, stays out of its token.
    fn tok_lines(&mut self, lit: &Syntax, k: Stt, modifiers: SemanticTokenModifiers) {
        let val = match lit.view() {
            SyntaxView::Node { args, .. } if args.len() == 1 => match args.get(0).unwrap().view() {
                SyntaxView::Atom { val, .. } => Some(val.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(val) = val else {
            return self.tok(lit, k, modifiers);
        };
        let Some(pos) = slean_init::core_data::init::prelude::syntax_get_pos_q(lit, false)
            .get()
            .cloned()
        else {
            return;
        };
        let val = val.as_str();
        if !val.contains('\n') {
            return self.tok(lit, k, modifiers);
        }
        let base = pos_usize(&pos);
        let mut line_start = 0;
        for (i, line) in val.split('\n').enumerate() {
            let mut from = line_start;
            line_start += line.len() + 1;
            if i > 0 {
                for _ in 0..self.base_column.cut().min(line.len()) {
                    if val.as_bytes().get(from) == Some(&b' ') && from < line_start - 1 {
                        from += 1;
                    }
                }
            }
            let to = line_start - 1;
            if from < to {
                let at = |b: usize| PosRaw::mk(Nat::small(base + b));
                let region =
                    crate::data::vocab::syntax::of_range(Range::mk(at(from), at(to)), true);
                self.tok(&region, k, modifiers.clone());
            }
        }
    }

    /// `collectVersoTokens.delim tk`: markup syntax, a `keyword` token with the `markupSyntax`
    /// modifier.
    fn delim(&mut self, tk: &Syntax) {
        self.tok(tk, Stt::Keyword, modifiers_of(&[Stm::MarkupSyntax]));
    }

    /// `collectVersoTokens.goArg arg`.
    fn go_arg(&mut self, arg: &Syntax) {
        use dv::ArgViewView;
        let Some(v) = crate::parser::safe::view::entries::arg_view_of(TSyntax::from_obj(
            arg.clone().into_obj(),
        ))
        .get()
        .cloned() else {
            return;
        };
        match v.view() {
            ArgViewView::Named {
                parens,
                name,
                assign,
                val,
                ..
            } => {
                if let Some(p) = parens.get() {
                    self.delim(p.fst());
                }
                self.tok(name.raw(), Stt::Property, no_modifiers());
                self.delim(assign);
                self.tok(val.raw(), Stt::Parameter, no_modifiers());
                if let Some(p) = parens.get() {
                    self.delim(p.snd());
                }
            }
            ArgViewView::Flag { sign, name, .. } => {
                self.delim(sign);
                self.tok(name.raw(), Stt::Property, no_modifiers());
            }
            ArgViewView::Anon { val, .. } => self.tok(val.raw(), Stt::Parameter, no_modifiers()),
            _ => unreachable!(),
        }
    }

    /// `collectVersoTokens.goTarget tgt`.
    fn go_target(&mut self, tgt: &dv::LinkTargetView) {
        use dv::LinkTargetViewView;
        match tgt.view() {
            LinkTargetViewView::Ref {
                opener,
                name,
                closer,
                ..
            } => {
                self.delim(opener);
                self.tok(name.raw(), Stt::MarkupCrossReference, no_modifiers());
                self.delim(closer);
            }
            LinkTargetViewView::Url {
                opener,
                url,
                closer,
                ..
            } => {
                self.delim(opener);
                self.tok_lines(url.raw(), Stt::MarkupUrl, no_modifiers());
                self.delim(closer);
            }
            _ => unreachable!(),
        }
    }

    /// `collectVersoTokens.goCode code`.
    fn go_code(&mut self, code: &dv::CodeView) {
        use dv::CodeViewApi;
        self.delim(code.opener().raw());
        let lines: LArray<TSyntax> = Value::from_obj(
            crate::parser::safe::doc_syntax::entries::get_verso_code_lines(code.content()),
        );
        for line in lines.iter() {
            let value = crate::parser::safe::doc_syntax::entries::get_verso_code_line(line);
            if let Some(region) = code_line_region(line.raw(), &value) {
                self.tok(&region, Stt::MarkupInlineCode, no_modifiers());
            }
        }
        self.delim(code.closer().raw());
    }

    /// `collectVersoTokens.goItem a marker contents`.
    fn go_item(&mut self, a: MarkupAttrs, marker: &Syntax, contents: &Obj) {
        self.delim(marker);
        for b in ts_array(contents).iter() {
            self.go(a, b);
        }
    }

    /// `collectVersoTokens.goDelimited a opener closer content`.
    fn go_delimited(&mut self, a: MarkupAttrs, opener: &Syntax, closer: &Syntax, content: &Obj) {
        self.delim(opener);
        for i in ts_array(content).iter() {
            self.go(a, i);
        }
        self.delim(closer);
    }

    /// `collectVersoTokens.goDesc a item`.
    fn go_desc(&mut self, a: MarkupAttrs, item: &dv::DescItemView) {
        use dv::DescItemViewApi;
        self.delim(item.marker());
        for i in ts_array(item.term()).iter() {
            self.go(a.with_block(MarkupBlockCtxt::List), i);
        }
        for b in ts_array(item.desc()).iter() {
            self.go(a, b);
        }
    }

    /// `collectVersoTokens.go a stx`: an inline, a block, or (for anything else) its children.
    fn go(&mut self, a: MarkupAttrs, stx: &Syntax) {
        use dv::*;
        let ts = TSyntax::from_obj(stx.clone().into_obj());
        if let Some(v) = crate::parser::safe::view::entries::inline_view_of(ts.clone())
            .get()
            .cloned()
        {
            match v.view() {
                InlineViewView::Text { view_: v } => {
                    self.tok_lines(v.content().raw(), a.token_type(), a.modifiers())
                }
                InlineViewView::Linebreak { .. } => {}
                InlineViewView::Bold { view_: v } => self.go_delimited(
                    a.with_bold(),
                    v.opener().raw(),
                    v.closer().raw(),
                    v.content(),
                ),
                InlineViewView::Emph { view_: v } => self.go_delimited(
                    a.with_italic(),
                    v.opener().raw(),
                    v.closer().raw(),
                    v.content(),
                ),
                InlineViewView::Link { view_: v } => {
                    self.go_delimited(a, v.opener(), v.closer(), v.content());
                    self.go_target(v.target());
                }
                InlineViewView::Image { view_: v } => {
                    self.delim(v.opener());
                    self.tok_lines(v.alt().raw(), Stt::String, no_modifiers());
                    self.delim(v.closer());
                    self.go_target(v.target());
                }
                InlineViewView::Footnote { view_: v } => {
                    self.delim(v.opener());
                    self.tok(v.name().raw(), Stt::MarkupCrossReference, no_modifiers());
                    self.delim(v.closer());
                }
                InlineViewView::Code { view_: v } => self.go_code(v),
                InlineViewView::Role { view_: v } => {
                    self.delim(v.brace_open());
                    self.tok(v.name().raw(), Stt::Function, no_modifiers());
                    for arg in ts_array(v.args()).iter() {
                        self.go_arg(arg);
                    }
                    self.delim(v.brace_close());
                    if let Some(b) = v.brackets().get() {
                        self.delim(b.fst());
                    }
                    for i in ts_array(v.content()).iter() {
                        self.go(a, i);
                    }
                    if let Some(b) = v.brackets().get() {
                        self.delim(b.snd());
                    }
                }
                InlineViewView::Math { view_: v } => {
                    self.delim(v.marker().raw());
                    self.go_code(v.code());
                }
                _ => unreachable!(),
            }
        } else if let Some(v) = crate::parser::safe::view::entries::block_view_of(ts)
            .get()
            .cloned()
        {
            match v.view() {
                BlockViewView::Para { view_: v } => {
                    for i in ts_array(v.content()).iter() {
                        self.go(a, i);
                    }
                }
                BlockViewView::Codeblock { view_: v } => {
                    self.delim(v.open_fence().raw());
                    if let Some(x) = v.name_q().get() {
                        self.tok(x.raw(), Stt::Function, no_modifiers());
                        for arg in ts_array(v.args()).iter() {
                            self.go_arg(arg);
                        }
                    }
                    let lines: LArray<TSyntax> = Value::from_obj(
                        crate::parser::safe::doc_syntax::entries::get_verso_code_block_lines(
                            v.content(),
                        ),
                    );
                    for line in lines.iter() {
                        let value =
                            crate::parser::safe::doc_syntax::entries::get_verso_code_line(line);
                        if let Some(region) = code_line_region(line.raw(), &value) {
                            self.tok(&region, Stt::MarkupCodeBlock, no_modifiers());
                        }
                    }
                    self.delim(v.close_fence().raw());
                }
                BlockViewView::Directive { view_: v } => {
                    self.delim(v.opener().raw());
                    self.tok(v.name().raw(), Stt::Function, no_modifiers());
                    for arg in ts_array(v.args()).iter() {
                        self.go_arg(arg);
                    }
                    for b in ts_array(v.content()).iter() {
                        self.go(a, b);
                    }
                    self.delim(v.closer().raw());
                }
                BlockViewView::Command { view_: v } => {
                    self.delim(v.brace_open());
                    self.tok(v.name().raw(), Stt::Function, no_modifiers());
                    for arg in ts_array(v.args()).iter() {
                        self.go_arg(arg);
                    }
                    self.delim(v.brace_close());
                }
                BlockViewView::Metadata { view_: v } => {
                    self.delim(v.opener());
                    let more = (self.get_tokens)(v.contents().raw());
                    self.toks.extend(more);
                    self.delim(v.closer());
                }
                BlockViewView::LinkRef { view_: v } => {
                    self.delim(v.opener());
                    self.tok(v.name().raw(), Stt::MarkupCrossReference, no_modifiers());
                    self.delim(v.closer());
                    self.tok(v.url().raw(), Stt::MarkupUrl, no_modifiers());
                }
                BlockViewView::FootnoteRef { view_: v } => {
                    self.delim(v.opener());
                    self.tok(v.name().raw(), Stt::MarkupCrossReference, no_modifiers());
                    self.delim(v.closer());
                    for i in ts_array(v.content()).iter() {
                        self.go(a, i);
                    }
                }
                BlockViewView::Header { view_: v } => {
                    self.delim(v.marker().raw());
                    for i in ts_array(v.content()).iter() {
                        self.go(a.with_block(MarkupBlockCtxt::Heading), i);
                    }
                }
                BlockViewView::Ul { view_: v } => {
                    for item in v.items().iter() {
                        self.go_item(
                            a.with_block(MarkupBlockCtxt::List),
                            item.marker().raw(),
                            item.contents(),
                        );
                    }
                }
                BlockViewView::Ol { view_: v } => {
                    for item in v.items().iter() {
                        self.go_item(
                            a.with_block(MarkupBlockCtxt::List),
                            item.marker().raw(),
                            item.contents(),
                        );
                    }
                }
                BlockViewView::Dl { view_: v } => {
                    for item in v.items().iter() {
                        self.go_desc(a, item);
                    }
                }
                BlockViewView::Blockquote { view_: v } => {
                    self.delim(v.marker());
                    for b in ts_array(v.content()).iter() {
                        self.go(a.with_block(MarkupBlockCtxt::Quote), b);
                    }
                }
                _ => unreachable!(),
            }
        } else {
            for arg in slean_init::core_data::init::prelude::syntax_get_args(stx).iter() {
                self.go(a, arg);
            }
        }
    }
}

/// `collectVersoTokens.codeLine line value`: the region of a code block line to highlight, without
/// its final newline, because some LSP clients (VS Code included) ignore a token that spans a line
/// break.
fn code_line_region(line: &Syntax, value: &lean_obj::LString) -> Option<Syntax> {
    let r = crate::data::vocab::syntax::get_range_q(line, false)
        .get()
        .cloned()?;
    let pos = r.start().clone();
    let tail = r.stop().clone();
    let tail = if value.as_str().ends_with('\n') {
        PosRaw::mk(tail.byte_idx().sub(&Nat::small(1)))
    } else {
        tail
    };
    Some(crate::data::vocab::syntax::of_range(
        Range::mk(pos, tail),
        true,
    ))
}

/// `collectVersoTokens.codeLine line value`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.codeLine",
    boxed
)]
pub fn code_line(line: &Syntax, value: &lean_obj::LString) -> LOption<Syntax> {
    LOption::from_option(code_line_region(line, value))
}

/// `Lean.Server.FileWorker.dbgShowTokens text toks`: the tokens by line (lines ascending, a line's
/// tokens by start column, stably), one line `l:\t[(c1, (c2, (type, (priority, modifiers)))), ...]`
/// each, as `toString` prints the tuples, the type and the modifiers as JSON.
#[lean_obj::lean_export("Lean.Server.FileWorker.dbgShowTokens", boxed, reads = file)]
pub fn dbg_show_tokens(text: FileMap, toks: &LArray<LeanSemanticToken>) -> lean_obj::LString {
    type Entry = (Nat, Nat, LeanSemanticToken);
    let json = |j| crate::data::data::json::pretty(j, &Nat::small(80));
    // `byLine`, its keys in first-seen order (sorted below, and keys are distinct).
    let mut by_line: Vec<(Nat, Vec<Entry>)> = Vec::new();
    for tok in toks.iter() {
        let start = crate::data::data::lsp_utf16::utf8_to_lsp(&text, tok.range().start());
        let stop = crate::data::data::lsp_utf16::utf8_to_lsp(&text, tok.range().stop());
        let (l, c1, c2) = (
            start.line().clone(),
            start.character().clone(),
            stop.character().clone(),
        );
        let e = (c1, c2, tok.clone());
        match by_line.iter_mut().find(|(k, _)| *k == l) {
            Some((_, v)) => v.push(e),
            None => by_line.push((l, vec![e])),
        }
    }
    let by_line = slean_base::sort::merge_sort(by_line, |x, y| x.0 <= y.0);
    let mut out = String::new();
    for (l, vals) in by_line {
        let vals = slean_base::sort::merge_sort(vals, |x, y| x.0 <= y.0);
        let items: Vec<String> = vals
            .iter()
            .map(|(c1, c2, tok)| {
                let ty = json(lean_types::lean::data::lsp::language_features::lean_lsp_inst_to_json_semantic_token_type_to_json::<crate::data::derive_rt::Rt>(tok.r#type()));
                let modifiers: Vec<String> = crate::data::data::lsp_language_features::semantic_token_modifiers_to_array(tok.modifiers())
                    .iter()
                    .map(|m| {
                        json(lean_types::lean::data::lsp::language_features::lean_lsp_inst_to_json_semantic_token_modifier_to_json::<crate::data::derive_rt::Rt>(Stm::from_repr(m.unbox().unwrap() as u8)))
                            .as_str()
                            .to_string()
                    })
                    .collect();
                format!(
                    "({}, ({}, ({}, ({}, #[{}]))))",
                    c1,
                    c2,
                    ty.as_str(),
                    tok.priority(),
                    modifiers.join(", ")
                )
            })
            .collect();
        out.push_str(&format!("{}:\t[{}]\n", l, items.join(", ")));
    }
    lean_obj::LString::new(&out)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instTypeNameSemanticTokensState", module = "Lean.Server.FileWorker.SemanticHighlighting")] pub c_l_lean_server_fileworker_insttypenamesemantictokensstate "Lean.Server.FileWorker.instTypeNameSemanticTokensState" = {
        let v1666_x_1 = s("SemanticTokensState");
        let v1666_x_2 = s("FileWorker");
        let v1666_x_3 = s("Server");
        let v1666_x_4 = s("Lean");
        f_l_lean_name_mkstr4(v1666_x_4.clone(), v1666_x_3.clone(), v1666_x_2.clone(), v1666_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7", module = "Lean.Server.FileWorker.SemanticHighlighting")] pub c_lean_server_fileworker_instimpl_lean_server_fileworker_semantichighlighting_607881837_hygctx_hyg_7 "Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7" = { lean_obj::Value::into_obj(lean_name!("Lean.Server.FileWorker.SemanticTokensState")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "semantic_highlighting/derived.rs"]
pub mod derived;
