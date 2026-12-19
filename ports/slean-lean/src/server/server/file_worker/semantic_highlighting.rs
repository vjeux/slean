//! Port of `Lean.Server.FileWorker.SemanticHighlighting`
//! (`src/Lean/Server/FileWorker/SemanticHighlighting.lean`): semantic tokens with LSP positions,
//! made non-overlapping and delta-encoded, and the semantic token requests. The token collectors,
//! the Verso docstring tokens (meta-match's share) and `dbgShowTokens` are here too; the derived
//! instances are lean-derive's.

use crate::server::server::async_list::{get_finished_prefix_with_timeout, wait_until};
use crate::server::server::request_cancellation::request_cancellation_token_cancellation_tasks;
use crate::server::server::requests::{request_m_check_cancelled, request_m_map_task_costly};
use crate::server::server::snapshots::{snapshot_end_pos, snapshot_info_tree_unforced};
use crate::server::support;
use lean_obj::closure::est_out;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::lsp::basic_aux::Position;
use lean_types::lean::data::lsp::language_features::{
    SemanticTokenType, SemanticTokens, SemanticTokensParams, SemanticTokensRangeParams,
};
use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::server::async_list::AsyncList;
use lean_types::lean::server::file_worker::semantic_highlighting::{
    AbsoluteLspSemanticToken as Tok, HandleOverlapState, LeanSemanticToken, SemanticTokensState,
};
use lean_types::lean::server::file_worker::utils::EditableDocument;
use lean_types::lean::server::requests::{LspResponse, RequestContext, RequestError};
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
#[lean_obj::lean_export("Lean.Server.FileWorker.computeAbsoluteLspSemanticTokens", boxed)]
pub fn compute_absolute_lsp_semantic_tokens(
    text: FileMap,
    begin_pos: &PosRaw,
    end_pos_q: &LOption<PosRaw>,
    tokens: &LArray<LeanSemanticToken>,
) -> LArray<Tok> {
    let mut out = Vec::new();
    for tok in tokens.iter() {
        let stx = tok.stx();
        let (Some(pos), Some(tail_pos)) = (
            slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
                .get()
                .cloned(),
            slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
                .get()
                .cloned(),
        ) else {
            continue;
        };
        if !(byte(begin_pos) <= byte(&pos) && end_pos_q.get().is_none_or(|e| byte(&pos) < byte(e)))
        {
            continue;
        }
        if !(byte(&pos) < byte(&tail_pos)) {
            continue;
        }
        let lsp_pos = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), &pos);
        let lsp_tail_pos =
            crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), &tail_pos);
        out.push(Tok::mk(
            lsp_pos,
            lsp_tail_pos,
            tok.r#type(),
            tok.priority().clone(),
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
fn better_(t: &Tok, so_far: &Tok) -> bool {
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

/// `HandleOverlapState.untilToken.better t soFar`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState.untilToken.better",
    boxed
)]
pub fn handle_overlap_state_until_token_better(t: &Tok, so_far: &Tok) -> bool {
    better_(t, so_far)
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
    // A stable sort (`List.mergeSort`): the input order is the final tiebreaker.
    let mut sorted: Vec<Tok> = tokens.iter().cloned().collect();
    sorted.sort_by(|a, b| {
        cmp_pos(a.pos(), b.pos()).then_with(|| cmp_pos(a.tail_pos(), b.tail_pos()))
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
/// line and start, length, type, no modifiers).
#[lean_obj::lean_export("Lean.Server.FileWorker.computeDeltaLspSemanticTokens")]
pub fn compute_delta_lsp_semantic_tokens(tokens: LArray<Tok>) -> SemanticTokens {
    let mut toks: Vec<Tok> = tokens.iter().cloned().collect();
    support::qsort(&mut toks, &mut |a: &Tok, b: &Tok| {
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
        data.extend([delta_line, delta_start, length, token_type, Nat::small(0)]);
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
    let begin_pos =
        crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, p.range().start().clone());
    let end_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, p.range().end().clone());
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

use lean_types::init::prelude::{Syntax, SyntaxView};
use slean_rt::containers::tree_map::TreeMapExt;

fn semantic_token(stx: Syntax, ty: SemanticTokenType) -> LeanSemanticToken {
    LeanSemanticToken::mk(stx, ty, Nat::small(5))
}

/// `Lean.Server.FileWorker.collectSyntaxBasedSemanticTokens text stx`: field projections as
/// properties, keywords by the keyword map; nothing in `noHighlightKinds`; Verso docs only.
#[lean_obj::lean_export("Lean.Server.FileWorker.collectSyntaxBasedSemanticTokens")]
pub fn collect_syntax_based_semantic_tokens(
    text: FileMap,
    stx: Syntax,
) -> LArray<LeanSemanticToken> {
    // spec 036 FR4: held on <= v4.35 (Verso docstring highlighting predates Lean.DocString.View).

    let arg = |s: &Syntax, i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
    };
    let term = |k: &str| support::name(&["Lean", "Parser", "Term", k]);
    let ident_kind = support::name(&["ident"]);
    // `($e.$id:ident)
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &term("proj"))
        && slean_init::core_data::init::prelude::syntax_is_of_kind(arg(&stx, 2), &ident_kind)
    {
        let tokens = collect_syntax_based_semantic_tokens(text, arg(&stx, 0));
        return tokens.push(semantic_token(arg(&stx, 2), SemanticTokenType::Property));
    }
    // `($e |>.$field:ident)
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &term("pipeProj"))
        && slean_init::core_data::init::prelude::syntax_is_of_kind(arg(&stx, 2), &ident_kind)
        && slean_init::core_data::init::prelude::syntax_matches_null(arg(&stx, 3), &Nat::small(0))
        && slean_init::core_data::init::prelude::syntax_matches_null(arg(&stx, 4), &Nat::small(0))
    {
        let tokens = collect_syntax_based_semantic_tokens(text, arg(&stx, 0));
        return tokens.push(semantic_token(arg(&stx, 2), SemanticTokenType::Property));
    }
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if crate::lean_globals::lean::server::file_worker::semantic_highlighting::NO_HIGHLIGHT_KINDS
        .get()
        .iter()
        .any(|k| *k == kind)
    {
        return LArray::new();
    }
    if crate::lean_globals::lean::server::file_worker::semantic_highlighting::DOC_KINDS
        .get()
        .iter()
        .any(|k| *k == kind)
    {
        // Docs are only highlighted in Verso format.
        let body = arg(&stx, 1);
        if slean_init::core_data::init::prelude::syntax_is_of_kind(
            body.clone(),
            &support::name(&["Lean", "Parser", "Command", "versoCommentBody"]),
        ) {
            let text_for_v35 = text.clone();
            let text = Shared::new(text);
            let get_tokens = crate::server::support::closure_fn(1, move |a| {
                collect_syntax_based_semantic_tokens(
                    text.get().clone(),
                    Syntax::from_obj(support::arg1(a)),
                )
                .into_obj()
            });
            let _ = &text_for_v35;
            return
                crate::server::server::file_worker::semantic_highlighting::verso::collect_verso_tokens_entry(
                    body,
                    get_tokens.into_obj(),
                )
            ;
        }
        return LArray::new();
    }
    let tokens = if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &support::name(&["choice"]),
    ) {
        collect_syntax_based_semantic_tokens(text, arg(&stx, 0))
    } else {
        let mut v = Vec::new();
        for a in slean_init::core_data::init::prelude::syntax_get_args(&stx).iter() {
            v.extend(
                collect_syntax_based_semantic_tokens(text.clone(), a.clone())
                    .iter()
                    .cloned(),
            );
        }
        LArray::from_vec(v)
    };
    let SyntaxView::Atom { val, .. } = stx.view() else {
        return tokens;
    };
    let id_first = |c: Option<char>| {
        c.is_some_and(|c| slean_init::core_data::init::meta::defs::is_id_first(c))
    };
    let is_regular_keyword = id_first(val.as_str().chars().next());
    let is_hash_keyword = id_first(
        val.as_str()
            .strip_prefix('#')
            .and_then(|r| r.chars().next()),
    );
    if !is_regular_keyword && !is_hash_keyword {
        return tokens;
    }
    let ty = crate::lean_globals::lean::server::file_worker::semantic_highlighting::KEYWORD_SEMANTIC_TOKEN_MAP
        .get()
        .get(
            |a: &lean_obj::LString, b: &lean_obj::LString| a.as_bytes().cmp(b.as_bytes()),
            val,
        )
        .map(|t| t.get())
        .unwrap_or(SemanticTokenType::Keyword);
    tokens.push(semantic_token(stx, ty))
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
        collect_info_based_semantic_tokens_lam_0(&info).into_obj()
    });
    let nodes: lean_types::List<LeanSemanticToken> =
        lean_obj::retype(crate::elab::info_tree::util::deepest_nodes(p.into_obj(), i));
    LArray::from_vec(nodes.iter().cloned().collect())
}

/// The node function of `collectInfoBasedSemanticTokens`.
fn collect_info_based_semantic_tokens_lam_0(
    info: &lean_types::lean::elab::info_tree::types::Info,
) -> lean_types::Option<LeanSemanticToken> {
    use lean_types::lean::elab::info_tree::types::InfoView;
    let InfoView::OfTermInfo { i: ti } = info.view() else {
        return lean_types::Option::none();
    };
    let stx = ti.to_elab_info().stx().clone();
    if !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view(),
        lean_types::init::prelude::SourceInfoView::Original { .. }
    ) {
        return lean_types::Option::none();
    }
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
                return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Function));
            }
        } else if !crate::data::vocab::local_context::is_implementation_detail(local_decl) {
            return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Variable));
        }
    }
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
        == *crate::lean_globals::lean::parser::term::IDENT_PROJ_KIND.get()
    {
        return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Property));
    }
    lean_types::Option::none()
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
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let cmp = |a: &lean_obj::LString, b: &lean_obj::LString| a.as_str().cmp(b.as_str());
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
// `collectVersoTokens` (meta-match's share of SemanticHighlighting.lean).

pub mod verso {
    //! The semantic tokens of Verso docstrings.
    use crate::server::server::file_worker::request_handling::handlers::*;

    // ---------------------------------------------------------------------------------------------
    // `collectVersoTokens` (meta-match's share of SemanticHighlighting.lean).

    pub(crate) use lean_types::lean::data::lsp::language_features::SemanticTokenType as Stt;

    pub(crate) use lean_types::lean::doc_string::view as dv;

    pub(crate) use lean_types::lean::server::file_worker::semantic_highlighting::{
        LeanSemanticToken, LeanSemanticTokenApi,
    };

    /// The state of `collectVersoTokens.go`: the tokens collected so far.
    pub(crate) struct VersoTokens<'a> {
        toks: Vec<LeanSemanticToken>,
        get_tokens: &'a dyn Fn(&Syntax) -> LArray<LeanSemanticToken>,
    }

    /// `collectVersoTokens stx getTokens`: the semantic tokens of a Verso docstring's syntax.
    pub fn collect_verso_tokens(
        stx: &Syntax,
        get_tokens: &dyn Fn(&Syntax) -> LArray<LeanSemanticToken>,
    ) -> LArray<LeanSemanticToken> {
        let mut st = VersoTokens {
            toks: Vec::new(),
            get_tokens,
        };
        verso_go(&mut st, stx);
        LArray::from_vec(st.toks)
    }

    /// `collectVersoTokens.tok tk k`: strings get priority 3, so that anything more specific in a
    /// code element overrides them; everything else 5.
    pub(crate) fn verso_tok(st: &mut VersoTokens, tk: &Syntax, k: Stt) {
        let priority = if matches!(k, Stt::String) { 3 } else { 5 };
        st.toks
            .push(LeanSemanticToken::mk(tk.clone(), k, Nat::small(priority)));
    }

    /// `collectVersoTokens.codeLine line value`: the line's range, without its final newline.
    pub(crate) fn verso_code_line(line: &Syntax, value: &LString) -> Option<Syntax> {
        use lean_types::lean::syntax::{Range, RangeApi};
        let r = crate::data::vocab::syntax::get_range_q(line, false)
            .get()
            .cloned()?;
        let pos = r.start().clone();
        let tail = r.stop().clone();
        let tail = if value.as_str().ends_with('\n') {
            lean_types::init::prelude::PosRaw::mk(tail.byte_idx().sub(&Nat::small(1)))
        } else {
            tail
        };
        Some(crate::data::vocab::syntax::of_range(
            Range::mk(pos, tail),
            true,
        ))
    }

    /// `collectVersoTokens.goArg arg`.
    pub(crate) fn verso_go_arg(st: &mut VersoTokens, arg: &Syntax) {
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
                    verso_tok(st, p.fst(), Stt::Keyword);
                }
                verso_tok(st, name.raw(), Stt::Property);
                verso_tok(st, assign, Stt::Keyword);
                verso_tok(st, val.raw(), Stt::Parameter);
                if let Some(p) = parens.get() {
                    verso_tok(st, p.snd(), Stt::Keyword);
                }
            }
            ArgViewView::Flag { sign, name, .. } => {
                verso_tok(st, sign, Stt::Keyword);
                verso_tok(st, name.raw(), Stt::Property);
            }
            ArgViewView::Anon { val, .. } => verso_tok(st, val.raw(), Stt::Parameter),
            _ => unreachable!(),
        }
    }

    /// `collectVersoTokens.goTarget tgt`.
    pub(crate) fn verso_go_target(st: &mut VersoTokens, tgt: &dv::LinkTargetView) {
        use dv::LinkTargetViewView;
        match tgt.view() {
            LinkTargetViewView::Ref {
                opener,
                name,
                closer,
                ..
            } => {
                verso_tok(st, opener, Stt::Keyword);
                verso_tok(st, name.raw(), Stt::Property);
                verso_tok(st, closer, Stt::Keyword);
            }
            LinkTargetViewView::Url {
                opener,
                url,
                closer,
                ..
            } => {
                verso_tok(st, opener, Stt::Keyword);
                verso_tok(st, url.raw(), Stt::String);
                verso_tok(st, closer, Stt::Keyword);
            }
            _ => unreachable!(),
        }
    }

    /// `collectVersoTokens.goCode code`.
    pub(crate) fn verso_go_code(st: &mut VersoTokens, code: &dv::CodeView) {
        use dv::CodeViewApi;
        verso_tok(st, code.opener().raw(), Stt::Keyword);
        let lines: LArray<TSyntax> = Value::from_obj(
            crate::parser::safe::doc_syntax::entries::get_verso_code_lines(code.content()),
        );
        for line in lines.iter() {
            let value = crate::parser::safe::doc_syntax::entries::get_verso_code_line(line);
            if let Some(region) = verso_code_line(line.raw(), &value) {
                verso_tok(st, &region, Stt::String);
            }
        }
        verso_tok(st, code.closer().raw(), Stt::Keyword);
    }

    /// The syntax of a `TSyntaxArray`.
    pub(crate) fn ts_array(a: &Obj) -> LArray<Syntax> {
        Value::from_obj(a.clone())
    }

    /// `collectVersoTokens.goItem marker contents`.
    pub(crate) fn verso_go_item(st: &mut VersoTokens, marker: &Syntax, contents: &Obj) {
        verso_tok(st, marker, Stt::Keyword);
        for b in ts_array(contents).iter() {
            verso_go(st, b);
        }
    }

    /// `collectVersoTokens.goDelimited opener closer content`.
    pub(crate) fn verso_go_delimited(
        st: &mut VersoTokens,
        opener: &Syntax,
        closer: &Syntax,
        content: &Obj,
    ) {
        verso_tok(st, opener, Stt::Keyword);
        for i in ts_array(content).iter() {
            verso_go(st, i);
        }
        verso_tok(st, closer, Stt::Keyword);
    }

    /// `collectVersoTokens.goDesc item`.
    pub(crate) fn verso_go_desc(st: &mut VersoTokens, item: &dv::DescItemView) {
        use dv::DescItemViewApi;
        verso_tok(st, item.marker(), Stt::Keyword);
        for i in ts_array(item.term()).iter() {
            verso_go(st, i);
        }
        for b in ts_array(item.desc()).iter() {
            verso_go(st, b);
        }
    }

    /// `collectVersoTokens.go stx`: an inline, a block, or (for anything else) its children.
    pub(crate) fn verso_go(st: &mut VersoTokens, stx: &Syntax) {
        use dv::*;
        let ts = TSyntax::from_obj(stx.clone().into_obj());
        if let Some(v) = crate::parser::safe::view::entries::inline_view_of(ts.clone())
            .get()
            .cloned()
        {
            match v.view() {
                InlineViewView::Text { .. } | InlineViewView::Linebreak { .. } => {}
                InlineViewView::Bold { view_: v } => {
                    verso_go_delimited(st, v.opener().raw(), v.closer().raw(), v.content())
                }
                InlineViewView::Emph { view_: v } => {
                    verso_go_delimited(st, v.opener().raw(), v.closer().raw(), v.content())
                }
                InlineViewView::Link { view_: v } => {
                    verso_go_delimited(st, v.opener(), v.closer(), v.content());
                    verso_go_target(st, v.target());
                }
                InlineViewView::Image { view_: v } => {
                    verso_tok(st, v.opener(), Stt::Keyword);
                    verso_tok(st, v.alt().raw(), Stt::String);
                    verso_tok(st, v.closer(), Stt::Keyword);
                    verso_go_target(st, v.target());
                }
                InlineViewView::Footnote { view_: v } => {
                    verso_tok(st, v.opener(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Property);
                    verso_tok(st, v.closer(), Stt::Keyword);
                }
                InlineViewView::Code { view_: v } => verso_go_code(st, v),
                InlineViewView::Role { view_: v } => {
                    verso_tok(st, v.brace_open(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Function);
                    for a in ts_array(v.args()).iter() {
                        verso_go_arg(st, a);
                    }
                    verso_tok(st, v.brace_close(), Stt::Keyword);
                    if let Some(b) = v.brackets().get() {
                        verso_tok(st, b.fst(), Stt::Keyword);
                    }
                    for i in ts_array(v.content()).iter() {
                        verso_go(st, i);
                    }
                    if let Some(b) = v.brackets().get() {
                        verso_tok(st, b.snd(), Stt::Keyword);
                    }
                }
                InlineViewView::Math { view_: v } => {
                    verso_tok(st, v.marker().raw(), Stt::Keyword);
                    verso_go_code(st, v.code());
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
                        verso_go(st, i);
                    }
                }
                BlockViewView::Codeblock { view_: v } => {
                    verso_tok(st, v.open_fence().raw(), Stt::Keyword);
                    if let Some(x) = v.name_q().get() {
                        verso_tok(st, x.raw(), Stt::Function);
                        for a in ts_array(v.args()).iter() {
                            verso_go_arg(st, a);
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
                        if let Some(region) = verso_code_line(line.raw(), &value) {
                            verso_tok(st, &region, Stt::String);
                        }
                    }
                    verso_tok(st, v.close_fence().raw(), Stt::Keyword);
                }
                BlockViewView::Directive { view_: v } => {
                    verso_tok(st, v.opener().raw(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Function);
                    for a in ts_array(v.args()).iter() {
                        verso_go_arg(st, a);
                    }
                    for b in ts_array(v.content()).iter() {
                        verso_go(st, b);
                    }
                    verso_tok(st, v.closer().raw(), Stt::Keyword);
                }
                BlockViewView::Command { view_: v } => {
                    verso_tok(st, v.brace_open(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Function);
                    for a in ts_array(v.args()).iter() {
                        verso_go_arg(st, a);
                    }
                    verso_tok(st, v.brace_close(), Stt::Keyword);
                }
                BlockViewView::Metadata { view_: v } => {
                    verso_tok(st, v.opener(), Stt::Keyword);
                    let more = (st.get_tokens)(v.contents().raw());
                    st.toks.extend(more.iter().cloned());
                    verso_tok(st, v.closer(), Stt::Keyword);
                }
                BlockViewView::LinkRef { view_: v } => {
                    verso_tok(st, v.opener(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Property);
                    verso_tok(st, v.closer(), Stt::Keyword);
                    verso_tok(st, v.url().raw(), Stt::String);
                }
                BlockViewView::FootnoteRef { view_: v } => {
                    verso_tok(st, v.opener(), Stt::Keyword);
                    verso_tok(st, v.name().raw(), Stt::Property);
                    verso_tok(st, v.closer(), Stt::Keyword);
                    for i in ts_array(v.content()).iter() {
                        verso_go(st, i);
                    }
                }
                BlockViewView::Header { view_: v } => {
                    verso_tok(st, v.marker().raw(), Stt::Keyword);
                    for i in ts_array(v.content()).iter() {
                        verso_go(st, i);
                    }
                }
                BlockViewView::Ul { view_: v } => {
                    for item in v.items().iter() {
                        verso_go_item(st, item.marker().raw(), item.contents());
                    }
                }
                BlockViewView::Ol { view_: v } => {
                    for item in v.items().iter() {
                        verso_go_item(st, item.marker().raw(), item.contents());
                    }
                }
                BlockViewView::Dl { view_: v } => {
                    for item in v.items().iter() {
                        verso_go_desc(st, item);
                    }
                }
                BlockViewView::Blockquote { view_: v } => {
                    verso_tok(st, v.marker(), Stt::Keyword);
                    for b in ts_array(v.content()).iter() {
                        verso_go(st, b);
                    }
                }
                _ => unreachable!(),
            }
        } else {
            for a in slean_init::core_data::init::prelude::syntax_get_args(stx).iter() {
                verso_go(st, a);
            }
        }
    }

    // The compiled entries of `collectVersoTokens` and its helpers (`StateM (Array LeanSemanticToken)`).

    /// Runs a helper from the state `s` and returns `((), s')`.
    pub(crate) fn verso_entry(
        get_tokens: Option<&Closure>,
        s: LArray<LeanSemanticToken>,
        f: impl FnOnce(&mut VersoTokens),
    ) -> Obj {
        let gt = |stx: &Syntax| -> LArray<LeanSemanticToken> {
            match get_tokens {
                Some(c) => Value::from_obj(c.apply1(stx.clone().into_obj())),
                None => LArray::new(),
            }
        };
        let mut st = VersoTokens {
            toks: s.iter().cloned().collect(),
            get_tokens: &gt,
        };
        f(&mut st);
        Prod::<Obj, LArray<LeanSemanticToken>>::new(Obj::boxed(0), LArray::from_vec(st.toks))
            .into_obj()
    }

    /// The compiled entry of `collectVersoTokens stx getTokens`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens"
    )]
    pub fn collect_verso_tokens_entry(stx: Syntax, get_tokens: Obj) -> LArray<LeanSemanticToken> {
        let get_tokens = Closure::from_obj(get_tokens);
        let gt = |s: &Syntax| -> LArray<LeanSemanticToken> {
            Value::from_obj(get_tokens.apply1(s.clone().into_obj()))
        };
        collect_verso_tokens(&stx, &gt)
    }

    /// `collectVersoTokens.go stx`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.go"
    )]
    pub fn collect_verso_tokens_go(
        get_tokens: Obj,
        stx: Syntax,
        s: LArray<LeanSemanticToken>,
    ) -> Obj {
        let get_tokens = Closure::from_obj(get_tokens);
        verso_entry(Some(&get_tokens), s, |st| verso_go(st, &stx))
    }

    /// `collectVersoTokens.tok tk k`.
    #[lean_obj::lean_export("_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.tok", boxed, repr(x1 = u8))]
    pub fn tok(tk: Syntax, k: Stt, s: LArray<LeanSemanticToken>) -> Obj {
        verso_entry(None, s, |st| verso_tok(st, &tk, k))
    }

    /// `collectVersoTokens.codeLine line value`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.codeLine",
        boxed
    )]
    pub fn code_line(line: &Syntax, value: &LString) -> LOption<Syntax> {
        match verso_code_line(line, value) {
            Some(s) => LOption::some(s),
            None => LOption::none(),
        }
    }

    /// `collectVersoTokens.goArg arg`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goArg"
    )]
    pub fn go_arg(arg: TSyntax, s: LArray<LeanSemanticToken>) -> Obj {
        verso_entry(None, s, |st| verso_go_arg(st, arg.raw()))
    }

    /// `collectVersoTokens.goTarget tgt`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goTarget"
    )]
    pub fn go_target(tgt: dv::LinkTargetView, s: LArray<LeanSemanticToken>) -> Obj {
        verso_entry(None, s, |st| verso_go_target(st, &tgt))
    }

    /// `collectVersoTokens.goCode code`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goCode"
    )]
    pub fn go_code(code: dv::CodeView, s: LArray<LeanSemanticToken>) -> Obj {
        verso_entry(None, s, |st| verso_go_code(st, &code))
    }

    /// `collectVersoTokens.goItem marker contents`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goItem",
        boxed
    )]
    pub fn go_item(
        get_tokens: Obj,
        marker: Syntax,
        contents: &Obj,
        s: LArray<LeanSemanticToken>,
    ) -> Obj {
        let get_tokens = Closure::from_obj(get_tokens);
        verso_entry(Some(&get_tokens), s, |st| {
            verso_go_item(st, &marker, contents)
        })
    }

    /// `collectVersoTokens.goDelimited opener closer content`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goDelimited",
        boxed
    )]
    pub fn go_delimited(
        get_tokens: Obj,
        opener: Syntax,
        closer: Syntax,
        content: &Obj,
        s: LArray<LeanSemanticToken>,
    ) -> Obj {
        let get_tokens = Closure::from_obj(get_tokens);
        verso_entry(Some(&get_tokens), s, |st| {
            verso_go_delimited(st, &opener, &closer, content)
        })
    }

    /// `collectVersoTokens.goDesc item`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.collectVersoTokens.goDesc"
    )]
    pub fn go_desc(get_tokens: Obj, item: dv::DescItemView, s: LArray<LeanSemanticToken>) -> Obj {
        let get_tokens = Closure::from_obj(get_tokens);
        verso_entry(Some(&get_tokens), s, |st| verso_go_desc(st, &item))
    }
}

/// `Lean.Server.FileWorker.dbgShowTokens text toks`: the tokens by line (lines ascending, a line's
/// tokens by start column, stably), one line `l:\t[(c1, (c2, (stx, (type, prio)))), ...]` each,
/// as `toString` prints the tuples.
#[lean_obj::lean_export("Lean.Server.FileWorker.dbgShowTokens", boxed)]
pub fn dbg_show_tokens(
    text: FileMap,
    toks: &LArray<lean_types::lean::server::file_worker::semantic_highlighting::LeanSemanticToken>,
) -> lean_obj::LString {
    use lean_types::lean::data::lsp::basic_aux::{PositionApi as _, RangeApi as _};
    use lean_types::lean::server::file_worker::semantic_highlighting::LeanSemanticTokenApi as _;
    type Entry = (
        Nat,
        Nat,
        lean_types::lean::server::file_worker::semantic_highlighting::LeanSemanticToken,
    );
    // `byLine`, its keys in first-seen order (sorted below, and keys are distinct).
    let mut by_line: Vec<(Nat, Vec<Entry>)> = Vec::new();
    for tok in toks.iter() {
        let Some(r) =
            crate::data::data::lsp_utf16::lsp_range_of_stx_q(text.clone(), tok.stx(), false)
                .get()
                .cloned()
        else {
            continue;
        };
        let (l, c1, c2) = (
            r.start().line().clone(),
            r.start().character().clone(),
            r.end().character().clone(),
        );
        let e = (c1, c2, tok.clone());
        match by_line.iter_mut().find(|(k, _)| *k == l) {
            Some((_, v)) => v.push(e),
            None => by_line.push((l, vec![e])),
        }
    }
    let by_line = support::merge_sort(&by_line, &mut |x, y| x.0 <= y.0);
    let mut out = String::new();
    for (l, vals) in by_line {
        let vals = support::merge_sort(&vals, &mut |x, y| x.0 <= y.0);
        let items: Vec<String> = vals
            .iter()
            .map(|(c1, c2, tok)| {
                let stx = slean_init::core_data::init::data::format::basic::pretty(
                    slean_init::core_data::init::data::format::syntax::syntax_format_stx(tok.stx().clone(), LOption::none(), false),
                    slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                    Nat::small(0),
                    Nat::small(0),
                );
                let json = crate::data::data::json::pretty(
                    ::lean_types::lean::data::lsp::language_features::lean_lsp_inst_to_json_semantic_token_type_to_json::<crate::data::derive_rt::Rt>(lean_types::lean::data::lsp::language_features::SemanticTokenType::from_repr(tok.r#type() as u8)),
                    &Nat::small(80),
                );
                format!("({}, ({}, ({}, ({}, {}))))", c1, c2, stx.as_str(), json.as_str(), tok.priority())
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7", module = "Lean.Server.FileWorker.SemanticHighlighting")] pub c_lean_server_fileworker_instimpl_lean_server_fileworker_semantichighlighting_607881837_hygctx_hyg_7 "Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Server.FileWorker.SemanticTokensState")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "semantic_highlighting/derived.rs"]
pub mod derived;
