//! Port of `Lean.Server.FileWorker.SemanticHighlighting`
//! (`src/Lean/Server/FileWorker/SemanticHighlighting.lean`): semantic tokens with LSP positions,
//! made non-overlapping and delta-encoded, and the semantic token requests. The token collectors
//! (they match syntax quotations) and the Verso docstring tokens stay compiled; the constants
//! and instances are built here and the derived functions generated (src/gen/derived.rs).

use crate::server::async_list::{get_finished_prefix_with_timeout, wait_until};
use crate::server::request_cancellation::request_cancellation_token_cancellation_tasks;
use crate::server::requests::{request_m_check_cancelled, request_m_map_task_costly};
use crate::server::snapshots::{snapshot_end_pos, snapshot_info_tree};
use crate::support;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::server::file_worker::semantic_highlighting as sh_calls;
use lean_obj::closure::{Closure, est_out};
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
            lean_calls::init::prelude::syntax_get_pos_q(stx, false)
                .get()
                .cloned(),
            lean_calls::init::prelude::syntax_get_tail_pos_q(stx, false)
                .get()
                .cloned(),
        ) else {
            continue;
        };
        if !(byte(begin_pos) <= byte(&pos) && end_pos_q.get().is_none_or(|e| byte(&pos) < byte(e)))
        {
            continue;
        }
        // Every token should be non-empty.
        if !(byte(&pos) < byte(&tail_pos)) {
            continue;
        }
        let lsp_pos = utf16::utf8_pos_to_lsp_pos(text.clone(), &pos);
        let lsp_tail_pos = utf16::utf8_pos_to_lsp_pos(text.clone(), &tail_pos);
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
pub fn handle_overlap_state_insert_surrounding(
    st: HandleOverlapState,
    s: Tok,
) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.insert_surrounding(s);
    state.into_lean()
}

/// `HandleOverlapState.insertSurrounding.go s toks`.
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
pub fn handle_overlap_state_until_token(
    st: HandleOverlapState,
    next_token_q: &LOption<Tok>,
) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.until_token(next_token_q.get());
    state.into_lean()
}

/// `HandleOverlapState.untilToken.takeBest toks`.
pub fn handle_overlap_state_until_token_take_best(toks: &List<Tok>) -> LOption<Tok> {
    let v: Vec<Tok> = toks.iter().cloned().collect();
    LOption::from_option(take_best(&v))
}

/// `HandleOverlapState.untilToken.better t soFar`.
pub fn handle_overlap_state_until_token_better(t: &Tok, so_far: &Tok) -> bool {
    better_(t, so_far)
}

/// `HandleOverlapState.token st t`.
pub fn handle_overlap_state_token(st: HandleOverlapState, t: Tok) -> HandleOverlapState {
    let mut state = State::of(&st);
    state.token(t);
    state.into_lean()
}

/// `Lean.Server.FileWorker.handleOverlappingSemanticTokens tokens`: one best token per interval
/// between token boundaries.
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
            sh_calls::collect_syntax_based_semantic_tokens(text.clone(), s.stx().clone());
        let info_based =
            sh_calls::collect_info_based_semantic_tokens(snapshot_info_tree(s.clone()));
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
pub fn handle_semantic_tokens_did_change(
    _p: &DidChangeTextDocumentParams,
    st: SemanticTokensState,
    _rc: &RequestContext,
) -> Result<Prod<Obj, SemanticTokensState>, RequestError> {
    Ok(Prod::new(Obj::boxed(0), st))
}

/// `Lean.Server.FileWorker.handleSemanticTokensRange p`: the tokens of the range once the
/// snapshots up to its end are elaborated.
pub fn handle_semantic_tokens_range(
    p: SemanticTokensRangeParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let begin_pos = utf16::lsp_pos_to_utf8_pos(&text, p.range().start().clone());
    let end_pos = utf16::lsp_pos_to_utf8_pos(&text, p.range().end().clone());
    let ep = Shared::new(end_pos.clone());
    let pred = Closure::from_fn(1, move |a| {
        let s = Snapshot::from_obj(support::arg1(a));
        support::of_bool(byte(&snapshot_end_pos(&s)) >= byte(ep.get()))
    });
    let t = wait_until(pred.into_obj(), cmd_snaps(&doc));
    let (doc_s, bp, ep) = (
        Shared::new(doc),
        Shared::new(begin_pos),
        Shared::new(end_pos),
    );
    let k = Closure::from_fn(3, move |args| {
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

#[allow(dead_code)]
fn _unused(_: SemanticTokenType) {}

// ---------------------------------------------------------------------------------------------
// Collecting tokens.

use lean_containers::tree_map::TreeMapExt;
use lean_types::init::prelude::{Name, Syntax, SyntaxView};

fn semantic_token(stx: Syntax, ty: SemanticTokenType) -> LeanSemanticToken {
    LeanSemanticToken::mk(stx, ty, Nat::small(5))
}

/// `Lean.Server.FileWorker.collectSyntaxBasedSemanticTokens text stx`: field projections as
/// properties, keywords by the keyword map; nothing in `noHighlightKinds`; Verso docs only.
pub fn collect_syntax_based_semantic_tokens(
    text: FileMap,
    stx: Syntax,
) -> LArray<LeanSemanticToken> {
    use lean_calls::init::prelude as p;
    let arg = |s: &Syntax, i: usize| p::get_arg(s, &Nat::small(i));
    let term = |k: &str| support::name(&["Lean", "Parser", "Term", k]);
    let ident_kind = support::name(&["ident"]);
    // `($e.$id:ident)
    if p::is_of_kind(stx.clone(), &term("proj")) && p::is_of_kind(arg(&stx, 2), &ident_kind) {
        let tokens = collect_syntax_based_semantic_tokens(text, arg(&stx, 0));
        return tokens.push(semantic_token(arg(&stx, 2), SemanticTokenType::Property));
    }
    // `($e |>.$field:ident)
    if p::is_of_kind(stx.clone(), &term("pipeProj"))
        && p::is_of_kind(arg(&stx, 2), &ident_kind)
        && p::matches_null(arg(&stx, 3), &Nat::small(0))
        && p::matches_null(arg(&stx, 4), &Nat::small(0))
    {
        let tokens = collect_syntax_based_semantic_tokens(text, arg(&stx, 0));
        return tokens.push(semantic_token(arg(&stx, 2), SemanticTokenType::Property));
    }
    let kind = p::get_kind(stx.clone());
    if sh_calls::NO_HIGHLIGHT_KINDS
        .get()
        .iter()
        .any(|k| *k == kind)
    {
        return LArray::new();
    }
    if sh_calls::DOC_KINDS.get().iter().any(|k| *k == kind) {
        // Docs are only highlighted in Verso format.
        let body = arg(&stx, 1);
        if p::is_of_kind(
            body.clone(),
            &support::name(&["Lean", "Parser", "Command", "versoCommentBody"]),
        ) {
            let text = Shared::new(text);
            let get_tokens = Closure::from_fn(1, move |a| {
                collect_syntax_based_semantic_tokens(
                    text.get().clone(),
                    Syntax::from_obj(support::arg1(a)),
                )
                .into_obj()
            });
            return sh_calls::collect_verso_tokens(body, get_tokens.into_obj());
        }
        return LArray::new();
    }
    let tokens = if p::is_of_kind(stx.clone(), &support::name(&["choice"])) {
        collect_syntax_based_semantic_tokens(text, arg(&stx, 0))
    } else {
        let mut v = Vec::new();
        for a in p::get_args(&stx).iter() {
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
    let id_first =
        |c: Option<char>| c.is_some_and(|c| lean_calls::init::meta::defs::is_id_first(c as u32));
    let is_regular_keyword = id_first(val.as_str().chars().next());
    let is_hash_keyword = id_first(
        val.as_str()
            .strip_prefix('#')
            .and_then(|r| r.chars().next()),
    );
    if !is_regular_keyword && !is_hash_keyword {
        return tokens;
    }
    let ty = sh_calls::KEYWORD_SEMANTIC_TOKEN_MAP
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
pub fn collect_info_based_semantic_tokens(
    i: lean_types::lean::elab::info_tree::types::InfoTree,
) -> LArray<LeanSemanticToken> {
    let p = Closure::from_fn(3, |args| {
        let mut a = args.into_iter();
        let _ctx = a.next();
        let info = lean_types::lean::elab::info_tree::types::Info::from_obj(a.next().unwrap());
        collect_info_based_semantic_tokens_lam_0(&info).into_obj()
    });
    let nodes = lean_calls::lean::elab::info_tree::util::deepest_nodes::<LeanSemanticToken>(
        p.into_obj(),
        i,
    );
    LArray::from_vec(nodes.iter().cloned().collect())
}

/// The node function of `collectInfoBasedSemanticTokens`.
fn collect_info_based_semantic_tokens_lam_0(
    info: &lean_types::lean::elab::info_tree::types::Info,
) -> lean_types::Option<LeanSemanticToken> {
    use lean_calls::init::prelude as p;
    use lean_types::lean::elab::info_tree::types::InfoView;
    let InfoView::OfTermInfo { i: ti } = info.view() else {
        return lean_types::Option::none();
    };
    let stx = ti.to_elab_info().stx().clone();
    if !matches!(
        p::get_head_info(&stx).view(),
        lean_types::init::prelude::SourceInfoView::Original { .. }
    ) {
        return lean_types::Option::none();
    }
    if p::is_of_kind(stx.clone(), &support::name(&["ident"]))
        && let lean_types::lean::expr::ExprView::Fvar { fvar_id } = ti.expr().view()
        && let Some(local_decl) =
            lean_calls::lean::local_context::find_q(ti.lctx().clone(), fvar_id.clone()).get()
    {
        // `isAuxDecl`: an auxiliary declaration for elaborating a recursive definition.
        if lean_calls::lean::local_context::is_aux_decl(local_decl) {
            if ti.is_binder() {
                return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Function));
            }
        } else if !lean_calls::lean::local_context::is_implementation_detail(local_decl) {
            return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Variable));
        }
    }
    if p::get_kind(stx.clone()) == *lean_calls::lean::parser::term::IDENT_PROJ_KIND.get() {
        return lean_types::Option::some(semantic_token(stx, SemanticTokenType::Property));
    }
    lean_types::Option::none()
}

#[allow(dead_code)]
fn _unused_sh(_: Name) {}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_beq_absolute_lsp_semantic_token_beq_pap() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq___boxed" / 2;
    pap fn inst_hashable_absolute_lsp_semantic_token_hash_pap() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash___boxed" / 1;
    pap fn inst_to_json_absolute_lsp_semantic_token_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_instToJsonAbsoluteLspSemanticToken_toJson" / 1;
    pap fn inst_from_json_absolute_lsp_semantic_token_from_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_instFromJsonAbsoluteLspSemanticToken_fromJson" / 1;
}

fn names(xs: &[&[&str]]) -> LArray<lean_types::init::prelude::Name> {
    LArray::from_vec(xs.iter().map(|n| support::name(n)).collect())
}

/// `Lean.Server.FileWorker.noHighlightKinds`.
pub fn no_highlight_kinds() -> LArray<lean_types::init::prelude::Name> {
    names(&[
        &["Lean", "Parser", "Term", "sorry"],
        &["Lean", "Parser", "Term", "type"],
        &["Lean", "Parser", "Term", "prop"],
        &["antiquotName"],
    ])
}

/// `Lean.Server.FileWorker.docKinds`.
pub fn doc_kinds() -> LArray<lean_types::init::prelude::Name> {
    names(&[
        &["Lean", "Parser", "Command", "plainDocComment"],
        &["Lean", "Parser", "Command", "docComment"],
        &["Lean", "Parser", "Command", "moduleDoc"],
    ])
}

/// `Lean.Server.FileWorker.keywordSemanticTokenMap`: `sorry`, `admit`, `stop` and `#exit` as
/// `leanSorryLike`, inserted in that order.
pub fn keyword_semantic_token_map() -> lean_types::lean_std::data::tree_map::basic::TreeMap<
    lean_obj::LString,
    lean_types::Boxed<SemanticTokenType>,
> {
    use lean_containers::tree_map::TreeMapExt as _;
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

/// `Lean.Server.FileWorker.instInhabitedHandleOverlapState.default` (`deriving Inhabited`).
pub fn inst_inhabited_handle_overlap_state_default() -> HandleOverlapState {
    use lean_types::lean::server::file_worker::semantic_highlighting::HandleOverlapStateApi as _;
    HandleOverlapState::mk(
        LArray::new(),
        lean_types::Option::none(),
        lean_types::List::nil(),
    )
}

/// `Lean.Server.FileWorker.instInhabitedSemanticTokensState.default`: the empty structure.
pub fn inst_inhabited_semantic_tokens_state_default() -> SemanticTokensState {
    SemanticTokensState::from_obj(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.instInhabitedSemanticTokensState`.
pub fn inst_inhabited_semantic_tokens_state()
-> lean_types::init::prelude::Inhabited<SemanticTokensState> {
    lean_types::init::prelude::Inhabited::from_obj(
        inst_inhabited_semantic_tokens_state_default().into_obj(),
    )
}

/// `Lean.Server.FileWorker.instTypeNameSemanticTokensState` (`deriving TypeName`).
pub fn inst_type_name_semantic_tokens_state()
-> lean_types::init::dynamic::TypeName<SemanticTokensState> {
    lean_types::init::dynamic::TypeName::from_obj(
        support::name(&["Lean", "Server", "FileWorker", "SemanticTokensState"]).into_obj(),
    )
}

/// `Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken` (`deriving BEq`).
pub fn inst_beq_absolute_lsp_semantic_token() -> lean_types::init::prelude::BEq<Tok> {
    lean_types::init::prelude::BEq::from_obj(
        inst_beq_absolute_lsp_semantic_token_beq_pap().into_obj(),
    )
}

/// `Lean.Server.FileWorker.instHashableAbsoluteLspSemanticToken` (`deriving Hashable`).
pub fn inst_hashable_absolute_lsp_semantic_token() -> lean_types::init::prelude::Hashable<Tok> {
    lean_types::init::prelude::Hashable::from_obj(
        inst_hashable_absolute_lsp_semantic_token_hash_pap().into_obj(),
    )
}

/// `Lean.Server.FileWorker.instToJsonAbsoluteLspSemanticToken` (`deriving ToJson`).
pub fn inst_to_json_absolute_lsp_semantic_token()
-> lean_types::lean::data::json::from_to_json::basic::ToJson<Tok> {
    lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(
        inst_to_json_absolute_lsp_semantic_token_to_json_pap().into_obj(),
    )
}

/// `Lean.Server.FileWorker.instFromJsonAbsoluteLspSemanticToken` (`deriving FromJson`).
pub fn inst_from_json_absolute_lsp_semantic_token()
-> lean_types::lean::data::json::from_to_json::basic::FromJson<Tok> {
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        inst_from_json_absolute_lsp_semantic_token_from_json_pap().into_obj(),
    )
}
