//! Proof states captured from a file worker's info trees, and candidate tactics evaluated on
//! them (spec 032 FR2, FR3, FR7-FR10).
//!
//! A captured state is the monad stack Lean elaborates a tactic block on: `Core`, `Meta` and
//! `Term` contexts and states plus the goal list, as Lean objects shared between threads. A
//! candidate runs through `TermElabM.toIO` (`Lean/Elab/Term/TermElabM.lean`: fresh heartbeat
//! count, `setElabConfig`) and `Tactic.run` (`Lean/Elab/Tactic/Basic.lean`) over those states,
//! so its environment is the captured one by reference and only the states it changes are new
//! objects. Running a candidate never touches the captured objects: every branch, and every
//! later branch from the same state, starts from the same values.

use super::protocol::{CandidateOut, MessageOut};
use crate::meta::basic::MetaOps as _;
use crate::server::server::file_worker::request_handling::handlers::{
    find_goals_at_q, format_to_string,
};
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::init::prelude::{Except, ExceptView, Name};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::core_m::{Context as CoreContext, State as CoreState};
use lean_types::lean::data::lsp::basic_aux::Position as LspPosition;
use lean_types::lean::declaration::{ConstantVal, Declaration, TheoremVal};
use lean_types::lean::elab::info_tree::types::{ContextInfo, Info};
use lean_types::lean::elab::term::term_elab_m::{Context as TermContext, TacticState, TermState};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::meta::basic::{Context as MetaContext, State as MetaState};
use lean_types::lean::server::file_worker::utils::EditableDocument;
use lean_types::lean::server::info_utils::GoalsAtResult;
use lean_types::lean::server::server_task::ServerTask;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// A captured proof state (spec 032 FR2): the monad stack a candidate tactic runs on.
pub struct ProofState {
    pub core_ctx: Shared<CoreContext>,
    pub core_state: Shared<CoreState>,
    pub meta_ctx: Shared<MetaContext>,
    pub meta_state: Shared<MetaState>,
    pub term_ctx: Shared<TermContext>,
    pub term_state: Shared<TermState>,
    /// The goals, the main goal first.
    pub goals: Shared<List<MVarId>>,
    /// The declaration being proved, when the state's environment contains its constant: a proof
    /// that uses it is circular (spec 032 FR8).
    pub guard: Option<Shared<Name>>,
    /// The goals, pretty-printed.
    pub goals_pp: Vec<String>,
    /// How many branch steps separate this state from its captured root.
    pub depth: u32,
    /// The document version the root was captured from.
    pub version: i64,
    /// What the root was captured on: `tactic` (a tactic's goals) or `term` (a term-mode
    /// `sorry`, whose candidates are spliced back as `by …`).
    pub hole_kind: &'static str,
}

/// Why a capture failed.
#[derive(Debug)]
pub enum CaptureError {
    /// No tactic proof state at the position (or no goals left there).
    NoState(String),
    /// The elaboration did not reach the position in time.
    Timeout(u64),
    /// The request was cancelled.
    Cancelled,
    /// Lean failed.
    Internal(String),
}

/// Waits for `t`, polling for cancellation and the deadline.
fn wait_task<T: Value>(
    t: &lean_types::Task<T>,
    deadline: Option<Instant>,
    cancelled: &dyn Fn() -> bool,
) -> Result<(), CaptureError> {
    loop {
        if slean_init::system::init::system::io::has_finished(::lean_obj::retype_ref(t)) {
            return Ok(());
        }
        if cancelled() {
            return Err(CaptureError::Cancelled);
        }
        if let Some(d) = deadline
            && Instant::now() >= d
        {
            return Err(CaptureError::Timeout(0));
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

/// `Term.Context`'s `{}` (`Lean/Elab/Term/TermElabM.lean`, `structure Context`): every field at
/// its default.
fn default_term_context() -> TermContext {
    let never = crate::server::support::closure_fn(1, |_args| Obj::boxed(0));
    // `{}` of a `NameMap` is the empty tree (`Std.DTreeMap.Internal.Impl.leaf`, boxed 1).
    let empty_name_map = || Obj::boxed(1);
    // v4.37's `Term.Context` has no `checkDeprecated` (the core context carries it).

    TermContext::mk(
        LOption::none(),  // declName?
        List::nil(),      // macroStack
        true,             // mayPostpone
        true,             // errToSorry
        LOption::none(),  // autoBoundImplicitContext
        never.into_obj(), // autoBoundImplicitForbidden := fun _ => false
        empty_name_map(), // sectionVars
        empty_name_map(), // sectionFVars
        true,             // implicitLambda
        true,             // heedElabAsElim
        false,            // isNoncomputableSection
        false,            // isMetaSection
        false,            // ignoreTCFailures
        false,            // inPattern
        LOption::none(),  // tacSnap?
        true,             // saveRecAppSyntax
        false,            // holesAsSyntheticOpaque
        true,             // checkDeprecated
        LArray::new(),    // fixedTermElabs
    )
}

/// `maxHeartbeats.get opts * 1000`, the core context's limit (`getMaxHeartbeats`,
/// Lean/CoreM.lean); `ContextInfo.runCoreM`'s context keeps the default, which `withOptions`
/// does not update.
fn max_heartbeats_of(
    opts: &lean_types::lean::data::options::Options,
    thousands: Option<u64>,
) -> Nat {
    let k = match thousands {
        Some(k) => Nat::from_u64(k),
        None => crate::data::data::options::get(
            opts,
            crate::lean_globals::lean::core_m::MAX_HEARTBEATS.get(),
        ),
    };
    k.mul(&Nat::small(1000))
}

/// The environment at the start of `target`: the previous command's result, or the header's,
/// found by walking the document's command snapshots.
fn env_before_command(
    init: &lean_types::lean::language::lean::types::HeaderParsedSnapshot,
    target: &lean_types::lean::language::lean::types::CommandParsedSnapshot,
) -> Option<LeanEnvironment> {
    use lean_types::lean::language::lean::types::{
        CommandElaboratingSnapshotApi as _, CommandParsedSnapshotApi as _,
        CommandResultSnapshotApi as _, HeaderParsedSnapshotApi as _, HeaderParsedStateApi as _,
        HeaderProcessedSnapshotApi as _, HeaderProcessedStateApi as _,
    };
    let parsed = init.result_q().get()?.clone();
    let processed = parsed.processed_snap().task().get().clone();
    let st = processed.result_q().get()?.clone();
    let mut prev_env = st.cmd_state().env().clone();
    let mut cur = st.first_cmd_snap().task().get().clone();
    loop {
        if cur.as_obj().ptr_eq(target.as_obj()) {
            return Some(prev_env);
        }
        let res = cur.elab_snap().result_snap().task().get().clone();
        prev_env = res.cmd_state().env().clone();
        let next = cur.next_cmd_snap_q().get()?.task().get().clone();
        cur = next;
    }
}

/// What the capture's `MetaM` step reads.
struct Captured {
    core_ctx: Shared<CoreContext>,
    core_state: Shared<CoreState>,
    meta_ctx: Shared<MetaContext>,
    meta_state: Shared<MetaState>,
    goals: Shared<List<MVarId>>,
    goals_pp: Vec<String>,
    /// The constants the goals' types and local contexts mention.
    constants: Vec<Shared<Name>>,
}

/// The constants `e` mentions, after instantiating its assigned metavariables.
fn constants_of(m: &mut lean_types::monad::MetaM<'_>, e: Expr, out: &mut Vec<Name>) {
    let e = m.instantiate_mvars(e);
    out.extend(
        crate::data::util::fold_consts::get_used_constants(e)
            .iter()
            .cloned(),
    );
}

/// `ppGoal g` as text, a placeholder when it throws (interrupts and runtime exceptions passed on).
fn pp_goal(
    m: &mut lean_types::monad::MetaM<'_>,
    g: &MVarId,
) -> Result<String, lean_types::lean::exception::Exception> {
    lean_obj::except::try_catch(
        m,
        |m| {
            crate::meta::pp_goal::exports::pp_goal(m, g)
                .map(|f| format_to_string(f).as_str().to_string())
        },
        |_, e| {
            Ok(format!(
                "<goal could not be printed: {}>",
                exception_text(e)
            ))
        },
    )
}

/// An exception's message as text.
fn exception_text(e: lean_types::lean::exception::Exception) -> String {
    crate::data::vocab::message_format::message_to_string(crate::env::exception::to_message_data(e))
        .as_str()
        .to_string()
}

/// Captures the proof state at an LSP position of the document (spec 032 FR2): the tactic goals
/// `findGoalsAt?` shows there (the first result), with the monad stack read inside
/// `ContextInfo.runMetaM`.
pub fn capture(
    doc: &EditableDocument,
    line: u64,
    character: u64,
    deadline: Option<Instant>,
    cancelled: &dyn Fn() -> bool,
) -> Result<ProofState, CaptureError> {
    let core = doc.to_editable_document_core();
    let meta = core.meta().clone();
    let text = meta.text().clone();
    let version = meta.version().to_small().map_or(0, |v| v as i64);
    let lsp_pos = LspPosition::mk(Nat::small(line as usize), Nat::small(character as usize));
    let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, lsp_pos);
    let at = format!("{}:{}", line, character);
    // A term-mode `sorry` at the position (`:= sorry`, or `exact f sorry` inside a tactic
    // block), else the tactic goals there (spec 032 FR2): a candidate replaces the `sorry` as a
    // term in the first case and as a tactic in the second.
    let (ci, lctx, target) = match term_sorry_at(core, &text, &pos, deadline, cancelled)? {
        Some(found) => found,
        None => {
            let task = ServerTask::<Obj>::from_obj(find_goals_at_q(doc.clone(), pos.clone()));
            wait_task(task.task(), deadline, cancelled)?;
            let found: LOption<List<GoalsAtResult>> = Value::from_obj(task.task().get().clone());
            let Some(first) = found.get().and_then(|rs| rs.iter().next().cloned()) else {
                return Err(CaptureError::NoState(format!(
                    "no proof state at {at} (put the position on a tactic or on a `sorry`)"
                )));
            };
            let (ci, ti) = (first.ctx_info().clone(), first.tactic_info().clone());
            let (goals, mctx) = if first.use_after() {
                (ti.goals_after().clone(), ti.mctx_after().clone())
            } else {
                (ti.goals_before().clone(), ti.mctx_before().clone())
            };
            if goals.is_nil() {
                return Err(CaptureError::NoState(format!("no goals at {at}")));
            }
            let cci = ci.to_command_context_info().clone().with_mctx(mctx);
            let ci: ContextInfo = ci.with_to_command_context_info(cci);
            (
                ci,
                crate::lean_globals::lean::local_context::EMPTY
                    .get()
                    .clone(),
                Target::Goals(Shared::new(goals)),
            )
        }
    };
    let hole_kind = match target {
        Target::Goals(_) => "tactic",
        Target::TermSorry { .. } => "term",
    };
    let cci = ci.to_command_context_info().clone();
    let options = cci.options().clone();
    let ctx_env = cci.env().clone();
    // Whose proof it is. The info tree of a proof that Lean elaborates on a branch of the environment doesn't say, the
    // branch does.
    let branch = ctx_env.async_ctx_q().get().cloned();
    let of_branch = branch.as_ref().map(|b| b.decl_prefix().clone());
    let parent_decl = ci.parent_decl_q().get().cloned().or(of_branch);

    // The environment the command started from, to elaborate candidates without the
    // declaration being proved (spec 032 FR8).
    let cmd = crate::server::server::requests::find::find_cmd_parsed_snap_task(
        core.init_snap().clone(),
        text.clone(),
        pos,
    );
    wait_task(&cmd, deadline, cancelled)?;
    let env0 = cmd
        .get()
        .get()
        .and_then(|c| env_before_command(core.init_snap(), c));

    let out: Arc<Mutex<Option<Captured>>> = Arc::new(Mutex::new(None));
    let (out2, target2) = (out.clone(), Arc::new(target));
    let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
        0,
        move |m, _| {
            let goals = match &*target2 {
                Target::Goals(g) => g.get().clone(),
                // A goal for the `sorry`: a fresh synthetic opaque metavariable of its expected
                // type (the `sorry`'s own type without one), in its local context.
                Target::TermSorry { ty, expr } => {
                    let t = match ty {
                        Some(t) => m.instantiate_mvars(t.get().clone()),
                        None => m.infer_type(expr.get().clone()).map_err(Value::into_obj)?,
                    };
                    let g = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                        m,
                        LOption::some(t),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(SYNTHETIC_OPAQUE),
                        Name::anonymous(),
                    )
                    .map_err(Value::into_obj)?;
                    match g.view() {
                        lean_types::lean::expr::ExprView::Mvar { mvar_id } => {
                            List::from_vec(vec![mvar_id.clone()])
                        }
                        _ => unreachable!("mkFreshExprMVar makes a metavariable"),
                    }
                }
            };
            let mut goals_pp = Vec::new();
            let mut constants = Vec::new();
            for g in goals.iter() {
                goals_pp.push(pp_goal(m, g).map_err(Value::into_obj)?);
                let decl = m.get_mvar_decl(g).map_err(Value::into_obj)?;
                constants_of(m, decl.r#type().clone(), &mut constants);
                for d in crate::server::support::lctx_decls(decl.lctx()) {
                    constants_of(m, crate::server::support::decl_type(&d), &mut constants);
                    if let lean_types::lean::local_context::LocalDeclView::Ldecl { value, .. } =
                        d.view()
                    {
                        constants_of(m, value.clone(), &mut constants);
                    }
                }
            }
            let c = Captured {
                core_ctx: Shared::new(m.inner().ctx().clone()),
                core_state: Shared::new(m.inner().get_state()),
                meta_ctx: Shared::new(m.ctx().clone()),
                meta_state: Shared::new(m.get_state()),
                goals: Shared::new(goals),
                goals_pp,
                constants: constants.into_iter().map(Shared::new).collect(),
            };
            *out2.lock().expect("capture result") = Some(c);
            Ok(Obj::boxed(0))
        },
    );
    crate::elab::info_tree::main::context_info_run_meta_m(ci, lctx, act.into_obj()).map_err(
        |e| {
            CaptureError::Internal(
                slean_init::system::init::system::io_error::to_string(e)
                    .as_str()
                    .into(),
            )
        },
    )?;
    let c = out
        .lock()
        .expect("capture result")
        .take()
        .ok_or_else(|| CaptureError::Internal("the capture step did not run".into()))?;

    let mut core_state = c.core_state.get().clone();
    let mut guard = None;
    let env0_usable = env0.filter(|e| {
        c.constants
            .iter()
            .all(|n| crate::env::environment::contains(e.clone(), n.get().clone(), false))
    });
    match env0_usable {
        Some(e) => {
            // The branch takes only constants under the theorem's name: a candidate that adds another one fails in the file.
            let e = e.with_async_ctx_q(ctx_env.async_ctx_q().clone());
            core_state = core_state.with_env(crate::env::environment::set_exporting(e, false));
        }
        None => {
            if let Some(d) = parent_decl.clone()
                && crate::env::environment::contains(ctx_env, d.clone(), false)
            {
                guard = Some(Shared::new(d));
            }
        }
    }
    // The constants a proof makes on its way are named after its theorem (`omega`'s `t._proof_1_1`): on a branch, counted
    // from 1 under the branch's own number.
    let theorem = parent_decl.clone().unwrap_or_else(Name::anonymous);
    let mut names = crate::env::core_m::decl_name_gen_of_prefix(theorem);
    if branch.is_some() {
        names = crate::env::core_m::decl_name_gen_mk_child(names)
            .fst()
            .clone();
    }
    // Branches record no info trees and start with an empty message log.
    let info = core_state.info_state().clone().with_enabled(false);
    let core_state = core_state
        .with_aux_decl_n_gen(names)
        .with_info_state(info)
        .with_messages(crate::lean_globals::lean::message::EMPTY.get().clone());
    let cold = c.core_ctx.get().to_cold().clone();
    let cold = cold
        .with_file_name(LString::new("<snapshot>"))
        .with_max_heartbeats(max_heartbeats_of(&options, None));
    let core_ctx = c.core_ctx.get().clone().with_to_cold(cold);
    let term_ctx = default_term_context().with_decl_name_q(match parent_decl {
        Some(n) => LOption::some(n),
        None => LOption::none(),
    });
    Ok(ProofState {
        core_ctx: Shared::new(core_ctx),
        core_state: Shared::new(core_state),
        meta_ctx: c.meta_ctx,
        meta_state: c.meta_state,
        term_ctx: Shared::new(term_ctx),
        term_state: Shared::new(
            crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone(),
        ),
        goals: c.goals,
        guard,
        goals_pp: c.goals_pp,
        depth: 0,
        version,
        hole_kind,
    })
}

/// What a capture found at its position.
enum Target {
    /// The goals of the tactic there.
    Goals(Shared<List<MVarId>>),
    /// A term-mode `sorry`: its expected type, and the elaborated `sorry` for its type when it
    /// has none.
    TermSorry {
        ty: Option<Shared<Expr>>,
        expr: Shared<Expr>,
    },
}

/// `MetavarKind.syntheticOpaque`, the kind of the goals a tactic block works on.
const SYNTHETIC_OPAQUE: u8 = 2;

/// The smallest term-mode `sorry` whose syntax covers `pos`, with its context: `findCmdDataAtPos`
/// for the command's info tree, then `InfoTree.smallestInfo?` over the `sorry` terms
/// (Lean/Server/InfoUtils.lean).
fn term_sorry_at(
    core: &lean_types::lean::server::file_worker::utils::EditableDocumentCore,
    text: &lean_types::lean::data::position::FileMap,
    pos: &PosRaw,
    deadline: Option<Instant>,
    cancelled: &dyn Fn() -> bool,
) -> Result<Option<(ContextInfo, LocalContext, Target)>, CaptureError> {
    let data = crate::server::server::requests::find::find_cmd_data_at_pos_task(
        core.init_snap().clone(),
        text.clone(),
        pos.clone(),
        true,
    );
    wait_task(&data, deadline, cancelled)?;
    let Some(pair) = data.get().get().cloned() else {
        return Ok(None);
    };
    let at = pos.byte_idx().to_small().unwrap_or(usize::MAX);
    // `Lean.Parser.Term.sorry`, the kind of a `sorry` term.
    let sorry_kind = Shared::new(crate::server::support::name(&[
        "Lean", "Parser", "Term", "sorry",
    ]));
    let p = crate::server::support::closure_fn(1, move |args| {
        let info = Info::from_obj(crate::server::support::arg1(args));
        let hit = match info.view() {
            lean_types::lean::elab::info_tree::types::InfoView::OfTermInfo { i } => {
                let stx = i.to_elab_info().stx();
                let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
                kind == *sorry_kind.get()
                    && covers(
                        slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
                            .get()
                            .cloned(),
                        slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, true)
                            .get()
                            .cloned(),
                        at,
                    )
            }
            _ => false,
        };
        Obj::boxed(usize::from(hit))
    });
    let found = crate::elab::info_tree::util::smallest_info_q(p.into_obj(), pair.snd().clone());
    let Some(found) = found.get() else {
        return Ok(None);
    };
    let (ci, info) = (found.fst().clone(), found.snd().clone());
    let lean_types::lean::elab::info_tree::types::InfoView::OfTermInfo { i } = info.view() else {
        return Ok(None);
    };
    Ok(Some((
        ci,
        i.lctx().clone(),
        Target::TermSorry {
            ty: i.expected_type_q().get().cloned().map(Shared::new),
            expr: Shared::new(i.expr().clone()),
        },
    )))
}

/// Whether the byte range `[start, stop]` covers `at`.
fn covers(start: Option<PosRaw>, stop: Option<PosRaw>, at: usize) -> bool {
    let idx = |p: Option<PosRaw>| p.and_then(|p| p.byte_idx().to_small());
    matches!((idx(start), idx(stop)), (Some(a), Some(b)) if a <= at && at <= b)
}

/// How a candidate runs.
#[derive(Clone, Debug)]
pub struct BranchOptions {
    /// Heartbeat limit in thousands; default: the state's `maxHeartbeats` option.
    pub max_heartbeats: Option<u64>,
    pub kernel_check: bool,
    pub keep_child: bool,
    /// Run on this goal alone (0-based), else on all the state's goals.
    pub goal_index: Option<usize>,
}

/// A candidate's outcome, with the state it leaves when goals remain.
pub struct BranchOutcome {
    pub out: CandidateOut,
    pub child: Option<ProofState>,
}

/// A parsed candidate: its syntax and the text the syntax's positions refer to.
struct ParsedCandidate {
    stx: lean_types::init::prelude::Syntax,
    /// The candidate's lines inside a `by` block (`by` on line 1, each line indented by two),
    /// for a candidate of several lines; `None`: the candidate itself.
    wrapped: Option<String>,
}

/// Parses a candidate tactic. One line: a tactic (category `tactic`), else a parenthesized
/// sequence. Several lines: a tactic block, parsed as the body of `by` with the lines indented,
/// so that a line starting at the block's column starts a new tactic (`·` bullets included)
/// instead of continuing the term of the line above.
fn parse_tactic(env: &LeanEnvironment, candidate: &str) -> Result<ParsedCandidate, String> {
    let parse = |category: &str, s: &str| {
        crate::parser::safe::extension::ext_entries3::run_parser_category(
            env.clone(),
            crate::server::support::name(&[category]),
            LString::new(s),
            LString::new("<candidate>"),
        )
    };
    let ok = |e: Except<LString, lean_types::init::prelude::Syntax>| match e.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
        _ => unreachable!(),
    };
    if candidate.trim_end().contains('\n') {
        let lines: Vec<String> = candidate.lines().map(|l| format!("  {l}")).collect();
        let wrapped = format!("by\n{}", lines.join("\n"));
        // not a Lean exception: a parse error.
        if let Ok(by) = ok(parse("term", &wrapped)) {
            let by_kind = crate::server::support::name(&["Lean", "Parser", "Term", "byTactic"]);
            if slean_init::core_data::init::prelude::syntax_get_kind(by.clone()) == by_kind {
                return Ok(ParsedCandidate {
                    stx: slean_init::core_data::init::prelude::syntax_get_arg(&by, &Nat::small(1)),
                    wrapped: Some(wrapped),
                });
            }
        }
    }
    // not a Lean exception: parse errors.
    let first_err = match ok(parse("tactic", candidate)) {
        Ok(stx) => return Ok(ParsedCandidate { stx, wrapped: None }),
        Err(e) => e,
    };
    // not a Lean exception: a parse error.
    match ok(parse("tactic", &format!("({candidate})"))) {
        Ok(stx) => Ok(ParsedCandidate { stx, wrapped: None }),
        Err(_) => Err(first_err),
    }
}

/// What the candidate's `TermElabM` step reports besides its result.
#[derive(Default)]
struct BranchScratch {
    remaining_pp: Vec<String>,
    /// `Some(reason)` when the goals are gone but the proof does not count as closed.
    not_closed: Option<String>,
    kernel_checked: Option<bool>,
    proof_done: bool,
    axioms: std::collections::BTreeSet<String>,
}

static CHECK_COUNTER: AtomicU64 = AtomicU64::new(1);

/// The error of a candidate stopped through its cancel token; the branch request replaces it
/// with why it stopped the candidate (`timeout`, `cancelled`).
pub const INTERRUPTED: &str = "interrupted";

/// The kernel check of a closed goal (spec 032 FR9): the instantiated proof of `g`, abstracted
/// over `g`'s local context (auxiliary declarations excepted), as a theorem added to `env`.
/// `Ok(None)`: not checkable (level metavariables, or a reference to an auxiliary declaration
/// of a recursive definition).
fn kernel_check(
    m: &mut lean_types::monad::MetaM<'_>,
    g: &MVarId,
    proof: Expr,
    env: LeanEnvironment,
    max_heartbeats: usize,
    max_rec_depth: usize,
) -> Result<Option<String>, lean_types::lean::exception::Exception> {
    let decl = m.get_mvar_decl(g)?;
    let lctx = decl.lctx().clone();
    let target = m.instantiate_mvars(decl.r#type().clone());
    let xs: Vec<Expr> = crate::server::support::lctx_decls(&lctx)
        .into_iter()
        .filter(|d| !crate::data::vocab::local_context::is_aux_decl(d))
        .map(crate::data::vocab::local_context::to_expr)
        .collect();
    let xs = LArray::from_vec(xs);
    // BinderInfo.implicit (`mkLambdaFVars`' default binder for metavariables).
    const IMPLICIT: u8 = 1;
    let r = m.with_lctx(
        lctx,
        |m| -> Result<_, lean_types::lean::exception::Exception> {
            let ty = crate::meta::binding::exports::mk_forall_fvars(
                m,
                &xs,
                target,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(IMPLICIT),
            )?;
            let val = crate::meta::binding::exports::mk_lambda_fvars(
                m,
                &xs,
                proof,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(IMPLICIT),
            )?;
            Ok((m.instantiate_mvars(ty), m.instantiate_mvars(val)))
        },
    );
    let (ty, val) = r?;
    if ty.has_level_mvar() || val.has_level_mvar() || ty.has_expr_mvar() || val.has_expr_mvar() {
        return Ok(None);
    }
    if ty.has_fvar() || val.has_fvar() {
        return Ok(None);
    }
    let s0 = lean_types::lean::util::collect_level_params::State::from_obj(
        crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
            .get()
            .clone()
            .into_obj(),
    );
    let s = crate::data::util::collect_level_params::collect_level_params(s0, ty.clone());
    let s = crate::data::util::collect_level_params::collect_level_params(s, val.clone());

    let level_params = List::from_vec(s.params().iter().cloned().collect());
    let n = CHECK_COUNTER.fetch_add(1, Ordering::Relaxed);
    let name = Name::num(
        crate::server::support::name(&["_slean_snapshot_check"]),
        Nat::small(n as usize),
    );
    // A proposition is checked as a theorem; a data hole (`def f : Nat → Nat := sorry`) as an
    // opaque definition, the kernel refusing a theorem whose type is not a proposition.
    let is_prop = lean_obj::except::try_catch(
        m,
        |m| crate::meta::infer_type::exports::is_prop(m, ty.clone()),
        |_, _| Ok(true),
    )?;
    let decl = if is_prop {
        Declaration::thm_decl(TheoremVal::mk(
            ConstantVal::mk(name.clone(), level_params, ty),
            val,
            List::from_vec(vec![name]),
        ))
    } else {
        use lean_types::lean::declaration::{
            DefinitionSafety, DefinitionVal, DefinitionValApi as _, ReducibilityHints,
            ReducibilityHintsApi as _,
        };
        Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(name.clone(), level_params, ty),
            val,
            ReducibilityHints::opaque(),
            DefinitionSafety::Safe,
            List::from_vec(vec![name]),
        ))
    };
    // The kernel's C entry (slean-kernel-lean, which slean-server does not depend on).
    let r = lean_types::externs::lean::environment::add_decl_check(
        env,
        max_heartbeats,
        max_rec_depth,
        &decl,
        &LOption::none(),
    );
    Ok(Some(match r.view() {
        ExceptView::Ok { .. } => String::new(),
        ExceptView::Error { a0 } => {
            use crate::data::{data::options, vocab::message_format as words};
            let said = words::kernel_exception_to_message_data(a0.clone(), options::empty());
            words::message_to_string(said).as_str().to_string()
        }
        _ => unreachable!(),
    }))
}

/// The axioms beyond `propext`, `Classical.choice`, `Quot.sound` and `sorryAx` that the
/// constants `consts` rest on (`collectAxioms`, imported constants read from their modules'
/// precomputed entries), and the first of them that `parent` lacks (the candidate added it)
/// and that rests on `sorryAx`.
fn proof_axioms<'a>(
    env: &LeanEnvironment,
    parent: &LeanEnvironment,
    consts: impl Iterator<Item = &'a Name>,
) -> (Vec<String>, Option<String>) {
    const STANDARD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
    let kparent = crate::env::environment::to_kernel_env(parent.clone());
    // `pure` for `collectAxioms`' continuation: the axioms themselves.
    let pure = lean_obj::closure::Closure::from_fn(2, |args| args[1].clone());
    let (mut out, mut added_sorry) = (std::collections::BTreeSet::new(), None);
    for c in consts {
        let r = crate::env::collect_axioms::generic::collect_lam_0(
            crate::env::collect_axioms::generic::INST_INHABITED_STATE
                .get()
                .clone(),
            c.clone().into_obj(),
            pure.clone().into_obj(),
            env.clone().into_obj(),
        );
        for a in LArray::<Name>::from_obj(r).iter() {
            let s = crate::server::support::name_to_string(a)
                .as_str()
                .to_string();
            if s == "sorryAx" {
                if added_sorry.is_none()
                    && crate::env::environment::kernel_find_q(kparent.clone(), c.clone())
                        .get()
                        .is_none()
                {
                    added_sorry = Some(
                        crate::server::support::name_to_string(c)
                            .as_str()
                            .to_string(),
                    );
                }
            } else if !STANDARD.contains(&s.as_str()) {
                out.insert(s);
            }
        }
    }
    (out.into_iter().collect(), added_sorry)
}

fn nat_to_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// The constants `after` has that `before` lacks, replayed through the kernel into `before`:
/// the kernel's error if one is not accepted.
fn replay_added(before: &LeanEnvironment, after: &LeanEnvironment) -> Result<(), String> {
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let kbefore = crate::env::environment::to_kernel_env(before.clone());
    let kafter = crate::env::environment::to_kernel_env(after.clone());
    let constants = kafter.constants_unrecorded();
    let mut added = 0usize;
    let new_constants = slean_rt::containers::phash_map::raw::foldl(
        constants.map2(),
        lean_types::lean_std::data::hash_map::basic::HashMap::<
            Name,
            lean_types::lean::declaration::ConstantInfo,
        >::empty(),
        |acc, n, c| {
            let n = Name::cast_ref(n);
            if crate::env::environment::kernel_find_q(kbefore.clone(), n.clone())
                .get()
                .is_some()
            {
                acc
            } else {
                added += 1;
                acc.insert(
                    n.clone(),
                    lean_types::lean::declaration::ConstantInfo::cast_ref(c).clone(),
                )
            }
        },
    );
    if added == 0 {
        return Ok(());
    }
    crate::env::replay::kernel_replay(&new_constants, kbefore)
        .map(|_| ())
        .map_err(|e| {
            slean_init::system::init::system::io_error::to_string(e)
                .as_str()
                .to_string()
        })
}

/// The auxiliary local of `g`'s context (a recursive declaration's own name) that `proof` uses,
/// if any.
fn recursive_reference(
    m: &mut lean_types::monad::MetaM<'_>,
    g: &MVarId,
    proof: &Expr,
) -> Result<Option<String>, lean_types::lean::exception::Exception> {
    let decl = m.get_mvar_decl(g)?;
    for d in crate::server::support::lctx_decls(decl.lctx()) {
        if crate::data::vocab::local_context::is_aux_decl(&d)
            && crate::data::vocab::expr2::contains_fvar(
                proof,
                &crate::data::vocab::local_context::fvar_id(&d),
            )
        {
            let n = crate::data::vocab::local_context::user_name(&d);
            return Ok(Some(
                crate::server::support::name_to_string(&n)
                    .as_str()
                    .to_string(),
            ));
        }
    }
    Ok(None)
}

/// Runs one candidate on `parent` (spec 032 FR3): parse, `Tactic.run` on the goals, then the
/// closed-proof checks when no goal remains (FR8, FR9) or the child state when goals remain.
pub fn run_candidate(
    parent: &ProofState,
    candidate: &str,
    opts: &BranchOptions,
    cancel: Option<&Shared<CancelToken>>,
) -> BranchOutcome {
    let started = Instant::now();
    let mut out = CandidateOut {
        candidate: candidate.to_string(),
        ..Default::default()
    };
    // spec 032 FR3: no fact another candidate derived is seen, and none is left
    let env = crate::env::environment::own_realizations(parent.core_state.get().env().clone());
    let parsed = match parse_tactic(&env, candidate) {
        Ok(s) => s,
        Err(e) => {
            out.error = Some(format!("parse error: {e}"));
            out.elapsed = started.elapsed();
            return BranchOutcome { out, child: None };
        }
    };
    let (stx, wrapped) = (parsed.stx, parsed.wrapped);
    let core_ctx = parent.core_ctx.get().clone();
    let options = core_ctx.to_cold().options().clone();
    let max_hb = max_heartbeats_of(&options, opts.max_heartbeats);
    let max_rec_depth = nat_to_usize(core_ctx.to_cold().max_rec_depth());
    let mut cold = core_ctx
        .to_cold()
        .clone()
        .with_file_name(LString::new("<candidate>"))
        .with_file_map(crate::data::data::position::of_string(LString::new(
            wrapped.as_deref().unwrap_or(candidate),
        )))
        .with_max_heartbeats(max_hb.clone());
    if let Some(tk) = cancel {
        cold = cold.with_cancel_tk_q(LOption::some(tk.get().clone()));
    }
    let run_ctx = core_ctx.with_to_cold(cold);

    let scratch: Arc<Mutex<BranchScratch>> = Arc::new(Mutex::new(BranchScratch::default()));
    // The goals the candidate works on: all of the state's, or the one `goalIndex` names (the
    // request checked the index).
    let goals = match opts.goal_index {
        None => parent.goals.clone(),
        Some(k) => Shared::new(List::from_vec(
            parent.goals.get().iter().skip(k).take(1).cloned().collect(),
        )),
    };
    let (sc, goals, stx, guard) = (
        scratch.clone(),
        goals,
        Shared::new(stx),
        parent.guard.clone(),
    );
    let parent_env = Shared::new(env.clone());
    let (kernel, max_hb_usize) = (opts.kernel_check, nat_to_usize(&max_hb));
    let x = crate::server::support::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |tm, _| {
            let goals = goals.get().clone();
            let Some(main) = goals.iter().next().cloned() else {
                return Ok(List::<MVarId>::nil().into_obj());
            };
            let all = goals.clone();
            let remaining = crate::tactic::elab::tactic::basic::run(tm, &main, |tac| {
                tac.state().set(TacticState::mk(all));
                crate::tactic::elab::tactic::basic::exports::eval_tactic_export(
                    tac,
                    stx.get().clone(),
                )?;
                Ok(())
            })
            .map_err(Value::into_obj)?;
            let mut s = BranchScratch::default();
            if remaining.is_nil() {
                // The end of a tactic block: pending elaboration problems are solved now, as
                // `Term.runTactic` does (`synthesizeSyntheticMVars (postpone := .no)`).
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(tm, false)
                    .map_err(Value::into_obj)?;
                s.proof_done = true;
                let m = tm.inner_mut();
                let env = m.env();
                // The constants the candidate added (a metaprogram's `addDecl`, perhaps with
                // `debug.skipKernelTC`): replayed through the kernel first, so that a proof cannot
                // rest on a declaration the kernel never checked (spec 032 FR9).
                if kernel && let Err(e) = replay_added(parent_env.get(), &env) {
                    s.not_closed = Some(format!("kernel replay: {e}"));
                    s.kernel_checked = Some(false);
                    *sc.lock().expect("branch scratch") = s;
                    return Ok(remaining.into_obj());
                }
                let sorry_ax = crate::server::support::name(&["sorryAx"]);
                let mut checked = true;
                for g in goals.iter() {
                    let proof = m.instantiate_mvars(Expr::mvar(g.clone()));
                    if proof.has_expr_mvar() {
                        s.not_closed = Some("the proof has unassigned metavariables".into());
                        break;
                    }
                    let consts = crate::data::util::fold_consts::get_used_constants(proof.clone());
                    if consts.iter().any(|c| *c == sorry_ax) {
                        s.not_closed = Some("the proof uses `sorry`".into());
                        break;
                    }
                    // The axioms the proof rests on, through every constant it uses: a declaration
                    // the candidate added (a metaprogram's `addDecl`) resting on `sorryAx` is a
                    // `sorry`; the others beyond the standard three are reported (spec 032 FR9).
                    let (axs, added_sorry) = proof_axioms(&env, parent_env.get(), consts.iter());
                    if let Some(via) = added_sorry {
                        s.not_closed = Some(format!(
                            "the proof uses `sorry` through `{via}`, a declaration the candidate added"
                        ));
                        break;
                    }
                    s.axioms.extend(axs);
                    // A call of the declaration's own auxiliary local (recursion) is checked for
                    // termination only when the whole declaration is elaborated (spec 032 FR8).
                    if proof.has_fvar()
                        && let Some(rec) =
                            recursive_reference(m, g, &proof).map_err(Value::into_obj)?
                    {
                        s.not_closed = Some(format!(
                            "the proof calls `{rec}` recursively; termination is checked only when \
                         the whole declaration is elaborated"
                        ));
                        break;
                    }
                    if let Some(d) = &guard
                        && consts.iter().any(|c| c == d.get())
                    {
                        s.not_closed = Some(format!(
                            "circular: the proof uses `{}`, the declaration being proved",
                            crate::server::support::name_to_string(d.get()).as_str()
                        ));
                        break;
                    }
                    if kernel {
                        match kernel_check(m, g, proof, env.clone(), max_hb_usize, max_rec_depth)
                            .map_err(Value::into_obj)?
                        {
                            None => checked = false,
                            Some(err) if err.is_empty() => {}
                            Some(err) => {
                                s.not_closed = Some(err);
                                s.kernel_checked = Some(false);
                                break;
                            }
                        }
                    }
                }
                if kernel && s.not_closed.is_none() {
                    s.kernel_checked = Some(checked);
                }
            } else {
                let m = tm.inner_mut();
                s.remaining_pp = remaining
                    .iter()
                    .map(|g| pp_goal(m, g))
                    .collect::<Result<_, _>>()
                    .map_err(Value::into_obj)?;
            }
            *sc.lock().expect("branch scratch") = s;
            Ok(remaining.into_obj())
        },
    );
    // (this process's own streams are the editor's)
    let isolate_stderr = crate::data::data::options::get(
        &options,
        crate::lean_globals::lean::core_m::STDERR_AS_MESSAGES.get(),
    );
    let (output, r) = crate::env::isolated_streams::isolated(isolate_stderr, || {
        crate::elab::term::term_elab_m::term_elab_m_to_io(
            x.into_obj(),
            run_ctx,
            parent.core_state.get().clone().with_env(env),
            parent.meta_ctx.get(),
            parent.meta_state.get().clone(),
            parent.term_ctx.get().clone(),
            parent.term_state.get().clone(),
        )
    });
    let output = (!output.as_str().is_empty()).then(|| MessageOut {
        severity: "information",
        line: 1,
        column: 0,
        text: output.as_str().to_string(),
    });
    let interrupted =
        cancel.is_some_and(|tk| slean_init::system::init::system::cancel_token::is_set(tk.get()));
    let r = match r {
        Ok(r) => r,
        // not a Lean exception (an `IO` error, `TermElabM.toIO`'s: the candidate has ended)
        Err(e) => {
            out.error = Some(if interrupted {
                INTERRUPTED.to_string()
            } else {
                slean_init::system::init::system::io_error::to_string(e)
                    .as_str()
                    .to_string()
            });
            out.messages.extend(output);
            out.elapsed = started.elapsed();
            return BranchOutcome { out, child: None };
        }
    };
    let remaining: List<MVarId> = Value::from_obj(r.fst().clone());
    let states: Prod<CoreState, Prod<MetaState, TermState>> = r.snd().clone();
    let core_state = states.fst().clone();
    let (meta_state, term_state) = (states.snd().fst().clone(), states.snd().snd().clone());

    let log = core_state.messages().clone();
    for msg in crate::data::vocab::message::to_array(&log).iter() {
        use lean_types::lean::data::position::PositionApi as _;
        use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
        let severity = match msg.severity() {
            MessageSeverity::Error => "error",
            MessageSeverity::Warning => "warning",
            _ => "information",
        };
        // Positions in the candidate: a `by` block's body is one line down and two columns in.
        let (mut line, mut column) = (
            msg.pos().line().to_small().unwrap_or(0) as u64,
            msg.pos().column().to_small().unwrap_or(0) as u64,
        );
        if wrapped.is_some() {
            (line, column) = (line.saturating_sub(1).max(1), column.saturating_sub(2));
        }
        out.messages.push(MessageOut {
            severity,
            line,
            column,
            text: crate::data::vocab::message_format::message_to_string(msg.data().clone())
                .as_str()
                .to_string(),
        });
    }
    out.messages.extend(output);
    let s = std::mem::take(&mut *scratch.lock().expect("branch scratch"));
    let first_error = out
        .messages
        .iter()
        .find(|m| m.severity == "error")
        .map(|m| m.text.clone());
    out.ok = first_error.is_none();
    out.error = first_error;
    out.remaining_goals = s.remaining_pp.clone();
    out.kernel_checked = s.kernel_checked;
    if s.proof_done && s.not_closed.is_none() {
        out.axioms = Some(s.axioms.iter().cloned().collect());
    }
    let mut child = None;
    if out.ok {
        if remaining.is_nil() {
            out.closed = s.proof_done && s.not_closed.is_none();
            if let Some(reason) = s.not_closed {
                out.error = Some(reason);
            }
        } else if opts.keep_child {
            child = Some(ProofState {
                core_ctx: parent.core_ctx.clone(),
                core_state: Shared::new(
                    core_state
                        .with_messages(crate::lean_globals::lean::message::EMPTY.get().clone()),
                ),
                meta_ctx: parent.meta_ctx.clone(),
                meta_state: Shared::new(meta_state),
                term_ctx: parent.term_ctx.clone(),
                term_state: Shared::new(term_state),
                goals: Shared::new(remaining),
                guard: parent.guard.clone(),
                goals_pp: s.remaining_pp,
                depth: parent.depth + 1,
                version: parent.version,
                hole_kind: parent.hole_kind,
            });
        }
    }
    out.elapsed = started.elapsed();
    BranchOutcome { out, child }
}
