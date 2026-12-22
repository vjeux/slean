//! Tactic mode of `slean repl` (spec 034 FR1): `runProofStep`, `createProofStepReponse` and
//! `getProofStatus` (REPL/Main.lean), over `ProofSnapshot.runString`, `newMessages`,
//! `newTraces` and `newInfoTrees` (REPL/Snapshots.lean). Port of the reference REPL's code
//! (Copyright (c) 2023 Scott Morrison, Apache 2.0).

use super::command::{compute_sorries, message_json};
use super::snapshots::ProofSnapshot;
use super::{State, Uncaught, jnat, jstr, mk_obj};
use lean_obj::monad::{Layer, MonadHandle as _};
use lean_obj::{LArray, Nat};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::declaration::{
    ConstantValApi as _, DeclarationApi as _, DefinitionSafety, DefinitionValApi as _,
    ReducibilityHintsApi as _,
};
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfo, CommandContextInfoApi as _, InfoStateApi as _, InfoTree, InfoTreeApi as _,
    PartialContextInfoApi as _,
};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::internal_exception_id::InternalExceptionIdApi as _;
use lean_types::lean::local_context::LocalContextApi as _;
use lean_types::lean::meta::basic::StateApi as _;
use lean_types::lean::util::trace::{TraceElemApi as _, TraceStateApi as _};
use lean_types::prelude::*;
use slean_lean::meta::basic::MetaOps as _;

type LMessage = lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>;

/// The message of the `IO` error `CoreM.toIO` makes of an exception.
pub fn core_to_io_message(e: &Exception) -> String {
    match e.view() {
        ExceptionView::Error { msg, .. } => {
            slean_lean::data::vocab::message_format::message_to_string(msg.clone())
                .as_str()
                .to_string()
        }
        ExceptionView::Internal { id, .. } => format!("internal exception #{}", id.idx()),
        _ => unreachable!("Exception has two constructors"),
    }
}

impl ProofSnapshot {
    /// The snapshot with a table of derived facts of its own: none that another tactic or command
    /// derived on its environment is seen (spec 034 FR15).
    fn with_own_facts(&self) -> ProofSnapshot {
        let env = slean_lean::env::environment::own_realizations(self.core_state.env().clone());
        ProofSnapshot {
            core_state: self.core_state.clone().with_env(env),
            ..self.clone()
        }
    }

    /// `p.runString t`: `t` parsed as a tactic (`Parser.runParserCategory`, file `<input>`;
    /// its error as an `IO.userError`), then run (`runSyntax`), on facts it derives itself.
    pub fn run_string(&self, t: &str) -> Result<ProofSnapshot, String> {
        use lean_types::init::prelude::ExceptView;
        let r = slean_lean::parser::safe::extension::ext_entries3::run_parser_category(
            self.core_state.env().clone(),
            Name::str(Name::anonymous(), lean_obj::LString::new("tactic")),
            lean_obj::LString::new(t),
            lean_obj::LString::new("<input>"),
        );
        match r.view() {
            ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
            ExceptView::Ok { a0 } => {
                let p = self.with_own_facts();
                let _own = slean_lean::env::claims::Recording::of(p.core_state.env(), false);
                p.run_syntax(a0.clone())
            }
            _ => unreachable!("Except has two constructors"),
        }
    }

    /// `p.runSyntax t`: `evalTactic t` in the snapshot's `TacticM` (`runTacticM`: its goals and
    /// `{ elaborator := .anonymous }`, over `runTermElabM`: `{}` and its term state, with
    /// `synthesizeSyntheticMVarsNoPostponing` after), the states after it.
    pub fn run_syntax(&self, stx: Syntax) -> Result<ProofSnapshot, String> {
        use lean_types::lean::elab::tactic::basic::{Context as TacticContext, ContextApi as _};
        use lean_types::lean::elab::term::term_elab_m::{TacticState, TacticStateApi as _};
        let tactic_ctx = TacticContext::mk(Name::anonymous(), true);
        let goals = lean_types::List::from_vec(self.goals.clone());
        let term_state = self.term_state.clone();
        let (r, mut p) = self.run_meta_m(|m| {
            slean_lean::elab::term::term_elab_m::term_elab_m_run_with(
                m,
                slean_lean::elab::term::term_elab_m::default_term_context(),
                term_state,
                |tm| {
                    let (r, tactic_state) =
                        Layer::run(&tactic_ctx, TacticState::mk(goals), tm.reborrow(), |t2| {
                            let mut t3 = t2.reborrow();
                            let t: &mut lean_types::monad::TacticM<'_> = &mut t3;
                            slean_lean::tactic::elab::tactic::basic::exports::eval_tactic_export(
                                t, stx,
                            )
                        });
                    r?;
                    slean_lean::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                        tm, false,
                    )?;
                    Ok(tactic_state)
                },
            )
        });
        let (tactic_state, term_state) = r.map_err(|e| core_to_io_message(&e))?;
        p.term_state = term_state;
        p.goals = tactic_state.goals().iter().cloned().collect();
        Ok(p)
    }

    /// `new.newMessages old?`: the messages after the old snapshot's.
    pub fn new_messages(&self, old: Option<&ProofSnapshot>) -> Vec<LMessage> {
        let all: Vec<LMessage> =
            slean_lean::data::vocab::message::to_list(self.core_state.messages())
                .iter()
                .cloned()
                .collect();
        let skip = old.map_or(0, |o| {
            slean_lean::data::vocab::message::to_list(o.core_state.messages()).len()
        });
        all.into_iter().skip(skip).collect()
    }

    /// `new.newTraces old?`: the trace messages after the old snapshot's, printed and trimmed.
    pub fn new_traces(&self, old: Option<&ProofSnapshot>) -> Vec<String> {
        let traces = |p: &ProofSnapshot| -> Vec<lean_types::lean::util::trace::TraceElem> {
            slean_lean::data::data::persistent_array::to_list(p.core_state.trace_state().traces())
                .iter()
                .cloned()
                .collect()
        };
        let skip = old.map_or(0, |o| traces(o).len());
        traces(self)
            .into_iter()
            .skip(skip)
            .map(|t| {
                slean_lean::data::vocab::message_format::message_to_string(t.msg().clone())
                    .as_str()
                    .trim_matches(super::is_ascii_ws)
                    .to_string()
            })
            .collect()
    }

    /// `new.newInfoTrees old?`: the info trees after the old snapshot's, their metavariables
    /// substituted by the info state's assignment.
    pub fn new_info_trees(&self, old: Option<&ProofSnapshot>) -> Vec<InfoTree> {
        let info = self.core_state.info_state();
        let skip = old.map_or(0, |o| {
            slean_lean::data::data::persistent_array::to_list(o.core_state.info_state().trees())
                .len()
        });
        slean_lean::data::data::persistent_array::to_list(info.trees())
            .iter()
            .skip(skip)
            .map(|t| slean_lean::elab::info_tree::basic::substitute(t.clone(), info.assignment()))
            .collect()
    }

    /// `CommandContextInfo.save` in the snapshot's `MetaM`.
    pub fn command_context_info(&self) -> CommandContextInfo {
        let cold = self.core_context.to_cold();
        CommandContextInfo::mk(
            self.core_state.env().clone(),
            lean_types::Option::none(),
            cold.file_map().clone(),
            self.meta_state.mctx().clone(),
            cold.options().clone(),
            cold.curr_namespace().clone(),
            cold.open_decls().clone(),
            self.core_state.ngen().clone(),
        )
    }
}

/// `collectFVarsAux e`: the names of the free variables `e` mentions through applications,
/// binders, `let`s, metadata and projections.
fn collect_fvars_aux(e: &Expr, out: &mut std::collections::HashSet<String>) {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            use lean_types::lean::expr::FVarIdApi as _;
            out.insert(name_key(fvar_id.name()));
        }
        ExprView::App { r#fn, arg } => {
            collect_fvars_aux(r#fn, out);
            collect_fvars_aux(arg, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            collect_fvars_aux(binder_type, out);
            collect_fvars_aux(body, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            collect_fvars_aux(r#type, out);
            collect_fvars_aux(value, out);
            collect_fvars_aux(body, out);
        }
        ExprView::Mdata { expr, .. } => collect_fvars_aux(expr, out),
        ExprView::Proj { r#struct, .. } => collect_fvars_aux(r#struct, out),
        _ => {}
    }
}

fn name_key(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), false)
        .as_str()
        .to_string()
}

/// `collectFVars e`: the local context's free variables (implementation details aside) that `e`
/// mentions, in the context's order.
fn collect_fvars(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Vec<Expr> {
    let mut names = std::collections::HashSet::new();
    collect_fvars_aux(e, &mut names);
    let lctx = m.lctx().clone();
    let mut out = vec![];
    for d in slean_lean::data::data::persistent_array::to_list(lctx.decls()).iter() {
        let Some(d) = d.get() else { continue };
        if slean_lean::data::vocab::local_context::is_implementation_detail(d) {
            continue;
        }
        let id = slean_lean::data::vocab::local_context::fvar_id(d);
        use lean_types::lean::expr::FVarIdApi as _;
        if names.contains(&name_key(id.name())) {
            out.push(Expr::fvar(id));
        }
    }
    out
}

/// `abstractAllLambdaFVars e`: `e` abstracted over the free variables it mentions until none is
/// left.
fn abstract_all_lambda_fvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Result<Expr, Exception> {
    let mut e = e;
    while e.has_fvar() {
        let fvars = collect_fvars(m, &e);
        if fvars.is_empty() {
            break;
        }
        e = slean_lean::meta::binding::exports::mk_lambda_fvars(
            m,
            &LArray::from_vec(fvars),
            e,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
    }
    Ok(e)
}

/// `getProofStatus proofState` (REPL/Main.lean).
pub fn proof_status(p: &ProofSnapshot) -> Result<String, String> {
    if !p.goals.is_empty() {
        return Ok("Incomplete: open goals remain".to_string());
    }
    let root_goals = p.root_goals.clone();
    let mctx = p.meta_state.mctx().clone();
    let (r, _) = p.run_meta_m(|m| {
        if root_goals.len() != 1 {
            return Ok("Not verified: more than one initial goal".to_string());
        }
        let goal = root_goals[0].clone();
        m.with_mvar_context(&goal.clone(), |m| {
            let Some(pf) =
                slean_lean::data::vocab::metavar_context::get_expr_assignment_core_q(&mctx, &goal)
                    .get()
                    .cloned()
            else {
                return Ok("Error: Goal not assigned".to_string());
            };
            let pf = m.instantiate_mvars(pf);
            let pft = m.infer_type(pf.clone())?;
            let pft = m.instantiate_mvars(pft);
            let expected = m.infer_type(Expr::mvar(goal.clone()))?;
            let expected = m.instantiate_mvars(expected);
            if !m.is_def_eq(pft.clone(), expected.clone())? {
                return Ok(format!(
                    "Error: proof has type {} but root goal has type {}",
                    slean_leanobj::print::dbg_to_string(&pft).as_str(),
                    slean_leanobj::print::dbg_to_string(&expected).as_str()
                ));
            }
            let pf = abstract_all_lambda_fvars(m, pf)?;
            let pft = m.infer_type(pf.clone())?;
            let pft = m.instantiate_mvars(pft);
            if pf.has_expr_mvar() {
                return Ok("Incomplete: contains metavariable(s)".to_string());
            }
            use lean_types::lean::util::collect_level_params::StateApi as _;
            let empty =
                slean_lean::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
                    .get()
                    .default()
                    .clone();
            let used = slean_lean::data::util::collect_level_params::collect_level_params(
                empty,
                pft.clone(),
            );
            let used = slean_lean::data::util::collect_level_params::collect_level_params(
                used,
                pf.clone(),
            );
            let params: Vec<Name> = used.params().iter().cloned().collect();
            let decl = lean_types::lean::declaration::Declaration::defn_decl(
                lean_types::lean::declaration::DefinitionVal::mk(
                    lean_types::lean::declaration::ConstantVal::mk(
                        Name::anonymous(),
                        lean_types::List::from_vec(params),
                        pft,
                    ),
                    pf.clone(),
                    lean_types::lean::declaration::ReducibilityHints::opaque(),
                    DefinitionSafety::Safe,
                    lean_types::List::from_vec(vec![Name::anonymous()]),
                ),
            );
            if let Err(ex) = slean_lean::env::add_decl::add_decl(m.inner_mut(), decl, false) {
                let md = slean_lean::env::exception::to_message_data(ex);
                return Ok(format!(
                    "Error: kernel type check failed: {}",
                    slean_lean::data::vocab::message_format::message_to_string(md).as_str()
                ));
            }
            if slean_lean::data::util::sorry::has_sorry(&pf) {
                return Ok("Incomplete: contains sorry".to_string());
            }
            Ok("Completed".to_string())
        })
    });
    r.map_err(|e| core_to_io_message(&e))
}

/// What `createProofStepReponse` computes before ids are assigned: the new messages and traces,
/// the `sorry`s (their proof states by index among the computation's), the snapshot's own index,
/// its goals and status.
pub struct StepData {
    pub messages: Vec<Json>,
    pub traces: Vec<String>,
    pub sorries: Vec<super::command::PendingSorry>,
    pub main: usize,
    pub goals: Vec<String>,
    pub status: String,
}

/// A proof step's outcome: the proof states it made, in the order the reference records them
/// (those made before an error too), and its data or the error.
pub struct Step {
    pub rec: Vec<ProofSnapshot>,
    pub result: Result<StepData, Uncaught>,
}

/// `createProofStepReponse proofState old?` (REPL/Main.lean), up to the ids: the new messages,
/// traces and `sorry`s (in the old snapshot's command context), the snapshot itself, its goals
/// and status.
pub fn compute_step(p: ProofSnapshot, old: Option<&ProofSnapshot>) -> Step {
    let mut rec = vec![];
    let result = compute_step_data(&mut rec, p, old);
    Step { rec, result }
}

fn compute_step_data(
    rec: &mut Vec<ProofSnapshot>,
    p: ProofSnapshot,
    old: Option<&ProofSnapshot>,
) -> Result<StepData, Uncaught> {
    let messages: Vec<Json> = p.new_messages(old).iter().map(message_json).collect();
    let traces = p.new_traces(old);
    let mut trees = p.new_info_trees(old);
    if let Some(old) = old {
        let ctx = lean_types::lean::elab::info_tree::types::PartialContextInfo::command_ctx(
            old.command_context_info(),
        );
        trees = trees
            .into_iter()
            .map(|t| InfoTree::context(ctx.clone(), t))
            .collect();
    }
    let sorries = compute_sorries(rec, &trees, None, Some(p.root_goals.clone()))?;
    rec.push(p.clone());
    let main = rec.len() - 1;
    let goals = p.pp_goals().map_err(Uncaught)?;
    let status = proof_status(&p).map_err(Uncaught)?;
    Ok(StepData {
        messages,
        traces,
        sorries,
        main,
        goals,
        status,
    })
}

/// A computed step's proof states recorded, ids from the next free one in order, and its
/// response (`ProofStepResponse`'s instance).
pub fn emit_step(state: &mut State, step: Step) -> Result<Json, Uncaught> {
    let base = state.proof_states.len();
    state.proof_states.extend(step.rec);
    let d = step.result?;
    let sorries: Vec<Json> = d
        .sorries
        .iter()
        .map(|s| super::command::sorry_json(&s.goal, &s.pos, &s.end_pos, Some(base + s.local)))
        .collect();
    let mut fields = vec![
        ("proofState", jnat(&Nat::small(base + d.main))),
        (
            "goals",
            Json::arr(LArray::from_vec(d.goals.iter().map(|g| jstr(g)).collect())),
        ),
    ];
    if !d.messages.is_empty() {
        fields.push(("messages", Json::arr(LArray::from_vec(d.messages))));
    }
    if !sorries.is_empty() {
        fields.push(("sorries", Json::arr(LArray::from_vec(sorries))));
    }
    if !d.traces.is_empty() {
        fields.push((
            "traces",
            Json::arr(LArray::from_vec(d.traces.iter().map(|t| jstr(t)).collect())),
        ));
    }
    fields.push(("proofStatus", jstr(&d.status)));
    Ok(mk_obj(fields))
}

/// `createProofStepReponse proofState old?` (REPL/Main.lean).
pub fn create_proof_step_response(
    state: &mut State,
    p: ProofSnapshot,
    old: Option<&ProofSnapshot>,
) -> Result<Json, Uncaught> {
    emit_step(state, compute_step(p, old))
}

/// `runProofStep s` once its proof state is known to exist: the tactic run, or `Lean error:`
/// and the error.
pub fn run_proof_step(state: &mut State, i: usize, tactic: &str) -> Result<Json, Uncaught> {
    let p = state.proof_states[i].clone();
    let r = p
        .run_string(tactic)
        .map_err(Uncaught)
        .and_then(|p2| create_proof_step_response(state, p2, Some(&p)));
    match r {
        Ok(j) => Ok(j),
        Err(Uncaught(e)) => Ok(super::error_value(&format!("Lean error:\n{e}"))),
    }
}
