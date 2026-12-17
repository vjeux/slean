//! Proof states of `slean repl` (spec 034 FR1): `ProofSnapshot` (REPL/Snapshots.lean), built
//! where a `sorry` (or a tactic) left goals, and the goals it prints. Port of the reference REPL's
//! code (Copyright (c) 2023 Scott Morrison, Apache 2.0).

use lean_obj::closure::Closure;
use lean_obj::monad::{Layer, MonadHandle as _};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::elab::info_tree::types::ContextInfo;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::{core_m, meta::basic as meta};
use lean_types::prelude::*;

/// The `CoreM` and `MetaM` states and contexts of a proof state, its goals and root goals
/// (`ProofSnapshot`; its term and tactic layers start from their defaults when a tactic runs).
#[derive(Clone)]
pub struct ProofSnapshot {
    pub core_state: core_m::State,
    pub core_context: core_m::Context,
    pub meta_state: meta::State,
    pub meta_context: meta::Context,
    pub term_state: lean_types::lean::elab::term::term_elab_m::TermState,
    pub goals: Vec<MVarId>,
    pub root_goals: Vec<MVarId>,
}

/// `Expr.mvarId!`.
fn mvar_id(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => panic!("mvarId!: not a metavariable"),
    }
}

impl ProofSnapshot {
    /// `ProofSnapshot.create ctx lctx? env? goals rootGoals? types`: the states `ctx.runMetaM`
    /// runs in on `lctx?` (empty when none), with a fresh metavariable for each type appended to
    /// the goals, and the core state's environment replaced by `env?` when given.
    pub fn create(
        ctx: &ContextInfo,
        lctx: Option<LocalContext>,
        env: Option<lean_types::lean::environment::LeanEnvironment>,
        goals: Vec<MVarId>,
        root_goals: Option<Vec<MVarId>>,
        types: Vec<Expr>,
    ) -> Result<ProofSnapshot, IoError> {
        let lctx = lctx.unwrap_or_else(|| {
            slean_lean::lean_globals::lean::local_context::EMPTY
                .get()
                .clone()
        });
        // The captures: the goals, the types, and the environment (none or one).
        let captures = vec![
            LArray::<Obj>::from_vec(goals.iter().map(|g| g.clone().into_obj()).collect())
                .into_obj(),
            LArray::<Obj>::from_vec(types.iter().map(|t| t.clone().into_obj()).collect())
                .into_obj(),
            LArray::<Obj>::from_vec(env.into_iter().map(Value::into_obj).collect()).into_obj(),
        ];
        let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            captures,
            0,
            |m, caps, _| {
                let mut gs: Vec<Obj> = LArray::<Obj>::cast_ref(&caps[0]).iter().cloned().collect();
                let env_obj: Option<Obj> = LArray::<Obj>::cast_ref(&caps[2]).iter().next().cloned();
                for t in LArray::<Obj>::cast_ref(&caps[1]).iter() {
                    let e = slean_lean::meta::meta_basic::exports::mk_fresh_expr_mvar(
                        m,
                        lean_types::Option::some(Expr::from_obj(t.clone())),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                        lean_types::init::prelude::Name::anonymous(),
                    )
                    .map_err(Value::into_obj)?;
                    gs.push(mvar_id(&e).into_obj());
                }
                let core_state = m.inner().get_state();
                let core_state = match &env_obj {
                    None => core_state,
                    Some(env) => core_state.with_env(
                        lean_types::lean::environment::LeanEnvironment::from_obj(env.clone()),
                    ),
                };
                Ok(LArray::<Obj>::from_vec(vec![
                    core_state.into_obj(),
                    m.inner().ctx().clone().into_obj(),
                    m.get_state().into_obj(),
                    m.ctx().clone().into_obj(),
                    LArray::<Obj>::from_vec(gs).into_obj(),
                ])
                .into_obj())
            },
        );
        let r = slean_lean::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            lctx,
            act.into_obj(),
        )?;
        let parts: Vec<Obj> = LArray::<Obj>::from_obj(r).iter().cloned().collect();
        let goals: Vec<MVarId> = LArray::<Obj>::from_obj(parts[4].clone())
            .iter()
            .map(|g| MVarId::from_obj(g.clone()))
            .collect();
        Ok(ProofSnapshot {
            core_state: core_m::State::from_obj(parts[0].clone()),
            core_context: core_m::Context::from_obj(parts[1].clone()),
            meta_state: meta::State::from_obj(parts[2].clone()),
            meta_context: meta::Context::from_obj(parts[3].clone()),
            term_state: slean_lean::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone(),
            root_goals: root_goals.unwrap_or_else(|| goals.clone()),
            goals,
        })
    }

    /// `p.runMetaM t`: `t` on the snapshot's `MetaM` and `CoreM` states and contexts
    /// (`CoreM.toIO`), with the states after it.
    pub fn run_meta_m<R>(
        &self,
        f: impl FnOnce(
            &mut lean_types::monad::MetaM<'_>,
        ) -> Result<R, lean_types::lean::exception::Exception>,
    ) -> (
        Result<R, lean_types::lean::exception::Exception>,
        ProofSnapshot,
    ) {
        let ((r, meta_state), core_state) =
            Layer::run_io(&self.core_context, self.core_state.clone(), |cm| {
                Layer::run(
                    &self.meta_context,
                    self.meta_state.clone(),
                    cm.reborrow(),
                    |m2| {
                        let mut m3 = m2.reborrow();
                        let m: &mut lean_types::monad::MetaM<'_> = &mut m3;
                        f(m)
                    },
                )
            });
        let mut p = self.clone();
        p.core_state = core_state;
        p.meta_state = meta_state;
        (r, p)
    }

    /// `p.ppGoals`, each printed as `toString` prints a `Format` (width 120).
    pub fn pp_goals(&self) -> Result<Vec<String>, String> {
        let goals = self.goals.clone();
        let (r, _) = self.run_meta_m(|m| {
            goals
                .iter()
                .map(|g| slean_lean::meta::pp_goal::exports::pp_goal(m, g))
                .collect::<Result<Vec<_>, _>>()
        });
        let fs = r.map_err(|e| exception_string(&e))?;
        Ok(fs.into_iter().map(format_string).collect())
    }
}

/// `toString f` for a `Format`: `Format.pretty f 120`.
pub fn format_string(f: lean_types::init::data::format::basic::Format) -> String {
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::small(120),
        Nat::small(0),
        Nat::small(0),
    )
    .as_str()
    .to_string()
}

/// An exception's message, as `CoreM.toIO` turns it into an `IO` error.
pub fn exception_string(e: &lean_types::lean::exception::Exception) -> String {
    let md = slean_lean::env::exception::to_message_data(e.clone());
    slean_lean::data::vocab::message_format::message_to_string(md)
        .as_str()
        .to_string()
}

/// `ctx.runMetaM lctx x` for a Rust `x` over captured Lean values.
pub fn run_meta_m_in(
    ctx: &ContextInfo,
    lctx: LocalContext,
    captures: Vec<Obj>,
    f: impl Fn(
        &mut lean_types::monad::MetaM<'_>,
        &[Obj],
    ) -> Result<Obj, lean_types::lean::exception::Exception>
    + Send
    + Sync
    + 'static,
) -> Result<Obj, IoError> {
    let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        captures,
        0,
        move |m, caps, _| f(m, caps).map_err(Value::into_obj),
    );
    slean_lean::elab::info_tree::main::context_info_run_meta_m(ctx.clone(), lctx, act.into_obj())
}

/// `toString (← ctx.ppGoals goals)` (Lean's `ContextInfo.ppGoals`): `no goals`, or each goal
/// after a line break (`Format.prefixJoin "\n"`).
pub fn context_pp_goals(ctx: &ContextInfo, goals: &[MVarId]) -> Result<String, IoError> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    if goals.is_empty() {
        return Ok("no goals".to_string());
    }
    let gs = LArray::<Obj>::from_vec(goals.iter().map(|g| g.clone().into_obj()).collect());
    let r = run_meta_m_in(
        ctx,
        slean_lean::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        vec![gs.into_obj()],
        |m, caps| {
            let nl = || Format::text(lean_obj::LString::new("\n"));
            let mut f: Option<Format> = None;
            for g in LArray::<Obj>::cast_ref(&caps[0]).iter() {
                let pg =
                    slean_lean::meta::pp_goal::exports::pp_goal(m, &MVarId::from_obj(g.clone()))?;
                f = Some(match f {
                    None => Format::append(nl(), pg),
                    Some(acc) => Format::append(Format::append(acc, nl()), pg),
                });
            }
            Ok(f.expect("goals is not empty").into_obj())
        },
    )?;
    Ok(format_string(
        lean_types::init::data::format::basic::Format::from_obj(r),
    ))
}

/// `Format.pretty (← ppTactic ctx stx)` (REPL/Main.lean's `ppTactic`): the tactic pretty-printed
/// in the context, `<failed to pretty print>` when that fails.
pub fn pp_tactic(
    ctx: &ContextInfo,
    stx: &lean_types::init::prelude::Syntax,
) -> Result<String, IoError> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let r = run_meta_m_in(
        ctx,
        slean_lean::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        vec![stx.clone().into_obj()],
        |m, caps| {
            let tstx = lean_types::init::prelude::TSyntax::from_obj(caps[0].clone());
            Ok(
                match slean_lean::pp::pretty_printer::entries2::pp_tactic(m.inner_mut(), tstx) {
                    Ok(f) => f,
                    Err(_) => Format::text(lean_obj::LString::new("<failed to pretty print>")),
                }
                .into_obj(),
            )
        },
    )?;
    Ok(format_string(Format::from_obj(r)))
}
