//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/LoopProtection.lean` (Copyright Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API: the looping-theorem warning (`mkLoopWarningMsg`,
//! `ppOrigins`) and `shouldCheckLoops`. `getLinterOptions` is the compiled `CoreM`
//! specialization at `shouldCheckLoops` (calls-aux.txt). `checkLoops` runs `simp` in a fresh
//! `SimpM` (`SimpM.run`), logging through the compiled `SimpM` specializations of `logWarning`
//! and `Linter.logLint`.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreResult};
#[allow(unused_imports)]
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, SimpTheorem, SimpTheoremApi as _,
};
use lean_types::lean::meta::tactic::simp::types::{
    Context, ContextApi as _, StateApi as _, UsedSimps,
};
use lean_types::monad::MetaSimpM;

use crate::simp::runtime::SimpOps as _;

/// `UsedSimps.toArray`: the origins in insertion order (their indices are distinct).
fn used_simps_to_array(s: &UsedSimps) -> Vec<Origin> {
    crate::simp::types::used_simps_to_array(s)
        .iter()
        .cloned()
        .collect()
}

/// `ppOrigins origins`.
pub fn pp_origins(origins: &[Origin]) -> MessageData {
    let items: Vec<MessageData> = origins
        .iter()
        .map(|o| m!("`", crate::simp::simp_theorems::pp_origin(o), "`"))
        .collect();
    crate::data::vocab::message::message_and_list(lean_types::List::from_vec(items))
}

/// `mkLoopWarningMsg thm`.
pub fn mk_loop_warning_msg(m: &mut MetaSimpM<'_>, thm: &SimpTheorem) -> MessageData {
    let origin = thm.origin().clone();
    let mut msg = m!(
        "",
        m!(
            "Possibly looping simp theorem: `",
            crate::simp::simp_theorems::pp_origin(&origin),
            "`"
        )
    );
    let used = m.with_simp_state(|s| s.used_theorems().clone());
    let others: Vec<Origin> = used_simps_to_array(&used)
        .into_iter()
        .filter(|o| !crate::simp::simp_theorems::origin_beq(o, &origin))
        .collect();
    if !others.is_empty() {
        msg = m!(
            msg,
            crate::data::vocab::message::message_note(m!(
                "Possibly caused by: ",
                pp_origins(&others)
            ))
        );
    }
    m!(
        msg,
        crate::data::vocab::message::message_hint_prime(m!(
            "You can disable a simp theorem from the default simp set by passing `- theoremName` to `simp`."
        ))
    )
}

/// `shouldCheckLoops force ctxt`.
pub fn should_check_loops(m: &mut CoreM<'_>, force: bool, ctxt: &Context) -> CoreResult<bool> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    if ctxt.config().single_pass() {
        return Ok(false);
    }
    if force {
        return Ok(true);
    }
    let o = crate::core::rt::log::get_linter_options(m);
    Ok(crate::elab::linter::entries::get_linter_value(
        crate::lean_globals::lean::meta::tactic::simp::loop_protection::LOOPING_SIMP_ARGS.get(),
        &o,
    ))
}

crate::static_name! {
    C_LOOP_PROTECTION = "Meta.Tactic.simp.loopProtection";
}

/// `checkLoops force ctxt methods thm`: unless loop checking is off (or the theorem's proof has
/// free variables), the right-hand side of the theorem's instantiated statement is simplified in a
/// fresh `SimpM` over `ctxt` and `methods`; an exception (runtime ones too) is traced and becomes
/// the looping warning (a plain warning when forced, else the `linter.loopingSimpArgs` lint).
pub fn check_loops(
    m: &mut MetaM<'_>,
    force: bool,
    ctxt: Context,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
    thm: SimpTheorem,
) -> MetaResult<()> {
    use crate::meta::basic::MetaOps as _;
    if !should_check_loops(m.inner_mut(), force, &ctxt)? {
        return Ok(());
    }
    if crate::data::vocab::expr::has_fvar(thm.proof()) {
        return Ok(());
    }
    let v = crate::simp::simp_theorems::get_value(m, &thm)?;
    let ty = m.infer_type(v)?;
    m.forall_telescope_reducing(ty, false, false, |m, _xs, ty| {
        let t = m.whnf(ty)?;
        let rhs = crate::data::vocab::expr::app_arg_bang(&t);
        let empty = crate::simp::main::state_of_stats(
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT.get(),
        );
        let thm2 = thm.clone();
        crate::simp::types::simp_m_run_with(m, ctxt.clone(), empty, methods.clone(), |sm| {
            lean_obj::except::try_catch_runtime(
                sm,
                |sm| crate::simp::types::simp(sm, rhs.clone()).map(drop),
                |sm, ex| {
                    let origin = thm2.origin().clone();
                    if crate::core::rt::trace::is_tracing_enabled_for(
                        sm.meta_m().inner(),
                        C_LOOP_PROTECTION.get(),
                    ) {
                        let msg = m!(
                            "loop protection for ",
                            crate::simp::simp_theorems::pp_origin(&origin),
                            ": got exception",
                            crate::core::rt::message::indent_d(
                                crate::env::exception::to_message_data(ex)
                            )
                        );
                        crate::core::rt::trace::add_trace(sm, C_LOOP_PROTECTION.get(), msg)?;
                    }
                    let warn = mk_loop_warning_msg(sm, &thm2);
                    if force {
                        crate::core::rt::log::log_warning(sm, warn)?;
                    } else {
                        // `Linter.logLint linter.loopingSimpArgs (← getRef) msg`.
                        use lean_types::lean::data::options::OptionApi as _;
                        let r = crate::core::rt::core_m::CoreOps::ref_(sm.meta_m().inner());
                        let opt = crate::lean_globals::lean::meta::tactic::simp::loop_protection::LOOPING_SIMP_ARGS
                            .get()
                            .clone();
                        crate::core::rt::log::log_lint(sm, opt.name(), &r, warn)?;
                    }
                    Ok(())
                },
            )
        })?;
        Ok(())
    })
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.Simp.checkLoops", boxed)]
    pub fn check_loops(
        m: &mut MetaM<'_>,
        force: bool,
        ctxt: Context,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
        thm: SimpTheorem,
    ) -> MetaResult<()> {
        super::check_loops(m, force, ctxt, methods, thm)
    }
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.LoopProtection.0.Lean.Meta.Simp.ppOrigins",
        boxed
    )]
    pub fn pp_origins(_m: &mut MetaM<'_>, origins: LArray<Origin>) -> MetaResult<MessageData> {
        let v: Vec<Origin> = origins.iter().cloned().collect();
        Ok(super::pp_origins(&v))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkLoopWarningMsg", boxed)]
    pub fn mk_loop_warning_msg(m: &mut MetaSimpM<'_>, thm: SimpTheorem) -> MetaResult<MessageData> {
        Ok(super::mk_loop_warning_msg(m, &thm))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.shouldCheckLoops", boxed)]
    pub fn should_check_loops(m: &mut CoreM<'_>, force: bool, ctxt: &Context) -> CoreResult<bool> {
        super::should_check_loops(m, force, ctxt)
    }
}
