//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/LoopProtection.lean` (Copyright Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API: the looping-theorem warning (`mkLoopWarningMsg`,
//! `ppOrigins`) and `shouldCheckLoops`. `getLinterOptions` is the compiled `CoreM`
//! specialization at `shouldCheckLoops` (calls-aux.txt). `checkLoops` runs `simp` in a fresh
//! `SimpM` (`SimpM.run`), logging through the compiled `SimpM` specializations of `logWarning`
//! and `Linter.logLint`.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::LArray;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, SimpTheorem, SimpTheoremApi as _,
};
use lean_types::lean::meta::tactic::simp::types::{
    Context, ContextApi as _, StateApi as _, UsedSimps,
};
use lean_types::monad::MetaSimpM;
use slean_core::m;
use slean_core::rt::core_m::{CoreM, CoreResult};
#[allow(unused_imports)]
use slean_core::rt::views::*;
use slean_meta::basic::MetaM;
use slean_meta::imports::MetaResult;

use crate::runtime::SimpOps as _;

/// `UsedSimps.toArray`: the origins in insertion order (their indices are distinct).
fn used_simps_to_array(s: &UsedSimps) -> Vec<Origin> {
    crate::types::used_simps_to_array(s)
        .iter()
        .cloned()
        .collect()
}

/// `ppOrigins origins`.
pub fn pp_origins(origins: &[Origin]) -> MessageData {
    let items: Vec<MessageData> = origins
        .iter()
        .map(|o| m!("`", crate::simp_theorems::pp_origin(o), "`"))
        .collect();
    lc::message::and_list(lean_types::List::from_vec(items))
}

/// `mkLoopWarningMsg thm`.
pub fn mk_loop_warning_msg(m: &mut MetaSimpM<'_>, thm: &SimpTheorem) -> MessageData {
    let origin = thm.origin().clone();
    let mut msg = m!(
        "",
        m!(
            "Possibly looping simp theorem: `",
            crate::simp_theorems::pp_origin(&origin),
            "`"
        )
    );
    let used = m.with_simp_state(|s| s.used_theorems().clone());
    let others: Vec<Origin> = used_simps_to_array(&used)
        .into_iter()
        .filter(|o| !crate::simp_theorems::origin_beq(o, &origin))
        .collect();
    if !others.is_empty() {
        msg = m!(
            msg,
            lc::message::note(m!("Possibly caused by: ", pp_origins(&others)))
        );
    }
    m!(
        msg,
        lc::message::hint_prime(m!(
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
    let o = lc::meta::tactic::simp::loop_protection::get_linter_options_at_should_check_loops(m)?;
    Ok(lc::linter::init::get_linter_value(
        lc::meta::tactic::simp::loop_protection::LOOPING_SIMP_ARGS.get(),
        &o,
    ))
}

lean_obj::import! {
    /// `logWarning msg` in `SimpM`, as compiled `checkLoops` specializes it.
    fn log_warning_simp(
        m: &mut MetaSimpM<'_>,
        msg: MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1"(msg, m..7);
    /// `Linter.logLint linterOption ref msg` in `SimpM`.
    fn log_lint_simp(
        m: &mut MetaSimpM<'_>,
        linter: lean_obj::Obj,
        r: lean_types::init::prelude::Syntax,
        msg: MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0"(linter, r, msg, m..7);
}

slean_core::static_name! {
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
    use slean_meta::basic::MetaOps as _;
    if !should_check_loops(m.inner_mut(), force, &ctxt)? {
        return Ok(());
    }
    if lc::expr::expr_has_f_var(thm.proof()) {
        return Ok(());
    }
    let v = crate::simp_theorems::get_value(m, &thm)?;
    let ty = m.infer_type(v)?;
    m.forall_telescope_reducing(ty, false, false, |m, _xs, ty| {
        let t = m.whnf(ty)?;
        let rhs = lc::expr::app_arg_bang(&t);
        let empty = crate::main::state_of_stats(
            lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT.get(),
        );
        let thm2 = thm.clone();
        crate::types::simp_m_run_with(m, ctxt.clone(), empty, methods.clone(), |sm| {
            lean_obj::except::try_catch_runtime(
                sm,
                |sm| crate::types::simp(sm, rhs.clone()).map(drop),
                |sm, ex| {
                    let origin = thm2.origin().clone();
                    if slean_core::rt::trace::is_tracing_enabled_for(
                        sm.meta_m().inner(),
                        C_LOOP_PROTECTION.get(),
                    ) {
                        let msg = m!(
                            "loop protection for ",
                            crate::simp_theorems::pp_origin(&origin),
                            ": got exception",
                            slean_core::rt::message::indent_d(lc::exception::to_message_data(ex))
                        );
                        slean_core::rt::trace::add_trace(sm, C_LOOP_PROTECTION.get(), msg)?;
                    }
                    let warn = mk_loop_warning_msg(sm, &thm2);
                    if force {
                        log_warning_simp(sm, warn)?;
                    } else {
                        let r = slean_core::rt::core_m::CoreOps::ref_(sm.meta_m().inner());
                        log_lint_simp(
                            sm,
                            lean_obj::Value::into_obj(
                                lc::meta::tactic::simp::loop_protection::LOOPING_SIMP_ARGS
                                    .get()
                                    .clone(),
                            ),
                            r,
                            warn,
                        )?;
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

    pub fn pp_origins(_m: &mut MetaM<'_>, origins: LArray<Origin>) -> MetaResult<MessageData> {
        let v: Vec<Origin> = origins.iter().cloned().collect();
        Ok(super::pp_origins(&v))
    }
    pub fn mk_loop_warning_msg(m: &mut MetaSimpM<'_>, thm: SimpTheorem) -> MetaResult<MessageData> {
        Ok(super::mk_loop_warning_msg(m, &thm))
    }
    pub fn should_check_loops(m: &mut CoreM<'_>, force: bool, ctxt: &Context) -> CoreResult<bool> {
        super::should_check_loops(m, force, ctxt)
    }
}
