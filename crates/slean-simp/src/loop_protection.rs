//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/LoopProtection.lean` (Copyright Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API: the looping-theorem warning (`mkLoopWarningMsg`,
//! `ppOrigins`) and `shouldCheckLoops`. `getLinterOptions` is the compiled `CoreM`
//! specialization at `shouldCheckLoops` (calls-aux.txt). `checkLoops`, which runs `simp` in a
//! fresh `SimpM`, stays compiled.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::{LArray, Nat};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, SimpTheorem, SimpTheoremApi as _,
};
use lean_types::lean::meta::tactic::simp::types::{
    Context, ContextApi as _, StateApi as _, UsedSimps, UsedSimpsApi as _,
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
    use lean_obj::Value as _;
    let map =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Origin, Nat>::cast_ref(
            s.map(),
        );
    let mut v: Vec<(Origin, Nat)> = map.foldl(Vec::new(), |mut v, k: &Origin, i: &Nat| {
        v.push((k.clone(), i.clone()));
        v
    });
    v.sort_by(|a, b| a.1.cmp(&b.1));
    v.into_iter().map(|(o, _)| o).collect()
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

/// The compiled entries.
pub mod exports {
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
