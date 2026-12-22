//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/BVDecide/BVTrace.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): the `bv_decide?` tactic, which suggests the tactic that closes the goal
//! without a SAT solver call.

use super::{add_tactic_suggestion, core, elab_config, lift_io, meta, opt_config_arg, stx_atom};
use super::{bv_check, stx_node};
use crate::core::rt::names::name_dotted;
use crate::meta::basic::MetaOps;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LString;
use lean_types::init::prelude::Syntax;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{TacticM, TermM};
use lean_types::prelude::*;

/// `BVTrace.getLratFileName`: `<file>-<declaration>-<line>-<column>.lrat` for the current
/// reference.
pub fn get_lrat_file_name(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use lean_types::lean::data::position::PositionApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let cold = m.inner().inner().ctx().to_cold().clone();
    let Some(base) = slean_init::system::init::system::file_path::file_name(FilePath::mk(
        cold.file_name().clone(),
    ))
    .get()
    .cloned() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "could not find file name",
        ));
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let Some(decl_name) = m.ctx().decl_name_q().get().cloned() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "could not find declaration name",
        ));
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    // `getRefPos`: the reference's position, `0` without one.
    let r = m.inner().inner().ctx().r#ref().clone();
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            use lean_types::init::prelude::PosRawApi;
            lean_types::init::prelude::PosRaw::mk(lean_obj::Nat::small(0))
        });
    let p = crate::data::data::position::to_position(cold.file_map().clone(), &pos);
    let s = format!(
        "{}-{}-{}-{}.lrat",
        base.as_str(),
        slean_init::core_data::init::data::to_string::name::name_to_string(decl_name, true)
            .as_str(),
        p.line(),
        p.column()
    );
    Ok(FilePath::mk(LString::new(&s)))
}

/// `evalBvTrace`: `bv_decide? config`, `bvDecide` without trimming the proof, then a suggestion:
/// `bv_normalize` when preprocessing closed the goal, else `bv_check` on the LRAT file it wrote.
pub fn eval_bv_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::meta::tactic::bv_decide::main::ResultApi;
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    let unsupported = crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax::<()>;
    if !syntax::is_node_of(stx, &name_dotted("Lean.Parser.Tactic.bvTrace"), 2) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let Some(cfg_stx) = opt_config_arg(stx, 1) else {
        return unsupported();
    };
    let cfg = elab_config(t, cfg_stx.clone())?.with_trim_proofs(false);
    let lrat_file = get_lrat_file_name(t.inner_mut())?;
    let ctx = bv_check::mk_context(t.inner_mut(), lrat_file.clone(), cfg.clone())?;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let trace =
        meta(t).with_mvar_context(&g, |m| crate::sym::bv_decide::main::bv_decide(m, &g, &ctx))?;
    let ref_ = core(t).ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&ref_, false);
    if trace.lrat_cert().get().is_none() {
        // `` `(tactic| bv_normalize) ``
        let normalize_stx = stx_node(
            &info,
            "Lean.Parser.Tactic.bvNormalize",
            vec![
                stx_atom(&info, "bv_normalize"),
                stx_node(
                    &info,
                    "Lean.Parser.Tactic.optConfig",
                    vec![stx_node(&info, "null", Vec::new())],
                ),
            ],
        );
        return Ok(add_tactic_suggestion(core(t), &tk, normalize_stx, ref_)?);
    }
    if ctx.config().trim_proofs() {
        let lrat_path = slean_init::system::init::system::file_path::join(
            bv_check::get_src_dir(t.inner_mut())?,
            lrat_file.clone(),
        );
        let proof =
            slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::load_lrat_proof(&lrat_path);
        let proof = lift_io(t, proof)?;
        let trimmed = match crate::sym::bv_decide::lrat::trim::entry_trim(&proof).view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
            lean_types::init::prelude::ExceptView::Error { a0 } => Err(
                slean_init::system::init::system::io_error::user_error(a0.clone()),
            ),
        };
        let trimmed = lift_io(t, trimmed)?;
        let r = slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::dump_lrat_proof(
            &lrat_path,
            &trimmed,
            cfg.binary_proofs(),
        );
        lift_io(t, r)?;
    }
    // `` `(tactic| bv_check $cfgStx:optConfig $(quote lratFile.toString)) ``
    let lit = {
        use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
            FilePathApi::to_string(&lrat_file).clone(),
            SourceInfo::none(),
        )
    };
    let check_stx = stx_node(
        &info,
        "Lean.Parser.Tactic.bvCheck",
        vec![
            stx_atom(&info, "bv_check"),
            cfg_stx,
            Syntax::from_obj(lit.into_obj()),
        ],
    );
    Ok(add_tactic_suggestion(core(t), &tk, check_stx, ref_)?)
}

/// `BVTrace.getLratFileName`.
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVTrace.getLratFileName", boxed)]
pub fn entry_get_lrat_file_name(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    get_lrat_file_name(m)
}

/// `BVTrace.evalBvTrace`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvTrace",
    decl = "Lean.Elab.Tactic.BVDecide.BVTrace.evalBvTrace",
    lean_src = "Lean/Elab/Tactic/BVDecide/BVTrace.lean:37"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVTrace.evalBvTrace", boxed)]
pub fn entry_eval_bv_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_trace(t, &stx)
}
