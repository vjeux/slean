//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/BVDecide/BVCheck.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): the `bv_check` tactic, `bv_decide` with the LRAT proof read from a file
//! next to the source file.

use super::{add_tactic_suggestion, elab_config, opt_config_arg, stx_atom, stx_node};
use crate::core::rt::names::name_dotted;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LString;
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

/// `BVCheck.getSrcDir`: the directory of the file being elaborated.
pub fn get_src_dir(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let file_name = m.inner().inner().ctx().to_cold().file_name().clone();
    match slean_init::system::init::system::file_path::parent(FilePath::mk(file_name.clone()))
        .get()
        .cloned()
    {
        Some(dir) => Ok(dir),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "cannot compute parent directory of `",
                    )),
                    crate::core::rt::message::of_text_string(file_name),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new("`")),
            );
            crate::core::rt::monad_env::throw_error(m, msg)
        }
    }
}

/// `BVCheck.mkContext lratPath cfg`: the tactic context with the LRAT path relative to the file's
/// directory.
pub fn mk_context(
    m: &mut TermM<'_>,
    lrat_path: FilePath,
    cfg: BVDecideConfig,
) -> TacticResult<TacticContext> {
    let lrat_path = slean_init::system::init::system::file_path::join(get_src_dir(m)?, lrat_path);
    crate::sym::bv_decide::tactic_context::tactic_context_new(m, lrat_path, cfg)
}

/// `BVCheck.bvCheck g ctx`: `discard <| closeWithBVReflection g (lratChecker ctx)`.
pub fn bv_check(m: &mut MetaM<'_>, g: &MVarId, ctx: &TacticContext) -> TacticResult<()> {
    crate::sym::bv_decide::prover::basic::close_with_bv_reflection(m, g, |m, _, rr, _| {
        crate::sym::bv_decide::prover::bitblast::lrat_checker(m, ctx, rr)
    })
    .map(drop)
}

/// `evalBvCheck`'s case of a goal the preprocessing alone closes: a warning, and a
/// `bv_normalize $cfgStx` suggestion.
fn suggest_bv_normalize(m: &mut MetaM<'_>, tk: &Syntax, cfg_stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi;
    let ref_ = m.inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&ref_, false);
    let stx = stx_node(
        &info,
        "Lean.Parser.Tactic.bvNormalize",
        vec![stx_atom(&info, "bv_normalize"), cfg_stx.clone()],
    );
    crate::core::rt::log::log_warning(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around.",
        )),
    )?;
    add_tactic_suggestion(m.inner_mut(), tk, stx, ref_)
}

/// `evalBvCheck`: `bv_check config "file.lrat"`, the main goal closed by the LRAT proof in that
/// file (next to the source file), or a `bv_normalize` suggestion when the preprocessing alone
/// closes it.
pub fn eval_bv_check(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let unsupported = crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax::<()>;
    if !syntax::is_node_of(stx, &name_dotted("Lean.Parser.Tactic.bvCheck"), 3) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let Some(cfg_stx) = opt_config_arg(stx, 1) else {
        return unsupported();
    };
    let path = syntax::arg(stx, 2);
    if !syntax::is_of_kind(&path, &name_dotted("str")) {
        return unsupported();
    }
    let cfg = elab_config(t, cfg_stx.clone())?;
    let lrat = slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
        path.into_obj(),
    ));
    let ctx = mk_context(t.inner_mut(), FilePath::mk(lrat), cfg.clone())?;
    crate::tactic::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| {
        match crate::sym::bv_decide::normalize::bv_normalize(m, g, &cfg)? {
            Some(g2) => bv_check(m, &g2, &ctx),
            None => suggest_bv_normalize(m, &tk, &cfg_stx),
        }
    })
}

/// `BVCheck.getSrcDir`.
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVCheck.getSrcDir", boxed)]
pub fn entry_get_src_dir(m: &mut TermM<'_>) -> TacticResult<FilePath> {
    get_src_dir(m)
}

/// `BVCheck.mkContext lratPath cfg`.
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVCheck.mkContext", boxed)]
pub fn entry_mk_context(
    m: &mut TermM<'_>,
    lrat_path: FilePath,
    cfg: BVDecideConfig,
) -> TacticResult<TacticContext> {
    mk_context(m, lrat_path, cfg)
}

/// `BVCheck.bvCheck g ctx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVCheck.bvCheck", boxed)]
pub fn entry_bv_check(m: &mut MetaM<'_>, g: MVarId, ctx: TacticContext) -> TacticResult<()> {
    bv_check(m, &g, &ctx)
}

/// `BVCheck.evalBvCheck`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.bvCheck",
    decl = "Lean.Elab.Tactic.BVDecide.BVCheck.evalBvCheck",
    lean_src = "Lean/Elab/Tactic/BVDecide/BVCheck.lean:48"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.BVDecide.BVCheck.evalBvCheck", boxed)]
pub fn entry_eval_bv_check(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    crate::tactic::init_ports();
    eval_bv_check(t, &stx)
}
