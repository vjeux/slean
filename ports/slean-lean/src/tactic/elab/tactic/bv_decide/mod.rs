//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/BVDecide.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0) and the modules it gathers: the `bv_decide` (`BVDecide/BVDecide.lean`),
//! `bv_check` (`BVDecide/BVCheck.lean`), `bv_decide?` (`BVDecide/BVTrace.lean`) and
//! `bv_normalize` (`BVDecide/Normalize.lean`) tactics.
//!
//! Here: what the four frontends share (the configuration's elaboration, `IO` lifted into
//! `TacticM`, `TryThis` suggestions of a tactic).

pub mod bv_check;
pub mod bv_decide;
pub mod bv_trace;
pub mod normalize;

use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::tactic::bv_decide::syntax::{
    BVDecideConfig, BVDecideConfigApi, SolverMode,
};
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;
use slean_base::names::NameLit;

/// `({} : BVDecideConfig)`.
fn default_bv_decide_config() -> BVDecideConfig {
    BVDecideConfig::mk(
        lean_obj::Nat::small(10),
        true,
        true,
        false,
        true,
        true,
        true,
        true,
        true,
        false,
        lean_obj::Nat::small(100_000),
        false,
        SolverMode::Proof,
    )
}

/// `elabBVDecideConfig cfg`.
pub(crate) fn elab_config(t: &mut TacticM<'_>, cfg: Syntax) -> TacticResult<BVDecideConfig> {
    crate::sym::bv_decide::attr::elab_bv_decide_config(t, cfg, default_bv_decide_config(), true)
}

/// `stx[i]` when it is an `optConfig` node (the frontends' `$cfg:optConfig`).
pub(crate) fn opt_config_arg(stx: &Syntax, i: usize) -> Option<Syntax> {
    let cfg = syntax::arg(stx, i);
    syntax::is_of_kind(&cfg, &lean_name!("Lean.Parser.Tactic.optConfig")).then_some(cfg)
}

pub(crate) fn core<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut CoreM<'b> {
    t.inner_mut().inner_mut().inner_mut()
}

pub(crate) fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// An `IO` error lifted into `TacticM`: an error at the current reference with its text.
pub(crate) fn lift_io<T>(
    t: &mut TacticM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> TacticResult<T> {
    r.map_err(|err| {
        use lean_types::lean::core_m::ContextApi;
        let rf = core(t).ctx().r#ref().clone();
        let msg = crate::core::rt::message::of_text_string(
            slean_init::system::init::system::io_error::to_string(err),
        );
        lean_types::lean::exception::ExceptionApi::error(rf, msg)
    })
}

/// `IO.FS.withTempFile f` at `TacticM`: `f` on a fresh temporary file, removed after it (`try …
/// finally`: also when `f` fails, the removal's error winning when both fail).
pub(crate) fn with_temp_file<R>(
    t: &mut TacticM<'_>,
    f: impl FnOnce(&mut TacticM<'_>, Obj, FilePath) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::ProdApi;
    // (of the file nobody hears: slean's own code writes it, reads it and takes it away)
    let made =
        slean_rt::observe::for_nobody(lean_types::externs::init::system::io::create_temp_file);
    let hp = lift_io(t, made)?;
    let (handle, path) = (hp.fst().clone(), hp.snd().clone());
    let r = f(t, handle, path.clone());
    let gone = || lean_types::externs::init::system::io::remove_file(&path);
    let fin = lift_io(t, slean_rt::observe::for_nobody(gone));
    match (r, fin) {
        (r, Ok(_)) => r,
        (_, Err(e)) => Err(e),
    }
}

/// `node info kind args`, the node a syntax quotation builds at `info`.
pub(crate) fn stx_node(
    info: &lean_types::init::prelude::SourceInfo,
    kind: NameLit,
    args: Vec<Syntax>,
) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::node(
        info.clone(),
        crate::data::names::of(kind),
        lean_obj::LArray::from_vec(args),
    )
}

/// `atom info val`.
pub(crate) fn stx_atom(info: &lean_types::init::prelude::SourceInfo, val: &str) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::atom(info.clone(), LString::new(val))
}

/// `TryThis.addSuggestion tk stx (origSpan? := ref)`: the `tactic` syntax `stx` suggested at `tk`.
pub(crate) fn add_tactic_suggestion(
    c: &mut CoreM<'_>,
    tk: &Syntax,
    stx: Syntax,
    ref_: Syntax,
) -> Result<(), Exception> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let s = Suggestion::mk(
        SuggestionText::tsyntax(lean_name!("tactic"), TSyntax::from_obj(stx.into_obj())),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::add_suggestion(
        c,
        tk,
        s,
        lean_types::Option::some(ref_),
        &LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}
