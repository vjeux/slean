//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/TacticContext.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the context of a `bv_decide` call (its auxiliary declaration
//! names, the SAT solver, the LRAT proof path and the configuration).

use crate::core::rt::message::MessageData;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
use lean_types::monad::{CoreM, TermM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EXPR_DEF = "_expr_def",
    CERT_DEF = "_cert_def",
    REFLECTION_DEF = "_reflection_def",
    META_TACTIC_SAT = "Meta.Tactic.sat",
}

/// `opt.get opts` for a string option (`Options.get` at `String`).
fn sat_solver_option(
    opts: &lean_types::lean::data::options::Options,
    opt: &lean_types::lean::data::options::Option<LString>,
) -> LString {
    use lean_types::lean::data::options::OptionApi as _;
    ::lean_obj::retype(crate::data::data::options::options_get(
        ::lean_obj::retype(
            crate::lean_globals::lean::data::kv_map::INST_VALUE_STRING
                .get()
                .clone(),
        ),
        opts,
        opt.name(),
        ::lean_obj::retype_ref(opt.def_value()),
    ))
}

/// `TacticContext.new.determineSolver`: the `sat.solver` option, or the `cadical` next to the
/// running binary when it exists, else `cadical` from the `PATH`.
fn determine_solver(c: &mut CoreM<'_>) -> Res<FilePath> {
    let opts = crate::env::core_m_ops::checked_options(c.ctx());
    let option = sat_solver_option(
        &opts,
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::SOLVER.get(),
    );
    if !option.as_str().is_empty() {
        return Ok(FilePath::mk(option));
    }
    let app = match lean_types::externs::init::system::io::app_path() {
        Ok(p) => p,
        Err(e) => {
            // `IO` errors lift into `CoreM` as `throwError (toString e)` at the current ref.
            let msg = crate::core::rt::message::of_text_string(
                slean_init::system::init::system::io_error::to_string(e),
            );
            return Err(lean_types::lean::exception::ExceptionApi::error(
                c.ctx().r#ref().clone(),
                msg,
            ));
        }
    };
    let parent = match slean_init::system::init::system::file_path::parent(app)
        .get()
        .cloned()
    {
        Some(p) => p,
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(FilePath::mk(LString::new(""))),
            slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                Nat::small(22),
                Nat::small(14),
                &LString::new("value is none"),
            ),
        ),
    };
    let cadical = slean_init::system::init::system::file_path::with_extension(
        slean_init::system::init::system::file_path::join(
            parent,
            FilePath::mk(LString::new("cadical")),
        ),
        slean_init::lean_globals::init::system::file_path::EXE_EXTENSION.get(),
    );
    if slean_init::system::init::system::io::path_exists(&cadical) {
        Ok(cadical)
    } else {
        Ok(FilePath::mk(LString::new("cadical")))
    }
}

/// `TacticContext.new lratPath config restrictedTypes`: fresh auxiliary names for the reflected
/// expression, the certificate and the reflection proof, and the SAT solver to run.
pub fn tactic_context_new(
    t: &mut TermM<'_>,
    lrat_path: FilePath,
    config: BVDecideConfig,
    restricted_types: lean_types::Option<LArray<Name>>,
) -> Res<TacticContext> {
    use crate::core::rt::trace::MetaStack;
    if crate::data::data::options::is_meta_restricted() {
        return crate::sym::bv_decide::external::throw_error(
            t.inner_mut().inner_mut(),
            "`bv_decide` and related tactics cannot be used because `meta.restrict` is set",
        );
    }
    let expr_def = crate::elab::term::term_elab_m::mk_aux_name(t, EXPR_DEF.get().clone())?;
    let cert_def = crate::elab::term::term_elab_m::mk_aux_name(t, CERT_DEF.get().clone())?;
    let reflection_def =
        crate::elab::term::term_elab_m::mk_aux_name(t, REFLECTION_DEF.get().clone())?;
    let solver = determine_solver(t.meta_m_mut().inner_mut())?;
    let s = solver.to_string().clone();
    crate::core::rt::trace::trace(t.meta_m_mut(), META_TACTIC_SAT.get(), move || {
        MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Using SAT solver at '",
                )),
                crate::core::rt::message::of_text_string(s),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("'")),
        )
    })?;
    Ok(TacticContext::mk(
        expr_def,
        cert_def,
        reflection_def,
        solver,
        lrat_path,
        config,
        restricted_types,
    ))
}

/// `TacticContext.new lratPath config restrictedTypes`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.TacticContext.new", boxed)]
pub fn entry_tactic_context_new(
    t: &mut TermM<'_>,
    lrat_path: FilePath,
    config: BVDecideConfig,
    restricted_types: lean_types::Option<LArray<Name>>,
) -> Res<TacticContext> {
    tactic_context_new(t, lrat_path, config, restricted_types)
}

/// `TacticContext.new.determineSolver`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.TacticContext.0.Lean.Meta.Tactic.BVDecide.TacticContext.new.determineSolver", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_determine_solver(c: &mut CoreM<'_>) -> Res<FilePath> {
    determine_solver(c)
}
