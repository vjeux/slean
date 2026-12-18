//! `Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr` (`Lean/Elab/Tactic/Do/Internal/VCGen/FrameProcAttr.lean`): the
//! `@[frameproc]` attribute's declaration handling.
//!
//! Stays compiled: the extension and attribute registrations (`builtin_initialize`, startup) and
//! the monad-generic `getFrameProcs`.

use crate::tactic_do_name;
use lean_obj::LString;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi as IoErrorApi};
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc;
use lean_types::lean::environment::{Context as ImportContext, ContextApi as ImportContextApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

tactic_do_name! {
    FRAME_PROC_TYPE = "Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc",
    FRAMEPROC_ATTR = "frameproc",
}

type IoResult<T> = Result<T, IoError>;

/// `getFrameProcFromDeclImpl declName` (ImportM): the compiled `FrameProc` value of a
/// `@[frameproc]` declaration, through `evalConst`.
pub fn get_frame_proc_from_decl_impl(decl_name: &Name, ctx: &ImportContext) -> IoResult<FrameProc> {
    let env = ctx.env().clone();
    let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
    let Some(info) = info.get().cloned() else {
        let s = slean_init::core_data::init::data::to_string::name::name_to_string(
            decl_name.clone(),
            true,
        );
        return Err(IoError::user_error(LString::new(&format!(
            "unknown constant '{}'",
            s.as_str()
        ))));
    };
    if !crate::data::vocab::expr::is_const_of(
        &crate::data::vocab::declaration::ci_type(&info),
        FRAME_PROC_TYPE.get(),
    ) {
        let s = slean_init::core_data::init::data::to_string::name::name_to_string(
            decl_name.clone(),
            true,
        );
        return Err(IoError::user_error(LString::new(&format!(
            "`{}` is not a `FrameProc`",
            s.as_str()
        ))));
    }
    // `IO.ofExcept (ctx.env.evalConst FrameProc ctx.opts declName)`.
    use lean_types::init::prelude::ExceptView;
    let r: lean_types::init::prelude::Except<lean_obj::LString, FrameProc> = lean_obj::retype(
        crate::env::environment::eval_const(&env, ctx.opts(), decl_name, true),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(IoError::user_error(a0.clone())),
        _ => unreachable!(),
    }
}

/// `toFrameProcEntry declName`: the extension's entry for a declaration.
pub fn to_frame_proc_entry(
    decl_name: &Name,
    ctx: &ImportContext,
) -> IoResult<Prod<Name, FrameProc>> {
    use lean_types::ProdApi;
    Ok(Prod::new(
        decl_name.clone(),
        get_frame_proc_from_decl_impl(decl_name, ctx)?,
    ))
}

/// `addFrameProcAttr declName kind` (AttrM): the declaration's `FrameProc` added to the extension
/// (an IO error of the ImportM step thrown as the error message at the current reference).
pub fn add_frame_proc_attr(
    m: &mut CoreM<'_>,
    decl_name: &Name,
    kind: AttributeKind,
) -> Result<(), Exception> {
    use lean_types::lean::core_m::{
        ColdApi, ContextApi as CoreContextApi, StateApi as CoreStateApi,
    };
    crate::env::attributes::ensure_attr_decl_is_meta(
        m,
        FRAMEPROC_ATTR.get().clone(),
        decl_name.clone(),
        lean_types::lean::attributes::AttributeKind::from_repr(kind as u8),
    )?;
    let env = m.with_state(|s| s.env().clone());
    let core_ctx = m.ctx().clone();
    let ictx = ImportContext::mk(
        env,
        crate::core::rt::compat::core_ctx_checked_options(&core_ctx),
    );
    let fp = match get_frame_proc_from_decl_impl(decl_name, &ictx) {
        Ok(fp) => fp,
        Err(e) => {
            let s = slean_init::system::init::system::io_error::to_string(e);
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(s),
            );
            return Err(Exception::error(core_ctx.r#ref().clone(), msg));
        }
    };
    // `frameProcExt.add (declName, fp) kind`: `modifyEnv (·.addCore …)` at the current namespace.
    let ns = core_ctx.to_cold().curr_namespace().clone();
    let ext = crate::lean_globals::lean::elab::tactic::r#do::internal::vc_gen::frame_proc_attr::FRAME_PROC_EXT
        .get()
        .clone();
    let entry = Prod::new(decl_name.clone(), fp);
    crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
        crate::env::scoped_env_extension::add_core(
            env,
            ::lean_obj::retype(ext),
            ::lean_obj::retype(entry),
            lean_types::lean::attributes::AttributeKind::from_repr(kind as u8),
            ns,
        )
    });
    Ok(())
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.getFrameProcFromDeclImpl",
        io,
        boxed
    )]
    pub fn get_frame_proc_from_decl_impl(
        decl_name: Name,
        ctx: &ImportContext,
    ) -> IoResult<FrameProc> {
        crate::tactic_do::util::init();
        super::get_frame_proc_from_decl_impl(&decl_name, ctx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.toFrameProcEntry", io, boxed)]
    pub fn to_frame_proc_entry(
        decl_name: Name,
        ctx: &ImportContext,
    ) -> IoResult<Prod<Name, FrameProc>> {
        crate::tactic_do::util::init();
        super::to_frame_proc_entry(&decl_name, ctx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.addFrameProcAttr", boxed, repr(x1 = u8))]
    pub fn add_frame_proc_attr(
        m: &mut CoreM<'_>,
        decl_name: Name,
        kind: AttributeKind,
    ) -> Result<(), Exception> {
        crate::tactic_do::util::init();
        super::add_frame_proc_attr(m, &decl_name, kind)
    }
}
