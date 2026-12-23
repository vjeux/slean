//! `Lean.Compiler.LCNF.Simp` (`src/Lean/Compiler/LCNF/Simp.lean`): the LCNF simplifier. `Decl.simp`
//! and its modules `Simp/*.lean` run on the flat arena (compiler/lcnf/arena/: spec 023 FR86). This
//! module keeps `Decl.simp`'s entry, the helpers that need no code, and what compiled code finds by symbol.

use crate::compiler::lcnf::basic::alt_code;
use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::types::entries as types;
use crate::core::rt::core_m::CoreOps as _;
use lean_obj::Nat;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{Arg, Code, CodeView, Decl, FunDecl, Purity};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::key::Key;

pub(crate) use crate::compiler::lcnf::arena::simp::NameKey;

pub(crate) mod fun_decl_info;
pub(crate) mod lean_api;
mod main;
pub use main::decl_simp;

type Res<T> = Result<T, Exception>;

/// The trace class of `parts`.
pub(crate) fn cls(parts: &[&str]) -> Name {
    crate::data::names::name(parts)
}

pub(crate) fn tracing(m: &CompilerM<'_>, c: &Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(m.inner(), c)
}

pub(crate) fn add_trace(m: &mut CompilerM<'_>, c: &Name, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::add_trace(&mut CompilerTrace(m), c, msg)
}

/// `Decl.inlineAttr?` matches `some k`.
pub(crate) fn has_inline_attr(decl: &Decl, k: InlineAttributeKind) -> bool {
    decl.inline_attr_q()
        .get()
        .is_some_and(|b| b.get() as u8 == k as u8)
}

/// `env.find? n` as a constructor.
pub(crate) fn find_ctor_val(m: &CompilerM<'_>, n: &Name) -> Option<ConstructorVal> {
    let env = m.inner().env();
    let c = crate::env::environment::find_q(env, n.clone(), false);
    match c.get()?.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    }
}

pub(crate) fn nat(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |x| x as usize)
}

/// `getConfig`'s field, from CompilerM's context.
pub(crate) fn config_options(
    m: &CompilerM<'_>,
) -> lean_types::lean::compiler::lcnf::config_options::ConfigOptions {
    m.ctx().config().clone()
}

/// `getIndInfo?`: the universe levels and parameters of `type`, an application of `ind`.
pub(crate) fn get_ind_info(
    m: &mut lean_types::monad::CoreM<'_>,
    ty: &Expr,
    ind: &Name,
) -> Res<Option<(List<lean_types::lean::level::Level>, Vec<Arg>)>> {
    let ty = crate::data::vocab::expr2::head_beta(ty.clone());
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(None);
    };
    if !decl_name.key_eq(ind) {
        return Ok(None);
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(None);
    };
    let num_params = nat(val.num_params());
    let args = crate::data::vocab::expr::get_app_args(ty.clone());
    if args.len() < num_params {
        return Ok(None);
    }
    let params = args
        .iter()
        .take(num_params)
        .map(|e| match e.view() {
            ExprView::Fvar { fvar_id } => Arg::fvar(fvar_id.clone()),
            _ if types::is_erased(e) => Arg::erased(),
            _ => Arg::r#type(e.clone()),
        })
        .collect();
    Ok(Some((us.clone(), params)))
}

/// What compiled code calls by symbol of Simp/Basic.lean.
pub mod tdo_entries {
    use super::*;

    /// `findFunDecl'? fvarId`: `findFunDecl?`, following `let _x.i := _x.j` aliases.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.findFunDecl'?", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_fun_decl_follow(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: FVarId,
    ) -> Res<lean_types::Option<FunDecl>> {
        let decl = crate::compiler::lcnf::lctx_store::follow_fun_decl(m, pu, &f);
        Ok(lean_types::Option::from_option(decl))
    }
}
