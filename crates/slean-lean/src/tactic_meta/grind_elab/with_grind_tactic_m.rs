//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/WithGrindTacticM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): a `GrindTacticM` computation run from a command
//! in a minimal context (default parameters, no goals).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::tactic_meta::grind_elab::runtime::Res;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::lean::elab::tactic::grind::basic::{Context, ContextApi, State, StateApi};
use lean_types::monad::{CommandM, GrindFamily, GrindTacticM, TermFamily};
use lean_types::prelude::*;

crate::name! {
    REGISTER_SYM_SIMP = "registerSymSimp",
}

/// `withGrindTacticM k`, `k` over the Lean values `captures` (the closures built here keep them as
/// their own fixed arguments, spec 003 FR13).
pub fn with_grind_tactic_m(
    c: &mut CommandM<'_>,
    captures: Vec<Obj>,
    k: impl Fn(&mut GrindTacticM<'_>, &[Obj]) -> Res<Obj> + Send + Sync + 'static,
) -> Res<Obj> {
    let x = Closure::from_monadic_fn_with::<TermFamily>(captures, 0, move |m, caps, _| {
        let r: Res<Obj> = (|| {
            let params = crate::grind::main_driver::exports::mk_default_params(
                m.inner_mut(),
                crate::tactic_meta::grind_elab::main_::default_config(),
            )?;
            let body = Closure::from_monadic_fn_with::<GrindFamily>(
                vec![params.clone().into_obj()],
                0,
                |g, caps, _| {
                    let r: Res<Obj> = (|| {
                        let params =
                            lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]);
                        let methods = crate::grind::action::get_methods(g)?;
                        let grind_ctx = g.inner().ctx().clone();
                        let sym_ctx = g.inner().inner().ctx().clone();
                        let grind_state = g.inner().with_state(|s| s.clone());
                        let sym_state = g.inner().inner().with_state(|s| s.clone());
                        let ctx = Context::mk(
                            lean_types::lean::elab::tactic::basic::Context::mk(
                                REGISTER_SYM_SIMP.get().clone(),
                                true,
                            ),
                            grind_ctx,
                            sym_ctx,
                            methods,
                            params.clone(),
                            false,
                        );
                        let st = State::mk(
                            sym_state,
                            grind_state,
                            List::nil(),
                            crate::tactic_meta::grind_elab::basic::empty_cache(),
                        );
                        Ok(lean_types::Prod::new(ctx, st).into_obj())
                    })();
                    r.map_err(|e| e.into_obj())
                },
            );
            let r: lean_types::Prod<Context, State> =
                ::lean_obj::retype(crate::grind::main_run::entry_grind_m_run(
                    m.inner_mut(),
                    body.into_obj(),
                    params,
                    lean_types::Option::none(),
                )?);
            let (ctx, st) = (r.fst().clone(), r.snd().clone());
            let (a, _) =
                crate::tactic_meta::grind_elab::basic::grind_tactic_m_run(m, &ctx, st, |t| {
                    k(t, caps)
                })?;
            Ok(a)
        })();
        r.map_err(|e| e.into_obj())
    });
    crate::elab::command::lift_term_elab_m(c, x.into_obj())
}

/// The export of `withGrindTacticM`: `k` is the Lean closure.
#[lean_obj::lean_export("Lean.Elab.Command.withGrindTacticM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn entry_with_grind_tactic_m(c: &mut CommandM<'_>, k: Obj) -> Res<Obj> {
    with_grind_tactic_m(c, vec![k], |t, caps| {
        Closure::cast_ref(&caps[0])
            .call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
