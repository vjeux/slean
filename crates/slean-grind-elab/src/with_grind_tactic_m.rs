//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/WithGrindTacticM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): a `GrindTacticM` computation run from a command
//! in a minimal context (default parameters, no goals).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::Res;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::lean::elab::tactic::grind::basic::{Context, ContextApi, State, StateApi};
use lean_types::monad::{CommandM, GrindFamily, GrindTacticM, TermFamily};
use lean_types::prelude::*;

slean_sym::name! {
    REGISTER_SYM_SIMP = "registerSymSimp",
}

/// `withGrindTacticM k`.
pub fn with_grind_tactic_m(
    c: &mut CommandM<'_>,
    k: impl Fn(&mut GrindTacticM<'_>) -> Res<Obj> + 'static,
) -> Res<Obj> {
    let k = std::rc::Rc::new(k);
    let x = Closure::from_monadic_fn::<TermFamily>(0, move |m, _| {
        let k = k.clone();
        let r: Res<Obj> = (|| {
            let params = lean_calls::lean::meta::tactic::grind::main::mk_default_params(
                m.inner_mut(),
                crate::main_::default_config(),
            )?;
            let params2 = params.clone();
            let body = Closure::from_monadic_fn::<GrindFamily>(0, move |g, _| {
                let r: Res<Obj> = (|| {
                    let methods = lean_calls::lean::meta::tactic::grind::types::get_methods(g)?;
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
                        params2.clone(),
                        false,
                    );
                    let st = State::mk(
                        sym_state,
                        grind_state,
                        List::nil(),
                        crate::basic::empty_cache(),
                    );
                    Ok(lean_types::Prod::new(ctx, st).into_obj())
                })();
                r.map_err(|e| e.into_obj())
            });
            let r: lean_types::Prod<Context, State> =
                lean_calls::lean::meta::tactic::grind::main::run(
                    m.inner_mut(),
                    body.into_obj(),
                    params,
                    lean_types::Option::none(),
                )?;
            let (ctx, st) = (r.fst().clone(), r.snd().clone());
            let (a, _) = crate::basic::grind_tactic_m_run(m, &ctx, st, |t| k(t))?;
            Ok(a)
        })();
        r.map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::command::lift_term_elab_m::<Obj>(c, x.into_obj())
}

/// The export of `withGrindTacticM`: `k` is the Lean closure.
pub fn entry_with_grind_tactic_m(c: &mut CommandM<'_>, k: Obj) -> Res<Obj> {
    let k = Closure::from_obj(k);
    with_grind_tactic_m(c, move |t| {
        k.call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
