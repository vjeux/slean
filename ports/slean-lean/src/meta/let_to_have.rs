//! `letToHave` (`src/Lean/Meta/LetToHave.lean`) on Lean's terms, for the elaborator, the ports and compiled code that
//! calls it by name: slean's one `letToHave` is `slean_meta_arena::let_to_have`.

#![forbid(unsafe_code)]

use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::form::MetaObjects;
use crate::meta::imports::MetaResult;
use lean_types::init::meta_types::TransparencyMode;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_meta_arena::let_to_have as shared;

names! {
    C_LET_TO_HAVE = "Meta.letToHave";
}

/// `LetToHave.main e`'s answer, and its trace node's message.
fn transformed(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<(Expr, MessageData)> {
    if !shared::has_dep_let(&Objects::new(&mut Kept::default()), Term(e)) {
        return Ok((e.clone(), m!("no `let` expressions")));
    }
    crate::meta::closure::with_tracking_zeta_delta(m, |m| {
        m.with_transparency(TransparencyMode::All, |m| {
            crate::meta::infer_type::with_infer_type_config(m, |m| {
                let mut kept = Kept::default();
                let (r, count) = shared::let_to_have(&mut MetaObjects::new(&mut kept, m), Term(e))?;
                if is_tracing_enabled_for(m.inner(), C_LET_TO_HAVE.get()) {
                    let result = match count {
                        0 => m!("result: (no change)"),
                        _ => m!("result:", indent_expr(r.0)),
                    };
                    add_trace(m, C_LET_TO_HAVE.get(), result)?;
                }
                let msg = m!(
                    "transformed ",
                    count.to_string(),
                    " `let` expressions into `have` expressions"
                );
                Ok((r.0.clone(), msg))
            })
        })
    })
}

/// `letToHave e`, outside the profiler's node
fn run(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let e = m.instantiate_mvars(e);
    let msg = |_: &mut MetaM<'_>, r: &MetaResult<(Expr, MessageData)>| match r {
        Ok((_, msg)) => Ok(msg.clone()),
        Err(ex) => Ok(crate::core::rt::imports::exception_to_message_data(
            ex.clone(),
        )),
    };
    crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
        let cls = C_LET_TO_HAVE.get();
        let main = |m: &mut MetaM<'_>| transformed(m, &e);
        let (e, _) = with_trace_node(m, cls, default_trace_result, msg, main, true, "")?;
        Ok(e)
    })
}

/// `letToHave e`
#[lean_obj::lean_export("Lean.Meta.letToHave", boxed)]
pub fn let_to_have(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    let opts = m.inner().options().clone();
    if !crate::meta::imports::get_profiler(&opts) {
        return run(m, e);
    }
    let what = "let-to-have transformation";
    let timed = move |m: &mut MetaM<'_>| run(m, e.clone()).map(Some);
    let r = crate::meta::imports::profileit_meta(m, what, &opts, Name::anonymous(), timed)?;
    Ok(r.expect("profileitM: the action's result"))
}
