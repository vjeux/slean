//! Generic `MetaM` functions at the instances Lean's specialization cache hands to compiled code
//! downstream (spec 016's downstream targets: Mathlib's objects call these specializations by
//! symbol), hand-ported from their generic declarations' sources (spec 006 DEC-7): each runs the
//! Rust port of the generic function in `MetaM`. Those whose specialization dropped the context it
//! does not read (`_redArg`) take the references they keep and return the `EIO` result.

use crate::meta::basic::MetaOps as _;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;

/// `throwError msg` in `MetaM` (Lean/Exception.lean): the message given its full context, at the
/// current reference.
pub fn throw_error(m: &mut MetaM<'_>, msg: Obj) -> MetaResult<Obj> {
    crate::meta::synth_instance::throw_error(m, MessageData::from_obj(msg))
}

/// `forallTelescopeReducing type k whnfType cleanupAnnotations` in `MetaM` (Lean/Meta/Basic.lean):
/// `k` (a `MetaM` closure) on the telescope's free variables and body.
pub fn forall_telescope_reducing(
    m: &mut MetaM<'_>,
    ty: Obj,
    k: Obj,
    whnf_type: u8,
    cleanup: u8,
) -> MetaResult<Obj> {
    m.forall_telescope_reducing(
        Expr::from_obj(ty),
        cleanup != 0,
        whnf_type != 0,
        |m, xs, body| {
            Closure::from_obj(k)
                .into_call(
                    m,
                    vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
                )
                .map_err(Exception::from_obj)
        },
    )
}

/// `withNewMCtxDepth k allowLevelAssignments` in `MetaM` (Lean/Meta/Basic.lean): `k` (a `MetaM`
/// action) one metavariable depth deeper.
pub fn with_new_mctx_depth(
    m: &mut MetaM<'_>,
    k: Obj,
    allow_level_assignments: u8,
) -> MetaResult<Obj> {
    m.with_new_mctx_depth(allow_level_assignments != 0, |m| {
        Closure::from_obj(k)
            .into_call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}
