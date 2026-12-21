//! Port of Lean v4.38.0-rc2's `Lean.Elab.Deriving.Meta.Hashable`
//! (`src/Lean/Elab/Deriving/Meta/Hashable.lean`, Copyright Robin Arnez, Apache 2.0): the
//! `Hashable` deriving handler, on the `Lean.Meta.Deriving` framework (`meta_util`).

use super::meta_util::{DCtx, DState};
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstructorVal, ConstructorValApi as _, InductiveVal, InductiveValApi as _,
};
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, TermM};
use lean_types::prelude::*;

/// `toExpr (n : UInt64)`.
fn uint64_expr(n: u64) -> Expr {
    Expr::from_obj(crate::data::vocab::to_expr::insts::lambdas::uint64_lam_0(n))
}

/// `deriveHashable`'s constructor alternative: the constructor's index (when there are several)
/// mixed with the hashes of its fields that are not proofs.
fn hash_ctor(
    t: &mut TermM<'_>,
    d: &DCtx,
    s: &mut DState,
    ival: &InductiveVal,
    cval: &ConstructorVal,
    fields: &[Expr],
    _ctor_app: &Expr,
) -> MetaResult<Expr> {
    let mut hash: Option<Expr> = None;
    if ival.ctors().len() != 1 {
        hash = Some(uint64_expr(cval.cidx().to_u64().unwrap_or(0)));
    }
    for field in fields {
        let m = t.inner_mut();
        let ty = m.infer_type(field.clone())?;
        let u = crate::meta::infer_type::get_level(m, &ty)?;
        if crate::data::vocab::level::is_always_zero(&u) {
            continue;
        }
        let us = List::from_vec(vec![u]);
        let inst = super::meta_util::synth_instance_deriving(
            m,
            d,
            s,
            Expr::app(
                Expr::r#const(super::dotted(&["Hashable"]), us.clone()),
                ty.clone(),
            ),
        )?;
        let field_hash = [ty, inst, field.clone()].into_iter().fold(
            Expr::r#const(super::dotted(&["Hashable", "hash"]), us),
            Expr::app,
        );
        hash = Some(match hash {
            Some(h) => [h, field_hash].into_iter().fold(
                Expr::r#const(super::dotted(&["mixHash"]), List::nil()),
                Expr::app,
            ),
            None => field_hash,
        });
    }
    Ok(hash.unwrap_or_else(|| uint64_expr(0)))
}

/// `deriveHashable`'s mutual block.
fn per_mutual_block(t: &mut TermM<'_>, d: &DCtx, s: &mut DState) -> MetaResult<bool> {
    super::meta_util::derive_transformation_inst_per_constructor(t, d, s, Box::new(hash_ctor))
}

/// `deriveHashable declNames`.
#[lean_obj::lean_export("Lean.Meta.Deriving.deriveHashable", boxed)]
pub fn derive_hashable(c: &mut CommandM<'_>, decl_names: &LArray<Name>) -> MetaResult<bool> {
    crate::tactic::init_ports();
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    super::meta_util::mk_inductive_deriving_handler(
        c,
        &super::dotted(&["Hashable"]),
        per_mutual_block,
        &names,
    )
}
