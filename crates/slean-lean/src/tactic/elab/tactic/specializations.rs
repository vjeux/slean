//! The tactic framework's specializations compiled code downstream calls (spec 016 FR53's
//! downstream targets: Mathlib's objects call them by symbol), hand-ported from the sources of the
//! declarations they specialize (spec 006 DEC-7): `MVarId.withContext` at `TermElabM` and
//! `TacticM`, and the loops of `getAltNumFields`, `evalCasesCore`, `evalInductionCore`
//! (Lean/Elab/Tactic/Induction.lean) and `mkSimpContext` (Lean/Elab/Tactic/Simp.lean).

use crate::tactic::runtime::{TacticOps as _, TacticResult};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value as _};
use lean_types::containers::ListApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::monad::{MetaM, TacticM, TermM};

/// `mvarId.withContext x` at `TermElabM` (Lean/Meta/Basic.lean: `x` in the metavariable's local
/// context and local instances; `saveAltVarsInfo`'s specialization).
#[lean_obj::lean_export(
    "Lean.MVarId.withContext._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.saveAltVarsInfo.spec_1._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn mvar_id_with_context_term(t: &mut TermM<'_>, mvar_id: Obj, x: Obj) -> TacticResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let decl = t.inner_mut().get_mvar_decl(MVarId::cast_ref(&mvar_id))?;
    let ctx = t
        .inner()
        .ctx()
        .clone()
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    t.with_inner(
        |m| m.rebind(&ctx),
        |t| {
            Closure::cast_ref(&x)
                .call(t, Vec::new())
                .map_err(Exception::from_obj)
        },
    )
}

/// `mvarId.withContext x` at `TacticM` (`evalAlt`'s specialization).
#[lean_obj::lean_export(
    "Lean.MVarId.withContext._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalAlt.spec_3._redArg",
    via = "Lean.Elab.Tactic.TacticM",
    boxed
)]
pub fn mvar_id_with_context_tactic(t: &mut TacticM<'_>, mvar_id: Obj, x: Obj) -> TacticResult<Obj> {
    t.with_mvar_context_tactic(MVarId::cast_ref(&mvar_id), |t| {
        Closure::cast_ref(&x)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `for altInfo in elimInfo.altsInfo do if altInfo.name == altName then return altInfo.numFields`
/// (`getAltNumFields`), its loop from `i` to `stop`: the do block's state `⟨some numFields, ()⟩`
/// at the first alternative named `altName`, else `⟨none, ()⟩` after each (`b` when nothing is
/// left); an `EIO` result.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.getAltNumFields.spec_0._redArg",
    world,
    boxed
)]
pub fn get_alt_num_fields_loop(alt_name: &Obj, alts: &Obj, stop: usize, i: usize, b: Obj) -> Obj {
    let name = Name::cast_ref(alt_name);
    let alts = LArray::<Obj>::cast_ref(alts);
    let mut b = b;
    for j in i..stop {
        let info = alts
            .get(j)
            .expect("an alternative")
            .ctor()
            .expect("an ElimAltInfo");
        if lean_types::derive::BEq::beq(Name::cast_ref(info.field(0)), name) {
            let found = Obj::new_ctor(1, [info.field(2).clone()], 0).finish();
            return lean_obj::closure::est_out(Ok(
                Obj::new_ctor(0, [found, Obj::boxed(0)], 0).finish()
            ));
        }
        b = Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish();
    }
    lean_obj::closure::est_out(Ok(b))
}

/// `elimInfo.targetsPos.mapM fun i => instantiateMVars elimArgs[i]!` (`evalCasesCore`), from
/// index `i` to `stop` of `positions`: each position's argument (`default` and Lean's panic past
/// the end), its metavariables instantiated.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCasesCore.spec_1",
    via = "Lean.Elab.Tactic.TacticM",
    boxed
)]
pub fn eval_cases_core_targets(
    t: &mut TacticM<'_>,
    elim_args: &Obj,
    stop: usize,
    i: usize,
    positions: Obj,
) -> TacticResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    let elim_args = LArray::<Expr>::cast_ref(elim_args);
    let mut out = LArray::<Obj>::from_obj(positions);
    for j in i..stop {
        let p = lean_obj::Nat::cast_ref(out.get(j).expect("a position")).clone();
        let e = match p.to_u64().and_then(|k| elim_args.get(k as usize)) {
            Some(e) => e.clone(),
            None => Expr::from_obj(lean_obj::lean_h::panic_fn_borrowed(
                &crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .clone()
                    .into_obj(),
                lean_obj::LString::new("Error: index out of bounds"),
            )),
        };
        let e = t.inner_mut().inner_mut().instantiate_mvars(e);
        out.make_mut().set(j, e.into_obj());
    }
    Ok(out.into_obj())
}

/// `targets.map (·.fvarId!)` (`evalInductionCore`), from index `i` to `stop`: each target's free
/// variable (`Expr.fvarId!`, its panic for another expression).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInductionCore.spec_0",
    boxed
)]
pub fn eval_induction_core_fvar_ids(stop: usize, i: usize, targets: Obj) -> Obj {
    let mut out = LArray::<Obj>::from_obj(targets);
    for j in i..stop {
        let e = Expr::cast_ref(out.get(j).expect("a target")).clone();
        let id = crate::data::vocab::expr::fvar_id_bang(&e);
        out.make_mut().set(j, id.into_obj());
    }
    out.into_obj()
}

/// `simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)` (`mkSimpContext`): each
/// declaration of `names` added to the theorems (`SimpTheorems.addConst`, with `post`, not `inv`,
/// at the default priority 1000), in `MetaM`.
#[lean_obj::lean_export(
    "List.foldlM._at_.Lean.Elab.Tactic.mkSimpContext.spec_2._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn mk_simp_context_add_builtins(
    m: &mut MetaM<'_>,
    post: u8,
    init: Obj,
    names: Obj,
) -> TacticResult<Obj> {
    let mut s = lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems::from_obj(init);
    for n in lean_types::List::<Name>::cast_ref(&names).iter() {
        s = crate::simp::simp_theorems::add_const(
            m,
            s,
            n,
            post != 0,
            false,
            lean_obj::Nat::small(1000),
        )?;
    }
    Ok(s.into_obj())
}
