//! `Lean.Meta.Tactic.Refl` (Lean v4.37.0's `Lean/Meta/Tactic/Refl.lean`): `MVarId.refl`
//! (`Eq.refl`), `reflOrProve`, `heqOfEq`, `eqOfHEq` and `hrefl`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::apply::{apply, default_config};
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::expr_util::{app_fn_args, mk_app_n};
use crate::meta::meta_tactic::names;
use crate::meta::tactic_util::{check_not_assigned, get_type_prime, throw_tactic_ex};
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_RFL: LeanStatic<Name> = LeanStatic::new();
static NAME_HREFL: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ_OF_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_OF_HEQ: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ_REFL: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REFL.set(names::simple("refl"));
    NAME_RFL.set(names::simple("rfl"));
    NAME_HREFL.set(names::simple("hrefl"));
    NAME_EQ.set(names::simple("Eq"));
    NAME_EQ_REFL.set(dotted(&["Eq", "refl"]));
    NAME_HEQ_OF_EQ.set(names::simple("heq_of_eq"));
    NAME_EQ_OF_HEQ.set(names::simple("eq_of_heq"));
    NAME_HEQ_REFL.set(dotted(&["HEq", "refl"]));
}

/// `mvarId.refl check`: closes `a = b` with `Eq.refl a` (after checking `a =?= b` when
/// `check`).
pub fn refl(m: &mut MetaM<'_>, mvar_id: &MVarId, check: bool) -> MetaResult<()> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REFL.get())?;
        let target = get_type_prime(m, mvar_id)?;
        let (f, args) = app_fn_args(&target);
        let is_eq = args.len() == 3
            && matches!(f.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_EQ.get()));
        if !is_eq {
            let msg = m!("equality expected", indent_expr(&target));
            return throw_tactic_ex(m, NAME_RFL.get(), mvar_id, Some(&msg));
        }
        let lhs = m.instantiate_mvars(args[1].clone());
        let rhs = m.instantiate_mvars(args[2].clone());
        if check && !m.is_def_eq(lhs.clone(), rhs.clone())? {
            let msg = m!(
                "equality lhs",
                indent_expr(&lhs),
                "\nis not definitionally equal to rhs",
                indent_expr(&rhs)
            );
            return throw_tactic_ex(m, NAME_RFL.get(), mvar_id, Some(&msg));
        }
        let ExprView::Const { us, .. } = f.view() else {
            unreachable!("an `Eq` application");
        };
        let c = Expr::r#const(NAME_EQ_REFL.get().clone(), us.clone());
        calls::assign(m, mvar_id, mk_app_n(c, vec![args[0].clone(), lhs]));
        Ok(())
    })
}

/// `reflOrProve rfl prove`: `rfl`, with no reduction step that needs the constructor of a `String`
/// literal (`Config.stringLitToCtor`); failing that, `prove`, and when `prove` fails too, `rfl`
/// without that restriction from the state before `prove` (`prove`'s exception when it fails).
/// `rfl` must throw when it fails.
pub fn refl_or_prove(
    m: &mut MetaM<'_>,
    rfl: &mut dyn FnMut(&mut MetaM<'_>) -> MetaResult<()>,
    prove: &mut dyn FnMut(&mut MetaM<'_>) -> MetaResult<()>,
) -> MetaResult<()> {
    use crate::core::rt::trace::is_uncatchable;
    let cfg = m.config().with_string_lit_to_ctor(false);
    match crate::meta::imports::with_config(m, cfg, |m| rfl(m)) {
        Err(e) if !is_uncatchable(&e) => {}
        r => return r,
    }
    let s = m.save_state()?;
    match prove(m) {
        Err(ex) if !is_uncatchable(&ex) => {
            m.restore(&s)?;
            match rfl(m) {
                Err(e) if !is_uncatchable(&e) => Err(ex),
                r => r,
            }
        }
        r => r,
    }
}

/// `observing? (mvarId.apply (mkConst c [← mkFreshLevelMVar]))`: the new goals, or `none` (and
/// the state before) when `apply` fails.
fn observing_apply_const(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    c: &Name,
) -> MetaResult<Option<List<MVarId>>> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| {
            let u = calls::mk_fresh_level_mvar(m)?;
            let e = Expr::r#const(c.clone(), List::cons(u, List::nil()));
            apply(m, mvar_id, e, &default_config(), None).map(Some)
        },
        |m, _| {
            m.restore(&s)?;
            Ok(None)
        },
    )
}

fn single(gs: &List<MVarId>) -> Option<MVarId> {
    let mut it = gs.iter();
    match (it.next(), it.next()) {
        (Some(g), None) => Some(g.clone()),
        _ => None,
    }
}

/// `mvarId.heqOfEq`: `heq_of_eq` applied when it gives one goal, else the goal unchanged.
pub fn heq_of_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let r = observing_apply_const(m, mvar_id, NAME_HEQ_OF_EQ.get())?;
        Ok(r.as_ref()
            .and_then(single)
            .unwrap_or_else(|| mvar_id.clone()))
    })
}

/// `mvarId.eqOfHEq`: `eq_of_heq` applied when it gives one goal, else the goal unchanged.
pub fn eq_of_heq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let r = observing_apply_const(m, mvar_id, NAME_EQ_OF_HEQ.get())?;
        Ok(r.as_ref()
            .and_then(single)
            .unwrap_or_else(|| mvar_id.clone()))
    })
}

/// `mvarId.hrefl`: closes the goal with `HEq.refl` (failing unless no goal remains).
pub fn hrefl(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<()> {
    m.with_mvar_context(mvar_id, |m| {
        let r = observing_apply_const(m, mvar_id, NAME_HEQ_REFL.get())?;
        match r.as_ref().map(|gs| gs.view()) {
            Some(ListView::Nil) => Ok(()),
            _ => throw_tactic_ex(m, NAME_HREFL.get(), mvar_id, None),
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.refl", boxed)]
    pub fn refl(m: &mut MetaM<'_>, mvar_id: MVarId, check: bool) -> MetaResult<()> {
        super::refl(m, &mvar_id, check)
    }

    #[lean_obj::lean_export("Lean.Meta.reflOrProve", boxed)]
    pub fn refl_or_prove(
        m: &mut MetaM<'_>,
        rfl: lean_obj::Obj,
        prove: lean_obj::Obj,
    ) -> MetaResult<()> {
        let run = |m: &mut MetaM<'_>, k: &lean_obj::Obj| -> MetaResult<()> {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(k)
                .call(m, Vec::new())
                .map(|_| ())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        };
        super::refl_or_prove(m, &mut |m| run(m, &rfl), &mut |m| run(m, &prove))
    }

    #[lean_obj::lean_export("Lean.MVarId.heqOfEq", boxed)]
    pub fn heq_of_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::heq_of_eq(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.eqOfHEq", boxed)]
    pub fn eq_of_heq(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::eq_of_heq(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.hrefl", boxed)]
    pub fn hrefl(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<()> {
        super::hrefl(m, &mvar_id)
    }
}
