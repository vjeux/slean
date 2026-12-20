//! `Lean.Meta.Tactic.UnifyEq` (`Lean/Meta/Tactic/UnifyEq.lean`): `unifyEq?`, one step of solving
//! the equations `cases` and `induction` introduce (substitution, `injection`, offsets, or a
//! reduction).

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::injection::injection_core;
use crate::meta::meta_tactic::names;
use crate::meta::meta_tactic::subst::subst_core_q;
use crate::meta::meta_tactic::{assert, clear};
use crate::meta::tactic_util::{
    get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, throw_error,
};
use lean_obj::{LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::injection::InjectionResultCoreView;
use lean_types::lean::meta::tactic::unify_eq::{UnifyEqResult, UnifyEqResultApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static ELIM_OFFSET: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    ELIM_OFFSET.set(
        ["Nat", "Internal", "elimOffset"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

fn decl_parts(d: &LocalDecl) -> (FVarId, Name, Expr, Nat) {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id,
            user_name,
            r#type,
            ..
        }
        | LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            r#type,
            ..
        } => (
            fvar_id.clone(),
            user_name.clone(),
            r#type.clone(),
            index.clone(),
        ),
        _ => unreachable!(),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `heqToEq' mvarId eqDecl`: the `HEq` hypothesis replaced by an `Eq` one.
fn heq_to_eq_prime(m: &mut MetaM<'_>, mvar_id: &MVarId, eq_decl: &LocalDecl) -> MetaResult<MVarId> {
    let (fvar_id, user_name, _, _) = decl_parts(eq_decl);
    let prf = calls::mk_eq_of_heq(m, Expr::fvar(fvar_id.clone()))?;
    let ty = m.infer_type(prf.clone())?;
    let a_eq_b = m.whnf(ty)?;
    let g = assert::assert(m, mvar_id, user_name, a_eq_b, prf)?;
    clear::clear(m, &g, &fvar_id)
}

/// `toOffset? e`: `(0, k)` for a numeral `k`, else `isOffset? e`.
fn to_offset_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Option<(Expr, Nat)>> {
    if let Some(k) = crate::meta::offset::exports::eval_nat(m, e.clone())?.get() {
        return Ok(Some((
            crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
            k.clone(),
        )));
    }
    Ok(crate::meta::offset::exports::is_offset_q(m, e)?
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone())))
}

fn result(mvar_id: MVarId, subst: FVarSubst, num_new_eqs: usize) -> UnifyEqResult {
    UnifyEqResult::mk(mvar_id, subst, Nat::small(num_new_eqs))
}

/// `unifyEq? mvarId eqFVarId subst acyclic caseName?`: one step on the equation `eqFVarId`.
/// `none` means the goal was closed (distinct constructors, or `acyclic`).
pub fn unify_eq_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    eq_fvar_id: &FVarId,
    subst: FVarSubst,
    acyclic: &mut dyn FnMut(&mut MetaM<'_>, &MVarId, Expr) -> MetaResult<bool>,
    case_name: Option<&Name>,
) -> MetaResult<Option<UnifyEqResult>> {
    m.with_mvar_context(mvar_id, |m| {
        let eq_decl = m.get_fvar_decl(eq_fvar_id)?;
        let (_, user_name, eq_type, _) = decl_parts(&eq_decl);
        if calls::expr_heq_q(&eq_type).is_some() {
            let g = heq_to_eq_prime(m, mvar_id, &eq_decl)?;
            return Ok(Some(result(g, subst, 1)));
        }
        let Some((_, a, b)) = calls::expr_eq_q(&eq_type) else {
            let msg = m!("Expected an equality, but found", indent_expr(&eq_type));
            return throw_error(m, msg);
        };
        let fail = |m: &mut MetaM<'_>| -> MetaResult<Option<UnifyEqResult>> {
            let msg = m!(
                "Dependent elimination failed: Failed to solve equation",
                indent_expr(&eq_type)
            );
            throw_error(m, msg)
        };
        // `substEq symm`: substitution (skipping `x = x`), else a definitional equation is
        // dropped, else `acyclic`.
        let mut subst_eq = |m: &mut MetaM<'_>, symm: bool| -> MetaResult<Option<UnifyEqResult>> {
            if let Some((s, g)) =
                subst_core_q(m, mvar_id, eq_fvar_id, symm, subst.clone(), true, true)?
            {
                return Ok(Some(result(g, s, 0)));
            }
            if m.is_def_eq(a.clone(), b.clone())? {
                let g = clear::clear(m, mvar_id, eq_fvar_id)?;
                return Ok(Some(result(g, subst.clone(), 0)));
            }
            if acyclic(m, mvar_id, Expr::fvar(eq_fvar_id.clone()))? {
                return Ok(None);
            }
            fail(m)
        };
        let a2 = m.instantiate_mvars(a.clone());
        let b2 = m.instantiate_mvars(b.clone());
        match (a2.view(), b2.view()) {
            (ExprView::Fvar { fvar_id: fa }, ExprView::Fvar { fvar_id: fb }) => {
                let (_, _, _, ia) = decl_parts(&m.get_fvar_decl(fa)?);
                let (_, _, _, ib) = decl_parts(&m.get_fvar_decl(fb)?);
                return subst_eq(m, ia < ib);
            }
            (ExprView::Fvar { .. }, _) => return subst_eq(m, false),
            (_, ExprView::Fvar { .. }) => return subst_eq(m, true),
            _ => {}
        }
        if m.is_def_eq(a2.clone(), b2.clone())? {
            let g = clear::clear(m, mvar_id, eq_fvar_id)?;
            return Ok(Some(result(g, subst, 0)));
        }
        // `injection a b`: v4.38 `mkLitNeProof?` for distinct `String` / `ByteArray` literals.
        if let Some(hne) = mk_lit_ne_proof_q(m, &a2, &b2)? {
            let target = get_type(m, mvar_id)?;
            let absurd = crate::meta::app_builder::exports::mk_absurd(
                m,
                target,
                Expr::fvar(eq_fvar_id.clone()),
                hne,
            )?;
            calls::assign(m, mvar_id, absurd);
            return Ok(None);
        }
        if let Some(g) = injection_offset_q(m, mvar_id, eq_fvar_id, &a2, &b2)? {
            return Ok(Some(result(g, subst, 1)));
        }
        if crate::meta::dec_level::exports::is_constructor_app(m, a2.clone())?
            && crate::meta::dec_level::exports::is_constructor_app(m, b2.clone())?
        {
            let r = injection_core(m, mvar_id, eq_fvar_id)?;
            return match r.view() {
                InjectionResultCoreView::Solved => Ok(None),
                InjectionResultCoreView::Subgoal {
                    mvar_id,
                    num_new_eqs,
                } => Ok(Some(UnifyEqResult::mk(
                    mvar_id.clone(),
                    subst,
                    num_new_eqs.clone(),
                ))),
                _ => unreachable!(),
            };
        }
        let a3 = m.whnf(a2.clone())?;
        let b3 = m.whnf(b2.clone())?;
        if !calls::expr_eqv(&a3, &a2) || !calls::expr_eqv(&b3, &b2) {
            let prf = Expr::fvar(eq_fvar_id.clone());
            let a_eq_b = calls::mk_eq(m, a3, b3)?;
            let g = assert::assert(m, mvar_id, user_name, a_eq_b, prf)?;
            let g = clear::clear(m, &g, eq_fvar_id)?;
            return Ok(Some(result(g, subst, 1)));
        }
        match case_name {
            None => fail(m),
            Some(c) => {
                let msg = m!(
                    "Dependent elimination failed: Failed to solve equation",
                    indent_expr(&eq_type),
                    "\nat case `",
                    calls::of_const_name(c),
                    "`"
                );
                throw_error(m, msg)
            }
        }
    })
}

/// `mkLitNeProof? a b` (v4.38): proves `a ≠ b` directly for distinct `String` or `ByteArray` literals.
fn mk_lit_ne_proof_q(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<Expr>> {
    use lean_types::lean::expr::LiteralView;
    if let (ExprView::Lit { a0: la }, ExprView::Lit { a0: lb }) = (a.view(), b.view()) {
        match (la.view(), lb.view()) {
            (LiteralView::StrVal { val: s1 }, LiteralView::StrVal { val: s2 }) => {
                if s1.as_str() == s2.as_str() {
                    return Ok(None);
                }
                let thm = crate::core::rt::names::name(&[
                    "String",
                    "Internal",
                    "ne_of_toByteArray_getAsNat!_beq_false",
                ]);
                if !crate::env::environment::contains(m.env(), thm, true) {
                    return Ok(None);
                }
                let p = crate::meta::string_lit_proof::mk_string_lit_ne_proof(
                    m,
                    s1.as_str(),
                    s2.as_str(),
                )?;
                return Ok(Some(p));
            }
            (LiteralView::ByteArrayVal { val: b1 }, LiteralView::ByteArrayVal { val: b2 }) => {
                use lean_obj::Value as _;
                let s1 = lean_obj::LByteArray::cast_ref(b1.obj()).as_slice();
                let s2 = lean_obj::LByteArray::cast_ref(b2.obj()).as_slice();
                if s1 == s2 {
                    return Ok(None);
                }
                let thm = crate::core::rt::names::name(&[
                    "ByteArray",
                    "Internal",
                    "ne_of_getAsNat!_beq_false",
                ]);
                if !crate::env::environment::contains(m.env(), thm, true) {
                    return Ok(None);
                }
                let p = crate::meta::string_lit_proof::mk_byte_array_lit_ne_proof(
                    b1.clone(),
                    b2.clone(),
                );
                return Ok(Some(p));
            }
            _ => {}
        }
    }
    Ok(None)
}

/// `injectionOffset? a b`: `x + ka = y + kb` (or numerals) reduced by `Nat.Internal.elimOffset`.
fn injection_offset_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    eq_fvar_id: &FVarId,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<MVarId>> {
    let env = m.env();
    if !crate::env::environment::contains(env, ELIM_OFFSET.get().clone(), true) {
        return Ok(None);
    }
    let Some((xa, ka)) = to_offset_q(m, a.clone())? else {
        return Ok(None);
    };
    let Some((xb, kb)) = to_offset_q(m, b.clone())? else {
        return Ok(None);
    };
    if ka.is_zero() || kb.is_zero() {
        return Ok(None);
    }
    let (x, y, k) = if ka < kb {
        let d = crate::data::vocab::expr::mk_nat_lit(nat_sub(&kb, &ka));
        (xa, calls::mk_add(m, xb, d)?, ka)
    } else if ka == kb {
        (xa, xb, ka)
    } else {
        let d = crate::data::vocab::expr::mk_nat_lit(nat_sub(&ka, &kb));
        (calls::mk_add(m, xa, d)?, xb, kb)
    };
    let target = get_type(m, mvar_id)?;
    let u = calls::get_level(m, target.clone())?;
    let eq = calls::mk_eq(m, x.clone(), y.clone())?;
    let new_target = crate::env::core_m_ops::mk_arrow(m.inner_mut(), eq, target.clone())?;
    let tag = get_tag(m, mvar_id)?;
    let new_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, new_target, tag)?;
    let c = Expr::r#const(ELIM_OFFSET.get().clone(), List::cons(u, List::nil()));
    let val = crate::meta::meta_tactic::expr_util::mk_app_n(
        c,
        vec![
            target,
            x,
            y,
            crate::data::vocab::expr::mk_nat_lit(k),
            Expr::fvar(eq_fvar_id.clone()),
            new_mvar.clone(),
        ],
    );
    calls::assign(m, mvar_id, val);
    let g = clear::try_clear(m, &mvar_id_of(&new_mvar), eq_fvar_id)?;
    Ok(Some(g))
}

fn nat_sub(a: &Nat, b: &Nat) -> Nat {
    a.sub(b)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Meta.unifyEq?", boxed)]
    pub fn unify_eq_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        eq_fvar_id: FVarId,
        subst: FVarSubst,
        acyclic: Obj,
        case_name: LOption<Name>,
        _use_new_eq: bool,
    ) -> MetaResult<LOption<UnifyEqResult>> {
        let acyclic = Closure::from_obj(acyclic);
        let mut ac = |m: &mut MetaM<'_>, g: &MVarId, h: Expr| -> MetaResult<bool> {
            let r = acyclic
                .call(m, vec![g.clone().into_obj(), h.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(r.unbox() == Some(1))
        };
        let r = super::unify_eq_q(m, &mvar_id, &eq_fvar_id, subst, &mut ac, case_name.get())?;
        Ok(match r {
            Some(v) => LOption::some(v),
            None => LOption::none(),
        })
    }
}
