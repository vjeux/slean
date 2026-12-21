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

/// `unifyEqInvertingBijections? mvarId eqDecl subst α a b` (Lean v4.38 `UnifyEq.lean`):
/// replace `b x = t` (or `t = b x`) where `b` is a chain of one-field structure constructors and
/// projections with `x = b⁻¹ t` so the next `unifyEq?` step can substitute `x`.
fn unify_eq_inverting_bijections_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    eq_fvar_id: &FVarId,
    user_name: &Name,
    subst: &FVarSubst,
    alpha: &Expr,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<UnifyEqResult>> {
    use lean_types::lean::local_context::LocalDeclView;
    use lean_types::lean::meta::tactic::one_field_structure::{
        BijectionApi as _, BijectionWrappedFVarApi as _,
    };
    let go =
        |m: &mut MetaM<'_>, bx: &Expr, t: &Expr, symm: bool| -> MetaResult<Option<UnifyEqResult>> {
            let Some(wrapped) = crate::meta::one_field_structure::bijection_wrapped_fvar_q(
                m,
                bx.clone(),
                List::nil(),
            )?
            .get()
            .cloned() else {
                return Ok(None);
            };
            let x = wrapped.fvar_id().clone();
            let x_decl = m.get_fvar_decl(&x)?;
            let (is_let, is_impl) = match x_decl.view() {
                LocalDeclView::Cdecl { kind, .. } => (
                    false,
                    kind == lean_types::lean::local_context::LocalDeclKind::ImplDetail,
                ),
                LocalDeclView::Ldecl { kind, .. } => (
                    true,
                    kind == lean_types::lean::local_context::LocalDeclKind::ImplDetail,
                ),
                _ => (false, false),
            };
            if is_let || is_impl {
                return Ok(None);
            }
            let fwd = crate::meta::meta_tactic::calls::collect_forward_deps(
                m,
                &[Expr::fvar(x.clone())],
                false,
            )?;
            let mut deps: Vec<FVarId> = vec![x.clone()];
            for d in &fwd {
                if let ExprView::Fvar { fvar_id } = d.view() {
                    deps.push(fvar_id.clone());
                }
            }
            let deps_contains = |id: &FVarId| deps.iter().any(|d| d.name() == id.name());
            let bs: Vec<_> = wrapped.bijections_inside_out().iter().cloned().collect();
            if crate::meta::depends_on::find_expr_depends_on(m, t, &deps_contains) {
                return Ok(None);
            }
            for bij in &bs {
                for p in bij.params().iter() {
                    if crate::meta::depends_on::find_expr_depends_on(m, p, &deps_contains) {
                        return Ok(None);
                    }
                }
            }
            let inv = |m: &mut MetaM<'_>, mut e: Expr| -> MetaResult<Expr> {
                for bij in bs.iter().rev() {
                    let bi = crate::meta::one_field_structure::bijection_inv(bij.clone());
                    e = crate::meta::one_field_structure::bijection_mk_app_and_simplify(m, bi, e)?;
                }
                Ok(e)
            };
            let mut prf = Expr::fvar(eq_fvar_id.clone());
            if symm {
                prf = calls::mk_eq_symm(m, prf)?;
            }
            let fn_lam = m.with_local_decl(
                crate::core::rt::names::name(&["z"]),
                lean_types::lean::expr::BinderInfo::Default,
                alpha.clone(),
                |m, z| {
                    let body = inv(m, z.clone())?;
                    calls::mk_lambda_fvars(m, &[z], body)
                },
            )?;
            let prf = crate::meta::app_builder::mk_congr_arg(m, fn_lam, prf)?;
            let inv_t = inv(m, t.clone())?;
            let new_ty = calls::mk_eq(m, Expr::fvar(x), inv_t)?;
            let g = assert::assert(m, mvar_id, user_name.clone(), new_ty, prf)?;
            let g = clear::clear(m, &g, eq_fvar_id)?;
            Ok(Some(result(g, subst.clone(), 1)))
        };
    if let Some(r) = go(m, a, b, false)? {
        return Ok(Some(r));
    }
    go(m, b, a, true)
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
    unify_eq_q_with(m, mvar_id, eq_fvar_id, subst, acyclic, case_name, false)
}

/// `unifyEq?` with Lean v4.38 `invertBijections` parameter.
pub fn unify_eq_q_with(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    eq_fvar_id: &FVarId,
    subst: FVarSubst,
    acyclic: &mut dyn FnMut(&mut MetaM<'_>, &MVarId, Expr) -> MetaResult<bool>,
    case_name: Option<&Name>,
    invert_bijections: bool,
) -> MetaResult<Option<UnifyEqResult>> {
    m.with_mvar_context(mvar_id, |m| {
        let eq_decl = m.get_fvar_decl(eq_fvar_id)?;
        let (_, user_name, eq_type, _) = decl_parts(&eq_decl);
        if calls::expr_heq_q(&eq_type).is_some() {
            let g = heq_to_eq_prime(m, mvar_id, &eq_decl)?;
            return Ok(Some(result(g, subst, 1)));
        }
        let Some((alpha, a, b)) = calls::expr_eq_q(&eq_type) else {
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
        // `injection a b`.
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
        if let Some(r) = injection_offset_q(m, mvar_id, eq_fvar_id, &a2, &b2)? {
            return Ok(r.map(|g| result(g, subst, 1)));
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
        if invert_bijections
            && let Some(r) = unify_eq_inverting_bijections_q(
                m, mvar_id, eq_fvar_id, &user_name, &subst, &alpha, &a2, &b2,
            )?
        {
            return Ok(Some(r));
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

/// `mkLitNeProof? a b` (private): a proof of `¬ a = b` when `a` and `b` are different literals of
/// the same type: `String` and `ByteArray` (`mkStringLitNeProof`, `mkByteArrayLitNeProof`), or a
/// numeral or character of type `Nat`, `Int`, `Char`, `Fin n`, `BitVec n`, `UInt8`–`UInt64` or
/// `Int8`–`Int64` in its standard representation (`normLitValue`), proved by a theorem such as
/// `Nat.ne_of_beq_eq_false` applied to `Eq.refl false`.
fn mk_lit_ne_proof_q(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<Expr>> {
    use lean_types::lean::expr::LiteralView;
    let lit = |e: &Expr| match e.view() {
        ExprView::Lit { a0 } => Some(a0.clone()),
        _ => None,
    };
    let contains = |m: &mut MetaM<'_>, parts: &[&str]| {
        crate::env::environment::contains(m.env(), crate::core::rt::names::name(parts), true)
    };
    if let Some(la) = lit(a)
        && let LiteralView::StrVal { val: s1 } = la.view()
    {
        let lb = lit(b);
        let Some(LiteralView::StrVal { val: s2 }) = lb.as_ref().map(|l| l.view()) else {
            return Ok(None);
        };
        if s1.as_str() == s2.as_str() {
            return Ok(None);
        }
        // The theorem used in the proof is not available in the modules that precede its
        // declaration.
        if !contains(
            m,
            &[
                "String",
                "Internal",
                "ne_of_toByteArray_getAsNat!_beq_false",
            ],
        ) {
            return Ok(None);
        }
        let p = crate::meta::string_lit_proof::mk_string_lit_ne_proof(m, s1.as_str(), s2.as_str())?;
        return Ok(Some(p));
    }
    if let Some(la) = lit(a)
        && let LiteralView::ByteArrayVal { val: b1 } = la.view()
    {
        let lb = lit(b);
        let Some(LiteralView::ByteArrayVal { val: b2 }) = lb.as_ref().map(|l| l.view()) else {
            return Ok(None);
        };
        use lean_obj::Value as _;
        if lean_obj::LByteArray::cast_ref(b1.obj()).as_slice()
            == lean_obj::LByteArray::cast_ref(b2.obj()).as_slice()
        {
            return Ok(None);
        }
        if !contains(m, &["ByteArray", "Internal", "ne_of_getAsNat!_beq_false"]) {
            return Ok(None);
        }
        return Ok(Some(
            crate::meta::string_lit_proof::mk_byte_array_lit_ne_proof(b1.clone(), b2.clone()),
        ));
    }
    // A literal elaborated with a nonstandard instance, such as `(5 : UInt8)` with a local
    // `OfNat UInt8 5`, may denote a different value: `neThm?` does not inspect the instance.
    let na = crate::meta::lit_values::norm_lit_value(m, a)?;
    let nb = crate::meta::lit_values::norm_lit_value(m, b)?;
    if !(calls::expr_eqv(&na, a) && calls::expr_eqv(&nb, b)) {
        return Ok(None);
    }
    let Some(thm) = ne_thm_q(m, a, b)? else {
        return Ok(None);
    };
    let thm = crate::core::rt::names::name(&thm);
    if !crate::env::environment::contains(m.env(), thm.clone(), true) {
        return Ok(None);
    }
    let one = lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero());
    let h = Expr::app(
        Expr::app(
            Expr::r#const(
                crate::core::rt::names::name(&["Eq", "refl"]),
                List::cons(one, List::nil()),
            ),
            Expr::r#const(crate::core::rt::names::name(&["Bool"]), List::nil()),
        ),
        Expr::r#const(
            crate::core::rt::names::name(&["Bool", "false"]),
            List::nil(),
        ),
    );
    // The theorems for `Fin n` and `BitVec n` have `n` as their first argument.
    let ty = m.infer_type(a.clone())?;
    let ty = crate::meta::imports::whnf_r(m, ty)?;
    let thm = match ty.view() {
        ExprView::App { arg, .. } => Expr::app(Expr::r#const(thm, List::nil()), arg.clone()),
        _ => Expr::r#const(thm, List::nil()),
    };
    Ok(Some(Expr::app(
        Expr::app(Expr::app(thm, a.clone()), b.clone()),
        h,
    )))
}

/// `mkLitNeProof?.neThm?`: the theorem proving `a ≠ b` for different literals of a supported type.
fn ne_thm_q(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<Vec<&'static str>>> {
    use crate::meta::lit_values as lv;
    fn ne(differ: bool, thm: &[&'static str]) -> Option<Vec<&'static str>> {
        differ.then(|| thm.to_vec())
    }
    if let Some(x) = lv::get_nat_value_q(m, a)? {
        let Some(y) = lv::get_nat_value_q(m, b)? else {
            return Ok(None);
        };
        return Ok(ne(x != y, &["Nat", "ne_of_beq_eq_false"]));
    }
    if let Some(x) = lv::get_int_value_q(m, a)? {
        let Some(y) = lv::get_int_value_q(m, b)? else {
            return Ok(None);
        };
        if x == y {
            return Ok(None);
        }
        return Ok(Some(if x.to_nat() != y.to_nat() {
            vec!["Int", "ne_of_toNat_beq_eq_false"]
        } else {
            vec!["Int", "ne_of_neg_toNat_beq_eq_false"]
        }));
    }
    if let Some(x) = lv::get_char_value_q(m, a)? {
        let Some(y) = lv::get_char_value_q(m, b)? else {
            return Ok(None);
        };
        return Ok(ne(x != y, &["Char", "ne_of_toNat_beq_eq_false"]));
    }
    if let Some((n, x)) = lv::get_fin_value_q(m, a)? {
        let Some((n2, y)) = lv::get_fin_value_q(m, b)? else {
            return Ok(None);
        };
        return Ok(ne(n == n2 && x != y, &["Fin", "ne_of_val_beq_eq_false"]));
    }
    if let Some((n, x)) = lv::get_bit_vec_value_q(m, a)? {
        let Some((n2, y)) = lv::get_bit_vec_value_q(m, b)? else {
            return Ok(None);
        };
        return Ok(ne(
            n == n2 && x != y,
            &["BitVec", "ne_of_toNat_beq_eq_false"],
        ));
    }
    macro_rules! fixed {
        ($get:ident, $ty:literal) => {
            if let Some(x) = lv::$get(m, a)? {
                let Some(y) = lv::$get(m, b)? else {
                    return Ok(None);
                };
                return Ok(ne(x != y, &[$ty, "ne_of_toNat_beq_eq_false"]));
            }
        };
    }
    fixed!(get_uint8_value_q, "UInt8");
    fixed!(get_uint16_value_q, "UInt16");
    fixed!(get_uint32_value_q, "UInt32");
    fixed!(get_uint64_value_q, "UInt64");
    fixed!(get_int8_value_q, "Int8");
    fixed!(get_int16_value_q, "Int16");
    fixed!(get_int32_value_q, "Int32");
    fixed!(get_int64_value_q, "Int64");
    Ok(None)
}

/// `injectionOffset? a b`: `none` if `a = b` is not an offset equality; else `x + ka = y + kb` (or
/// numerals) reduced by `Nat.Internal.elimOffset` (`some (some g)`), or the goal closed when one
/// side is `0` and the other `x + k` with `k` positive (`some none`).
fn injection_offset_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    eq_fvar_id: &FVarId,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<Option<MVarId>>> {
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
        // `x + k = 0` or `0 = x + k`, where `k` is positive: the goal is closed. `x + k` is
        // definitionally equal to `Nat.succ (x + (k - 1))`.
        let succ_ne_zero = crate::core::rt::names::name(&["Nat", "succ_ne_zero"]);
        if !(crate::env::environment::contains(m.env(), succ_ne_zero.clone(), true)
            && crate::env::environment::contains(
                m.env(),
                crate::core::rt::names::name(&["Ne", "symm"]),
                true,
            ))
        {
            return Ok(None);
        }
        let one = Nat::small(1);
        let zero = Some(Nat::small(0));
        let hne = if !ka.is_zero()
            && crate::meta::offset::exports::eval_nat(m, b.clone())?
                .get()
                .cloned()
                == zero
        {
            let xk = calls::mk_add(m, xa, crate::data::vocab::expr::mk_nat_lit(ka.sub(&one)))?;
            Expr::app(Expr::r#const(succ_ne_zero, List::nil()), xk)
        } else if !kb.is_zero()
            && crate::meta::offset::exports::eval_nat(m, a.clone())?
                .get()
                .cloned()
                == zero
        {
            let xk = calls::mk_add(m, xb, crate::data::vocab::expr::mk_nat_lit(kb.sub(&one)))?;
            let h = Expr::app(Expr::r#const(succ_ne_zero, List::nil()), xk);
            crate::meta::app_builder::exports::mk_app_m(
                m,
                crate::core::rt::names::name(&["Ne", "symm"]),
                lean_obj::LArray::from_vec(vec![h]),
            )?
        } else {
            // the default `noConfusion`
            return Ok(None);
        };
        let target = get_type(m, mvar_id)?;
        let absurd = crate::meta::app_builder::exports::mk_absurd(
            m,
            target,
            Expr::fvar(eq_fvar_id.clone()),
            hne,
        )?;
        calls::assign(m, mvar_id, absurd);
        return Ok(Some(None));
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
    Ok(Some(Some(g)))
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
        invert_bijections: bool,
    ) -> MetaResult<LOption<UnifyEqResult>> {
        let acyclic = Closure::from_obj(acyclic);
        let mut ac = |m: &mut MetaM<'_>, g: &MVarId, h: Expr| -> MetaResult<bool> {
            let r = acyclic
                .call(m, vec![g.clone().into_obj(), h.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(r.unbox() == Some(1))
        };
        let r = super::unify_eq_q_with(
            m,
            &mvar_id,
            &eq_fvar_id,
            subst,
            &mut ac,
            case_name.get(),
            invert_bijections,
        )?;
        Ok(match r {
            Some(v) => LOption::some(v),
            None => LOption::none(),
        })
    }
}
