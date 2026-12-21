//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Nat.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `Nat` terms as `Int` terms (`natToInt`,
//! with proofs of `↑e = e'`), and the nonnegativity facts of `↑a` and of terms built from
//! nonnegative parts.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::util::{get, modify};
use crate::grind::handles::{Res, meta, sym};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::int::linear::Poly;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrProof;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::PersistentHashMapExt;

name! {
    INT = "Int",
    EQ_REFL = "Eq.refl",
    HADD = "HAdd.hAdd",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    OF_NAT = "OfNat.ofNat",
    FIN_VAL = "Fin.val",
    FIN_IS_LT = "Fin.isLt",
    NAT_CAST = "NatCast.natCast",
    INST_NAT_CAST_INT = "instNatCastInt",
    ADD_CONGR = "Nat.ToInt.add_congr",
    MUL_CONGR = "Nat.ToInt.mul_congr",
    DIV_CONGR = "Nat.ToInt.div_congr",
    MOD_CONGR = "Nat.ToInt.mod_congr",
    POW_CONGR = "Nat.ToInt.pow_congr",
    NAT_CAST_OF_NAT = "Nat.ToInt.natCast_ofNat",
    NONNEG_NUM = "Int.Nonneg.num",
    NONNEG_ADD = "Int.Nonneg.add",
    NONNEG_MUL = "Int.Nonneg.mul",
    NONNEG_DIV = "Int.Nonneg.div",
    NONNEG_MOD = "Int.Nonneg.mod",
    NONNEG_POW = "Int.Nonneg.pow",
    NONNEG_NAT_CAST = "Int.Nonneg.natCast",
    NONNEG_TO_POLY = "Int.Nonneg.toPoly",
}

type NatToIntMap = PersistentHashMap<ExprPtr, Prod<Expr, Expr>>;

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `Int.mkType`.
fn int_type() -> Expr {
    konst(INT.get())
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

fn nat_to_int_map(
    s: &lean_types::lean::meta::tactic::grind::arith::cutsat::types::State,
) -> &NatToIntMap {
    NatToIntMap::cast_ref(s.nat_to_int_map())
}

/// `mkNatVar e`: `(↑e, rfl)`, recorded, with `↑e` internalized before `e` is marked as a solver
/// term.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkNatVar", boxed)]
pub fn mk_nat_var(g: &mut GoalM<'_>, e: Expr) -> Res<Prod<Expr, Expr>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(p) = nat_to_int_map(&get(g)?).find(&key) {
        return Ok(p.clone());
    }
    let e2 = crate::sym::sym_m::share_common(
        sym(g),
        crate::data::vocab::expr3::mk_int_nat_cast(e.clone()),
    )?;
    let (e2, he) = nat_cast_refl(e2);
    let r = Prod::new(e2.clone(), he);
    let r2 = r.clone();
    modify(g, |s| {
        let m = NatToIntMap::from_obj(s.nat_to_int_map().clone()).insert(key, r2);
        s.with_nat_to_int_map(m.into_obj())
    });
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    crate::grind::internalize::internalize_impl(g, e2, generation, LOption::none())?;
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            super::util::CUTSAT_EXT.get().clone(),
        )),
        e,
    )?;
    Ok(r)
}

/// `natImage e e'` (private): `e'` maximally shared and internalized at `e`'s generation.
fn nat_image(g: &mut GoalM<'_>, e: &Expr, e2: Expr) -> Res<Expr> {
    let e2 = crate::sym::sym_m::share_common(sym(g), e2)?;
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::internalize::internalize_impl(g, e2.clone(), generation, LOption::none())?;
    Ok(e2)
}

/// `natCastRefl e` (private): `(e, Eq.refl e)`.
fn nat_cast_refl(e: Expr) -> (Expr, Expr) {
    let refl = Expr::r#const(
        EQ_REFL.get().clone(),
        List::cons(Level::succ(Level::zero()), List::nil()),
    );
    let h = apps(refl, [int_type(), e.clone()]);
    (e, h)
}

/// The callbacks of `natToIntAux` (Lean's `@[specialize]` monad parameter): the monad's `MetaM`,
/// `toVar` and `image`.
trait NatToIntCtx<'a> {
    fn meta(&mut self) -> &mut lean_types::monad::MetaM<'a>;
    /// `toVar e`: `(e', h)` with `h : ↑e = e'` for a term `natToIntAux` does not decompose.
    fn to_var(&mut self, e: &Expr) -> Res<(Expr, Expr)>;
    /// `image e e'`: the integer image `e'` of `e`, a nonlinear term.
    fn image(&mut self, e: &Expr, e2: Expr) -> Res<Expr>;
}

/// `natToIntAux toVar image e` (private): `(e', h)` with `h : ↑e = e'`.
fn nat_to_int_aux<'a, C: NatToIntCtx<'a>>(c: &mut C, e: &Expr) -> Res<(Expr, Expr)> {
    let (head, args) = spine(e);
    type Tester = fn(&mut lean_types::monad::MetaM<'_>, Expr) -> Res<bool>;
    let bins: [(&Name, Tester, &Name); 4] = [
        (
            HADD.get(),
            crate::meta::inst_testers::exports::nat_s_is_inst_h_add_nat,
            ADD_CONGR.get(),
        ),
        (
            HMUL.get(),
            crate::meta::inst_testers::exports::nat_s_is_inst_h_mul_nat,
            MUL_CONGR.get(),
        ),
        (
            HDIV.get(),
            crate::meta::inst_testers::exports::nat_s_is_inst_h_div_nat,
            DIV_CONGR.get(),
        ),
        (
            HMOD.get(),
            crate::meta::inst_testers::exports::nat_s_is_inst_h_mod_nat,
            MOD_CONGR.get(),
        ),
    ];
    for (i, (op, tester, congr)) in bins.into_iter().enumerate() {
        if let Some([_, _, _, inst, a, b]) = app_of(&head, &args, op, 6) {
            if !tester(c.meta(), inst.clone())? {
                return c.to_var(e);
            }
            let (a2, h1) = nat_to_int_aux(c, a)?;
            let (b2, h2) = nat_to_int_aux(c, b)?;
            let h = apps(
                konst(congr),
                [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2],
            );
            let r = match i {
                0 => crate::data::vocab::expr3::mk_int_add(a2, b2),
                1 => crate::data::vocab::expr3::mk_int_mul(a2, b2),
                2 => c.image(e, crate::data::vocab::expr3::mk_int_div(a2, b2))?,
                _ => c.image(e, crate::data::vocab::expr3::mk_int_mod(a2, b2))?,
            };
            return Ok((r, h));
        }
    }
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return match crate::meta::lit_values::exports::get_nat_value_q(c.meta(), e)?.get() {
            Some(n) => {
                let h = Expr::app(konst(NAT_CAST_OF_NAT.get()), e.clone());
                Ok((crate::data::vocab::expr3::mk_int_lit(&n.to_int()), h))
            }
            None => c.to_var(e),
        };
    }
    if let Some([_, _, _, inst, a, k]) = app_of(&head, &args, HPOW.get(), 6) {
        if !crate::meta::inst_testers::exports::nat_s_is_inst_h_pow_nat(c.meta(), inst.clone())? {
            return c.to_var(e);
        }
        let (a2, h1) = nat_to_int_aux(c, a)?;
        let h = apps(
            konst(POW_CONGR.get()),
            [a.clone(), k.clone(), a2.clone(), h1],
        );
        let r = c.image(e, crate::data::vocab::expr3::mk_int_pow_nat(a2, k.clone()))?;
        return Ok((r, h));
    }
    c.to_var(e)
}

/// `natToInt`'s callbacks: `Nat` variables registered in the goal (a `Fin.val` term also asserts
/// its bound), images internalized.
struct GoalNatToInt<'g, 'a>(&'g mut GoalM<'a>);

impl<'g, 'a> NatToIntCtx<'a> for GoalNatToInt<'g, 'a> {
    fn meta(&mut self) -> &mut lean_types::monad::MetaM<'a> {
        meta(self.0)
    }
    fn to_var(&mut self, e: &Expr) -> Res<(Expr, Expr)> {
        let g = &mut *self.0;
        let t = if e.has_expr_mvar() {
            crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), e)
        } else {
            e.clone()
        };
        let (head, args) = spine(&t);
        let Some([n, a]) = app_of(&head, &args, FIN_VAL.get(), 2) else {
            let r = mk_nat_var(g, e.clone())?;
            return Ok((r.fst().clone(), r.snd().clone()));
        };
        let already = nat_to_int_map(&get(g)?).contains(&ExprPtr::mk(e.clone()));
        let r = mk_nat_var(g, e.clone())?;
        if !already {
            let fact = apps(konst(FIN_IS_LT.get()), [n.clone(), a.clone()]);
            crate::grind::simp::push_new_fact(g, fact, Nat::small(0))?;
        }
        Ok((r.fst().clone(), r.snd().clone()))
    }
    fn image(&mut self, e: &Expr, e2: Expr) -> Res<Expr> {
        nat_image(self.0, e, e2)
    }
}

/// `natToInt a`: `(a', h)` with `a' : Int` maximally shared and `h : ↑a = a'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.natToInt", boxed)]
pub fn nat_to_int(g: &mut GoalM<'_>, a: Expr) -> Res<Prod<Expr, Expr>> {
    let (b, h) = nat_to_int_aux(&mut GoalNatToInt(g), &a)?;
    let b = crate::sym::sym_m::share_common(sym(g), b)?;
    Ok(Prod::new(b, h))
}

/// `natToIntExpr`'s callbacks: atoms cast to `Int`, nothing registered.
struct MetaNatToInt<'m, 'a>(&'m mut lean_types::monad::MetaM<'a>);

impl<'m, 'a> NatToIntCtx<'a> for MetaNatToInt<'m, 'a> {
    fn meta(&mut self) -> &mut lean_types::monad::MetaM<'a> {
        self.0
    }
    fn to_var(&mut self, e: &Expr) -> Res<(Expr, Expr)> {
        Ok(nat_cast_refl(crate::data::vocab::expr3::mk_int_nat_cast(
            e.clone(),
        )))
    }
    fn image(&mut self, _e: &Expr, e2: Expr) -> Res<Expr> {
        Ok(e2)
    }
}

/// `natToIntExpr e`: the integer image of the natural-number expression `e`, without registering
/// solver terms.
pub fn nat_to_int_expr(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<Expr> {
    Ok(nat_to_int_aux(&mut MetaNatToInt(m), e)?.0)
}

/// `-x ≤ 0` (`.add (-1) x (.num 0)`).
fn neg_var_poly(x: Nat) -> Poly {
    Poly::add(Int::from_i64(-1), x, Poly::num(Int::from_i64(0)))
}

/// `assertNatCast e x`: when `e` is `↑a` (`instNatCastInt`, `a` not a numeral or a defined
/// `Nat` variable), asserts `-x ≤ 0`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.assertNatCast", boxed)]
pub fn assert_nat_cast(g: &mut GoalM<'_>, e: &Expr, x: Nat) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, inst, a]) = app_of(&head, &args, NAT_CAST.get(), 3) else {
        return Ok(());
    };
    let (ih, iargs) = spine(inst);
    if app_of(&ih, &iargs, INST_NAT_CAST_INT.get(), 0).is_none() {
        return Ok(());
    }
    if is_app_of(a, OF_NAT.get()) {
        return Ok(());
    }
    let nat_def = PersistentHashMap::<ExprPtr, Nat>::cast_ref(get(g)?.nat_def())
        .contains(&ExprPtr::mk(a.clone()));
    if nat_def {
        return Ok(());
    }
    mk_nat_var(g, a.clone())?;
    let c = super::types::le_cnstr(neg_var_poly(x), LeCnstrProof::of_nat_nonneg(a.clone()));
    crate::grind::arith::cutsat::le_cnstr::assert(g, c)?;
    Ok(())
}

/// `isNatTerm e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isNatTerm", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn is_nat_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(nat_to_int_map(&get(g)?).contains(&ExprPtr::mk(e.clone())))
}

/// `isNonneg e` (private): `e` is built from nonnegative numerals and `↑_` by `+`, `*`, `/`, `%`
/// and `^` on `Int`.
fn is_nonneg(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<bool> {
    let (head, args) = spine(e);
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return Ok(
            matches!(crate::meta::lit_values::exports::get_int_value_q(m, e.clone())?.get(), Some(n) if *n >= Int::from_i64(0)),
        );
    }
    type Tester = fn(&mut lean_types::monad::MetaM<'_>, Expr) -> Res<bool>;
    let ops: [(&Name, Tester, bool); 5] = [
        (
            HADD.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_add_int,
            true,
        ),
        (
            HMUL.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int,
            true,
        ),
        (
            HDIV.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_div_int,
            true,
        ),
        (
            HMOD.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_mod_int,
            false,
        ),
        (
            HPOW.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_pow_int,
            false,
        ),
    ];
    for (op, tester, both) in ops {
        if let Some([_, _, _, i, a, b]) = app_of(&head, &args, op, 6) {
            return Ok(tester(m, i.clone())? && is_nonneg(m, a)? && (!both || is_nonneg(m, b)?));
        }
    }
    // `let_expr NatCast.natCast _ inst _ ← e`: matched after instantiating metavariables.
    let e = crate::grind::handles::instantiate_mvars(m, e.clone());
    let (head, args) = spine(&e);
    let Some([_, inst, _]) = app_of(&head, &args, NAT_CAST.get(), 3) else {
        return Ok(false);
    };
    let (ih, iargs) = spine(inst);
    Ok(app_of(&ih, &iargs, INST_NAT_CAST_INT.get(), 0).is_some())
}

/// `mkNonnegThm?.go e` (private).
fn nonneg_thm(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<Expr> {
    let (head, args) = spine(e);
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return Ok(apps(
            konst(NONNEG_NUM.get()),
            [e.clone(), eager_refl_bool_true()],
        ));
    }
    for (op, thm) in [
        (HADD.get(), NONNEG_ADD.get()),
        (HMUL.get(), NONNEG_MUL.get()),
        (HDIV.get(), NONNEG_DIV.get()),
    ] {
        if let Some([_, _, _, _, a, b]) = app_of(&head, &args, op, 6) {
            let ha = nonneg_thm(m, a)?;
            let hb = nonneg_thm(m, b)?;
            return Ok(apps(konst(thm), [a.clone(), b.clone(), ha, hb]));
        }
    }
    for (op, thm) in [
        (HMOD.get(), NONNEG_MOD.get()),
        (HPOW.get(), NONNEG_POW.get()),
    ] {
        if let Some([_, _, _, _, a, b]) = app_of(&head, &args, op, 6) {
            let ha = nonneg_thm(m, a)?;
            return Ok(apps(konst(thm), [a.clone(), b.clone(), ha]));
        }
    }
    let e = crate::grind::handles::instantiate_mvars(m, e.clone());
    let (head, args) = spine(&e);
    match app_of(&head, &args, NAT_CAST.get(), 3) {
        Some([_, _, a]) => Ok(Expr::app(konst(NONNEG_NAT_CAST.get()), a.clone())),
        _ => unreachable!("mkNonnegThm?.go: isNonneg admitted the term"),
    }
}

/// `mkNonnegThm? e`: a proof of `e ≥ 0` (as `Int.Nonneg e`) when `isNonneg e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkNonnegThm?", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn mk_nonneg_thm_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Expr>> {
    if !is_nonneg(meta(g), &e)? {
        return Ok(LOption::none());
    }
    Ok(LOption::some(nonneg_thm(meta(g), &e)?))
}

/// `assertNonneg e x`: asserts `-x ≤ 0` when `e` is provably nonnegative (and not `↑_` or a
/// numeral).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.assertNonneg", boxed)]
pub fn assert_nonneg(g: &mut GoalM<'_>, e: Expr, x: Nat) -> Res<()> {
    if is_app_of(&e, NAT_CAST.get()) || is_app_of(&e, OF_NAT.get()) {
        return Ok(());
    }
    let Some(h) = mk_nonneg_thm_q(g, e.clone())?.get().cloned() else {
        return Ok(());
    };
    let h = apps(konst(NONNEG_TO_POLY.get()), [e, h]);
    let c = super::types::le_cnstr(neg_var_poly(x), LeCnstrProof::bound(h));
    crate::grind::arith::cutsat::le_cnstr::assert(g, c)?;
    Ok(())
}

static INT_ITE: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::level::Level;
    let n = |parts: &[&str]| {
        parts
            .iter()
            .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
                lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
            })
    };
    Expr::app(
        Expr::r#const(
            n(&["ite"]),
            lean_types::List::from_vec(vec![Level::succ(Level::zero())]),
        ),
        Expr::r#const(n(&["Int"]), lean_types::List::nil()),
    )
});

/// `intIte` (private): `mkApp (mkConst ``ite [1]) Int.mkType`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat.0.Lean.Meta.Grind.Arith.Cutsat.intIte",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat"
)]
pub fn int_ite() -> Expr {
    INT_ITE.get().clone()
}
