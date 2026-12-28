//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the proof terms of cutsat's
//! justifications, which the constraints have as data ([`slean_meta_arena::grind::cutsat::cnstr`]), the
//! multiplication/division/modulo/power equalities, the `ProofM` helpers (the orders of the variables, the cache by address, the
//! declarations of each order), and the declarations bound as `let`s.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order.

use super::known::{Cnstr, Diseq, Dvd, Eqn, Given, Le, Split, Unsat};
use super::store::known;
use super::util::{at, denote_poly, dvd_pp, dvd_unexpected, eq_pp, eq_unexpected, get, le_pp};
use super::var_rename::{collect, expr_rename_vars};
use crate::core::rt::message::indent_expr;
use crate::data::panic::{elem, persistent_expr};
use crate::data::vocab::expr_consts::inst_inhabited_expr;
use crate::grind::ac::proof::{declare, fresh_fvar, let_in, lets, rfl_true};
use crate::grind::arith::comm_ring::proof::{Term as RingTerm, terms, vars_of_terms};
use crate::grind::arith::linear::proof::vars_at;
use crate::grind::handles::{Res, called, meta, report_panic, throw_error, trace};
use crate::grind::meta_calls::mk_eq_refl;
use crate::grind::util::apps;
use crate::grind::var_rename::{FoundVars, found_vars_to_array, mk_var_rename};
use crate::m;
use crate::meta::arena::OffTheCount;
use crate::meta::inst_testers;
use crate::simp::arith::exports::int_of_linear_expr;
use crate::simp::arith::poly_to_expr;
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, poly_expr};
use crate::sym::arith::var_rename::{renamed_poly, vars_of_poly};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Expr as LinExpr, Poly as LPoly};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::EqCnstr;
use lean_types::monad::{CutsatProofM, GoalM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::hash::table::FxHashMap;
use slean_base::linear::{Poly, gcd_ext};
use slean_base::number::{Integer, Natural};
use slean_base::ring::Poly as RingPoly;
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::basic::pow as int_pow;
use slean_init::arith::init::data::int::linear::{block, lean_poly};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    CooperPred, DiseqWhy, DvdWhy, EqWhy, LeWhy, SplitWhy, Why,
};
use slean_meta_arena::grind::named::Names as _;
use slean_meta_arena::lean_map::{Key, Map};
use slean_rt::containers::{HashSetExt, PersistentArrayExt, PersistentHashMapExt};
use std::collections::BTreeSet;

names! {
    NORM_INT = "Lean.Grind.CommRing.norm_int";
    TO_NAT_NONNEG = "Nat.ToInt.toNat_nonneg";
    EQ_REFL = "Eq.refl";
    INT = "Int";
    HMUL = "HMul.hMul";
    HDIV = "HDiv.hDiv";
    HMOD = "HMod.hMod";
    HPOW = "HPow.hPow";
    CLS_PROOF = "grind.debug.lia.proof";
    H = "h";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof";

type Vars = PersistentArray<Expr>;
type VarMap = PersistentHashMap<ExprPtr, Nat>;

/// The theorems of `Int.Internal.Linear`, each a constant that's made once, as Lean's closed terms are.
macro_rules! thms {
    ($($id:ident = $name:literal;)*) => {$(
        static $id: LeanLazy<Expr> = LeanLazy::new(|| {
            let name = crate::lean_name!(concat!("Int.Internal.Linear.", $name));
            Expr::r#const(name, List::nil())
        });
    )*};
}

thms! {
    COOPER_DVD_LEFT = "cooper_dvd_left";
    COOPER_DVD_LEFT_SPLIT = "cooper_dvd_left_split";
    COOPER_DVD_LEFT_SPLIT_DVD1 = "cooper_dvd_left_split_dvd1";
    COOPER_DVD_LEFT_SPLIT_DVD2 = "cooper_dvd_left_split_dvd2";
    COOPER_DVD_LEFT_SPLIT_INEQ = "cooper_dvd_left_split_ineq";
    COOPER_DVD_RIGHT = "cooper_dvd_right";
    COOPER_DVD_RIGHT_SPLIT = "cooper_dvd_right_split";
    COOPER_DVD_RIGHT_SPLIT_DVD1 = "cooper_dvd_right_split_dvd1";
    COOPER_DVD_RIGHT_SPLIT_DVD2 = "cooper_dvd_right_split_dvd2";
    COOPER_DVD_RIGHT_SPLIT_INEQ = "cooper_dvd_right_split_ineq";
    COOPER_LEFT = "cooper_left";
    COOPER_LEFT_SPLIT = "cooper_left_split";
    COOPER_LEFT_SPLIT_DVD = "cooper_left_split_dvd";
    COOPER_LEFT_SPLIT_INEQ = "cooper_left_split_ineq";
    COOPER_RIGHT = "cooper_right";
    COOPER_RIGHT_SPLIT = "cooper_right_split";
    COOPER_RIGHT_SPLIT_DVD = "cooper_right_split_dvd";
    COOPER_RIGHT_SPLIT_INEQ = "cooper_right_split_ineq";
    COOPER_UNSAT = "cooper_unsat";
    DISEQ_COEFF = "diseq_coeff";
    DISEQ_NEG = "diseq_neg";
    DISEQ_NORM = "diseq_norm";
    DISEQ_NORM_POLY = "diseq_norm_poly";
    DISEQ_OF_CORE = "diseq_of_core";
    DISEQ_SPLIT_RESOLVE = "diseq_split_resolve";
    DISEQ_UNSAT = "diseq_unsat";
    DIV_EQ = "div_eq";
    DIV_EQ2 = "div_eq'";
    DVD_COEFF = "dvd_coeff";
    DVD_ELIM = "dvd_elim";
    DVD_LE_TIGHT = "dvd_le_tight";
    DVD_NEG_LE_TIGHT = "dvd_neg_le_tight";
    DVD_NORM = "dvd_norm";
    DVD_NORM_EXPR = "dvd_norm_expr";
    DVD_NORM_POLY = "dvd_norm_poly";
    DVD_OF_EQ = "dvd_of_eq";
    DVD_SOLVE_COMBINE = "dvd_solve_combine";
    DVD_SOLVE_ELIM = "dvd_solve_elim";
    DVD_UNSAT = "dvd_unsat";
    EQ_COEFF = "eq_coeff";
    EQ_DEF2 = "eq_def'";
    EQ_DEF2_NORM = "eq_def'_norm";
    EQ_DEF_STRUCT = "eq_def_struct";
    EQ_DEF_STRUCT_NORM = "eq_def_struct_norm";
    EQ_DISEQ_SUBST = "eq_diseq_subst";
    EQ_DVD_SUBST = "eq_dvd_subst";
    EQ_EQ_SUBST2 = "eq_eq_subst'";
    EQ_LE_SUBST_NONNEG = "eq_le_subst_nonneg";
    EQ_LE_SUBST_NONPOS = "eq_le_subst_nonpos";
    EQ_NORM = "eq_norm";
    EQ_NORM_EXPR = "eq_norm_expr";
    EQ_NORM_POLY = "eq_norm_poly";
    EQ_OF_CORE = "eq_of_core";
    EQ_OF_LE_GE = "eq_of_le_ge";
    EQ_OF_ZERO_DVD = "eq_of_zero_dvd";
    EQ_ONE_MUL = "eq_one_mul";
    EQ_UNSAT = "eq_unsat";
    EQ_UNSAT_COEFF = "eq_unsat_coeff";
    LE_COEFF = "le_coeff";
    LE_COMBINE = "le_combine";
    LE_COMBINE_COEFF = "le_combine_coeff";
    LE_NEG = "le_neg";
    LE_NORM = "le_norm";
    LE_NORM_EXPR = "le_norm_expr";
    LE_NORM_POLY = "le_norm_poly";
    LE_OF_LE_DISEQ = "le_of_le_diseq";
    LE_UNSAT = "le_unsat";
    MOD_EQ = "mod_eq";
    MOD_EQ2 = "mod_eq'";
    MUL_EQ_KK = "mul_eq_kk";
    MUL_EQ_KKX = "mul_eq_kkx";
    MUL_EQ_KXK = "mul_eq_kxk";
    MUL_EQ_ZERO_LEFT = "mul_eq_zero_left";
    MUL_EQ_ZERO_RIGHT = "mul_eq_zero_right";
    NOT_EQ_NORM_EXPR = "not_eq_norm_expr";
    OF_VAR_EQ = "of_var_eq";
    OF_VAR_EQ_MUL = "of_var_eq_mul";
    OF_VAR_EQ_VAR = "of_var_eq_var";
    OR_OVER_CASES = "orOver_cases";
    POW_EQ = "pow_eq";
    VAR_EQ = "var_eq";
}

type Thm = &'static LeanLazy<Expr>;

/// An expression of the module's as a key of `exprDecls` (`instHashableExpr_lean`, `instBEqExpr`).
struct Term(LinExpr);

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        lean_types::derive::BEq::beq(&self.0, &other.0)
    }
}

impl Key for Term {
    fn hash(&self) -> u64 {
        lean_types::derive::Hashable::hash(&self.0)
    }
}

/// What a proof names in one order of the variables, each with the free variable that stands for it: `EpochDecls`.
#[derive(Default)]
struct Decls {
    vars: Map<Natural, Expr>,
    polys: Map<Poly, Expr>,
    exprs: Map<Term, Expr>,
}

/// `ProofM`: its context and its state, and the goal. The declarations stand in the order of Lean's maps, which `mkContext` shows.
struct PM<'b, 'a> {
    g: &'b mut GoalM<'a>,
    /// The context of each order of the variables, the current one's last.
    ctxs: Vec<Expr>,
    /// The order that the constraint at hand uses: each `.reorder` goes to the one before.
    epoch: Nat,
    ring_ctx: Expr,
    /// The proofs so far, by the constraint's address, as in Lean: whoever asks for one holds it.
    cache: FxHashMap<usize, Expr>,
    /// The declarations of each order.
    decls: Vec<Decls>,
    ring_polys: Map<RingPoly, Expr>,
    ring_exprs: Map<RingTerm, Expr>,
}

fn goal<'c, 'a>(m: &'c mut PM<'_, 'a>) -> &'c mut GoalM<'a> {
    m.g
}

/// `getContext` (private): the variable context of the order at hand.
fn get_context(m: &PM<'_, '_>) -> Expr {
    elem(&m.ctxs, m.epoch.cut(), inst_inhabited_expr)
}

/// `withPrevEpoch k` (private): `k` in the order before the one at hand.
fn with_prev_epoch<'b, 'a, R>(
    m: &mut PM<'b, 'a>,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<R>,
) -> Res<R> {
    let before = m.epoch.sub(&Nat::small(1));
    let here = std::mem::replace(&mut m.epoch, before);
    let r = k(m);
    m.epoch = here;
    r
}

/// `getCurrVars` (private).
fn get_curr_vars(m: &mut PM<'_, '_>) -> Res<Vars> {
    let s = get(m.g)?;
    let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history());
    if m.epoch == *PersistentArrayExt::size(history) {
        return Ok(Vars::cast_ref(s.vars()).clone());
    }
    Ok(at(history, &m.epoch).fst().clone())
}

/// `(← getCurrVars)[x]!`
fn curr_var(m: &mut PM<'_, '_>, x: &Natural) -> Res<Expr> {
    Ok(persistent_expr(&get_curr_vars(m)?, &Nat::from(x)))
}

/// `getVarMap` (private).
fn get_var_map(m: &mut PM<'_, '_>) -> Res<VarMap> {
    let s = get(m.g)?;
    let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history());
    if m.epoch == *PersistentArrayExt::size(history) {
        return Ok(VarMap::cast_ref(s.var_map()).clone());
    }
    Ok(at(history, &m.epoch).snd().clone())
}

/// `getVarOf e` (private).
fn get_var_of(m: &mut PM<'_, '_>, e: &Expr) -> Res<Natural> {
    let vm = get_var_map(m)?;
    match vm.find(&ExprPtr::mk(e.clone())) {
        Some(x) => Ok(x.into()),
        None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, missing cutsat variable",
                indent_expr(e)
            ),
        ),
    }
}

/// `caching c k` (private): `k`'s proof of the constraint `c`.
fn caching<'b, 'a, C>(
    m: &mut PM<'b, 'a>,
    c: &Arc<C>,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<Expr>,
) -> Res<Expr> {
    let at = Arc::as_ptr(c).addr();
    if let Some(h) = m.cache.get(&at) {
        return Ok(h.clone());
    }
    let h = k(m)?;
    m.cache.insert(at, h.clone());
    Ok(h)
}

/// `declareInEpoch`: the free variable that stands for `k` among the declarations `of` of the order at hand.
fn declare_here<K: Key>(
    m: &mut PM<'_, '_>,
    k: K,
    of: impl FnOnce(&mut Decls) -> &mut Map<K, Expr>,
) -> Expr {
    let at = m.epoch.cut().min(m.decls.len());
    match m.decls.get_mut(at) {
        Some(decls) => declare(of(decls), k, m.g),
        // (a program's own `ProofM`: an order without declarations is reported and gets none)
        None => {
            crate::compiler_ir::array_get_bang_out_of_bounds(());
            fresh_fvar(m.g)
        }
    }
}

/// `mkVarDecl x` (private).
fn var(m: &mut PM<'_, '_>, x: &Natural) -> Expr {
    declare_here(m, x.clone(), |decls| &mut decls.vars)
}

/// `mkPolyDecl p` (private).
fn poly(m: &mut PM<'_, '_>, p: &Poly) -> Expr {
    declare_here(m, p.clone(), |decls| &mut decls.polys)
}

/// `mkExprDecl e` (private).
fn expr(m: &mut PM<'_, '_>, e: &LinExpr) -> Expr {
    declare_here(m, Term(e.clone()), |decls| &mut decls.exprs)
}

/// `Grind.CommRing.norm_int rctx (re) (rp) eagerReflBoolTrue` of a `commRingNorm` step.
fn ring_norm(m: &mut PM<'_, '_>, given: &Given) -> Expr {
    match given {
        Given::Ring(e, p) => ring_norm_by(m, e, p),
        _ => unreachable!("{IN_USE}"),
    }
}

fn ring_norm_by(m: &mut PM<'_, '_>, e: &RingExpr, p: &RingPoly) -> Expr {
    // `mkRingExprDecl`, `mkRingPolyDecl`: one for all orders
    let e = declare(&mut m.ring_exprs, RingTerm(e.clone()), m.g);
    let p = declare(&mut m.ring_polys, p.clone(), m.g);
    let args = [m.ring_ctx.clone(), e, p, rfl_true()];
    apps(Expr::r#const(NORM_INT.get().clone(), List::nil()), args)
}

/// `DvdCnstr.get_d_a c` (private).
fn dvd_get_d_a(g: &mut GoalM<'_>, c: &Dvd) -> Res<(Integer, Integer)> {
    match c.p.split() {
        Some((k, ..)) => Ok((c.d.clone(), k.clone())),
        None => dvd_unexpected(g, &c.d, &c.p),
    }
}

fn i(k: &Integer) -> Expr {
    int_to_expr(&Int::from(k))
}

fn n(k: &Natural) -> Expr {
    nat_to_expr(&Nat::from(k))
}

/// The theorem `f` applied to `args`. (They're made in their order, which is Lean's: a declaration gets the next free variable.)
fn thm(f: Thm, args: impl IntoIterator<Item = Expr>) -> Res<Expr> {
    Ok(apps(f.get().clone(), args))
}

fn same(a: &Expr, b: &Expr) -> bool {
    lean_glue::instances::lean_expr_eqv(a.obj(), b.obj())
}

/// `MulEqProof`
enum MulEq {
    /// `const k h`
    Const(Integer, Expr),
    /// `mulVar k a h`
    MulVar(Integer, Expr, Expr),
    /// `none`
    None,
}

/// The factors of a product: `a?`, which has no value, and `cs`, those that have one, by an equation.
struct Factors<'a> {
    a: Option<&'a Expr>,
    known: &'a [Expr],
    cs: &'a [(Integer, Eqn)],
}

/// `mkMulEqProof x a? cs c'` (private).
fn mk_mul_eq_proof(m: &mut PM<'_, '_>, x: &Natural, of: &Factors<'_>, p: &Poly) -> Res<Expr> {
    let ex = curr_var(m, x)?;
    match mul_go(m, of, &ex)? {
        MulEq::Const(k, h) => {
            let ctx = get_context(m);
            let args = [ctx, var(m, x), i(&k), poly(m, p), rfl_true(), h];
            thm(&OF_VAR_EQ, args)
        }
        MulEq::MulVar(k, a, h) => {
            if !of.a.is_some_and(|a0| same(a0, &a)) {
                // (`ProofM` has a state: the default term)
                report_panic(&format!(
                    "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.mkMulEqProof {MODULE}:248:4: assertion violation: a? == some a\n    "
                ));
                return Ok(inst_inhabited_expr());
            }
            let y = get_var_of(m, &a)?;
            let ctx = get_context(m);
            let vars = [var(m, x), i(&k), var(m, &y)];
            let [xv, k, yv] = vars;
            thm(&OF_VAR_EQ_MUL, [ctx, xv, k, yv, poly(m, p), rfl_true(), h])
        }
        MulEq::None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, cutsat failed to construct proof for multiplication equality"
            ),
        ),
    }
}

/// `mkMulEqProof.goVar e` (private).
fn mul_go_var(m: &mut PM<'_, '_>, of: &Factors<'_>, e: &Expr) -> Res<MulEq> {
    if of.a.is_some_and(|a| same(a, e)) {
        let h = Expr::app(EQ_ONE_MUL.get().clone(), e.clone());
        return Ok(MulEq::MulVar(Integer::ONE, e.clone(), h));
    }
    let mut known = of.known.iter().zip(of.cs);
    let Some((_, (k, c))) = known.find(|(e2, _)| same(e2, e)) else {
        return Ok(MulEq::None);
    };
    let x = get_var_of(m, e)?;
    let h = var_eq(m, &x, i(k), c)?;
    Ok(MulEq::Const(k.clone(), h))
}

/// `var_eq ctx x k c.p rfl h`: `x` is `k`, by `c`.
fn var_eq(m: &mut PM<'_, '_>, x: &Natural, k: Expr, c: &Eqn) -> Res<Expr> {
    let ctx = get_context(m);
    let (x, p) = (var(m, x), poly(m, &c.p));
    let h = eq_proof(m, c)?;
    thm(&VAR_EQ, [ctx, x, k, p, rfl_true(), h])
}

/// `mkMulEqProof.go e` (private).
fn mul_go(m: &mut PM<'_, '_>, of: &Factors<'_>, e: &Expr) -> Res<MulEq> {
    let (head, args) = spine(e);
    let Some([_, _, _, inst, x, y]) = app_of(&head, &args, HMUL.get(), 6) else {
        return mul_go_var(m, of, e);
    };
    let (inst, x, y) = (inst.clone(), x.clone(), y.clone());
    if !inst_testers::is_inst(meta(goal(m)), &inst_testers::int::HMUL, &inst) {
        return mul_go_var(m, of, e);
    }
    let a = mul_go(m, of, &x)?;
    if let MulEq::Const(k, h) = &a
        && k.is_zero()
    {
        let h = apps(MUL_EQ_ZERO_LEFT.get().clone(), [x, y, h.clone()]);
        return Ok(MulEq::Const(Integer::ZERO, h));
    }
    let b = mul_go(m, of, &y)?;
    if let MulEq::Const(k, h) = &b
        && k.is_zero()
    {
        let h = apps(MUL_EQ_ZERO_RIGHT.get().clone(), [x, y, h.clone()]);
        return Ok(MulEq::Const(Integer::ZERO, h));
    }
    let t = rfl_true;
    Ok(match (a, b) {
        (MulEq::Const(k1, h1), MulEq::Const(k2, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), i(&k2), i(&k), h1, h2, t()];
            MulEq::Const(k, apps(MUL_EQ_KK.get().clone(), args))
        }
        (MulEq::Const(k1, h1), MulEq::MulVar(k2, c, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), i(&k2), c.clone(), i(&k), h1, h2, t()];
            MulEq::MulVar(k, c, apps(MUL_EQ_KKX.get().clone(), args))
        }
        (MulEq::MulVar(k1, c, h1), MulEq::Const(k2, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), c.clone(), i(&k2), i(&k), h1, h2, t()];
            MulEq::MulVar(k, c, apps(MUL_EQ_KXK.get().clone(), args))
        }
        _ => MulEq::None,
    })
}

/// The `a` and `b` of `F _ _ _ _ a b` (`let_expr`).
fn bin_args(e: &Expr, f: &Name) -> Option<(Expr, Expr)> {
    let (head, args) = spine(e);
    app_of(&head, &args, f, 6).map(|a| (a[4].clone(), a[5].clone()))
}

/// The variable that `p` defines, and the two sides of what it's defined as, by the operation `f`.
fn defined(m: &mut PM<'_, '_>, p: &Poly, f: &Name) -> Res<(Natural, Expr, Expr)> {
    let Some((_, x, _)) = p.split() else {
        return eq_unexpected(goal(m), p);
    };
    let e = curr_var(m, x)?;
    match bin_args(&e, f) {
        Some((a, b)) => Ok((x.clone(), a, b)),
        None => eq_unexpected(goal(m), p),
    }
}

/// `mkDivEqProof`/`mkModEqProof k y? c c'` (private).
fn mk_div_mod_eq_proof(
    m: &mut PM<'_, '_>,
    k: &Integer,
    y: Option<&Natural>,
    c: &Eqn,
    p: &Poly,
    div: bool,
) -> Res<Expr> {
    let (x, a, b) = defined(m, p, if div { HDIV.get() } else { HMOD.get() })?;
    let b_var = get_var_of(m, &b)?;
    // `toExpr k` once: the compiled code's CSE shares it between `var_eq` and `div_eq`/`mod_eq`
    // (one object in the proof term, as the stock .olean's sharing has it).
    let ek = i(k);
    let h = var_eq(m, &b_var, ek.clone(), c)?;
    let (of_var, of_num) = match div {
        true => (&DIV_EQ, &DIV_EQ2),
        false => (&MOD_EQ, &MOD_EQ2),
    };
    if let Some(y) = y {
        let h = thm(of_var, [a, b, ek, h])?;
        let ctx = get_context(m);
        let args = [ctx, var(m, &x), var(m, y), poly(m, p), rfl_true(), h];
        return thm(&OF_VAR_EQ_VAR, args);
    }
    let Some(a_val) = crate::meta::lit_values::exports::get_int_value_q(meta(goal(m)), a.clone())?
        .get()
        .map(Integer::from)
    else {
        let (decl, line) = if div {
            ("mkDivEqProof", 297)
        } else {
            ("mkModEqProof", 312)
        };
        report_panic(&format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.{decl} {MODULE}:{line}:37: unreachable code has been reached"
        ));
        return Ok(inst_inhabited_expr());
    };
    let (q, r) = a_val.ediv_emod(k);
    // `toExpr k` (the quotient or remainder) once, shared by `div_eq'`/`mod_eq'` and
    // `of_var_eq` as in the compiled code; `toExpr b'` is a fresh one there too.
    let value = i(if div { &q } else { &r });
    let h = thm(of_num, [a, b, i(k), value.clone(), h, rfl_true()])?;
    let ctx = get_context(m);
    let args = [ctx, var(m, &x), value, poly(m, p), rfl_true(), h];
    thm(&OF_VAR_EQ, args)
}

fn int_type() -> Expr {
    Expr::r#const(INT.get().clone(), List::nil())
}

/// `mkPowEqProof ka ca? kb cb? c'` (private).
fn mk_pow_eq_proof(
    m: &mut PM<'_, '_>,
    (ka, ca): &(Integer, Option<Eqn>),
    (kb, cb): &(Natural, Option<Eqn>),
    p: &Poly,
) -> Res<Expr> {
    let (x, a, b) = defined(m, p, HPOW.get())?;
    let refl = |k: &Integer| {
        let one = lean_types::lean::level::Level::zero();
        let one = List::from_vec(vec![lean_types::lean::level::Level::succ(one)]);
        let value = crate::data::vocab::expr3::mk_int_lit(&Int::from(k));
        apps(
            Expr::r#const(EQ_REFL.get().clone(), one),
            [int_type(), value],
        )
    };
    let h1 = match ca {
        Some(ca) => {
            let av = get_var_of(m, &a)?;
            var_eq(m, &av, i(ka), ca)?
        }
        None => refl(ka),
    };
    let kb_int = Integer::from(kb.clone());
    let h2 = match cb {
        Some(cb) => {
            let b2 = super::nat::mk_nat_var(goal(m), b.clone())?.fst().clone();
            let bv = get_var_of(m, &b2)?;
            var_eq(m, &bv, i(&kb_int), cb)?
        }
        None => refl(&kb_int),
    };
    let k = Integer::from(&int_pow(&Int::from(ka), &Nat::from(kb)));
    // `toExpr k` once, shared by `pow_eq` and `of_var_eq` as in the compiled code.
    let ek = i(&k);
    let args = [a, b, i(ka), i(&kb_int), ek.clone(), h1, h2, rfl_true()];
    let h = apps(POW_EQ.get().clone(), args);
    let ctx = get_context(m);
    let args = [ctx, var(m, &x), ek, poly(m, p), rfl_true(), h];
    thm(&OF_VAR_EQ, args)
}

/// `EqCnstr.toExprProof c'`
fn eq_proof(m: &mut PM<'_, '_>, c2: &Eqn) -> Res<Expr> {
    caching(m, c2, |m| {
        trace(goal(m), CLS_PROOF.get(), |g| eq_pp(g, &c2.p))?;
        let p = &c2.p;
        let t = rfl_true;
        match &c2.why {
            EqWhy::Common(Why::Given(given)) => eq_proof_of(m, given, p),
            EqWhy::Common(Why::Norm(c)) => {
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    t(),
                    eq_proof(m, c)?,
                ];
                thm(&EQ_NORM, args)
            }
            EqWhy::Common(Why::DivCoeffs(c)) => {
                let k = i(&c.p.gcd_coeffs(c.p.constant()));
                let ctx = get_context(m);
                let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), eq_proof(m, c)?];
                thm(&EQ_COEFF, args)
            }
            EqWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| eq_proof(m, c)),
            EqWhy::Common(Why::CommRingNorm(c, given)) => {
                let h = ring_norm(m, given);
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    h,
                    eq_proof(m, c)?,
                ];
                thm(&EQ_NORM_POLY, args)
            }
            EqWhy::Subst(x, c1, c2) => {
                let (a, b) = (i(&c1.p.coeff(x)), i(&c2.p.coeff(x)));
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [
                    ctx,
                    a,
                    b,
                    p1,
                    p2,
                    p3,
                    t(),
                    eq_proof(m, c1)?,
                    eq_proof(m, c2)?,
                ];
                thm(&EQ_EQ_SUBST2, args)
            }
            EqWhy::OfLeGe(c1, c2) => {
                let ctx = get_context(m);
                let args = [
                    ctx,
                    poly(m, &c1.p),
                    poly(m, &c2.p),
                    t(),
                    le_proof(m, c1)?,
                    le_proof(m, c2)?,
                ];
                thm(&EQ_OF_LE_GE, args)
            }
            EqWhy::OfZeroDvd(c) => {
                let args = [get_context(m), poly(m, &c.p), dvd_proof(m, c)?];
                thm(&EQ_OF_ZERO_DVD, args)
            }
            EqWhy::Mul(Given::Mul { a, known }, cs) => {
                let Some((_, x, _)) = p.split() else {
                    return eq_unexpected(goal(m), p);
                };
                let a = a.as_ref();
                mk_mul_eq_proof(m, x, &Factors { a, known, cs }, p)
            }
            EqWhy::Div(k, y, c) => mk_div_mod_eq_proof(m, k, y.as_ref(), c, p, true),
            EqWhy::Mod(k, y, c) => mk_div_mod_eq_proof(m, k, y.as_ref(), c, p, false),
            EqWhy::Pow(a, b) => mk_pow_eq_proof(m, a, b, p),
            EqWhy::Common(Why::Gone) | EqWhy::Mul(..) => unreachable!("{IN_USE}"),
        }
    })
}

const IN_USE: &str = "one that's in use, with what its proof needs";

/// The proof of the equation `p = 0` that the core or a definition gives.
fn eq_proof_of(m: &mut PM<'_, '_>, given: &Given, p: &Poly) -> Res<Expr> {
    let t = rfl_true;
    match given {
        Given::Zero { a, zero } => {
            crate::grind::proof::mk_eq_proof(goal(m), a.clone(), zero.clone())
        }
        Given::Two { a, b, p: [p1, p2] } => {
            let h = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
            let args = [get_context(m), poly(m, p1), poly(m, p2), poly(m, p), t(), h];
            thm(&EQ_OF_CORE, args)
        }
        Given::ToInt {
            a,
            b,
            thm: to_int,
            sides: [l, r],
        } => {
            let h = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
            let h = Expr::app(to_int.clone(), h);
            let args = [get_context(m), expr(m, l), expr(m, r), poly(m, p), t(), h];
            thm(&EQ_NORM_EXPR, args)
        }
        Given::Defn { e, is } => {
            let x = get_var_of(m, e)?;
            let args = [
                get_context(m),
                var(m, &x),
                expr(m, is),
                poly(m, p),
                t(),
                eq_refl(m, e)?,
            ];
            thm(&EQ_DEF_STRUCT, args)
        }
        Given::DefnNat { h, x, is } => {
            let args = [
                get_context(m),
                var(m, x),
                expr(m, is),
                poly(m, p),
                t(),
                h.clone(),
            ];
            thm(&EQ_DEF2, args)
        }
        Given::DefnCommRing {
            e,
            is,
            p: [p1, p2],
            ring,
        } => {
            let h = ring_norm_by(m, &ring.0, &ring.1);
            let x = get_var_of(m, e)?;
            let ctx = get_context(m);
            let (x, is) = (var(m, &x), expr(m, is));
            let ps = [poly(m, p1), poly(m, p2), poly(m, p)];
            let [p1, p2, p3] = ps;
            thm(
                &EQ_DEF_STRUCT_NORM,
                [ctx, x, is, p1, p2, p3, t(), eq_refl(m, e)?, h],
            )
        }
        Given::DefnNatCommRing {
            h,
            x,
            is,
            p: [p1, p2],
            ring,
        } => {
            let h2 = ring_norm_by(m, &ring.0, &ring.1);
            let ctx = get_context(m);
            let (x, is) = (var(m, x), expr(m, is));
            let ps = [poly(m, p1), poly(m, p2), poly(m, p)];
            let [p1, p2, p3] = ps;
            thm(&EQ_DEF2_NORM, [ctx, x, is, p1, p2, p3, t(), h.clone(), h2])
        }
        _ => unreachable!("{IN_USE}"),
    }
}

fn eq_refl(m: &mut PM<'_, '_>, e: &Expr) -> Res<Expr> {
    mk_eq_refl(meta(goal(m)), e.clone())
}

/// The proof of `e`, which is `True` or `False`: `mkOfEqTrue (← mkEqTrueProof e)`.
fn of_eq_true(m: &mut PM<'_, '_>, e: &Expr) -> Res<Expr> {
    let h = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
    crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
}

/// What a theorem about a split says of what it's on: its polynomials, and `d` where it has a divisibility.
fn pred_args(m: &mut PM<'_, '_>, pred: &CooperPred<Given>) -> Vec<Expr> {
    let mut args = vec![
        get_context(m),
        poly(m, &pred.lower.p),
        poly(m, &pred.upper.p),
    ];
    if let Some(c) = &pred.dvd {
        args.push(poly(m, &c.p));
        args.push(i(&c.d));
    }
    args
}

/// What's said of a split, for a bound from below and one from above, and for these with a divisibility.
type OfSplit = [Thm; 4];

const CASES: OfSplit = [
    &COOPER_LEFT,
    &COOPER_RIGHT,
    &COOPER_DVD_LEFT,
    &COOPER_DVD_RIGHT,
];
const CASE: OfSplit = [
    &COOPER_LEFT_SPLIT,
    &COOPER_RIGHT_SPLIT,
    &COOPER_DVD_LEFT_SPLIT,
    &COOPER_DVD_RIGHT_SPLIT,
];
const BOUND: OfSplit = [
    &COOPER_LEFT_SPLIT_INEQ,
    &COOPER_RIGHT_SPLIT_INEQ,
    &COOPER_DVD_LEFT_SPLIT_INEQ,
    &COOPER_DVD_RIGHT_SPLIT_INEQ,
];
/// That the bound's coefficient divides it: the split's only divisibility, or its first one.
const DIVIDES: OfSplit = [
    &COOPER_LEFT_SPLIT_DVD,
    &COOPER_RIGHT_SPLIT_DVD,
    &COOPER_DVD_LEFT_SPLIT_DVD1,
    &COOPER_DVD_RIGHT_SPLIT_DVD1,
];

/// The theorem of `all` for the split `pred`.
fn on(all: OfSplit, pred: &CooperPred<Given>) -> Expr {
    let at = 2 * usize::from(pred.dvd.is_some()) + usize::from(!pred.left);
    all[at].get().clone()
}

/// The theorem `f`, which is about a split, for its case `s`, `of` and the polynomial `p`.
fn of_split(m: &mut PM<'_, '_>, f: Expr, s: &Split, of: Expr, p: &Poly) -> Res<Expr> {
    let mut args = pred_args(m, &s.pred);
    args.extend([n(&s.k), of, poly(m, p), split_proof(m, s)?, rfl_true()]);
    Ok(apps(f, args))
}

/// `DvdCnstr.toExprProof c'` (private).
fn dvd_proof(m: &mut PM<'_, '_>, c2: &Dvd) -> Res<Expr> {
    caching(m, c2, |m| {
        trace(goal(m), CLS_PROOF.get(), |g| dvd_pp(g, &c2.d, &c2.p))?;
        let (d, p) = (&c2.d, &c2.p);
        let t = rfl_true;
        match &c2.why {
            DvdWhy::Common(Why::Given(Given::Core(e))) => of_eq_true(m, e),
            DvdWhy::Common(Why::Given(Given::DvdOfNat {
                e,
                thm: to_int,
                d,
                a,
            })) => {
                let h = Expr::app(to_int.clone(), of_eq_true(m, e)?);
                let d = i(&d.clone().into());
                let args = [get_context(m), d, expr(m, a), poly(m, p), t(), h];
                thm(&DVD_NORM_EXPR, args)
            }
            DvdWhy::Common(Why::Norm(c)) => {
                let ctx = get_context(m);
                let args = [
                    ctx,
                    i(&c.d),
                    poly(m, &c.p),
                    poly(m, p),
                    t(),
                    dvd_proof(m, c)?,
                ];
                thm(&DVD_NORM, args)
            }
            DvdWhy::Common(Why::DivCoeffs(c)) => {
                let g = c.p.gcd_coeffs(&c.d);
                let g = i(&if c.d.is_below_zero() { -g } else { g });
                let ctx = get_context(m);
                let (p1, p3) = (poly(m, &c.p), poly(m, p));
                thm(
                    &DVD_COEFF,
                    [ctx, i(&c.d), p1, i(d), p3, g, t(), dvd_proof(m, c)?],
                )
            }
            DvdWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| dvd_proof(m, c)),
            DvdWhy::Common(Why::CommRingNorm(c, given)) => {
                let h = ring_norm(m, given);
                let ctx = get_context(m);
                let args = [ctx, i(&c.d), poly(m, &c.p), poly(m, p), h, dvd_proof(m, c)?];
                thm(&DVD_NORM_POLY, args)
            }
            DvdWhy::Elim(c) => {
                let ctx = get_context(m);
                let (p1, p3) = (poly(m, &c.p), poly(m, p));
                thm(
                    &DVD_ELIM,
                    [ctx, i(&c.d), p1, i(d), p3, t(), dvd_proof(m, c)?],
                )
            }
            DvdWhy::SolveCombine(c1, c2) => {
                let (d1, a1) = dvd_get_d_a(goal(m), c1)?;
                let (d2, a2) = dvd_get_d_a(goal(m), c2)?;
                let (g, alpha, beta) = gcd_ext(&(a1 * &d2), &(a2 * &d1));
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [
                    ctx,
                    i(&d1),
                    p1,
                    i(&d2),
                    p2,
                    i(d),
                    p3,
                    i(&g),
                    i(&alpha),
                    i(&beta),
                ];
                let h = apps(DVD_SOLVE_COMBINE.get().clone(), args);
                Ok(apps(h, [t(), dvd_proof(m, c1)?, dvd_proof(m, c2)?]))
            }
            DvdWhy::SolveElim(c1, c2) => {
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let h = apps(
                    DVD_SOLVE_ELIM.get().clone(),
                    [ctx, i(&c1.d), p1, i(&c2.d), p2, i(d), p3, t()],
                );
                Ok(apps(h, [dvd_proof(m, c1)?, dvd_proof(m, c2)?]))
            }
            DvdWhy::OfEq(x, c) => {
                let ctx = get_context(m);
                let (x, p1, p3) = (var(m, x), poly(m, &c.p), poly(m, p));
                thm(&DVD_OF_EQ, [ctx, x, p1, i(d), p3, t(), eq_proof(m, c)?])
            }
            DvdWhy::Subst(x, c1, c2) => {
                let ctx = get_context(m);
                let x = var(m, x);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let h = apps(
                    EQ_DVD_SUBST.get().clone(),
                    [ctx, x, p1, i(&c2.d), p2, i(d), p3, t()],
                );
                Ok(apps(h, [eq_proof(m, c1)?, dvd_proof(m, c2)?]))
            }
            DvdWhy::Cooper1(s) => of_split(m, on(DIVIDES, &s.pred), s, i(d), p),
            DvdWhy::Cooper2(s) if s.pred.dvd.is_some() => {
                let f = match s.pred.left {
                    true => &COOPER_DVD_LEFT_SPLIT_DVD2,
                    false => &COOPER_DVD_RIGHT_SPLIT_DVD2,
                };
                of_split(m, f.get().clone(), s, i(d), p)
            }
            DvdWhy::Cooper2(_) => throw_error(
                goal(m),
                m!("`grind` internal error, unexpected `cooper₂` proof"),
            ),
            DvdWhy::Common(Why::Given(_) | Why::Gone) => unreachable!("{IN_USE}"),
        }
    })
}

/// `LeCnstr.toExprProof c'` (private).
fn le_proof(m: &mut PM<'_, '_>, c2: &Le) -> Res<Expr> {
    caching(m, c2, |m| {
        trace(goal(m), CLS_PROOF.get(), |g| le_pp(g, &c2.p))?;
        let p = &c2.p;
        let t = rfl_true;
        match &c2.why {
            LeWhy::Common(Why::Given(given)) => le_proof_of(m, given, p),
            LeWhy::Common(Why::Norm(c)) => {
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    t(),
                    le_proof(m, c)?,
                ];
                thm(&LE_NORM, args)
            }
            LeWhy::Common(Why::DivCoeffs(c)) => {
                let k = i(&c.p.gcd_of_coeffs().into());
                let ctx = get_context(m);
                let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), le_proof(m, c)?];
                thm(&LE_COEFF, args)
            }
            LeWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| le_proof(m, c)),
            LeWhy::Common(Why::CommRingNorm(c, given)) => {
                let h = ring_norm(m, given);
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    h,
                    le_proof(m, c)?,
                ];
                thm(&LE_NORM_POLY, args)
            }
            LeWhy::Combine(c1, c2) => {
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [ctx, p1, p2, p3, t(), le_proof(m, c1)?, le_proof(m, c2)?];
                thm(&LE_COMBINE, args)
            }
            LeWhy::CombineDivCoeffs(c1, c2, k) => {
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [
                    ctx,
                    p1,
                    p2,
                    p3,
                    i(k),
                    t(),
                    le_proof(m, c1)?,
                    le_proof(m, c2)?,
                ];
                thm(&LE_COMBINE_COEFF, args)
            }
            LeWhy::Subst(x, c1, c2) => {
                let f = match c1.p.coeff(x).is_below_zero() {
                    false => &EQ_LE_SUBST_NONNEG,
                    true => &EQ_LE_SUBST_NONPOS,
                };
                let ctx = get_context(m);
                let x = var(m, x);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [ctx, x, p1, p2, p3, t(), eq_proof(m, c1)?, le_proof(m, c2)?];
                thm(f, args)
            }
            LeWhy::OfLeDiseq(c1, c2) => {
                let ctx = get_context(m);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [ctx, p1, p2, p3, t(), le_proof(m, c1)?, diseq_proof(m, c2)?];
                thm(&LE_OF_LE_DISEQ, args)
            }
            LeWhy::DvdTight { neg, by, of } => {
                let f = match neg {
                    true => &DVD_NEG_LE_TIGHT,
                    false => &DVD_LE_TIGHT,
                };
                let ctx = get_context(m);
                let ps = [poly(m, &by.p), poly(m, &of.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [
                    ctx,
                    i(&by.d),
                    p1,
                    p2,
                    p3,
                    t(),
                    dvd_proof(m, by)?,
                    le_proof(m, of)?,
                ];
                thm(f, args)
            }
            LeWhy::OfDiseqSplit(c, h, Given::DiseqSplit { dec_var, .. }) => {
                let q = c.p.add_const(&Integer::ONE);
                let h = unsat_proof(m, h)?;
                let vars = get_curr_vars(m)?;
                let zero = crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0));
                let ty = crate::data::vocab::expr3::mk_int_le(denote_poly(&vars, &q), zero);
                let h_not = without_decision(ty, &h, dec_var);
                let ctx = get_context(m);
                let ps = [poly(m, &c.p), poly(m, &q), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [ctx, p1, p2, p3, t(), diseq_proof(m, c)?, h_not];
                thm(&DISEQ_SPLIT_RESOLVE, args)
            }
            LeWhy::Cooper(s) => {
                let pred = &s.pred;
                let of = if pred.left { &pred.upper } else { &pred.lower };
                of_split(m, on(BOUND, pred), s, i(&of.p.lead_coeff()), p)
            }
            LeWhy::Common(Why::Gone) | LeWhy::OfDiseqSplit(..) => unreachable!("{IN_USE}"),
        }
    })
}

/// `fun h : ty => proof`, whose `h` is the decision `x`.
fn without_decision(ty: Expr, proof: &Expr, x: &FVarId) -> Expr {
    let xs = LArray::from_vec(vec![Expr::fvar(x.clone())]);
    let body = slean_leanobj::abstract_::abstract_(proof, &xs);
    Expr::lam(H.get().clone(), ty, body, BinderInfo::Default)
}

/// The proof of the bound `p ≤ 0` that the core gives, or that's decided.
fn le_proof_of(m: &mut PM<'_, '_>, given: &Given, p: &Poly) -> Res<Expr> {
    use crate::grind::goal_types::{mk_eq_false_proof, mk_eq_true_proof};
    use crate::meta::app_builder::exports;
    let t = rfl_true;
    match given {
        Given::Core(e) => of_eq_true(m, e),
        Given::CoreNeg { e, p: p1 } => {
            let h = mk_eq_false_proof(goal(m), e.clone())?;
            let h = exports::mk_of_eq_false(meta(goal(m)), h)?;
            thm(&LE_NEG, [get_context(m), poly(m, p1), poly(m, p), t(), h])
        }
        Given::LeToInt {
            e,
            pos,
            thm: to_int,
            sides: [l, r],
        } => {
            let h = if *pos {
                let h = mk_eq_true_proof(goal(m), e.clone())?;
                exports::mk_of_eq_true_core_e(e.clone(), h)
            } else {
                let h = mk_eq_false_proof(goal(m), e.clone())?;
                exports::mk_of_eq_false_core_e(e.clone(), h)
            };
            let h = Expr::app(to_int.clone(), h);
            let args = [get_context(m), expr(m, l), expr(m, r), poly(m, p), t(), h];
            thm(&LE_NORM_EXPR, args)
        }
        Given::OfNatNonneg(a) => {
            let f = Expr::r#const(TO_NAT_NONNEG.get().clone(), List::nil());
            Ok(Expr::app(f, a.clone()))
        }
        Given::Bound(h) => Ok(h.clone()),
        Given::Decided(h) => Ok(Expr::fvar(h.clone())),
        _ => unreachable!("{IN_USE}"),
    }
}

/// `DiseqCnstr.toExprProof c'` (private).
fn diseq_proof(m: &mut PM<'_, '_>, c2: &Diseq) -> Res<Expr> {
    caching(m, c2, |m| {
        let p = &c2.p;
        let t = rfl_true;
        match &c2.why {
            DiseqWhy::Common(Why::Given(Given::Zero { a, zero })) => {
                crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), zero.clone())
            }
            DiseqWhy::Common(Why::Given(Given::Two { a, b, p: [p1, p2] })) => {
                let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
                let args = [get_context(m), poly(m, p1), poly(m, p2), poly(m, p), t(), h];
                thm(&DISEQ_OF_CORE, args)
            }
            DiseqWhy::Common(Why::Given(Given::ToInt {
                a,
                b,
                thm: to_int,
                sides: [l, r],
            })) => {
                let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
                let h = Expr::app(to_int.clone(), h);
                let args = [get_context(m), expr(m, l), expr(m, r), poly(m, p), t(), h];
                thm(&NOT_EQ_NORM_EXPR, args)
            }
            DiseqWhy::Common(Why::Norm(c)) => {
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    t(),
                    diseq_proof(m, c)?,
                ];
                thm(&DISEQ_NORM, args)
            }
            DiseqWhy::Neg(c) => {
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    t(),
                    diseq_proof(m, c)?,
                ];
                thm(&DISEQ_NEG, args)
            }
            DiseqWhy::Common(Why::DivCoeffs(c)) => {
                let k = i(&c.p.gcd_coeffs(c.p.constant()));
                let ctx = get_context(m);
                let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), diseq_proof(m, c)?];
                thm(&DISEQ_COEFF, args)
            }
            DiseqWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| diseq_proof(m, c)),
            DiseqWhy::Common(Why::CommRingNorm(c, given)) => {
                let h = ring_norm(m, given);
                let args = [
                    get_context(m),
                    poly(m, &c.p),
                    poly(m, p),
                    h,
                    diseq_proof(m, c)?,
                ];
                thm(&DISEQ_NORM_POLY, args)
            }
            DiseqWhy::Subst(x, c1, c2) => {
                let ctx = get_context(m);
                let x = var(m, x);
                let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
                let [p1, p2, p3] = ps;
                let args = [
                    ctx,
                    x,
                    p1,
                    p2,
                    p3,
                    t(),
                    eq_proof(m, c1)?,
                    diseq_proof(m, c2)?,
                ];
                thm(&EQ_DISEQ_SUBST, args)
            }
            DiseqWhy::Common(Why::Given(_) | Why::Gone) => unreachable!("{IN_USE}"),
        }
    })
}

/// `CooperSplit.toExprProof s` (private).
fn split_proof(m: &mut PM<'_, '_>, s: &Split) -> Res<Expr> {
    caching(m, s, |m| {
        let (hs, refuted) = match &s.why {
            SplitWhy::Decided(Given::Decided(h)) => return Ok(Expr::fvar(h.clone())),
            SplitWhy::Last(hs, Given::Last { refuted, .. }) => (hs, refuted),
            _ => unreachable!("{IN_USE}"),
        };
        let pred = &*s.pred;
        let cases = pred.num_cases();
        if Natural::from(hs.len() + 1) != cases {
            return unexpected_cases(m, pred, hs.len(), &cases);
        }
        let mut args = pred_args(m, pred);
        args.extend([n(&cases), rfl_true()]);
        args.extend([le_proof(m, &pred.lower)?, le_proof(m, &pred.upper)?]);
        if let Some(c) = &pred.dvd {
            args.push(dvd_proof(m, c)?);
        }
        let base = apps(on(CASES, pred), args);
        let args = pred_args(m, pred);
        let case = apps(on(CASE, pred), args);
        let mut k = cases - Natural::ONE;
        let mut result = apps(OR_OVER_CASES.get().clone(), [n(&k), case.clone(), base]);
        for (x, h) in refuted.iter().zip(hs) {
            let ty = Expr::app(case.clone(), n(&k));
            let h = unsat_proof(m, h)?;
            result = Expr::app(result, without_decision(ty, &h, x));
            k = k - Natural::ONE;
        }
        Ok(result)
    })
}

/// The error that a split has another number of cases than was refuted.
fn unexpected_cases(
    m: &mut PM<'_, '_>,
    pred: &CooperPred<Given>,
    refuted: usize,
    cases: &Natural,
) -> Res<Expr> {
    let of_text = crate::core::rt::message::of_text;
    let a = le_pp(goal(m), &pred.lower.p)?;
    let b = le_pp(goal(m), &pred.upper.p)?;
    let c = match &pred.dvd {
        Some(c) => dvd_pp(goal(m), &c.d, &c.p)?,
        None => m!(""),
    };
    throw_error(
        goal(m),
        m!(
            "`grind` internal error, unexpected number of cases at `CooperSplit` hs.size: ",
            of_text(&refuted.to_string()),
            ", n: ",
            of_text(&cases.to_string()),
            ", left: ",
            of_text(if pred.left { "true" } else { "false" }),
            "\nc₁: ",
            a,
            "\nc₂: ",
            b,
            "\nc₃: ",
            c
        ),
    )
}

/// `UnsatProof.toExprProofCore h` (private): the proof of `False`.
fn unsat_proof(m: &mut PM<'_, '_>, h: &Unsat) -> Res<Expr> {
    let t = rfl_true;
    match h {
        Unsat::Le(c) => {
            let args = [get_context(m), poly(m, &c.p), t(), le_proof(m, c)?];
            thm(&LE_UNSAT, args)
        }
        Unsat::Dvd(c) => {
            let args = [
                get_context(m),
                i(&c.d),
                poly(m, &c.p),
                t(),
                dvd_proof(m, c)?,
            ];
            thm(&DVD_UNSAT, args)
        }
        Unsat::Eq(c) if c.p.is_unsat_eq() => {
            let args = [get_context(m), poly(m, &c.p), t(), eq_proof(m, c)?];
            thm(&EQ_UNSAT, args)
        }
        Unsat::Eq(c) => {
            let k = i(&c.p.gcd_of_coeffs().into());
            let args = [get_context(m), poly(m, &c.p), k, t(), eq_proof(m, c)?];
            thm(&EQ_UNSAT_COEFF, args)
        }
        Unsat::Diseq(c) => {
            let args = [get_context(m), poly(m, &c.p), t(), diseq_proof(m, c)?];
            thm(&DISEQ_UNSAT, args)
        }
        Unsat::Cooper(c1, c2, c3) => {
            let Some((c, ..)) = c3.p.split() else {
                return dvd_unexpected(goal(m), &c3.d, &c3.p);
            };
            let (_, alpha, beta) = gcd_ext(c, &c3.d);
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, &c3.p)];
            let [p1, p2, p3] = ps;
            let args = [ctx, p1, p2, p3, i(&c3.d), i(&alpha), i(&beta)];
            let h = apps(COOPER_UNSAT.get().clone(), args);
            Ok(apps(
                h,
                [t(), le_proof(m, c1)?, le_proof(m, c2)?, dvd_proof(m, c3)?],
            ))
        }
    }
}

/// `CollectDecVarsM.run h.collectDecVars`: the decisions that `h` depends on, some more than once; how many constraints it comes from; and how
/// often one that was seen is named again.
pub(super) fn collect_dec_vars(h: &Unsat) -> (Vec<FVarId>, usize, usize) {
    let mut found = Vec::new();
    let mut again = 0;
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let mut left: Vec<Cnstr> = h.named().into_vec();
    while let Some(c) = left.pop() {
        if !seen.insert(c.at()) {
            again += 1;
            continue;
        }
        match c.given() {
            Some(Given::Decided(h)) => found.push(h.clone()),
            Some(Given::DiseqSplit { dec_vars, .. } | Given::Last { dec_vars, .. }) => {
                found.extend(dec_vars.iter().cloned());
            }
            _ => {}
        }
        match &c {
            // (what refuted the other case was looked at then)
            Cnstr::Le(c) if matches!(c.why, LeWhy::OfDiseqSplit(..)) => {}
            // (Lean goes to what the split is of, and not to the pair of bounds that's shared by all its cases)
            Cnstr::Split(s) => left.extend(Cnstr::from(&s.pred).named()),
            _ => left.extend(c.named()),
        }
    }
    (found, seen.len(), again)
}

// ---------------------------------------------------------------------------------------------
// The proof's context: the declarations of each order of the variables bound by `let`s (`withProofContext`, `mkContext`,
// `mkRingContext`), then `UnsatProof.toExprProof` and `setInconsistent`.
// ---------------------------------------------------------------------------------------------

names! {
    C_RARRAY = "Lean.RArray";
    C_INT_LIN_EXPR = "Int.Internal.Linear.Expr";
    C_INT_LIN_POLY = "Int.Internal.Linear.Poly";
    C_CR_EXPR = "Lean.Grind.CommRing.Expr";
    C_CR_POLY = "Lean.Grind.CommRing.Poly";
    N_CTX_E = "e";
    N_CTX_P = "p";
    N_CTX_CTX = "ctx";
    N_CTX_RE = "re";
    N_CTX_RP = "rp";
    N_CTX_RCTX = "rctx";
}

/// `RArray Int`
fn rarray_int() -> Expr {
    let us = List::from_vec(vec![lean_types::lean::level::Level::zero()]);
    Expr::app(Expr::r#const(C_RARRAY.get().clone(), us), int_type())
}

/// `h` with the context `ctx` bound to `vars` by a `let`, if it has it.
fn over_context(
    g: &mut GoalM<'_>,
    h: Expr,
    ctx: &Expr,
    name: Name,
    vars: &LArray<Expr>,
) -> Res<Expr> {
    let_in(h, ctx, name, || {
        Ok((
            rarray_int(),
            to_context_expr_core(meta(g), vars, &int_type())?,
        ))
    })
}

/// `mkContext ctxVar epoch? vars decls h` (private): the declarations `decls` of one order of the variables, `vars`, bound by `let`s around
/// `h`, with their variables numbered anew without gaps, and that order's context, if `h` has it. The names of an order before the current
/// one end in its number.
fn mk_context(
    g: &mut GoalM<'_>,
    ctx: &Expr,
    epoch: Option<usize>,
    vars: &Vars,
    decls: &Decls,
    h: Expr,
) -> Res<Expr> {
    let name = |n: &Name| match epoch {
        None => n.clone(),
        Some(i) => slean_init::core_data::init::meta::defs::name_append_index_after(
            n.clone(),
            Nat::small(i),
        ),
    };
    let mut used: BTreeSet<Natural> = decls.vars.iter().map(|(x, _)| x.clone()).collect();
    for (p, _) in decls.polys.iter() {
        used.extend(p.terms().iter().map(|(_, x)| x.clone()));
    }
    let found = decls.exprs.iter();
    let found = found.fold(FoundVars::empty(), |found, (e, _)| collect(&e.0, found));
    used.extend(found_vars_to_array(&found).iter().map(Natural::from));
    let used: Vec<Natural> = used.into_iter().collect();
    let old: LArray<Nat> = used.iter().map(Nat::from).collect();
    let fvar = |x| {
        decls
            .vars
            .get(x)
            .cloned()
            .unwrap_or_else(inst_inhabited_expr)
    };
    let fvars: LArray<Expr> = used.iter().map(fvar).collect();
    let ids: LArray<Expr> = (0..used.len())
        .map(|i| nat_to_expr(&Nat::small(i)))
        .collect();
    let h = crate::data::vocab::expr2::replace_fvars(&h, &fvars, &ids);
    let rename = mk_var_rename(&old);
    let exprs = decls.exprs.iter().map(|(e, x)| {
        let e = expr_rename_vars(e.0.clone(), &rename);
        (int_of_linear_expr(e), x)
    });
    let h = lets(h, exprs, &name(N_CTX_E.get()), C_INT_LIN_EXPR.get());
    let new = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
    let polys = decls.polys.iter();
    let polys = polys.map(|(p, x)| (poly_to_expr(&p.rename(new)), x));
    let h = lets(h, polys, &name(N_CTX_P.get()), C_INT_LIN_POLY.get());
    over_context(g, h, ctx, name(N_CTX_CTX.get()), &vars_at(vars, &old))
}

/// `mkRingContext h` (private): the declarations of `Int`'s ring, if cutsat used it, as in [`mk_context`].
fn mk_ring_context(m: &mut PM<'_, '_>, h: Expr) -> Res<Expr> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context;
    if !get(m.g)?.used_comm_ring() {
        return Ok(h);
    }
    let Some(ring) = get_int_ring_id_q(m.g)?.get().cloned() else {
        return Ok(h);
    };
    let all = {
        let ctx = Context::mk(ring, false);
        let mut r = lean_obj::monad::ReaderLayer::new(&ctx, m.g.reborrow());
        let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(&mut r)?;
        let vars = crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st);
        Vars::cast_ref(vars).clone()
    };
    let mut used: BTreeSet<Natural> = vars_of_terms(&m.ring_exprs).collect();
    used.extend(m.ring_polys.iter().flat_map(|(p, _)| vars_of_poly(p)));
    let used: Vec<Natural> = used.into_iter().collect();
    let renamed = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
    let used: LArray<Nat> = used.iter().map(Nat::from).collect();
    let rename = mk_var_rename(&used);
    let h = lets(
        h,
        terms(&m.ring_exprs, &rename),
        N_CTX_RE.get(),
        C_CR_EXPR.get(),
    );
    let polys = m.ring_polys.iter();
    let polys = polys.map(|(p, x)| (poly_expr(&renamed_poly(p, renamed)), x));
    let h = lets(h, polys, N_CTX_RP.get(), C_CR_POLY.get());
    let name = N_CTX_RCTX.get().clone();
    over_context(m.g, h, &m.ring_ctx, name, &vars_at(&all, &used))
}

/// `withProofContext x` (private): `x` in a fresh `ProofM`, its declarations then bound by [`mk_ring_context`] and, for each order of the
/// variables, by [`mk_context`].
fn with_proof_context(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut PM<'_, '_>) -> Res<Expr>,
) -> Res<Expr> {
    type History = PersistentArray<Prod<Vars, VarMap>>;
    let before = PersistentArrayExt::size(History::cast_ref(get(g)?.vars_history())).clone();
    let mut ctxs: Vec<Expr> = before.cut().times().map(|()| fresh_fvar(g)).collect();
    ctxs.push(fresh_fvar(g));
    let ring_ctx = fresh_fvar(g);
    let decls = ctxs.iter().map(|_| Decls::default()).collect();
    let mut m = PM {
        g,
        ctxs,
        epoch: before,
        ring_ctx,
        cache: FxHashMap::default(),
        decls,
        ring_polys: Map::default(),
        ring_exprs: Map::default(),
    };
    let h = x(&mut m)?;
    let mut h = mk_ring_context(&mut m, h)?;
    let PM { g, ctxs, decls, .. } = m;
    let st = get(g)?;
    let history = History::cast_ref(st.vars_history());
    for (i, (ctx, decls)) in ctxs.iter().zip(&decls).enumerate() {
        let (epoch, vars) = match i + 1 < ctxs.len() {
            true => (Some(i), at(history, &Nat::small(i)).fst().clone()),
            false => (None, Vars::cast_ref(st.vars()).clone()),
        };
        h = mk_context(g, ctx, epoch, &vars, decls, h)?;
    }
    Ok(h)
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
pub(super) fn unsat_to_expr_proof(g: &mut GoalM<'_>, h: &Unsat) -> Res<Expr> {
    with_proof_context(g, |pm| unsat_proof(pm, h))
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
pub(super) fn set_inconsistent(g: &mut GoalM<'_>, h: Unsat) -> Res<()> {
    if get(g)?.case_splits() {
        called(beats::CONFLICT);
        super::store::change(g, |s| s.set_conflict(h))
    } else {
        let p = unsat_to_expr_proof(g, &h)?;
        crate::grind::types_misc::close_goal(g, p)
    }
}

/// `toContextExprCore vars type` (private): the variables' `RArray` over `type` (`0` when there
/// are none).
pub fn to_context_expr_core(
    m: &mut lean_types::monad::MetaM<'_>,
    vars: &LArray<Expr>,
    ty: &Expr,
) -> Res<Expr> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    let zero = crate::data::vocab::expr3::mk_int_lit(&lean_obj::Int::from_i64(0));
    crate::sym::arith::to_expr::mk_context(m, ty, &zero, &v)
}

/// `getIntRingId?` (`Cutsat/CommRing.lean`): the commutative-ring id of `Int`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getIntRingId?", boxed, red_arg(x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_int_ring_id_q(g: &mut GoalM<'_>) -> Res<LOption<Nat>> {
    let int = crate::sym::sym_m::get_int_expr(crate::grind::handles::sym(g))?;
    crate::grind::arith::comm_ring::ring_id::get_comm_ring_id(g, int)
}

/// A program's own `ProofM`, for the one function of it that has a symbol.
#[path = "proof/entry.rs"]
pub mod entry;

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "proof/derived.rs"]
pub mod derived;
