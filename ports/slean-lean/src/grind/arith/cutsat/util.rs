//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Util.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's state access, variables and
//! occurrences, the partial model's evaluation, and the constraints' printing, denotation and
//! triviality tests. What's asked of a constraint is asked of its polynomial, in the engine's form ([`slean_base::linear`]). A function that
//! a program calls by name is given Lean's: it asks the same, or takes Lean's own steps on that where a block would take longer.

use super::known::{Eqn, Given};
use super::store::read;
use crate::core::rt::message::of_text;
use crate::data::panic::persistent_expr;
use crate::grind::arith::util::{is_int_type, is_nat_type, quote_if_arith_term};
use crate::grind::handles::{Res, called, config, meta, throw_error};
use crate::m;
use crate::sym::arith::to_expr::int_to_expr;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, DvdCnstr, EqCnstr, LeCnstr, State,
};
use lean_types::lean::meta::tactic::grind::types::SolverExtension;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_base::heartbeats::{as_int, int};
use slean_base::linear::Poly;
use slean_base::number::{Cut, Integer, Natural};
use slean_base::rational::Rational;
use slean_base::ring::Poly as RingPoly;
use slean_base::sync::Arc;
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{CooperPred, Kind, Unsat, stored};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

lean_obj::global! {
    /// `cutsatExt`, the solver extension `builtin_initialize` registers (Types.lean).
    pub static CUTSAT_EXT: SolverExtension<State> = "l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt";
}

names! {
    FIN = "Fin";
    BIT_VEC = "BitVec";
    UINT8 = "UInt8";
    UINT16 = "UInt16";
    UINT32 = "UInt32";
    UINT64 = "UInt64";
    USIZE = "USize";
    INT8 = "Int8";
    INT16 = "Int16";
    INT32 = "Int32";
    INT64 = "Int64";
    ISIZE = "ISize";
}

/// The typed containers of cutsat's state (its fields are generic objects in lean-types).
pub type Vars = PersistentArray<Expr>;
pub type VarMap = PersistentHashMap<ExprPtr, Nat>;
pub type VarSet = TreeSet<Nat>;

pub fn vars(s: &State) -> &Vars {
    Vars::cast_ref(s.vars())
}

pub fn var_map(s: &State) -> &VarMap {
    VarMap::cast_ref(s.var_map())
}

pub fn occurs(s: &State) -> &PersistentArray<VarSet> {
    PersistentArray::cast_ref(s.occurs())
}

/// An element of the arrays in cutsat's state, and its type's default.
pub trait Element: Value {
    fn default_element() -> Self;
}
impl Element for VarSet {
    fn default_element() -> VarSet {
        TreeSet::empty()
    }
}
impl Element for Boxed<bool> {
    fn default_element() -> Self {
        Boxed::new(false)
    }
}
impl Element for Prod<Vars, VarMap> {
    fn default_element() -> Self {
        Prod::new(PersistentArray::empty(), PersistentHashMap::empty())
    }
}

/// `a[i]!` of a persistent array: the element, or Lean's report and the type's default.
pub fn at<T: Element>(a: &PersistentArray<T>, i: &Nat) -> T {
    crate::data::panic::persistent_elem(a, i, T::default_element)
}

/// `cutsatExt.id`: where its state is among `sstates`.
pub(crate) fn ext_id() -> Cut {
    CUTSAT_EXT.get().id().cut()
}

// ----- state

/// `get'`: cutsat's state in the goal (`cutsatExt.getState`).
pub fn get(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    Ok(g.with_state(|goal| {
        let states = goal.to_goal_state().sstates().as_slice();
        State::cast_ref(id.of(states).expect("cutsat's solver state")).clone()
    }))
}

/// `modify' f` (`cutsatExt.modifyState f`): the state taken out of the goal's solver states,
/// updated, and put back (in place when nothing else holds them).
pub fn modify(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    crate::grind::goal_types::modify_solver_state(g, ext_id(), |s| {
        f(State::from_obj(s)).into_obj()
    });
}

// ----- types

/// `isSupportedType type`: `Nat`, `Int`, `Fin _`, `BitVec _`, and the fixed-width integers.
pub fn is_supported_type(_g: &mut GoalM<'_>, ty: Expr) -> Res<bool> {
    Ok(supported_type(&ty))
}

pub fn supported_type(ty: &Expr) -> bool {
    if is_nat_type(ty) || is_int_type(ty) {
        return true;
    }
    let (head, args) = spine(ty);
    if app_of(&head, &args, FIN.get(), 1).is_some()
        || app_of(&head, &args, BIT_VEC.get(), 1).is_some()
    {
        return true;
    }
    [
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        UINT64.get(),
        USIZE.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
        ISIZE.get(),
    ]
    .into_iter()
    .any(|c| app_of(&head, &args, c, 0).is_some())
}

/// `isCutsatType type`: cutsat is on (`lia`) and supports `type`.
pub fn is_cutsat_type(g: &mut GoalM<'_>, ty: Expr) -> Res<bool> {
    Ok(config(g).lia() && supported_type(&ty))
}

/// `canBeEvaluated α`: the embedded values of `α`'s numerals can be computed (its modulus is
/// known).
pub fn can_be_evaluated(g: &mut GoalM<'_>, ty: &Expr) -> Res<bool> {
    let (head, args) = spine(ty);
    if let Some([n]) = app_of(&head, &args, FIN.get(), 1) {
        return crate::meta::lit_values::is_nat_value(meta(g), n);
    }
    if let Some([w]) = app_of(&head, &args, BIT_VEC.get(), 1) {
        return crate::meta::lit_values::is_nat_value(meta(g), w);
    }
    Ok([
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        UINT64.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
    ]
    .into_iter()
    .any(|c| app_of(&head, &args, c, 0).is_some()))
}

/// `inconsistent`: the goal or cutsat's state is inconsistent.
pub fn inconsistent(g: &mut GoalM<'_>) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(g)? {
        return Ok(true);
    }
    read(g, |c| c.conflict().is_some())
}

// ----- variables

/// `getVar x`: the term variable `x` denotes.
pub fn entry_get_var(g: &mut GoalM<'_>, x: &Nat) -> Res<Expr> {
    Ok(persistent_expr(vars(&get(g)?), x))
}

/// `getVar x`
pub fn get_var(g: &mut GoalM<'_>, x: &Natural) -> Res<Expr> {
    entry_get_var(g, &Nat::from(x))
}

/// `hasVar e`: `e` already has a cutsat variable.
pub fn has_var(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(var_map(&get(g)?).contains(&ExprPtr::mk(e.clone())))
}

/// `isIntTerm e`.
pub fn is_int_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    has_var(g, e)
}

/// `eliminated x`: `x` was eliminated with an equality.
pub fn entry_eliminated(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    Ok(elim_eq(g, &x.into())?.is_some())
}

/// `elimEqs[x]!`: the equation that eliminates `x`.
pub(super) fn elim_eq(g: &mut GoalM<'_>, x: &Natural) -> Res<Option<Eqn>> {
    read(g, |c| c.elims.get(x).cloned())
}

/// `resetAssignmentFrom x`: the assignment of every variable from `x` on dropped.
pub(super) fn reset_assignment_from(g: &mut GoalM<'_>, x: &Natural) -> Res<()> {
    called(beats::RESET);
    super::store::change(g, |c| c.values.keep(x))
}

// ----- printing and denotation

pub(super) fn int_msg(k: &Integer) -> MessageData {
    of_text(&k.to_string())
}

/// `quoteIfArithTerm (← getVar x)`
pub(super) fn var_msg(g: &mut GoalM<'_>, x: &Natural) -> Res<MessageData> {
    Ok(quote_if_arith_term(get_var(g, x)?))
}

/// `Poly.pp p`.
pub fn poly_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let one = Integer::ONE;
    let mut r: Option<MessageData> = None;
    for (k, x) in p.terms() {
        let x = var_msg(g, x)?;
        r = Some(match r {
            None if *k == one => x,
            None => m!(int_msg(k), "*", x),
            Some(r) if *k == one => m!(r, " + ", x),
            Some(r) => m!(r, " + ", int_msg(k), "*", x),
        });
    }
    let k = p.constant();
    Ok(match r {
        None => int_msg(k),
        Some(r) if k.is_zero() => r,
        Some(r) => m!(r, " + ", int_msg(k)),
    })
}

/// `Poly.denoteExpr ctx p` (Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean) with `ctx` the
/// variables' terms.
pub fn denote_poly(vars: &Vars, p: &Poly) -> Expr {
    use crate::data::vocab::expr3::{mk_int_add, mk_int_mul};
    let one = Integer::ONE;
    let number = |k: &Integer| int_to_expr(&Int::from(k));
    let mut r: Option<Expr> = None;
    for (k, x) in p.terms() {
        let x = persistent_expr(vars, &Nat::from(x));
        let t = if *k == one {
            x
        } else {
            mk_int_mul(number(k), x)
        };
        r = Some(match r {
            None => t,
            Some(r) => mk_int_add(r, t),
        });
    }
    let k = p.constant();
    match r {
        None => number(k),
        Some(r) if k.is_zero() => r,
        Some(r) => mk_int_add(r, number(k)),
    }
}

/// `Poly.denoteExpr' p`: `p` over the variables' terms.
pub fn poly_denote_expr(g: &mut GoalM<'_>, p: &Poly) -> Res<Expr> {
    Ok(denote_poly(vars(&get(g)?), p))
}

// ----- the split depth of stored constraints

/// `markStored c`: a constraint that's stored now, and wasn't before, has the split depth of the current goal.
pub(super) fn mark_stored<C: Kind<Given> + Clone>(g: &mut GoalM<'_>, c: Arc<C>) -> Res<Arc<C>> {
    let depth = crate::grind::hoist::get_goal_stack_depth(g)?;
    Ok(stored(c, (&depth).into()))
}

/// `markStored` of each kind of constraint, for a program that calls it by name.
macro_rules! mark_stored_entries {
    ($($(#[$lean:meta])* $entry:ident: $kind:ty;)*) => {$(
        /// `markStored c`
        $(#[$lean])* pub fn $entry(g: &mut GoalM<'_>, c: $kind) -> Res<$kind> {
            if c.depth_q().get().is_some() {
                return Ok(c);
            }
            let depth = crate::grind::hoist::get_goal_stack_depth(g)?;
            Ok(c.with_depth_q(LOption::some(depth)))
        }
    )*};
}

mark_stored_entries! {
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    eq_mark_stored: EqCnstr;
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    dvd_mark_stored: DvdCnstr;
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    le_mark_stored: LeCnstr;
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    diseq_mark_stored: DiseqCnstr;
}

/// `throwUnexpected` of a constraint that's shown as `pp`.
fn throw_unexpected<T>(g: &mut GoalM<'_>, pp: MessageData) -> Res<T> {
    let msg = m!(
        "`grind` internal error, unexpected",
        crate::data::vocab::message::indent_d(pp)
    );
    throw_error(g, msg)
}

/// `DvdCnstr.isTrivial c`.
pub fn dvd_is_trivial(d: &Integer, p: &Poly) -> bool {
    match p.as_num() {
        Some(k) => int(k.ediv_emod(d).1).is_zero(),
        None => *d == Integer::ONE,
    }
}

/// `DvdCnstr.pp c`.
pub fn dvd_pp(g: &mut GoalM<'_>, d: &Integer, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(int_msg(d), " ∣ ", p))
}

/// `DvdCnstr.throwUnexpected c`.
pub fn dvd_unexpected<T>(g: &mut GoalM<'_>, d: &Integer, p: &Poly) -> Res<T> {
    let pp = dvd_pp(g, d, p)?;
    let msg = m!(
        "`grind` internal error, unexpected",
        crate::data::vocab::message::indent_d(pp),
        " "
    );
    throw_error(g, msg)
}

/// `DiseqCnstr.isTrivial c`.
pub fn diseq_is_trivial(p: &Poly) -> bool {
    match p.as_num() {
        Some(k) => !k.is_zero(),
        None => {
            let k = as_int(&p.gcd_of_coeffs()).clone().into();
            !int(p.constant().ediv_emod(&k).1).is_zero()
        }
    }
}

/// `DiseqCnstr.pp c`.
pub fn diseq_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " ≠ 0"))
}

/// `DiseqCnstr.throwUnexpected c`.
pub fn diseq_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = diseq_pp(g, p)?;
    throw_unexpected(g, pp)
}

/// `LeCnstr.pp c`.
pub fn le_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " ≤ 0"))
}

/// `LeCnstr.throwUnexpected c`.
pub fn le_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = le_pp(g, p)?;
    throw_unexpected(g, pp)
}

/// `EqCnstr.pp c`.
pub fn eq_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " = 0"))
}

/// `EqCnstr.throwUnexpected c`.
pub fn eq_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = eq_pp(g, p)?;
    throw_unexpected(g, pp)
}

// ----- occurrences

/// `getOccursOf x`.
pub fn get_occurs_of(g: &mut GoalM<'_>, x: &Nat) -> Res<VarSet> {
    Ok(at(occurs(&get(g)?), x))
}

pub fn nat_cmp(a: &Nat, b: &Nat) -> std::cmp::Ordering {
    a.cmp(b)
}

/// `addOcc x y`: `y` added to the occurrences of `x`.
pub fn add_occ(g: &mut GoalM<'_>, x: Nat, y: Nat) -> Res<()> {
    if get_occurs_of(g, &x)?.contains(nat_cmp, &y) {
        return Ok(());
    }
    modify(g, |s| {
        let occs = PersistentArray::<VarSet>::from_obj(s.occurs().clone());
        // (in place, where nothing else holds the state)
        let s = s.with_occurs(Obj::boxed(0));
        let occs =
            crate::data::data::persistent_array::modify(occs, &x, |ys| ys.insert(nat_cmp, y));
        s.with_occurs(occs.into_obj())
    });
    Ok(())
}

/// `Poly.updateOccs p`: the leading variable added to the occurrences of the others.
pub fn poly_update_occs(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    let Some((_, y, rest)) = p.split() else {
        return throw_error(
            g,
            crate::core::rt::message::of_str(
                "`grind` internal error, unexpected constant polynomial",
            ),
        );
    };
    let y = Nat::from(y);
    rest.iter()
        .try_for_each(|(_, x)| add_occ(g, Nat::from(x), y.clone()))
}

// ----- the partial model

/// `Poly.eval? p`: `p`'s value under the assignment, `none` when it has unassigned variables.
pub fn poly_eval_q(g: &mut GoalM<'_>, p: &Poly) -> Res<Option<Rational>> {
    let v = read(g, |c| p.eval(|x| c.values.get(x)))?;
    called(match v {
        Some(_) => beats::eval(p.terms().len()),
        None => beats::NO_VALUE,
    });
    Ok(v)
}

/// What `holds` says of the value of `p`.
fn satisfied(g: &mut GoalM<'_>, p: &Poly, holds: impl Fn(&Rational) -> bool) -> Res<LBool> {
    Ok(match poly_eval_q(g, p)?.map(|v| holds(&v)) {
        None => LBool::Undef,
        Some(true) => LBool::True,
        Some(false) => LBool::False,
    })
}

/// `DvdCnstr.satisfied c`.
pub fn dvd_satisfied(g: &mut GoalM<'_>, d: &Integer, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| {
        *v.denominator() == Natural::ONE && int(v.numerator().ediv_emod(d).1).is_zero()
    })
}

/// `Poly.satisfiedLe p`.
pub fn poly_satisfied_le(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v <= Rational::ZERO)
}

/// `DiseqCnstr.satisfied c`.
pub fn diseq_satisfied(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v != Rational::ZERO)
}

/// `EqCnstr.satisfied c`.
pub fn eq_satisfied(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v == Rational::ZERO)
}

/// `Poly.findVarToSubst p`: a monomial `k*x` of `p` whose `x` was eliminated by `c`.
pub(super) fn find_var_to_subst(
    g: &mut GoalM<'_>,
    p: &Poly,
) -> Res<Option<(Integer, Natural, Eqn)>> {
    let found = read(g, |c| {
        p.terms().iter().enumerate().find_map(|(i, (k, x))| {
            let eq = c.elims.get(x)?;
            called(beats::found(i));
            Some((k.clone(), x.clone(), Arc::clone(eq)))
        })
    })?;
    if found.is_none() {
        called(beats::looked(p.terms().len()));
    }
    Ok(found)
}

// ----- Cooper splits and conflicts

/// `CooperSplitPred.pp pred`.
pub fn cooper_pp<G>(g: &mut GoalM<'_>, pred: &CooperPred<G>) -> Res<MessageData> {
    let a = le_pp(g, &pred.lower.p)?;
    let b = le_pp(g, &pred.upper.p)?;
    let c = match &pred.dvd {
        Some(c) => dvd_pp(g, &c.d, &c.p)?,
        None => crate::core::rt::message::of_str("none"),
    };
    Ok(m!(a, ", ", b, ", ", c))
}

/// `UnsatProof.pp h`.
pub fn unsat_pp<G>(g: &mut GoalM<'_>, h: &Unsat<G>) -> Res<MessageData> {
    match h {
        Unsat::Le(c) => le_pp(g, &c.p),
        Unsat::Eq(c) => eq_pp(g, &c.p),
        Unsat::Dvd(c) => dvd_pp(g, &c.d, &c.p),
        Unsat::Diseq(c) => diseq_pp(g, &c.p),
        Unsat::Cooper(a, b, c) => {
            let a = le_pp(g, &a.p)?;
            let b = le_pp(g, &b.p)?;
            let c = dvd_pp(g, &c.d, &c.p)?;
            Ok(m!(a, ", ", b, ", ", c))
        }
    }
}

// ----- `Int.Internal.Linear.Poly` predicates

// ---------------------------------------------------------------------------------------------
// Cutsat/CommRing.lean: the nonlinear-polynomial probes.
// ---------------------------------------------------------------------------------------------

names! {
    NL_HMUL = "HMul.hMul";
    NL_HPOW = "HPow.hPow";
}

fn is_app_of_name(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    let mut f = e;
    while let lean_types::lean::expr::ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    matches!(f.view(), lean_types::lean::expr::ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `Poly.isNonlinear p` (`Cutsat/CommRing.lean`): whether a variable of `p` denotes a product or a
/// power.
pub fn poly_is_nonlinear(g: &mut GoalM<'_>, p: &Poly) -> Res<bool> {
    for (_, x) in p.terms() {
        // (Lean looks it up twice, and a variable that isn't there is reported each time)
        let (x, again) = (get_var(g, x)?, get_var(g, x)?);
        if is_app_of_name(&x, NL_HMUL.get()) || is_app_of_name(&again, NL_HPOW.get()) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `Poly.getGeneration p` (`Cutsat/CommRing.lean`): the largest generation of `p`'s
/// variables' terms (`0` without variables).
pub fn poly_get_generation(g: &mut GoalM<'_>, p: &Poly) -> Res<Nat> {
    let mut acc = Nat::small(0);
    for (_, x) in p.terms() {
        let x = get_var(g, x)?;
        let of = crate::grind::goal_types::get_generation(g, &x)?;
        acc = if of > acc { of } else { acc };
    }
    Ok(acc)
}

names! {
    CLS_LIA_ASSERT_NONLINEAR = "grind.lia.assert.nonlinear";
}

/// `Poly.normCommRing? p` (`Cutsat/CommRing.lean`): a nonlinear `p` normalized through `Int`'s
/// commutative ring: the reified ring term, its ring polynomial, and the cutsat polynomial of its
/// (internalized) denotation; `none` when nothing changes.
pub fn poly_norm_comm_ring(
    g: &mut GoalM<'_>,
    p: &Poly,
) -> Res<Option<((RingExpr, RingPoly), Poly)>> {
    if !poly_is_nonlinear(g, p)? {
        return Ok(None);
    }
    let Some(ring_id) = super::proof::get_int_ring_id_q(g)?.get().cloned() else {
        return Ok(None);
    };
    crate::grind::arith::comm_ring::types::ring_m_run(g, ring_id, |r| {
        let e = poly_denote_expr(r.inner_mut(), p)?;
        let e = crate::sym::canon::sym_canon(crate::grind::handles::sym(r.inner_mut()), e)?;
        let e = crate::sym::sym_m::share_common(crate::grind::handles::sym(r.inner_mut()), e)?;
        let generation = poly_get_generation(r.inner_mut(), p)?;
        let Some(re) = crate::grind::arith::comm_ring::reify::reify_q(r, e, true)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let Some(p1) = crate::grind::arith::comm_ring::safe_poly::to_poly_q(r, &re)? else {
            return Ok(None);
        };
        let e1 = crate::sym::arith::denote_expr::denote_poly(
            &mut crate::grind::arith::comm_ring::arith_insts::RingArith(r),
            &p1,
        )?;
        let e1 = crate::grind::simp::preprocess_light(r.inner_mut(), e1)?;
        crate::grind::internalize::internalize_impl(
            r.inner_mut(),
            e1.clone(),
            generation,
            LOption::some(crate::grind::arith::util::get_int_module_virtual_parent()),
        )?;
        let p2 = super::var::to_poly(r.inner_mut(), e1)?;
        if *p == p2 {
            return Ok(None);
        }
        modify(r.inner_mut(), |s| s.with_used_comm_ring(true));
        crate::grind::handles::trace(r.inner_mut(), CLS_LIA_ASSERT_NONLINEAR.get(), |g| {
            let a = poly_pp(g, p)?;
            let b = poly_pp(g, &p2)?;
            Ok(m!(a, " ===> ", b))
        })?;
        Ok(Some(((re, p1), p2)))
    })
}
