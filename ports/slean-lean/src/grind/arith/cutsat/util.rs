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
use crate::grind::handles::{Res, called, config, meta, once, throw_error};
use crate::m;
use crate::meta::arena::OffTheCount;
use crate::sym::arith::to_expr::int_to_expr;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::closure::Closure;
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Poly as LPoly, PolyView};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as LRingPoly};
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplitPred, DiseqCnstr, DvdCnstr, EqCnstr, LeCnstr, State, UnsatProof, UnsatProofView,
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
use slean_init::arith::init::data::int::linear::{self as by_name, block, lean_poly};
use slean_init::arith::init::data::rat::basic::lean_rat;
use slean_init::tactics::init::grind::ring::comm_solver::lean_poly as lean_ring_poly;
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    self, CooperPred, DiseqWhy, DvdWhy, EqWhy, Kind, LeWhy, Unsat, Why, stored,
};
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.get'", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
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

/// `modify' f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.modify'", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn modify_closure(g: &mut GoalM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify(g, |s| State::from_obj(f.into_apply1(s.into_obj())));
    Ok(())
}

// ----- types

/// `isSupportedType type`: `Nat`, `Int`, `Fin _`, `BitVec _`, and the fixed-width integers.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isSupportedType", boxed, red_arg(x0, x8 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isCutsatType", boxed, red_arg(x0, x3 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn is_cutsat_type(g: &mut GoalM<'_>, ty: Expr) -> Res<bool> {
    Ok(config(g).lia() && supported_type(&ty))
}

/// `canBeEvaluated α`: the embedded values of `α`'s numerals can be computed (its modulus is
/// known).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.canBeEvaluated", boxed, red_arg(x0 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.inconsistent", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn inconsistent(g: &mut GoalM<'_>) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(g)? {
        return Ok(true);
    }
    read(g, |c| c.conflict().is_some())
}

// ----- variables

/// `getVars`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getVars", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_vars(g: &mut GoalM<'_>) -> Res<Obj> {
    Ok(get(g)?.vars().clone())
}

/// `getVar x`: the term variable `x` denotes.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getVar", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_get_var(g: &mut GoalM<'_>, x: &Nat) -> Res<Expr> {
    Ok(persistent_expr(vars(&get(g)?), x))
}

/// `getVar x`
pub fn get_var(g: &mut GoalM<'_>, x: &Natural) -> Res<Expr> {
    entry_get_var(g, &Nat::from(x))
}

/// `hasVar e`: `e` already has a cutsat variable.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.hasVar", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn has_var(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(var_map(&get(g)?).contains(&ExprPtr::mk(e.clone())))
}

/// `isIntTerm e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isIntTerm", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn is_int_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    has_var(g, e)
}

/// `eliminated x`: `x` was eliminated with an equality.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.eliminated", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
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

/// `resetAssignmentFrom`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.resetAssignmentFrom", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_reset_assignment_from(g: &mut GoalM<'_>, x: Nat) -> Res<()> {
    super::store::change(g, |c| c.values.keep(&(&x).into()))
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

/// `Poly.pp`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_pp(g: &mut GoalM<'_>, p: LPoly) -> Res<MessageData> {
    poly_pp(g, &block(&p))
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

/// `Poly.denoteExpr'`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.denoteExpr'", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_denote_expr(g: &mut GoalM<'_>, p: LPoly) -> Res<Expr> {
    poly_denote_expr(g, &block(&p))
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

fn zero_expr() -> Expr {
    crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0))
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

/// `DvdCnstr.isTrivial`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.isTrivial", boxed)]
pub fn entry_dvd_is_trivial(c: &DvdCnstr) -> bool {
    match c.p().view() {
        PolyView::Num { k } => k.emod(c.d()) == Int::from_i64(0),
        _ => *c.d() == Int::from_i64(1),
    }
}

/// `DvdCnstr.pp c`.
pub fn dvd_pp(g: &mut GoalM<'_>, d: &Integer, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(int_msg(d), " ∣ ", p))
}

/// `DvdCnstr.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_dvd_pp(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<MessageData> {
    dvd_pp(g, &c.d().into(), &block(c.p()))
}

/// `DvdCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dvd_denote_expr(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, &block(c.p()))?;
    Ok(crate::data::vocab::expr3::mk_int_dvd(int_to_expr(c.d()), p))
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

/// `DvdCnstr.throwUnexpected`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn dvd_throw_unexpected(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<Obj> {
    dvd_unexpected(g, &c.d().into(), &block(c.p()))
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

/// `DiseqCnstr.isTrivial`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.isTrivial", boxed)]
pub fn entry_diseq_is_trivial(c: &DiseqCnstr) -> bool {
    let zero = Int::from_i64(0);
    match c.p().view() {
        PolyView::Num { k } => *k != zero,
        PolyView::Add { k, p, .. } => {
            // (`gcdCoeffs'`: until it's 1)
            let (mut gcd, mut rest) = (k.nat_abs(), p);
            while gcd != Nat::small(1)
                && let PolyView::Add { k, p, .. } = rest.view()
            {
                (gcd, rest) = (gcd.gcd(&k.nat_abs()), p);
            }
            by_name::get_const(rest).emod(&gcd.to_int()) != zero
        }
    }
}

/// `DiseqCnstr.pp c`.
pub fn diseq_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " ≠ 0"))
}

/// `DiseqCnstr.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_diseq_pp(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<MessageData> {
    diseq_pp(g, &block(c.p()))
}

/// `DiseqCnstr.throwUnexpected c`.
pub fn diseq_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = diseq_pp(g, p)?;
    throw_unexpected(g, pp)
}

/// `DiseqCnstr.throwUnexpected`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn diseq_throw_unexpected(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<Obj> {
    diseq_unexpected(g, &block(c.p()))
}

/// `DiseqCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn diseq_denote_expr(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<Expr> {
    use crate::data::vocab::expr3::{mk_int_eq, mk_not};
    let p = poly_denote_expr(g, &block(c.p()))?;
    Ok(mk_not(mk_int_eq(p, zero_expr())))
}

/// `LeCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.isTrivial", boxed)]
pub fn le_is_trivial(c: &LeCnstr) -> bool {
    by_name::is_valid_le(c.p())
}

/// `LeCnstr.pp c`.
pub fn le_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " ≤ 0"))
}

/// `LeCnstr.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_le_pp(g: &mut GoalM<'_>, c: LeCnstr) -> Res<MessageData> {
    le_pp(g, &block(c.p()))
}

/// `LeCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn le_denote_expr(g: &mut GoalM<'_>, c: LeCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, &block(c.p()))?;
    Ok(crate::data::vocab::expr3::mk_int_le(p, zero_expr()))
}

/// `LeCnstr.throwUnexpected c`.
pub fn le_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = le_pp(g, p)?;
    throw_unexpected(g, pp)
}

/// `LeCnstr.throwUnexpected`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn le_throw_unexpected(g: &mut GoalM<'_>, c: LeCnstr) -> Res<Obj> {
    le_unexpected(g, &block(c.p()))
}

/// `EqCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.isTrivial", boxed)]
pub fn eq_is_trivial(c: &EqCnstr) -> bool {
    poly_is_zero(c.p())
}

/// `EqCnstr.pp c`.
pub fn eq_pp(g: &mut GoalM<'_>, p: &Poly) -> Res<MessageData> {
    let p = poly_pp(g, p)?;
    Ok(m!(p, " = 0"))
}

/// `EqCnstr.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_eq_pp(g: &mut GoalM<'_>, c: EqCnstr) -> Res<MessageData> {
    eq_pp(g, &block(c.p()))
}

/// `EqCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn eq_denote_expr(g: &mut GoalM<'_>, c: EqCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, &block(c.p()))?;
    Ok(crate::data::vocab::expr3::mk_int_eq(p, zero_expr()))
}

/// `EqCnstr.throwUnexpected c`.
pub fn eq_unexpected<T>(g: &mut GoalM<'_>, p: &Poly) -> Res<T> {
    let pp = eq_pp(g, p)?;
    throw_unexpected(g, pp)
}

/// `EqCnstr.throwUnexpected`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn eq_throw_unexpected(g: &mut GoalM<'_>, c: EqCnstr) -> Res<Obj> {
    eq_unexpected(g, &block(c.p()))
}

// ----- occurrences

/// `getOccursOf x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getOccursOf", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_occurs_of(g: &mut GoalM<'_>, x: &Nat) -> Res<VarSet> {
    Ok(at(occurs(&get(g)?), x))
}

pub fn nat_cmp(a: &Nat, b: &Nat) -> std::cmp::Ordering {
    a.cmp(b)
}

/// `addOcc x y`: `y` added to the occurrences of `x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.addOcc", boxed, red_arg(x0, x1, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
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

/// `Poly.updateOccs`' entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.updateOccs", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_poly_update_occs(g: &mut GoalM<'_>, p: LPoly) -> Res<()> {
    poly_update_occs(g, &block(&p))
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

/// `Poly.eval?`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.eval?", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_eval_q(g: &mut GoalM<'_>, p: LPoly) -> Res<LOption<Rat>> {
    let v = once(poly_eval_q(g, &block(&p)))?;
    let _off = OffTheCount::from_here();
    Ok(LOption::from_option(v.as_ref().map(lean_rat)))
}

/// `DvdCnstr.isUnsat c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.isUnsat", boxed)]
pub fn dvd_is_unsat(c: DvdCnstr) -> bool {
    by_name::is_unsat_dvd(c.d().clone(), c.p())
}

/// `LeCnstr.isUnsat c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.isUnsat", boxed)]
pub fn le_is_unsat(c: &LeCnstr) -> bool {
    by_name::is_unsat_le(c.p())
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

/// `DvdCnstr.satisfied`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn entry_dvd_satisfied(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<LBool> {
    once(dvd_satisfied(g, &c.d().into(), &block(c.p())))
}

/// `Poly.satisfiedLe p`.
pub fn poly_satisfied_le(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v <= Rational::ZERO)
}

/// `Poly.satisfiedLe`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.satisfiedLe", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn entry_poly_satisfied_le(g: &mut GoalM<'_>, p: LPoly) -> Res<LBool> {
    once(poly_satisfied_le(g, &block(&p)))
}

/// `LeCnstr.satisfied c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn le_satisfied(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LBool> {
    once(poly_satisfied_le(g, &block(c.p())))
}

/// `DiseqCnstr.satisfied c`.
pub fn diseq_satisfied(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v != Rational::ZERO)
}

/// `DiseqCnstr.satisfied`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn entry_diseq_satisfied(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<LBool> {
    once(diseq_satisfied(g, &block(c.p())))
}

/// `EqCnstr.satisfied c`.
pub fn eq_satisfied(g: &mut GoalM<'_>, p: &Poly) -> Res<LBool> {
    satisfied(g, p, |v| *v == Rational::ZERO)
}

/// `EqCnstr.satisfied`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn entry_eq_satisfied(g: &mut GoalM<'_>, c: EqCnstr) -> Res<LBool> {
    once(eq_satisfied(g, &block(c.p())))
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

/// `Poly.findVarToSubst`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.findVarToSubst", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn poly_find_var_to_subst(
    g: &mut GoalM<'_>,
    p: LPoly,
) -> Res<LOption<Prod<Int, Prod<Nat, EqCnstr>>>> {
    let Some((k, x, c)) = once(find_var_to_subst(g, &block(&p)))? else {
        return Ok(LOption::none());
    };
    let c = super::store::known(g, |known| known.lean_eq(&c));
    let _off = OffTheCount::from_here();
    let of = Prod::new(Nat::from(&x), c);
    Ok(LOption::some(Prod::new(Int::from(&k), of)))
}

// ----- Cooper splits and conflicts

/// The constraints that `pred` names, for what goes by their polynomials alone.
fn bare_pred(pred: &CooperSplitPred) -> CooperPred<()> {
    CooperPred {
        left: pred.left(),
        lower: bare_le(pred.c1()),
        upper: bare_le(pred.c2()),
        dvd: pred.c3_q().get().map(bare_dvd),
    }
}

fn bare_le(c: &LeCnstr) -> cnstr::LeRef<()> {
    cnstr::le(block(c.p()), LeWhy::Common(Why::Given(())))
}

fn bare_dvd(c: &DvdCnstr) -> cnstr::DvdRef<()> {
    let (d, p, why) = (c.d().into(), block(c.p()), DvdWhy::Common(Why::Given(())));
    cnstr::dvd(d, p, why)
}

/// `CooperSplitPred.numCases pred`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.numCases", boxed)]
pub fn cooper_num_cases(pred: &CooperSplitPred) -> Nat {
    let bound = if pred.left() { pred.c1() } else { pred.c2() };
    let a = by_name::lead_coeff(bound.p());
    let Some(c3) = pred.c3_q().get() else {
        return a.nat_abs();
    };
    let ad = a.mul(c3.d());
    let of = ad.ediv(&ad.gcd(&by_name::lead_coeff(c3.p())).to_int());
    // (`Int.lcm`)
    let (a, of) = (a.nat_abs(), of.nat_abs());
    let g = a.gcd(&of);
    if g.is_zero() { g } else { a.mul(&of).div(&g) }
}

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

/// `CooperSplitPred.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_cooper_pp(g: &mut GoalM<'_>, pred: CooperSplitPred) -> Res<MessageData> {
    cooper_pp(g, &bare_pred(&pred))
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

/// `UnsatProof.pp`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_unsat_pp(g: &mut GoalM<'_>, h: UnsatProof) -> Res<MessageData> {
    let h: Unsat<()> = match h.view() {
        UnsatProofView::Le { c } => Unsat::Le(bare_le(c)),
        UnsatProofView::Eq { c } => {
            let (p, why) = (block(c.p()), EqWhy::Common(Why::Given(())));
            Unsat::Eq(cnstr::eqn(p, why))
        }
        UnsatProofView::Dvd { c } => Unsat::Dvd(bare_dvd(c)),
        UnsatProofView::Diseq { c } => {
            let (p, why) = (block(c.p()), DiseqWhy::Common(Why::Given(())));
            Unsat::Diseq(cnstr::diseq(p, why))
        }
        UnsatProofView::Cooper { c1, c2, c3 } => {
            Unsat::Cooper(bare_le(c1), bare_le(c2), bare_dvd(c3))
        }
    };
    unsat_pp(g, &h)
}

// ----- `Int.Internal.Linear.Poly` predicates

/// `Poly.isZero p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isZero", boxed)]
pub fn poly_is_zero(p: &LPoly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == Int::from_i64(0))
}

/// `Poly.isSorted p`: the variables decrease strictly.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isSorted", boxed)]
pub fn poly_is_sorted(p: &LPoly) -> bool {
    let mut prev: Option<&Nat> = None;
    let mut p = p;
    while let PolyView::Add { v: y, p: rest, .. } = p.view() {
        if let Some(x) = prev
            && x <= y
        {
            return false;
        }
        prev = Some(y);
        p = rest;
    }
    true
}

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

/// `Poly.isNonlinear`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isNonlinear", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_is_nonlinear(g: &mut GoalM<'_>, p: &LPoly) -> Res<bool> {
    poly_is_nonlinear(g, &block(p))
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

/// `Poly.getGeneration`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.getGeneration", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_get_generation(g: &mut GoalM<'_>, p: LPoly) -> Res<Nat> {
    poly_get_generation(g, &block(&p))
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

/// `Poly.normCommRing?`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.normCommRing?", boxed)]
pub fn poly_norm_comm_ring_q(
    g: &mut GoalM<'_>,
    p: LPoly,
) -> Res<LOption<Prod<RingExpr, Prod<LRingPoly, LPoly>>>> {
    let r = poly_norm_comm_ring(g, &block(&p))?;
    let r = r.map(|((re, rp), p)| Prod::new(re, Prod::new(lean_ring_poly(&rp), lean_poly(&p))));
    Ok(LOption::from_option(r))
}
