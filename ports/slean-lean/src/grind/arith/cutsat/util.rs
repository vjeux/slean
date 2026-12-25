//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Util.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's state access, variables and
//! occurrences, the partial model's evaluation, the split depth stored constraints record
//! (`markStored`), and the constraints' printing, denotation and triviality tests.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use crate::core::rt::message::of_text;
use crate::grind::arith::util::{is_int_type, is_nat_type, quote_if_arith_term, shrink};
use crate::grind::handles::{Res, config, meta, throw_error};
use crate::m;
use crate::sym::arith::to_expr::int_to_expr;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::closure::Closure;
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::data::rat::basic::Rat;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplitPred, DiseqCnstr, DvdCnstr, EqCnstr, LeCnstr, State, UnsatProof, UnsatProofView,
};
use lean_types::lean::meta::tactic::grind::types::SolverExtension;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::arith::init::data::int::linear as poly_ops;
use slean_init::arith::init::data::rat::basic as rat;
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

pub fn elim_eqs(s: &State) -> &PersistentArray<LOption<EqCnstr>> {
    PersistentArray::cast_ref(s.elim_eqs())
}

pub fn occurs(s: &State) -> &PersistentArray<VarSet> {
    PersistentArray::cast_ref(s.occurs())
}

pub fn assignment(s: &State) -> &PersistentArray<Rat> {
    PersistentArray::cast_ref(s.assignment())
}

/// A variable index (`Var := Nat`) as an array position; one past a machine word is past every array.
pub fn idx(x: &Nat) -> usize {
    x.to_small().unwrap_or(usize::MAX)
}

/// An element of the arrays in cutsat's state, and its type's default.
pub trait Element: Value {
    fn default_element() -> Self;
}
impl Element for Expr {
    fn default_element() -> Expr {
        crate::data::vocab::expr_consts::inst_inhabited_expr()
    }
}
impl Element for Rat {
    fn default_element() -> Self {
        rat_of_int(&Int::from_i64(0))
    }
}
impl<T: Value> Element for LOption<T> {
    fn default_element() -> Self {
        LOption::none()
    }
}
impl<T: Value> Element for PersistentArray<T> {
    fn default_element() -> Self {
        PersistentArray::empty()
    }
}
impl Element for VarSet {
    fn default_element() -> VarSet {
        TreeSet::empty()
    }
}
impl Element for lean_types::Boxed<bool> {
    fn default_element() -> Self {
        lean_types::Boxed::new(false)
    }
}
impl Element for Prod<Vars, VarMap> {
    fn default_element() -> Self {
        Prod::new(PersistentArray::empty(), PersistentHashMap::empty())
    }
}

/// `a[i]!` of a persistent array: the element, or Lean's report and the type's default.
pub fn at<T: Element>(a: &PersistentArray<T>, i: usize) -> T {
    crate::data::panic::persistent_elem(a, &Nat::small(i), T::default_element)
}

pub(crate) fn ext_id() -> usize {
    idx(CUTSAT_EXT.get().id())
}

// ----- state

/// `get'`: cutsat's state in the goal (`cutsatExt.getState`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.get'", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    Ok(g.with_state(|goal| {
        State::cast_ref(
            goal.to_goal_state()
                .sstates()
                .get(id)
                .expect("cutsat's solver state"),
        )
        .clone()
    }))
}

/// `modify' f` (`cutsatExt.modifyState f`): the state taken out of the goal's solver states,
/// updated, and put back (in place when nothing else holds them).
pub fn modify(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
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
    Ok(get(g)?.conflict_q().get().is_some())
}

// ----- variables

/// `getVars`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getVars", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_vars(g: &mut GoalM<'_>) -> Res<Obj> {
    Ok(get(g)?.vars().clone())
}

/// `getVar x`: the term variable `x` denotes.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getVar", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_var(g: &mut GoalM<'_>, x: &Nat) -> Res<Expr> {
    Ok(at(vars(&get(g)?), idx(x)))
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
pub fn eliminated(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    Ok(at(elim_eqs(&get(g)?), idx(x)).get().is_some())
}

/// `resetAssignmentFrom x`: the assignment of every variable from `x` on dropped.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.resetAssignmentFrom", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn reset_assignment_from(g: &mut GoalM<'_>, x: Nat) -> Res<()> {
    modify(g, |s| {
        let a = s.assignment().clone();
        s.with_assignment(shrink(a, &x))
    });
    Ok(())
}

// ----- printing and denotation

fn int_msg(k: &Int) -> MessageData {
    of_text(&k.to_string())
}

/// `Poly.pp p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn poly_pp(g: &mut GoalM<'_>, p: Poly) -> Res<MessageData> {
    match p.view() {
        PolyView::Num { k } => Ok(int_msg(k)),
        PolyView::Add { k, v, p } => {
            let x = quote_if_arith_term(get_var(g, v)?);
            let r = if *k == Int::from_i64(1) {
                x
            } else {
                m!(int_msg(k), "*", x)
            };
            poly_pp_go(g, r, p)
        }
    }
}

fn poly_pp_go(g: &mut GoalM<'_>, mut r: MessageData, mut p: &Poly) -> Res<MessageData> {
    loop {
        match p.view() {
            PolyView::Num { k } => {
                return Ok(if *k == Int::from_i64(0) {
                    r
                } else {
                    m!(r, " + ", int_msg(k))
                });
            }
            PolyView::Add { k, v, p: rest } => {
                let x = quote_if_arith_term(get_var(g, v)?);
                r = if *k == Int::from_i64(1) {
                    m!(r, " + ", x)
                } else {
                    m!(r, " + ", int_msg(k), "*", x)
                };
                p = rest;
            }
        }
    }
}

/// `Poly.denoteExpr ctx p` (Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean) with `ctx` the
/// variables' terms.
pub fn denote_poly(vars: &Vars, p: &Poly) -> Expr {
    let var = |x: &Nat| at(vars, idx(x));
    let one = Int::from_i64(1);
    let (mut r, mut p) = match p.view() {
        PolyView::Num { k } => return int_to_expr(k),
        PolyView::Add { k, v, p } if *k == one => (var(v), p),
        PolyView::Add { k, v, p } => (
            crate::data::vocab::expr3::mk_int_mul(int_to_expr(k), var(v)),
            p,
        ),
    };
    loop {
        match p.view() {
            PolyView::Num { k } if *k == Int::from_i64(0) => return r,
            PolyView::Num { k } => return crate::data::vocab::expr3::mk_int_add(r, int_to_expr(k)),
            PolyView::Add { k, v, p: rest } => {
                let m = if *k == one {
                    var(v)
                } else {
                    crate::data::vocab::expr3::mk_int_mul(int_to_expr(k), var(v))
                };
                r = crate::data::vocab::expr3::mk_int_add(r, m);
                p = rest;
            }
        }
    }
}

/// `Poly.denoteExpr' p`: `p` over the variables' terms.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.denoteExpr'", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn poly_denote_expr(g: &mut GoalM<'_>, p: Poly) -> Res<Expr> {
    Ok(denote_poly(vars(&get(g)?), &p))
}

// ----- the split depth of stored constraints

/// `some (← getGoalStackDepth)`.
fn stored_depth(g: &mut GoalM<'_>) -> Res<LOption<Nat>> {
    Ok(LOption::some(crate::grind::hoist::get_goal_stack_depth(g)?))
}

/// `EqCnstr.markStored c`: the split depth of the current goal recorded in `c`, unless `c` was
/// already stored.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn eq_mark_stored(g: &mut GoalM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    if c.depth_q().get().is_some() {
        return Ok(c);
    }
    Ok(c.with_depth_q(stored_depth(g)?))
}

/// `DvdCnstr.markStored c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn dvd_mark_stored(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<DvdCnstr> {
    if c.depth_q().get().is_some() {
        return Ok(c);
    }
    Ok(c.with_depth_q(stored_depth(g)?))
}

/// `LeCnstr.markStored c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn le_mark_stored(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LeCnstr> {
    if c.depth_q().get().is_some() {
        return Ok(c);
    }
    Ok(c.with_depth_q(stored_depth(g)?))
}

/// `DiseqCnstr.markStored c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.markStored", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn diseq_mark_stored(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<DiseqCnstr> {
    if c.depth_q().get().is_some() {
        return Ok(c);
    }
    Ok(c.with_depth_q(stored_depth(g)?))
}

fn throw_unexpected<T>(g: &mut GoalM<'_>, pp: MessageData) -> Res<T> {
    let msg = m!(
        "`grind` internal error, unexpected",
        crate::data::vocab::message::indent_d(pp)
    );
    throw_error(g, msg)
}

/// `DvdCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.isTrivial", boxed)]
pub fn dvd_is_trivial(c: &DvdCnstr) -> bool {
    match c.p().view() {
        PolyView::Num { k } => k.emod(c.d()) == Int::from_i64(0),
        _ => *c.d() == Int::from_i64(1),
    }
}

/// `DvdCnstr.pp c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dvd_pp(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<MessageData> {
    let p = poly_pp(g, c.p().clone())?;
    Ok(m!(int_msg(c.d()), " ∣ ", p))
}

/// `DvdCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dvd_denote_expr(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, c.p().clone())?;
    Ok(crate::data::vocab::expr3::mk_int_dvd(int_to_expr(c.d()), p))
}

/// `DvdCnstr.throwUnexpected c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn dvd_throw_unexpected(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<Obj> {
    let pp = dvd_pp(g, c)?;
    let msg = m!(
        "`grind` internal error, unexpected",
        crate::data::vocab::message::indent_d(pp),
        " "
    );
    throw_error(g, msg)
}

/// `DiseqCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.isTrivial", boxed)]
pub fn diseq_is_trivial(c: &DiseqCnstr) -> bool {
    match c.p().view() {
        PolyView::Num { k } => *k != Int::from_i64(0),
        _ => poly_ops::get_const(c.p()).emod(&gcd_coeffs_prime(c.p()).to_int()) != Int::from_i64(0),
    }
}

/// `DiseqCnstr.pp c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn diseq_pp(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<MessageData> {
    let p = poly_pp(g, c.p().clone())?;
    Ok(m!(p, " ≠ 0"))
}

/// `DiseqCnstr.throwUnexpected c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn diseq_throw_unexpected(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<Obj> {
    let pp = diseq_pp(g, c)?;
    throw_unexpected(g, pp)
}

/// `DiseqCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn diseq_denote_expr(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, c.p().clone())?;
    Ok(crate::data::vocab::expr3::mk_not(
        crate::data::vocab::expr3::mk_int_eq(
            p,
            crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
        ),
    ))
}

/// `LeCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.isTrivial", boxed)]
pub fn le_is_trivial(c: &LeCnstr) -> bool {
    matches!(c.p().view(), PolyView::Num { k } if *k <= Int::from_i64(0))
}

/// `LeCnstr.pp c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn le_pp(g: &mut GoalM<'_>, c: LeCnstr) -> Res<MessageData> {
    let p = poly_pp(g, c.p().clone())?;
    Ok(m!(p, " ≤ 0"))
}

/// `LeCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn le_denote_expr(g: &mut GoalM<'_>, c: LeCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, c.p().clone())?;
    Ok(crate::data::vocab::expr3::mk_int_le(
        p,
        crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
    ))
}

/// `LeCnstr.throwUnexpected c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn le_throw_unexpected(g: &mut GoalM<'_>, c: LeCnstr) -> Res<Obj> {
    let pp = le_pp(g, c)?;
    throw_unexpected(g, pp)
}

/// `EqCnstr.isTrivial c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.isTrivial", boxed)]
pub fn eq_is_trivial(c: &EqCnstr) -> bool {
    matches!(c.p().view(), PolyView::Num { k } if *k == Int::from_i64(0))
}

/// `EqCnstr.pp c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn eq_pp(g: &mut GoalM<'_>, c: EqCnstr) -> Res<MessageData> {
    let p = poly_pp(g, c.p().clone())?;
    Ok(m!(p, " = 0"))
}

/// `EqCnstr.denoteExpr c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.denoteExpr", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn eq_denote_expr(g: &mut GoalM<'_>, c: EqCnstr) -> Res<Expr> {
    let p = poly_denote_expr(g, c.p().clone())?;
    Ok(crate::data::vocab::expr3::mk_int_eq(
        p,
        crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
    ))
}

/// `EqCnstr.throwUnexpected c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn eq_throw_unexpected(g: &mut GoalM<'_>, c: EqCnstr) -> Res<Obj> {
    let pp = eq_pp(g, c)?;
    throw_unexpected(g, pp)
}

// ----- occurrences

/// `getOccursOf x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getOccursOf", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_occurs_of(g: &mut GoalM<'_>, x: &Nat) -> Res<VarSet> {
    Ok(at(occurs(&get(g)?), idx(x)))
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
        let occs =
            crate::data::data::persistent_array::modify(occs, &x, |ys| ys.insert(nat_cmp, y));
        s.with_occurs(occs.into_obj())
    });
    Ok(())
}

/// `Poly.updateOccs p`: the leading variable added to the occurrences of the others.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.updateOccs", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn poly_update_occs(g: &mut GoalM<'_>, p: Poly) -> Res<()> {
    let PolyView::Add { v: y, p: rest, .. } = p.view() else {
        return throw_error(
            g,
            crate::core::rt::message::of_str(
                "`grind` internal error, unexpected constant polynomial",
            ),
        );
    };
    let mut q = rest;
    while let PolyView::Add { v: x, p: rest, .. } = q.view() {
        add_occ(g, x.clone(), y.clone())?;
        q = rest;
    }
    Ok(())
}

// ----- the partial model

/// `Poly.eval? p`: `p`'s value under the assignment, `none` when it has unassigned variables.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.eval?", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn poly_eval_q(g: &mut GoalM<'_>, p: Poly) -> Res<LOption<Rat>> {
    let s = get(g)?;
    Ok(LOption::from_option(eval(assignment(&s), &p)))
}

pub fn eval(a: &PersistentArray<Rat>, p: &Poly) -> Option<Rat> {
    let mut v = rat_of_int(&Int::from_i64(0));
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Num { k } => return Some(rat::add(v, rat_of_int(k))),
            PolyView::Add { k, v: x, p: rest } => {
                let ax =
                    crate::data::data::persistent_array::get_elem_q(a, x, Rat::default_element)?;
                v = rat::add(v, rat::mul(&rat_of_int(k), ax));
                p = rest;
            }
        }
    }
}

/// `(k : Rat)`.
pub fn rat_of_int(k: &Int) -> Rat {
    rat::of_int(k.clone())
}

fn rat_zero() -> Rat {
    rat_of_int(&Int::from_i64(0))
}

fn lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

/// `DvdCnstr.isUnsat c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.isUnsat", boxed)]
pub fn dvd_is_unsat(c: DvdCnstr) -> bool {
    poly_ops::is_unsat_dvd(c.d().clone(), c.p())
}

/// `LeCnstr.isUnsat c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.isUnsat", boxed)]
pub fn le_is_unsat(c: &LeCnstr) -> bool {
    poly_ops::is_unsat_le(c.p())
}

/// `DvdCnstr.satisfied c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn dvd_satisfied(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<LBool> {
    let Some(v) = poly_eval_q(g, c.p().clone())?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    if *v.den() != Nat::small(1) {
        return Ok(LBool::False);
    }
    Ok(lbool(v.num().emod(c.d()) == Int::from_i64(0)))
}

/// `Poly.satisfiedLe p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.satisfiedLe", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn poly_satisfied_le(g: &mut GoalM<'_>, p: Poly) -> Res<LBool> {
    let Some(v) = poly_eval_q(g, p)?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    Ok(lbool(rat::inst_decidable_le(v, rat_zero())))
}

/// `LeCnstr.satisfied c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn le_satisfied(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LBool> {
    poly_satisfied_le(g, c.p().clone())
}

/// `DiseqCnstr.satisfied c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn diseq_satisfied(g: &mut GoalM<'_>, c: DiseqCnstr) -> Res<LBool> {
    let Some(v) = poly_eval_q(g, c.p().clone())?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    Ok(lbool(
        !::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
            crate::data::derive_rt::Rt,
        >(&v, &rat_zero()),
    ))
}

/// `EqCnstr.satisfied c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.satisfied", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn eq_satisfied(g: &mut GoalM<'_>, c: EqCnstr) -> Res<LBool> {
    let Some(v) = poly_eval_q(g, c.p().clone())?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    Ok(lbool(
        ::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
            crate::data::derive_rt::Rt,
        >(&v, &rat_zero()),
    ))
}

/// `Poly.findVarToSubst p`: a monomial `k*x` of `p` whose `x` was eliminated by `c`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.findVarToSubst", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn poly_find_var_to_subst(
    g: &mut GoalM<'_>,
    p: Poly,
) -> Res<LOption<Prod<Int, Prod<Nat, EqCnstr>>>> {
    let s = get(g)?;
    let eqs = elim_eqs(&s);
    let mut q = &p;
    while let PolyView::Add { k, v: x, p: rest } = q.view() {
        if let Some(c) = at(eqs, idx(x)).get() {
            return Ok(LOption::some(Prod::new(
                k.clone(),
                Prod::new(x.clone(), c.clone()),
            )));
        }
        q = rest;
    }
    Ok(LOption::none())
}

// ----- Cooper splits and conflicts

fn int_lcm(a: &Int, b: &Int) -> Nat {
    let (a, b) = (a.nat_abs(), b.nat_abs());
    let g = a.gcd(&b);
    if g.is_zero() {
        Nat::small(0)
    } else {
        a.mul(&b).div(&g)
    }
}

/// `CooperSplitPred.numCases pred`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.numCases", boxed)]
pub fn cooper_num_cases(pred: &CooperSplitPred) -> Nat {
    let a = poly_ops::lead_coeff(pred.c1().p());
    let b = poly_ops::lead_coeff(pred.c2().p());
    match pred.c3_q().get() {
        None => {
            if pred.left() {
                a.nat_abs()
            } else {
                b.nat_abs()
            }
        }
        Some(c3) => {
            let c = poly_ops::lead_coeff(c3.p());
            let d = c3.d();
            let x = if pred.left() { &a } else { &b };
            let xd = x.mul(d);
            int_lcm(x, &xd.ediv(&xd.gcd(&c).to_int()))
        }
    }
}

/// `CooperSplitPred.pp pred`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn cooper_pp(g: &mut GoalM<'_>, pred: CooperSplitPred) -> Res<MessageData> {
    let a = le_pp(g, pred.c1().clone())?;
    let b = le_pp(g, pred.c2().clone())?;
    let c = match pred.c3_q().get() {
        Some(c3) => dvd_pp(g, c3.clone())?,
        None => crate::core::rt::message::of_str("none"),
    };
    Ok(m!(a, ", ", b, ", ", c))
}

/// `UnsatProof.pp h`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.pp", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn unsat_pp(g: &mut GoalM<'_>, h: UnsatProof) -> Res<MessageData> {
    match h.view() {
        UnsatProofView::Le { c } => le_pp(g, c.clone()),
        UnsatProofView::Eq { c } => eq_pp(g, c.clone()),
        UnsatProofView::Dvd { c } => dvd_pp(g, c.clone()),
        UnsatProofView::Diseq { c } => diseq_pp(g, c.clone()),
        UnsatProofView::Cooper { c1, c2, c3 } => {
            let a = le_pp(g, c1.clone())?;
            let b = le_pp(g, c2.clone())?;
            let c = dvd_pp(g, c3.clone())?;
            Ok(m!(a, ", ", b, ", ", c))
        }
    }
}

// ----- `Int.Internal.Linear.Poly` predicates

/// `Poly.isZero p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isZero", boxed)]
pub fn poly_is_zero(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == Int::from_i64(0))
}

/// `Poly.isSorted p`: the variables decrease strictly.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isSorted", boxed)]
pub fn poly_is_sorted(p: &Poly) -> bool {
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

/// `Poly.gcdCoeffs' p` (Lean/Meta/Tactic/Simp/Arith/Int/Simp.lean): the gcd of the
/// coefficients, constant excluded (`1` for a constant).
pub fn gcd_coeffs_prime(p: &Poly) -> Nat {
    let PolyView::Add { k, p, .. } = p.view() else {
        return Nat::small(1);
    };
    let mut k = k.nat_abs();
    let mut p = p;
    loop {
        if k == Nat::small(1) {
            return k;
        }
        match p.view() {
            PolyView::Num { .. } => return k,
            PolyView::Add { k: k2, p: rest, .. } => {
                k = k.gcd(&k2.nat_abs());
                p = rest;
            }
        }
    }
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
    let mut p = p.clone();
    loop {
        let PolyView::Add { v, p: rest, .. } = p.view() else {
            return Ok(false);
        };
        // (Lean looks it up twice, and a variable that isn't there is reported each time)
        let (x, again) = (get_var(g, v)?, get_var(g, v)?);
        if is_app_of_name(&x, NL_HMUL.get()) || is_app_of_name(&again, NL_HPOW.get()) {
            return Ok(true);
        }
        p = rest.clone();
    }
}

/// `Poly.isNonlinear`'s C entry signature.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isNonlinear", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_is_nonlinear(g: &mut GoalM<'_>, p: &Poly) -> Res<bool> {
    poly_is_nonlinear(g, p)
}

/// `Poly.getGeneration p` (`Cutsat/CommRing.lean`, with its `go`): the largest generation of `p`'s
/// variables' terms (`0` without variables).
pub fn poly_get_generation_go(g: &mut GoalM<'_>, p: &Poly, generation: Nat) -> Res<Nat> {
    let mut p = p.clone();
    let mut acc = generation;
    loop {
        match p.view() {
            PolyView::Num { .. } => return Ok(acc),
            PolyView::Add { v, p: rest, .. } => {
                let x = get_var(g, v)?;
                let gx = crate::grind::goal_types::get_generation(g, &x)?;
                acc = if gx > acc { gx } else { acc };
                p = rest.clone();
            }
        }
    }
}

/// `Poly.getGeneration`'s C entry signature.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.getGeneration", boxed, red_arg(x0, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_poly_get_generation(g: &mut GoalM<'_>, p: Poly) -> Res<Nat> {
    poly_get_generation_go(g, &p, Nat::small(0))
}

names! {
    CLS_LIA_ASSERT_NONLINEAR = "grind.lia.assert.nonlinear";
}

/// `Poly.normCommRing? p` (`Cutsat/CommRing.lean`): a nonlinear `p` normalized through `Int`'s
/// commutative ring: the reified ring term, its ring polynomial, and the cutsat polynomial of its
/// (internalized) denotation; `none` when nothing changes.
#[allow(clippy::type_complexity)]
pub fn poly_norm_comm_ring_q(
    g: &mut GoalM<'_>,
    p: Poly,
) -> Res<
    LOption<
        Prod<
            lean_types::init::grind::ring::comm_solver::Expr,
            Prod<lean_types::init::grind::ring::comm_solver::Poly, Poly>,
        >,
    >,
> {
    use lean_types::ProdApi;
    if !poly_is_nonlinear(g, &p)? {
        return Ok(LOption::none());
    }
    let Some(ring_id) = crate::grind::arith::cutsat::proof::get_int_ring_id_q(g)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    crate::grind::arith::comm_ring::types::ring_m_run(g, ring_id, |r| {
        let e = poly_denote_expr(r.inner_mut(), p.clone())?;
        let e = crate::sym::canon::sym_canon(crate::grind::handles::sym(r.inner_mut()), e)?;
        let e = crate::sym::sym_m::share_common(crate::grind::handles::sym(r.inner_mut()), e)?;
        let generation = poly_get_generation_go(r.inner_mut(), &p, Nat::small(0))?;
        let Some(re) = crate::grind::arith::comm_ring::reify::reify_q(r, e, true)?
            .get()
            .cloned()
        else {
            return Ok(LOption::none());
        };
        let Some(p1) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(r, re.clone())?
            .get()
            .cloned()
        else {
            return Ok(LOption::none());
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
        let p2 = crate::grind::arith::cutsat::var::to_poly(r.inner_mut(), e1)?;
        if lean_types::derive::beq(&p, &p2) {
            return Ok(LOption::none());
        }
        modify(r.inner_mut(), |s| s.with_used_comm_ring(true));
        if crate::grind::handles::is_tracing_enabled(r.inner_mut(), CLS_LIA_ASSERT_NONLINEAR.get())
        {
            let a = poly_pp(r.inner_mut(), p.clone())?;
            let b = poly_pp(r.inner_mut(), p2.clone())?;
            crate::grind::handles::trace(r.inner_mut(), CLS_LIA_ASSERT_NONLINEAR.get(), |_| {
                Ok(m!(a.clone(), " ===> ", b.clone()))
            })?;
        }
        Ok(LOption::some(Prod::new(re, Prod::new(p1, p2))))
    })
}

/// `Poly.normCommRing?`'s C entry signature.
#[allow(clippy::type_complexity)]
#[lean_obj::lean_export("Int.Internal.Linear.Poly.normCommRing?", boxed)]
pub fn entry_poly_norm_comm_ring_q(
    g: &mut GoalM<'_>,
    p: Poly,
) -> Res<
    LOption<
        Prod<
            lean_types::init::grind::ring::comm_solver::Expr,
            Prod<lean_types::init::grind::ring::comm_solver::Poly, Poly>,
        >,
    >,
> {
    poly_norm_comm_ring_q(g, p)
}
