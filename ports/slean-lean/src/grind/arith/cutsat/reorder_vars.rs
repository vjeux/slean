//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/ReorderVars.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's variable order, by decreasing
//! penalty (reordering requests) and then decreasing cost of the constraints' coefficients,
//! applied by renaming every stored constraint and asserting it again.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::dvd_cnstr;
use super::eq_cnstr::{diseq_assert, diseq_norm, eq_norm};
use super::inv::check_invariants;
use super::le_cnstr;
use super::types::{diseq_cnstr, dvd_cnstr as mk_dvd_cnstr, eq_cnstr, le_cnstr as mk_le_cnstr};
use super::util::{at, eliminated, get, modify, vars};
use crate::core::rt::message::{format_text, of_format, of_list, of_text};
use crate::grind::handles::{Res, trace};
use crate::m;
use crate::name;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::reorder_vars::VarInfo;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, DiseqCnstrProof, DvdCnstr, DvdCnstrProof, EqCnstr, EqCnstrProof, LeCnstr,
    LeCnstrProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};
use std::cmp::Ordering;

name! {
    CLS_REORDER = "grind.lia.reorder",
    CLS_SEARCH_REORDER = "grind.debug.lia.search.reorder",
}

/// The `Array VarInfo` of `collectVarInfo`, as plain counters.
#[derive(Clone)]
struct Info {
    lower: Nat,
    upper: Nat,
    dvd: Nat,
    /// The minimal absolute coefficient over all inequalities containing the variable.
    min_coeff: Nat,
    /// See `State.penalties`.
    penalty: Nat,
}

impl Default for Info {
    fn default() -> Self {
        Info {
            lower: Nat::small(0),
            upper: Nat::small(0),
            dvd: Nat::small(0),
            min_coeff: Nat::small(0),
            penalty: Nat::small(0),
        }
    }
}

fn nat_max(a: Nat, b: &Nat) -> Nat {
    if a >= *b { a } else { b.clone() }
}

fn nat_min(a: &Nat, b: &Nat) -> Nat {
    if a <= b { a.clone() } else { b.clone() }
}

/// `infos.modify x f`: nothing when `x` is out of range.
fn info_mut<'a>(infos: &'a mut [Info], x: &Nat) -> Option<&'a mut Info> {
    x.to_small().and_then(|i| infos.get_mut(i))
}

/// `updateLower a x` (private): `x`'s largest lower-bound coefficient.
fn update_lower(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = info_mut(infos, x) {
        info.lower = nat_max(a, &info.lower);
    }
}

/// `updateUpper a x` (private): `x`'s largest upper-bound coefficient.
fn update_upper(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = info_mut(infos, x) {
        info.upper = nat_max(a, &info.upper);
    }
}

/// `updateMin a x` (private): `x`'s smallest coefficient (`0`: none yet).
fn update_min(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = info_mut(infos, x) {
        info.min_coeff = if info.min_coeff.is_zero() {
            a
        } else {
            nat_min(&a, &info.min_coeff)
        };
    }
}

/// `updateVarCoeff a x` (private): a negative coefficient bounds `x` from below.
fn update_var_coeff(infos: &mut [Info], a: &Int, x: &Nat) {
    update_min(infos, a.nat_abs(), x);
    if *a < Int::from_i64(0) {
        update_lower(infos, a.nat_abs(), x)
    } else {
        update_upper(infos, a.nat_abs(), x)
    }
}

/// `updateDvd a x` (private): `x`'s largest divisibility coefficient.
fn update_dvd(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = info_mut(infos, x) {
        info.dvd = nat_max(a, &info.dvd);
    }
}

/// `collectVarInfo` (private): each variable's penalty, and its largest lower, upper and
/// divisibility coefficients and smallest coefficient over the non-eliminated variables'
/// constraints.
fn collect_var_info(g: &mut GoalM<'_>) -> Res<Vec<Info>> {
    let s = get(g)?;
    let n = PersistentArrayExt::size(vars(&s));
    let mut infos = vec![Info::default(); n];
    let vs = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
    let penalties = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.penalties()).clone();
    let lowers = PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(s.lowers()).clone();
    let uppers = PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(s.uppers()).clone();
    let dvds = PersistentArray::<LOption<DvdCnstr>>::cast_ref(s.dvds()).clone();
    drop(s);
    fn visit_poly(infos: &mut [Info], p: &Poly) {
        let mut p = p;
        while let PolyView::Add {
            k: a,
            v: x,
            p: rest,
        } = p.view()
        {
            update_var_coeff(infos, a, x);
            p = rest;
        }
    }
    for x in 0..n {
        let xn = Nat::small(x);
        if let Some(penalty) = penalties.find(&ExprPtr::mk(at(&vs, x))) {
            infos[x].penalty = penalty.clone();
        }
        if eliminated(g, &xn)? {
            continue;
        }
        for cs in [at(&lowers, x), at(&uppers, x)] {
            let cs: Vec<LeCnstr> = cs.foldl(Vec::new(), |mut v, c| {
                v.push(c.clone());
                v
            });
            for c in cs {
                visit_poly(&mut infos, c.p());
            }
        }
        if let Some(c) = at(&dvds, x).get() {
            update_dvd(&mut infos, c.d().nat_abs(), &xn);
        }
    }
    Ok(infos)
}

fn info_of(info: &VarInfo) -> Info {
    Info {
        lower: info.max_lower_coeff().clone(),
        upper: info.max_upper_coeff().clone(),
        dvd: info.max_dvd_coeff().clone(),
        min_coeff: info.min_coeff().clone(),
        penalty: info.penalty().clone(),
    }
}

/// `cost₁ info`: `max dvd (min lower upper)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.cost₁", boxed)]
pub fn cost1(info: &VarInfo) -> Nat {
    cost1_of(&info_of(info))
}

fn cost1_of(i: &Info) -> Nat {
    nat_max(i.dvd.clone(), &nat_min(&i.lower, &i.upper))
}

/// `cost₂ info`: `max dvd (max lower upper)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.cost₂", boxed)]
pub fn cost2(info: &VarInfo) -> Nat {
    cost2_of(&info_of(info))
}

fn cost2_of(i: &Info) -> Nat {
    nat_max(i.dvd.clone(), &nat_max(i.lower.clone(), &i.upper))
}

/// `cmp infos x y` (private): decreasing penalty (`cmpPenalty`), then decreasing `cost₁`
/// (`cmp₁`), decreasing `cost₂` (`cmp₂`), decreasing minimal coefficient (`cmp₃`), then the
/// original order.
fn cmp(infos: &[Info], x: usize, y: usize) -> Ordering {
    let (ix, iy) = (&infos[x], &infos[y]);
    iy.penalty
        .cmp(&ix.penalty)
        .then_with(|| cost1_of(iy).cmp(&cost1_of(ix)))
        .then_with(|| cost2_of(iy).cmp(&cost2_of(ix)))
        .then_with(|| iy.min_coeff.cmp(&ix.min_coeff))
        .then(x.cmp(&y))
}

/// `sortVars infos` (private): the variables sorted by `cmp` (a total order, so any sort gives
/// Lean's `qsort` result).
fn sort_vars(infos: &[Info]) -> Vec<usize> {
    let mut r: Vec<usize> = (0..infos.len()).collect();
    r.sort_by(|&x, &y| cmp(infos, x, y));
    r
}

/// `mkPermInv perm` (private).
fn mk_perm_inv(perm: &[usize]) -> Vec<usize> {
    let mut inv = vec![0; perm.len()];
    for (i, &p) in perm.iter().enumerate() {
        if p < inv.len() {
            inv[p] = i;
        }
    }
    inv
}

fn to_nats(v: &[usize]) -> LArray<Nat> {
    LArray::from_vec(v.iter().map(|&i| Nat::small(i)).collect())
}

/// `old2new[x]!` (`0` out of bounds, after Lean's panic, which no caller reaches).
fn renamed(old2new: &LArray<Nat>, x: &Nat) -> Nat {
    x.to_small()
        .and_then(|i| old2new.get(i).cloned())
        .unwrap_or_else(|| Nat::small(0))
}

/// `Poly.reorder p old2new`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.reorder", boxed)]
pub fn poly_reorder(p: Poly, old2new: &LArray<Nat>) -> Poly {
    let mut mons = Vec::new();
    let mut q = &p;
    let k = loop {
        match q.view() {
            PolyView::Num { k } => break k.clone(),
            PolyView::Add {
                k: a,
                v: x,
                p: rest,
            } => {
                mons.push((a.clone(), renamed(old2new, x)));
                q = rest;
            }
        }
    };
    mons.into_iter()
        .rev()
        .fold(Poly::num(k), |acc, (a, x)| Poly::add(a, x, acc))
}

/// `DvdCnstr.reorder c old2new`: a fresh constraint, so that `c.depth?` is not copied (see
/// `reorderVars`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.reorder", boxed)]
pub fn dvd_reorder(c: DvdCnstr, old2new: &LArray<Nat>) -> DvdCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    let d = c.d().clone();
    dvd_cnstr::norm(mk_dvd_cnstr(d, p, DvdCnstrProof::reorder(c)))
}

/// `EqCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.reorder", boxed)]
pub fn eq_reorder(c: EqCnstr, old2new: &LArray<Nat>) -> EqCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    eq_norm(eq_cnstr(p, EqCnstrProof::reorder(c)))
}

/// `LeCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.reorder", boxed)]
pub fn le_reorder(c: LeCnstr, old2new: &LArray<Nat>) -> LeCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    le_cnstr::norm(mk_le_cnstr(p, LeCnstrProof::reorder(c)))
}

/// `DiseqCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.reorder", boxed)]
pub fn diseq_reorder(c: DiseqCnstr, old2new: &LArray<Nat>) -> DiseqCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    diseq_norm(diseq_cnstr(p, DiseqCnstrProof::reorder(c)))
}

/// `reorderVarMap m new2old` for a known element type.
fn reorder_var_map<T: Value>(
    m: &PersistentArray<T>,
    new2old: &[usize],
    default: impl Fn() -> T,
) -> PersistentArray<T> {
    new2old.iter().fold(PersistentArray::empty(), |r, &j| {
        let v = if j < PersistentArrayExt::size(m) {
            at(m, j)
        } else {
            default()
        };
        r.push(v)
    })
}

fn all<T: Value>(a: &PersistentArray<T>) -> Vec<T> {
    a.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    })
}

/// `pm.map (old2new[·]!)` with `ExprPtr` keys (structure kept, as Lean's `PersistentHashMap.map`).
fn map_expr_ptr_values(
    pm: PersistentHashMap<ExprPtr, Nat>,
    old2new: &LArray<Nat>,
) -> PersistentHashMap<ExprPtr, Nat> {
    let f = Closure::from_fn_with(vec![old2new.clone().into_obj()], 1, |caps, args| {
        renamed(LArray::<Nat>::cast_ref(&caps[0]), Nat::cast_ref(&args[0])).into_obj()
    });
    ::lean_obj::retype(crate::data::data::persistent_hash_map::map(
        ::lean_obj::retype_ref(
            crate::lean_globals::lean::meta::sym::expr_ptr::INST_B_EQ_EXPR_PTR.get(),
        ),
        ::lean_obj::retype_ref(
            crate::lean_globals::lean::meta::sym::expr_ptr::INST_HASHABLE_EXPR_PTR.get(),
        ),
        ::lean_obj::retype(pm),
        f.into_obj(),
    ))
}

/// `a.map fun _ => v` of a persistent array (structure kept).
fn map_const<T: Value, U: Value>(a: PersistentArray<T>, v: U) -> PersistentArray<U> {
    let f = Closure::from_fn_with(vec![v.into_obj()], 1, |caps, _args| caps[0].clone());
    ::lean_obj::retype(crate::data::data::persistent_array::map(
        f.into_obj(),
        ::lean_obj::retype(a),
    ))
}

fn nat_list_msg(v: &[usize]) -> lean_types::lean::message::MessageData {
    let msgs: Vec<_> = v
        .iter()
        .map(|i| of_format(format_text(lean_obj::LString::new(&i.to_string()))))
        .collect();
    of_list(List::from_vec(msgs))
}

/// `reorderVars force`: the variables renamed by `cmp`'s order when a variable is out of place
/// (any on the first reordering or when `force`, one with `cost₁ > 1` afterwards).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reorderVars", boxed)]
pub fn reorder_vars(g: &mut GoalM<'_>, force: bool) -> Res<()> {
    let s = get(g)?;
    let n = PersistentArrayExt::size(vars(&s));
    if n == 0 {
        return Ok(());
    }
    drop(s);
    let infos = collect_var_info(g)?;
    let new2old = sort_vars(&infos);
    let old2new = mk_perm_inv(&new2old);
    let s = get(g)?;
    let (first_time, epoch) = {
        let history = PersistentArray::<Obj>::cast_ref(s.vars_history()).clone();
        let sz = PersistentArrayExt::size(&history);
        (sz == 0, sz + 1)
    };
    let needed = (0..n).any(|x| {
        old2new.get(x).copied().unwrap_or(0) != x
            && (force || first_time || cost1_of(&infos[x]) > Nat::small(1))
    });
    if !needed {
        return Ok(());
    }
    drop(s);
    trace(g, CLS_REORDER.get(), |_| {
        Ok(m!(
            "reordering variables, epoch: ",
            of_text(&epoch.to_string())
        ))
    })?;
    check_invariants(g)?;
    let s = get(g)?;
    let o2n = to_nats(&old2new);
    // We save the constraints to reinsert them later.
    let dvds: Vec<DvdCnstr> = all(PersistentArray::<LOption<DvdCnstr>>::cast_ref(s.dvds()))
        .into_iter()
        .filter_map(|c| c.get().cloned())
        .map(|c| dvd_reorder(c, &o2n))
        .collect();
    let mut ineqs: Vec<LeCnstr> = Vec::new();
    for css in [s.lowers(), s.uppers()] {
        for cs in all(PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(css)) {
            ineqs.extend(all(&cs));
        }
    }
    let ineqs: Vec<LeCnstr> = ineqs.into_iter().map(|c| le_reorder(c, &o2n)).collect();
    let mut diseqs: Vec<DiseqCnstr> = Vec::new();
    for cs in all(PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(
        s.diseqs(),
    )) {
        diseqs.extend(all(&cs));
    }
    let diseqs: Vec<DiseqCnstr> = diseqs.into_iter().map(|c| diseq_reorder(c, &o2n)).collect();
    drop(s);
    // The reordered constraints use the new variable order, which does not exist in the goals of
    // the enclosing case splits, so they must not inherit the split depth of the original
    // constraints (see `markStored`). The `dvds`, `ineqs` and `diseqs` are stored again by
    // `assert`, which records the current depth; the eliminated equations are stored directly, so
    // the current depth is recorded here.
    let depth = crate::grind::hoist::get_goal_stack_depth(g)?;
    let (n2o, o2n2) = (new2old.clone(), o2n.clone());
    modify(g, move |s| {
        let vs = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
        let new_vars = reorder_var_map(&vs, &n2o, || {
            crate::data::vocab::expr_consts::inst_inhabited_expr()
        });
        let var_map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map()).clone();
        let new_var_map = map_expr_ptr_values(var_map.clone(), &o2n2);
        let nat_def = map_expr_ptr_values(
            PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.nat_def()).clone(),
            &o2n2,
        );
        let dvds = map_const(
            PersistentArray::<LOption<DvdCnstr>>::cast_ref(s.dvds()).clone(),
            LOption::<DvdCnstr>::none(),
        );
        let lowers = map_const(
            PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(s.lowers()).clone(),
            PersistentArray::<LeCnstr>::empty(),
        );
        let uppers = map_const(
            PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(s.uppers()).clone(),
            PersistentArray::<LeCnstr>::empty(),
        );
        let diseqs = map_const(
            PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()).clone(),
            PersistentArray::<DiseqCnstr>::empty(),
        );
        let eqs = PersistentArray::<LOption<EqCnstr>>::cast_ref(s.elim_eqs()).clone();
        let eqs = reorder_var_map(&eqs, &n2o, LOption::none);
        let f = Closure::from_fn_with(
            vec![o2n2.clone().into_obj(), depth.clone().into_obj()],
            1,
            |caps, args| {
                let o = LArray::<Nat>::cast_ref(&caps[0]);
                match LOption::<EqCnstr>::cast_ref(&args[0]).get() {
                    Some(c) => {
                        let depth = Nat::cast_ref(&caps[1]).clone();
                        let c = eq_reorder(c.clone(), o).with_depth_q(LOption::some(depth));
                        LOption::some(c).into_obj()
                    }
                    None => LOption::<EqCnstr>::none().into_obj(),
                }
            },
        );
        let eqs: PersistentArray<LOption<EqCnstr>> = ::lean_obj::retype(
            crate::data::data::persistent_array::map(f.into_obj(), ::lean_obj::retype(eqs)),
        );
        let stack = List::from_vec(s.elim_stack().iter().map(|x| renamed(&o2n2, x)).collect());
        let active = reorder_var_map(
            PersistentArray::<Boxed<bool>>::cast_ref(s.active()),
            &n2o,
            || Boxed::new(false),
        );
        let occurs = map_const(
            PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone(),
            TreeSet::<Nat>::empty(),
        );
        let s = {
            let history = PersistentArray::<Obj>::cast_ref(s.vars_history())
                .clone()
                .push(Prod::new(vs.into_obj(), var_map.into_obj()).into_obj());
            s.with_vars_history(history.into_obj())
        };
        s.with_vars(new_vars.into_obj())
            .with_var_map(new_var_map.into_obj())
            .with_nat_def(nat_def.into_obj())
            .with_dvds(dvds.into_obj())
            .with_lowers(lowers.into_obj())
            .with_uppers(uppers.into_obj())
            .with_diseqs(diseqs.into_obj())
            .with_elim_eqs(eqs.into_obj())
            .with_elim_stack(stack)
            .with_active(active.into_obj())
            .with_occurs(occurs.into_obj())
            .with_diseq_splits(PersistentHashMap::<ExprPtr, Nat>::empty().into_obj())
    });
    for c in dvds {
        dvd_cnstr::assert(g, c)?;
    }
    for c in ineqs {
        le_cnstr::assert(g, c)?;
    }
    for c in diseqs {
        diseq_assert(g, c)?;
    }
    trace(g, CLS_SEARCH_REORDER.get(), |_| {
        Ok(m!("new2old: ", nat_list_msg(&new2old)))
    })?;
    trace(g, CLS_SEARCH_REORDER.get(), |_| {
        Ok(m!("old2new: ", nat_list_msg(&old2new)))
    })?;
    check_invariants(g)
}

/// `reorderVarMap m new2old`'s C entry signature (`[Inhabited α]` as its default value):
/// `m.get! j` for each `j` of `new2old`, out of range Lean's panic and the default.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reorderVarMap", erased = [0], red_arg(x1, x2, x3))]
pub fn entry_reorder_var_map(
    inst: lean_types::init::prelude::Inhabited<Obj>,
    m: Obj,
    new2old: LArray<Nat>,
) -> Obj {
    use lean_types::init::prelude::InhabitedApi;
    let m = PersistentArray::<Obj>::cast_ref(&m);
    let r = new2old
        .iter()
        .fold(PersistentArray::<Obj>::empty(), |r, j| {
            let v = match j.to_small().filter(|&j| j < PersistentArrayExt::size(m)) {
                Some(j) => at(m, j),
                None => {
                    // not a Lean exception: `panic_m`'s default, after its message.
                    let _ = crate::grind::handles::panic_m::<()>(
                        "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
                    );
                    inst.default().clone()
                }
            };
            r.push(v)
        });
    r.into_obj()
}

/// `reorderDiseqSplits m old2new`: the decision variables of disequality splits keyed by the
/// reordered polynomials (`for (p, h) in m`, in the map's fold order).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reorderDiseqSplits", boxed)]
pub fn entry_reorder_diseq_splits(m: &Obj, old2new: LArray<Nat>) -> Obj {
    type M = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        Poly,
        lean_types::lean::expr::FVarId,
    >;
    let old2new = &old2new;
    let entries = slean_rt::containers::phash_map::raw::foldl(m, Vec::new(), |mut acc, k, v| {
        acc.push((
            Poly::from_obj(k.clone()),
            lean_types::lean::expr::FVarId::from_obj(v.clone()),
        ));
        acc
    });
    entries
        .into_iter()
        .fold(
            lean_obj::retype::<_, M>(crate::data::data::persistent_hash_map::empty(
                lean_obj::retype_ref(slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY.get()),
                lean_obj::retype_ref(crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN.get()),
            )),
            |acc: M, (p, h)| {
            crate::data::data::persistent_hash_map::insert(
                slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY.get().clone(),
                crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN.get().clone(),
                acc,
                poly_reorder(p, old2new),
                h,
            )
        })
        .into_obj()
}
