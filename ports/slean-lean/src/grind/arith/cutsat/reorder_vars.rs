//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/ReorderVars.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's variable order, by decreasing penalty
//! (reordering requests) and then decreasing cost of the constraints' coefficients, applied by renaming every stored constraint and asserting
//! it again. The constraints and the rules that make one of others are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the
//! goal's state as [`super::store`] says.

use super::dvd_cnstr;
use super::eq_cnstr::diseq_assert;
use super::inv::check_invariants;
use super::known::{Diseq, Dvd, Known, Le};
use super::le_cnstr;
use super::store::{change, read};
use super::util::{get, modify, vars};
use crate::core::rt::message::{format_text, of_format, of_list, of_text};
use crate::data::panic::{elem, persistent_expr};
use crate::grind::handles::{Res, called, trace};
use crate::m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Poly as LPoly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::reorder_vars::{VarInfo, VarInfoApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, DvdCnstr, EqCnstr, LeCnstr,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod};
use slean_base::number::Natural;
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{dvd_norm, le_norm, norm, reordered, stored};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

names! {
    CLS_REORDER = "grind.lia.reorder";
    CLS_SEARCH_REORDER = "grind.debug.lia.search.reorder";
}

/// `VarInfo`: the largest coefficients of a variable in lower bounds and in upper ones, and in its divisibility.
#[derive(Clone)]
struct Info {
    lower: Natural,
    upper: Natural,
    dvd: Natural,
    /// The smallest one in either kind of bounds.
    min: Natural,
    /// `State.penalties`
    penalty: Natural,
}

impl Info {
    const NONE: Info = Info {
        lower: Natural::ZERO,
        upper: Natural::ZERO,
        dvd: Natural::ZERO,
        min: Natural::ZERO,
        penalty: Natural::ZERO,
    };

    fn of(info: &VarInfo) -> Info {
        Info {
            lower: info.max_lower_coeff().into(),
            upper: info.max_upper_coeff().into(),
            dvd: info.max_dvd_coeff().into(),
            min: info.min_coeff().into(),
            penalty: info.penalty().into(),
        }
    }

    /// `cost₁ info`: `max dvd (min lower upper)`.
    fn cost1(&self) -> &Natural {
        (&self.dvd).max((&self.lower).min(&self.upper))
    }

    /// `cost₂ info`: `max dvd (max lower upper)`.
    fn cost2(&self) -> &Natural {
        (&self.dvd).max((&self.lower).max(&self.upper))
    }
}

type Penalties = PersistentHashMap<ExprPtr, Nat>;

/// The larger of `at` and `a`, at `at`.
fn raise(at: &mut Natural, a: &Natural) {
    if *at < *a {
        *at = a.clone();
    }
}

/// `collectVarInfo` (private): each variable's penalty, and its largest lower, upper and divisibility coefficients and its smallest one
/// over the non-eliminated variables' constraints.
fn collect_var_info(g: &mut GoalM<'_>) -> Res<Vec<Info>> {
    let state = get(g)?;
    let (vars, penalties) = (vars(&state), Penalties::cast_ref(state.penalties()));
    // (`Array.replicate` has no more than memory holds, either)
    let n = PersistentArrayExt::size(vars).cut().min(usize::MAX);
    read(g, |s| {
        let mut infos = vec![Info::NONE; n];
        for (i, x) in (0..n).map(|i| (i, Natural::from(i))) {
            let e = persistent_expr(vars, &Nat::small(i));
            if let Some(penalty) = penalties.find(&ExprPtr::mk(e)) {
                infos[i].penalty = penalty.into();
            }
            if s.elims.get(&x).is_some() {
                continue;
            }
            for of in [&s.lowers, &s.uppers] {
                for (a, y) in of.get(&x).iter().flat_map(|c| c.p.terms()) {
                    // `updateVarCoeff`: a negative coefficient bounds the variable from below
                    let Some(info) = y.cut().nth(&mut infos) else {
                        continue;
                    };
                    let size = a.magnitude();
                    if info.min.is_zero() || *size < info.min {
                        info.min = size.clone();
                    }
                    let side = match a.is_below_zero() {
                        true => &mut info.lower,
                        false => &mut info.upper,
                    };
                    raise(side, size);
                }
            }
            if let Some(c) = s.dvds.get(&x)
                && let Some(info) = x.cut().nth(&mut infos)
            {
                raise(&mut info.dvd, c.d.magnitude());
            }
        }
        infos
    })
}

/// `cost₁ info`: `max dvd (min lower upper)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.cost₁", boxed)]
pub fn cost1(info: &VarInfo) -> Nat {
    Info::of(info).cost1().into()
}

/// `cost₂ info`: `max dvd (max lower upper)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.cost₂", boxed)]
pub fn cost2(info: &VarInfo) -> Nat {
    Info::of(info).cost2().into()
}

/// `sortVars infos` (private), by `cmp`: decreasing penalty, then decreasing `cost₁`, `cost₂` and smallest coefficient, then the original order.
fn sort_vars(infos: &[Info]) -> Vec<usize> {
    let mut r: Vec<usize> = (0..infos.len()).collect();
    slean_base::sort::qsort(&mut r, |&x, &y| {
        let (a, b) = (&infos[x], &infos[y]);
        let by = b.penalty.cmp(&a.penalty);
        let by = by.then_with(|| b.cost1().cmp(a.cost1()));
        let by = by.then_with(|| b.cost2().cmp(a.cost2()));
        let by = by.then_with(|| b.min.cmp(&a.min));
        by.then(x.cmp(&y)).is_lt()
    });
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

/// `old2new[x]!`: out of bounds, Lean's report and `0`.
fn renamed(old2new: &LArray<Nat>, x: &Nat) -> Nat {
    elem(old2new.as_slice(), x.cut(), || Nat::small(0))
}

/// The same, of a variable of a polynomial's.
fn new_name(old2new: &LArray<Nat>) -> impl Fn(&Natural) -> Natural {
    |x| (&elem(old2new.as_slice(), x.cut(), || Nat::small(0))).into()
}

/// `Poly.reorder p old2new`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.reorder", boxed)]
pub fn poly_reorder(p: LPoly, old2new: &LArray<Nat>) -> LPoly {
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
        .fold(LPoly::num(k), |acc, (a, x)| LPoly::add(a, x, acc))
}

/// `DvdCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.reorder", boxed)]
pub fn dvd_reorder(c: DvdCnstr, old2new: &LArray<Nat>) -> DvdCnstr {
    Known::on_dvd(&c, |c| dvd_norm(reordered(&c, new_name(old2new))))
}

/// `EqCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.reorder", boxed)]
pub fn eq_reorder(c: EqCnstr, old2new: &LArray<Nat>) -> EqCnstr {
    Known::on_eq(&c, |c| norm(reordered(&c, new_name(old2new))))
}

/// `LeCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.reorder", boxed)]
pub fn le_reorder(c: LeCnstr, old2new: &LArray<Nat>) -> LeCnstr {
    Known::on_le(&c, |c| le_norm(reordered(&c, new_name(old2new))))
}

/// `DiseqCnstr.reorder c old2new`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.reorder", boxed)]
pub fn diseq_reorder(c: DiseqCnstr, old2new: &LArray<Nat>) -> DiseqCnstr {
    Known::on_diseq(&c, |c| norm(reordered(&c, new_name(old2new))))
}

/// `reorderVarMap m new2old` for a known element type.
fn reorder_var_map<T: Value>(
    m: &PersistentArray<T>,
    new2old: &[usize],
    default: impl Fn() -> T,
) -> PersistentArray<T> {
    new2old.iter().fold(PersistentArray::empty(), |r, &j| {
        // `m.get! j`: `size` isn't asked
        let inst = lean_types::init::prelude::Inhabited::mk(default());
        r.push(crate::data::data::persistent_array::get_bang(
            &inst,
            m,
            &Nat::small(j),
        ))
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
    let f = Closure::from_fn_with(vec![v.into_obj()], 1, |caps, _args| caps[0].take());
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
    if PersistentArrayExt::size(vars(&s)).is_zero() {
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
        (sz.is_zero(), sz.add(&Nat::small(1)))
    };
    let needed = (0..infos.len()).any(|x| {
        old2new.get(x).copied().unwrap_or(0) != x
            && (force || first_time || *infos[x].cost1() > Natural::ONE)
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
    let names = LArray::from_vec(old2new.iter().map(|&x| Nat::small(x)).collect());
    let new = new_name(&names);
    // The constraints, to be asserted again. (None has a split depth: the goals of the splits around this one don't have the new order. `assert`
    // gives each this goal's, and the equations that eliminate a variable get it below.)
    let (dvds, ineqs, diseqs) = read(g, |s| {
        let dvds = s.dvds.iter().flatten();
        let dvds: Vec<Dvd> = dvds.map(|c| dvd_norm(reordered(c, &new))).collect();
        let ineqs = s.lowers.iter().chain(s.uppers.iter());
        let ineqs: Vec<Le> = ineqs.map(|c| le_norm(reordered(c, &new))).collect();
        let diseqs = s.diseqs.iter();
        let diseqs: Vec<Diseq> = diseqs.map(|c| norm(reordered(c, &new))).collect();
        (dvds, ineqs, diseqs)
    })?;
    let terms = dvds.iter().map(|c| c.p.terms().len());
    let terms = terms.chain(ineqs.iter().map(|c| c.p.terms().len()));
    let terms = terms.chain(diseqs.iter().map(|c| c.p.terms().len()));
    called(beats::renamed(infos.len(), terms));
    modify(g, |s| {
        let vs = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
        let new_vars = reorder_var_map(&vs, &new2old, || {
            crate::data::vocab::expr_consts::inst_inhabited_expr()
        });
        let var_map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map()).clone();
        let new_var_map = map_expr_ptr_values(var_map.clone(), &names);
        let history = PersistentArray::<Obj>::cast_ref(s.vars_history())
            .clone()
            .push(Prod::new(vs.into_obj(), var_map.into_obj()).into_obj());
        let nat_def = map_expr_ptr_values(
            PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.nat_def()).clone(),
            &names,
        );
        s.with_vars(new_vars.into_obj())
            .with_var_map(new_var_map.into_obj())
            .with_vars_history(history.into_obj())
            .with_nat_def(nat_def.into_obj())
            .with_diseq_splits(PersistentHashMap::<ExprPtr, Nat>::empty().into_obj())
    });
    let depth = Natural::from(&crate::grind::hoist::get_goal_stack_depth(g)?);
    change(g, |s| {
        s.dvds.clear();
        s.lowers.clear();
        s.uppers.clear();
        s.diseqs.clear();
        s.elims.reorder(&new2old, |c| {
            stored(norm(reordered(c, &new)), depth.clone())
        });
    })?;
    modify(g, |s| {
        let stack = s.elim_stack().iter().map(|x| renamed(&names, x)).collect();
        let active = PersistentArray::<Boxed<bool>>::cast_ref(s.active());
        let active = reorder_var_map(active, &new2old, || Boxed::new(false));
        let occurs = map_const(
            PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone(),
            TreeSet::<Nat>::empty(),
        );
        s.with_elim_stack(List::from_vec(stack))
            .with_active(active.into_obj())
            .with_occurs(occurs.into_obj())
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
/// `m.get! j` for each `j` of `new2old`, whose place goes by `tailOff` and never by `size`: a
/// `PersistentArray` whose fields contradict each other (only a program makes one) answers as in
/// Lean.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reorderVarMap", erased = [0], red_arg(x1, x2, x3))]
pub fn entry_reorder_var_map(
    inst: lean_types::init::prelude::Inhabited<Obj>,
    m: Obj,
    new2old: LArray<Nat>,
) -> Obj {
    let m = PersistentArray::<Obj>::cast_ref(&m);
    let r = new2old
        .iter()
        .fold(PersistentArray::<Obj>::empty(), |r, j| {
            r.push(crate::data::data::persistent_array::get_bang(&inst, m, j))
        });
    r.into_obj()
}

/// `reorderDiseqSplits m old2new`: the decision variables of disequality splits keyed by the
/// reordered polynomials (`for (p, h) in m`, in the map's fold order).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reorderDiseqSplits", boxed)]
pub fn entry_reorder_diseq_splits(m: &Obj, old2new: LArray<Nat>) -> Obj {
    type M = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        LPoly,
        lean_types::lean::expr::FVarId,
    >;
    let old2new = &old2new;
    let entries = slean_rt::containers::phash_map::raw::foldl(m, Vec::new(), |mut acc, k, v| {
        acc.push((
            LPoly::from_obj(k.clone()),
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
