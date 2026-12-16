//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/ReorderVars.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's variable order, by decreasing cost
//! of the constraints' coefficients, applied by renaming every stored constraint and asserting
//! it again.
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; entries from export!.

use super::dvd_cnstr;
use super::eq_cnstr::{diseq_assert, diseq_norm, eq_norm};
use super::inv::check_invariants;
use super::le_cnstr;
use super::util::{at, eliminated, get, modify, vars};
use crate::handles::{Res, trace};
use lean_containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::reorder_vars::VarInfo;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, DiseqCnstrProof, DvdCnstr, DvdCnstrProof, EqCnstr, EqCnstrProof, LeCnstr,
    LeCnstrProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_core::m;
use slean_core::rt::message::{format_text, of_format, of_list, of_text};
use slean_sym::name;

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
}

impl Default for Info {
    fn default() -> Self {
        Info {
            lower: Nat::small(0),
            upper: Nat::small(0),
            dvd: Nat::small(0),
        }
    }
}

fn nat_max(a: Nat, b: &Nat) -> Nat {
    if a >= *b { a } else { b.clone() }
}

fn nat_min(a: &Nat, b: &Nat) -> Nat {
    if a <= b { a.clone() } else { b.clone() }
}

/// `collectVarInfo` (private): each variable's largest lower, upper and divisibility
/// coefficients over the non-eliminated variables' constraints.
/// `updateLower a x` (private): `x`'s largest lower-bound coefficient (out of range: nothing).
fn update_lower(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = x.to_small().and_then(|i| infos.get_mut(i)) {
        info.lower = nat_max(a, &info.lower);
    }
}

/// `updateUpper a x` (private): `x`'s largest upper-bound coefficient.
fn update_upper(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = x.to_small().and_then(|i| infos.get_mut(i)) {
        info.upper = nat_max(a, &info.upper);
    }
}

/// `updateVarCoeff a x` (private): a negative coefficient bounds `x` from below.
fn update_var_coeff(infos: &mut [Info], a: &Int, x: &Nat) {
    if *a < Int::from_i64(0) {
        update_lower(infos, a.nat_abs(), x)
    } else {
        update_upper(infos, a.nat_abs(), x)
    }
}

/// `updateDvd a x` (private): `x`'s largest divisibility coefficient.
fn update_dvd(infos: &mut [Info], a: Nat, x: &Nat) {
    if let Some(info) = x.to_small().and_then(|i| infos.get_mut(i)) {
        info.dvd = nat_max(a, &info.dvd);
    }
}

fn collect_var_info(g: &mut GoalM<'_>) -> Res<Vec<Info>> {
    let s = get(g)?;
    let n = PersistentArrayExt::size(vars(&s));
    let mut infos = vec![Info::default(); n];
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

/// `cost₁ info`: `max dvd (min lower upper)`.
pub fn cost1(info: &VarInfo) -> Nat {
    cost1_of(&Info {
        lower: info.max_lower_coeff().clone(),
        upper: info.max_upper_coeff().clone(),
        dvd: info.max_dvd_coeff().clone(),
    })
}

fn cost1_of(i: &Info) -> Nat {
    nat_max(i.dvd.clone(), &nat_min(&i.lower, &i.upper))
}

/// `cost₂ info`: `max dvd (max lower upper)`.
pub fn cost2(info: &VarInfo) -> Nat {
    cost2_of(&Info {
        lower: info.max_lower_coeff().clone(),
        upper: info.max_upper_coeff().clone(),
        dvd: info.max_dvd_coeff().clone(),
    })
}

fn cost2_of(i: &Info) -> Nat {
    nat_max(i.dvd.clone(), &nat_max(i.lower.clone(), &i.upper))
}

/// `sortVars infos` (private): decreasing `cost₁`, then decreasing `cost₂`, then the original
/// order (a total order, so any sort gives Lean's `qsort` result).
fn sort_vars(infos: &[Info]) -> Vec<usize> {
    let mut r: Vec<usize> = (0..infos.len()).collect();
    r.sort_by(|&x, &y| {
        cost1_of(&infos[y])
            .cmp(&cost1_of(&infos[x]))
            .then_with(|| cost2_of(&infos[y]).cmp(&cost2_of(&infos[x])))
            .then(x.cmp(&y))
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

/// `DvdCnstr.reorder c old2new`.
pub fn dvd_reorder(c: DvdCnstr, old2new: &LArray<Nat>) -> DvdCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    let c2 = c.clone().with_p(p).with_h(DvdCnstrProof::reorder(c));
    dvd_cnstr::norm(c2)
}

/// `EqCnstr.reorder c old2new`.
pub fn eq_reorder(c: EqCnstr, old2new: &LArray<Nat>) -> EqCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    eq_norm(EqCnstr::mk(p, EqCnstrProof::reorder(c)))
}

/// `LeCnstr.reorder c old2new`.
pub fn le_reorder(c: LeCnstr, old2new: &LArray<Nat>) -> LeCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    le_cnstr::norm(LeCnstr::mk(p, LeCnstrProof::reorder(c)))
}

/// `DiseqCnstr.reorder c old2new`.
pub fn diseq_reorder(c: DiseqCnstr, old2new: &LArray<Nat>) -> DiseqCnstr {
    let p = poly_reorder(c.p().clone(), old2new);
    diseq_norm(DiseqCnstr::mk(p, DiseqCnstrProof::reorder(c)))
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
    ::lean_obj::retype(slean_data::data::persistent_hash_map::map(
        ::lean_obj::retype_ref(slean_sym::lean_globals::lean::meta::sym::expr_ptr::INST_B_EQ_EXPR_PTR.get()),
        ::lean_obj::retype_ref(slean_sym::lean_globals::lean::meta::sym::expr_ptr::INST_HASHABLE_EXPR_PTR.get()),
        ::lean_obj::retype(pm),
        f.into_obj(),
    ))
}

/// `a.map fun _ => v` of a persistent array (structure kept).
fn map_const<T: Value, U: Value>(a: PersistentArray<T>, v: U) -> PersistentArray<U> {
    let f = Closure::from_fn_with(vec![v.into_obj()], 1, |caps, _args| caps[0].clone());
    ::lean_obj::retype(slean_data::data::persistent_array::map(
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

/// `reorderVars`: the variables renamed by `cmp`'s order when a variable is out of place (any
/// on the first reordering, one with `cost₁ > 1` afterwards).
pub fn reorder_vars(g: &mut GoalM<'_>) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_reorder_vars(g).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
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
    let (first_time, epoch) = slean_version::if_else_ge_4_36!({
        {
            let history = PersistentArray::<Obj>::cast_ref(s.vars_history()).clone();
            let sz = PersistentArrayExt::size(&history);
            (sz == 0, sz + 1)
        }
    } else {
        {
            let vp = PersistentArray::<Obj>::cast_ref(s.vars_prime());
            if PersistentArrayExt::size(vp) != 0 {
                return Ok(());
            }
            (true, 1)
        }
    });
    let needed = (0..n).any(|x| {
        old2new.get(x).copied().unwrap_or(0) != x
            && (first_time || cost1_of(&infos[x]) > Nat::small(1))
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
    let (n2o, o2n2) = (new2old.clone(), o2n.clone());
    modify(g, move |s| {
        let vs = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
        let new_vars = reorder_var_map(&vs, &n2o, || Expr::bvar(Nat::small(0)));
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
        let f = Closure::from_fn_with(vec![o2n2.clone().into_obj()], 1, |caps, args| {
            let o = LArray::<Nat>::cast_ref(&caps[0]);
            match LOption::<EqCnstr>::cast_ref(&args[0]).get() {
                Some(c) => LOption::some(eq_reorder(c.clone(), o)).into_obj(),
                None => LOption::<EqCnstr>::none().into_obj(),
            }
        });
        let eqs: PersistentArray<LOption<EqCnstr>> = ::lean_obj::retype(
            slean_data::data::persistent_array::map(f.into_obj(), ::lean_obj::retype(eqs)),
        );
        let stack = List::from_vec(s.elim_stack().iter().map(|x| renamed(&o2n2, x)).collect());
        let occurs = map_const(
            PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone(),
            TreeSet::<Nat>::empty(),
        );
        let s = slean_version::if_else_ge_4_36!({
            {
                let history = PersistentArray::<Obj>::cast_ref(s.vars_history())
                    .clone()
                    .push(Prod::new(vs.into_obj(), var_map.into_obj()).into_obj());
                s.with_vars_history(history.into_obj())
            }
        } else {
            s.with_vars_prime(vs.into_obj())
                .with_var_map_prime(var_map.into_obj())
        });
        s.with_vars(new_vars.into_obj())
            .with_var_map(new_var_map.into_obj())
            .with_nat_def(nat_def.into_obj())
            .with_dvds(dvds.into_obj())
            .with_lowers(lowers.into_obj())
            .with_uppers(uppers.into_obj())
            .with_diseqs(diseqs.into_obj())
            .with_elim_eqs(eqs.into_obj())
            .with_elim_stack(stack)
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
                    let _ = crate::handles::panic_m::<()>(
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
pub fn entry_reorder_diseq_splits(m: &Obj, old2new: LArray<Nat>) -> Obj {
    type M = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        Poly,
        lean_types::lean::expr::FVarId,
    >;
    let old2new = &old2new;
    let entries = lean_containers::phash_map::raw::foldl(m, Vec::new(), |mut acc, k, v| {
        acc.push((
            Poly::from_obj(k.clone()),
            lean_types::lean::expr::FVarId::from_obj(v.clone()),
        ));
        acc
    });
    entries
        .into_iter()
        .fold(
            lean_obj::retype::<_, M>(slean_data::data::persistent_hash_map::empty(
                lean_obj::retype_ref(slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY.get()),
                lean_obj::retype_ref(crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN.get()),
            )),
            |acc: M, (p, h)| {
            slean_data::data::persistent_hash_map::insert(
                slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY.get().clone(),
                crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN.get().clone(),
                acc,
                poly_reorder(p, old2new),
                h,
            )
        })
        .into_obj()
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.Arith.Cutsat.reorderVars` on v4.35: its compiled original.
        fn held_4_35_reorder_vars(g: & mut GoalM < '_ >) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_reorderVars"(g..10);
    }
}
// ---- end of port-drift --route v4.35 ----
