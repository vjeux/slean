//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Omega.OmegaM` (Lean/Elab/Tactic/Omega/OmegaM.lean):
//! the atoms of an `omega` problem, the facts recorded for each new atom, and the ground-term
//! evaluators.
//!
//! Not ported yet (the compiled originals run): `OmegaM.run`, `commitWhen` and
//! `withoutModifyingState`, which run `OmegaM` closures.

use super::ConstName;
use crate::core::rt::views::ExprExt;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::meta::defs::{OmegaConfig, OmegaConfigApi};
use lean_types::init::prelude::{BEq, Hashable, Name};
use lean_types::lean::elab::tactic::omega::omega_m::{ContextApi, State, StateApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{MetaCanonM, MetaM, OmegaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

static NAME_NAT_CAST: ConstName = ConstName::new();
static NAME_HADD: ConstName = ConstName::new();
static NAME_HMUL: ConstName = ConstName::new();
static NAME_HSUB: ConstName = ConstName::new();
static NAME_HDIV: ConstName = ConstName::new();
static NAME_HPOW: ConstName = ConstName::new();
static NAME_HMOD: ConstName = ConstName::new();
static NAME_INT: ConstName = ConstName::new();
static NAME_NAT: ConstName = ConstName::new();
static NAME_COEFFS_OF_LIST: ConstName = ConstName::new();
static NAME_INT_NAT_CAST_NONNEG: ConstName = ConstName::new();
static NAME_INT_OF_NAT_SUB_DICHOTOMY: ConstName = ConstName::new();
static NAME_INT_NAT_ABS: ConstName = ConstName::new();
static NAME_INT_LE_NAT_ABS: ConstName = ConstName::new();
static NAME_INT_NEG_LE_NAT_ABS: ConstName = ConstName::new();
static NAME_FIN_VAL: ConstName = ConstName::new();
static NAME_FIN_IS_LT: ConstName = ConstName::new();
static NAME_BITVEC_TO_NAT: ConstName = ConstName::new();
static NAME_BITVEC_IS_LT: ConstName = ConstName::new();
static NAME_NE: ConstName = ConstName::new();
static NAME_EQ: ConstName = ConstName::new();
static NAME_INT_INST_DECIDABLE_EQ: ConstName = ConstName::new();
static NAME_INST_DECIDABLE_NOT: ConstName = ConstName::new();
static NAME_INT_DEC_LT: ConstName = ConstName::new();
static NAME_NAT_DEC_LT: ConstName = ConstName::new();
static NAME_LT_LT: ConstName = ConstName::new();
static NAME_INT_INST_LT_INT: ConstName = ConstName::new();
static NAME_INST_LT_NAT: ConstName = ConstName::new();
static NAME_INT_MUL_EDIV_SELF_LE: ConstName = ConstName::new();
static NAME_INT_LT_MUL_EDIV_SELF_ADD: ConstName = ConstName::new();
static NAME_OMEGA_INT_POS_POW_OF_POS: ConstName = ConstName::new();
static NAME_INT_EMOD_NONNEG: ConstName = ConstName::new();
static NAME_INT_NE_OF_GT: ConstName = ConstName::new();
static NAME_INT_EMOD_LT_OF_POS: ConstName = ConstName::new();
static NAME_NAT_POW_POS: ConstName = ConstName::new();
static NAME_INT_OF_NAT_POS_OF_POS: ConstName = ConstName::new();
static NAME_INT_EMOD_OF_NAT_NONNEG: ConstName = ConstName::new();
static NAME_MIN_MIN: ConstName = ConstName::new();
static NAME_MAX_MAX: ConstName = ConstName::new();
static NAME_INT_MIN_LE_LEFT: ConstName = ConstName::new();
static NAME_INT_MIN_LE_RIGHT: ConstName = ConstName::new();
static NAME_INT_LE_MAX_LEFT: ConstName = ConstName::new();
static NAME_INT_LE_MAX_RIGHT: ConstName = ConstName::new();
static NAME_ITE: ConstName = ConstName::new();
static NAME_ITE_DISJUNCTION: ConstName = ConstName::new();
static NAME_TRACE_OMEGA: ConstName = ConstName::new();

/// The module's closed terms, built once at initialization.
fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(crate::tactic::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = dotted;
    NAME_NAT_CAST.set(d(&["Nat", "cast"]));
    NAME_HADD.set(d(&["HAdd", "hAdd"]));
    NAME_HMUL.set(d(&["HMul", "hMul"]));
    NAME_HSUB.set(d(&["HSub", "hSub"]));
    NAME_HDIV.set(d(&["HDiv", "hDiv"]));
    NAME_HPOW.set(d(&["HPow", "hPow"]));
    NAME_HMOD.set(d(&["HMod", "hMod"]));
    NAME_INT.set(d(&["Int"]));
    NAME_NAT.set(d(&["Nat"]));
    NAME_COEFFS_OF_LIST.set(d(&["Lean", "Omega", "Coeffs", "ofList"]));
    NAME_INT_NAT_CAST_NONNEG.set(d(&["Int", "natCast_nonneg"]));
    NAME_INT_OF_NAT_SUB_DICHOTOMY.set(d(&["Lean", "Omega", "Int", "ofNat_sub_dichotomy"]));
    NAME_INT_NAT_ABS.set(d(&["Int", "natAbs"]));
    NAME_INT_LE_NAT_ABS.set(d(&["Int", "le_natAbs"]));
    NAME_INT_NEG_LE_NAT_ABS.set(d(&["Lean", "Omega", "Int", "neg_le_natAbs"]));
    NAME_FIN_VAL.set(d(&["Fin", "val"]));
    NAME_FIN_IS_LT.set(d(&["Fin", "isLt"]));
    NAME_BITVEC_TO_NAT.set(d(&["BitVec", "toNat"]));
    NAME_BITVEC_IS_LT.set(d(&["BitVec", "isLt"]));
    NAME_NE.set(d(&["Ne"]));
    NAME_EQ.set(d(&["Eq"]));
    NAME_INT_INST_DECIDABLE_EQ.set(d(&["Int", "instDecidableEq"]));
    NAME_INST_DECIDABLE_NOT.set(d(&["instDecidableNot"]));
    NAME_INT_DEC_LT.set(d(&["Int", "decLt"]));
    NAME_NAT_DEC_LT.set(d(&["Nat", "decLt"]));
    NAME_LT_LT.set(d(&["LT", "lt"]));
    NAME_INT_INST_LT_INT.set(d(&["Int", "instLTInt"]));
    NAME_INST_LT_NAT.set(d(&["instLTNat"]));
    NAME_INT_MUL_EDIV_SELF_LE.set(d(&["Int", "mul_ediv_self_le"]));
    NAME_INT_LT_MUL_EDIV_SELF_ADD.set(d(&["Int", "lt_mul_ediv_self_add"]));
    NAME_OMEGA_INT_POS_POW_OF_POS.set(d(&["Lean", "Omega", "Int", "pos_pow_of_pos"]));
    NAME_INT_EMOD_NONNEG.set(d(&["Int", "emod_nonneg"]));
    NAME_INT_NE_OF_GT.set(d(&["Int", "ne_of_gt"]));
    NAME_INT_EMOD_LT_OF_POS.set(d(&["Int", "emod_lt_of_pos"]));
    NAME_NAT_POW_POS.set(d(&["Nat", "pow_pos"]));
    NAME_INT_OF_NAT_POS_OF_POS.set(d(&["Lean", "Omega", "Int", "ofNat_pos_of_pos"]));
    NAME_INT_EMOD_OF_NAT_NONNEG.set(d(&["Lean", "Omega", "Int", "emod_ofNat_nonneg"]));
    NAME_MIN_MIN.set(d(&["Min", "min"]));
    NAME_MAX_MAX.set(d(&["Max", "max"]));
    NAME_INT_MIN_LE_LEFT.set(d(&["Int", "min_le_left"]));
    NAME_INT_MIN_LE_RIGHT.set(d(&["Int", "min_le_right"]));
    NAME_INT_LE_MAX_LEFT.set(d(&["Int", "le_max_left"]));
    NAME_INT_LE_MAX_RIGHT.set(d(&["Int", "le_max_right"]));
    NAME_ITE.set(d(&["ite"]));
    NAME_ITE_DISJUNCTION.set(d(&["Lean", "Omega", "ite_disjunction"]));
    NAME_TRACE_OMEGA.set(d(&["omega"]));
}

/// `e.getAppFnArgs`: the head constant's name (none for another head) and the arguments.
fn app_fn_args(e: &Expr) -> (Option<Name>, Vec<Expr>) {
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => (Some(decl_name.clone()), e.get_app_args()),
        _ => (None, e.get_app_args()),
    }
}

fn is(f: &Option<Name>, n: &ConstName) -> bool {
    f.as_ref().is_some_and(|f| calls::name_beq(f, n.get()))
}

fn cnst(n: &ConstName, us: Vec<Level>) -> Expr {
    n.expr(us)
}

fn int_ty() -> Expr {
    cnst(&NAME_INT, vec![])
}

fn nat_q(e: &Expr) -> Option<Nat> {
    crate::data::vocab::expr2::nat_q(e.clone()).get().cloned()
}

fn int_q(e: &Expr) -> Option<Int> {
    crate::data::vocab::expr2::int_q(e.clone()).get().cloned()
}

/// `toExpr (i : Int)`.
fn int_to_expr(i: &Int) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get();
    Expr::from_obj(Closure::from_obj(inst.to_expr().clone()).apply1(i.clone().into_obj()))
}

/// `toExpr (n : Nat)`.
fn nat_to_expr(n: &Nat) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAT.get();
    Expr::from_obj(Closure::from_obj(inst.to_expr().clone()).apply1(n.clone().into_obj()))
}

/// `natCast? n`: `Expr.nat?`, also through `Nat.cast`.
pub fn nat_cast_q(n: &Expr) -> Option<Nat> {
    let (f, args) = app_fn_args(n);
    if is(&f, &NAME_NAT_CAST) && args.len() == 3 {
        return nat_q(&args[2]);
    }
    nat_q(n)
}

/// `intCast? n`: `Expr.int?`, also through `Nat.cast`.
pub fn int_cast_q(n: &Expr) -> Option<Int> {
    let (f, args) = app_fn_args(n);
    if is(&f, &NAME_NAT_CAST) && args.len() == 3 {
        return nat_q(&args[2]).map(|n| Int::of_nat(&n));
    }
    int_q(n)
}

#[derive(Clone, Copy)]
enum Op {
    Add,
    Mul,
    Sub,
    Div,
    Pow,
}

fn binop(f: &Option<Name>, args: &[Expr]) -> Option<Op> {
    if args.len() != 6 {
        return None;
    }
    if is(f, &NAME_HADD) {
        Some(Op::Add)
    } else if is(f, &NAME_HMUL) {
        Some(Op::Mul)
    } else if is(f, &NAME_HSUB) {
        Some(Op::Sub)
    } else if is(f, &NAME_HDIV) {
        Some(Op::Div)
    } else if is(f, &NAME_HPOW) {
        Some(Op::Pow)
    } else {
        None
    }
}

/// `groundNat? e`: the value of a closed natural number expression built from numerals,
/// `Nat.cast`, `+`, `*`, `-`, `/` and `^`.
pub fn ground_nat_q(e: &Expr) -> Option<Nat> {
    let (f, args) = app_fn_args(e);
    if is(&f, &NAME_NAT_CAST) && args.len() == 3 {
        return ground_nat_q(&args[2]);
    }
    if let Some(op) = binop(&f, &args) {
        let x = ground_nat_q(&args[4]);
        let y = ground_nat_q(&args[5]);
        let (x, y) = (x?, y?);
        return Some(match op {
            Op::Add => x.add(&y),
            Op::Mul => x.mul(&y),
            Op::Sub => x.sub(&y),
            Op::Div => x.div(&y),
            Op::Pow => slean_rt::nat::pow(&x, &y),
        });
    }
    nat_q(e)
}

/// `x ^ n` on `Int`.
fn int_pow(x: &Int, n: &Nat) -> Int {
    let mut r = Int::from_i64(1);
    let mut b = x.clone();
    let mut n = n.clone();
    let two = Nat::small(2);
    while !n.is_zero() {
        if !n.modulo(&two).is_zero() {
            r = r.mul(&b);
        }
        n = n.div(&two);
        if !n.is_zero() {
            b = b.mul(&b);
        }
    }
    r
}

/// `groundInt? e`: the value of a closed integer expression built from numerals, `Nat.cast`,
/// `+`, `*`, `-`, `/` and `^` (a natural exponent).
pub fn ground_int_q(e: &Expr) -> Option<Int> {
    let (f, args) = app_fn_args(e);
    if is(&f, &NAME_NAT_CAST) && args.len() == 3 {
        return ground_nat_q(&args[2]).map(|n| Int::of_nat(&n));
    }
    if let Some(op) = binop(&f, &args) {
        if let Op::Pow = op {
            let x = ground_int_q(&args[4]);
            let y = ground_nat_q(&args[5]);
            let (x, y) = (x?, y?);
            return Some(int_pow(&x, &y));
        }
        let x = ground_int_q(&args[4]);
        let y = ground_int_q(&args[5]);
        let (x, y) = (x?, y?);
        return Some(match op {
            Op::Add => x.add(&y),
            Op::Mul => x.mul(&y),
            Op::Sub => x.sub(&y),
            Op::Div => x.ediv(&y),
            Op::Pow => unreachable!(),
        });
    }
    int_q(e)
}

/// `mkEqReflWithExpectedType a b`: `(Eq.refl a : a = b)`.
pub fn mk_eq_refl_with_expected_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    let refl = crate::meta::app_builder::exports::mk_eq_refl(m, a.clone())?;
    let eq = crate::meta::app_builder::exports::mk_eq(m, a, b)?;
    Ok(crate::meta::app_builder::exports::mk_expected_prop_hint_e(
        refl, eq,
    ))
}

/// The `MetaM` under an `OmegaM` handle.
fn meta<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaM<'a> {
    m.inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
}

/// The `CanonM` under an `OmegaM` handle.
fn canon_m<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaCanonM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `cfg`: the user's configuration.
pub fn cfg(m: &mut OmegaM<'_>) -> OmegaConfig {
    m.inner_mut().inner_mut().ctx().cfg().clone()
}

/// `Expr`'s `BEq` and `Hashable` instances, as closures: `Expr.eqv` and `Expr.hash`.
fn expr_beq() -> BEq<Obj> {
    BEq::from_obj(
        Closure::from_fn(2, |mut args| {
            let b = Expr::from_obj(args.pop().unwrap());
            let a = Expr::from_obj(args.pop().unwrap());
            Obj::boxed(calls::expr_eqv(&a, &b) as usize)
        })
        .into_obj(),
    )
}

fn expr_hashable() -> Hashable<Obj> {
    Hashable::from_obj(
        Closure::from_fn(1, |mut args| {
            use lean_types::BoxedApi;
            let a = Expr::from_obj(args.pop().unwrap());
            lean_types::Boxed::<u64>::new(crate::data::vocab::expr::hash_ex(a)).into_obj()
        })
        .into_obj(),
    )
}

/// The recorded atoms, by index.
fn atoms_vec(state: &State) -> Vec<Expr> {
    let map: HashMap<Expr, Nat> = state.atoms().clone();
    let entries: LArray<lean_types::Prod<Expr, Nat>> = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_map::basic::hash_map_to_array(
            &expr_beq(),
            &expr_hashable(),
            ::lean_obj::retype(map),
        ),
    );
    let mut out: Vec<Option<Expr>> = vec![None; entries.len()];
    for p in entries.iter() {
        let i = calls::nat_to_usize(p.snd());
        if i < out.len() {
            out[i] = Some(p.fst().clone());
        }
    }
    out.into_iter().flatten().collect()
}

/// `atoms`: the atoms recorded so far, in order.
pub fn atoms(m: &mut OmegaM<'_>) -> Vec<Expr> {
    let st = m.inner_mut().get_state();
    atoms_vec(&st)
}

/// `atomsList`: the atoms as a list literal of `Int`s.
pub fn atoms_list(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
    let xs = atoms(m);
    crate::meta::app_builder::exports::mk_list_lit(meta(m), int_ty(), List::from_vec(xs))
}

/// `atomsCoeffs`: the atoms as a `Coeffs`, built once per list of atoms in an `omega` run
/// ([`super::proof_cache`]).
pub fn atoms_coeffs(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
    let xs = atoms(m);
    let key = super::proof_cache::Key::atoms(&xs);
    let keep: Vec<&Obj> = xs.iter().map(|a| a.as_obj()).collect();
    super::proof_cache::memo(m, key, &keep, |m| {
        let l = atoms_list(m)?;
        Ok(Expr::app(cnst(&NAME_COEFFS_OF_LIST, vec![]), l))
    })
}

/// The atoms' addresses, the key of the proofs built over them ([`super::proof_cache::atoms_key`]);
/// `None` outside a caching run.
pub fn atoms_key(m: &mut OmegaM<'_>) -> Option<std::rc::Rc<[usize]>> {
    if !super::proof_cache::active() {
        return None;
    }
    let st = m.inner_mut().get_state();
    let obj = st.clone().into_obj();
    super::proof_cache::atoms_key(&obj, || {
        atoms_vec(&st).iter().map(|a| a.as_obj().addr()).collect()
    })
}

/// The core state's name generator (`Core.State.ngen`).
impl super::proof_cache::FreshNames for OmegaM<'_> {
    fn fresh_state(&mut self) -> (Obj, u64) {
        use lean_types::init::meta_types::NameGeneratorApi;
        use lean_types::lean::core_m::StateApi;
        let g = meta(self).inner().with_state(|s| s.ngen().clone());
        let idx = g.idx().to_small().map_or(u64::MAX, |i| i as u64);
        (g.name_prefix().clone().into_obj(), idx)
    }
    fn skip_fresh(&mut self, n: u64) {
        use lean_types::init::meta_types::NameGeneratorApi;
        use lean_types::lean::core_m::StateApi;
        if n == 0 {
            return;
        }
        meta(self).inner_mut().state().update(|s| {
            let g = s.ngen().clone();
            let next = Nat::add(g.idx(), &Nat::from_u64(n));
            s.with_ngen(g.with_idx(next))
        });
    }
}

fn app(f: &ConstName, us: Vec<Level>, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(cnst(f, us), Expr::app)
}

/// `List.insert a l`: `l` if it contains `a`, else `a :: l`.
fn list_insert(l: Vec<Expr>, a: Expr) -> Vec<Expr> {
    if l.iter().any(|x| calls::expr_eqv(x, &a)) {
        l
    } else {
        let mut v = Vec::with_capacity(l.len() + 1);
        v.push(a);
        v.extend(l);
        v
    }
}

fn lt(ty: &ConstName, inst: &ConstName, a: Expr, b: Expr) -> Expr {
    app(
        &NAME_LT_LT,
        vec![Level::zero()],
        vec![cnst(ty, vec![]), cnst(inst, vec![]), a, b],
    )
}

/// `analyzeAtom e`: the facts recorded for a new atom.
pub fn analyze_atom(m: &mut OmegaM<'_>, e: &Expr) -> MetaResult<Vec<Expr>> {
    let (f, args) = app_fn_args(e);
    let zero = || closed!(int_to_expr(&Int::from_i64(0)));
    if is(&f, &NAME_NAT_CAST) && args.len() == 3 {
        if let ExprView::Const { decl_name, us } = args[0].view() {
            if calls::name_beq(decl_name, NAME_INT.get()) && us.is_nil() {
                let e2 = args[2].clone();
                let mut r = vec![app(&NAME_INT_NAT_CAST_NONNEG, vec![], vec![e2.clone()])];
                let split_nat_sub = cfg(m).split_nat_sub();
                let (g, gargs) = app_fn_args(&e2);
                if split_nat_sub && is(&g, &NAME_HSUB) && gargs.len() == 6 {
                    r = list_insert(
                        r,
                        app(
                            &NAME_INT_OF_NAT_SUB_DICHOTOMY,
                            vec![],
                            vec![gargs[4].clone(), gargs[5].clone()],
                        ),
                    );
                } else if is(&g, &NAME_INT_NAT_ABS) && gargs.len() == 1 {
                    r = list_insert(r, app(&NAME_INT_LE_NAT_ABS, vec![], vec![gargs[0].clone()]));
                    r = list_insert(
                        r,
                        app(&NAME_INT_NEG_LE_NAT_ABS, vec![], vec![gargs[0].clone()]),
                    );
                } else if is(&g, &NAME_FIN_VAL) && gargs.len() == 2 {
                    r = list_insert(
                        r,
                        app(
                            &NAME_FIN_IS_LT,
                            vec![],
                            vec![gargs[0].clone(), gargs[1].clone()],
                        ),
                    );
                } else if is(&g, &NAME_BITVEC_TO_NAT) && gargs.len() == 2 {
                    r = list_insert(
                        r,
                        app(
                            &NAME_BITVEC_IS_LT,
                            vec![],
                            vec![gargs[0].clone(), gargs[1].clone()],
                        ),
                    );
                }
                return Ok(r);
            }
        }
        return Ok(Vec::new());
    }
    if is(&f, &NAME_HDIV) && args.len() == 6 {
        let x = args[4].clone();
        let k = args[5].clone();
        return match nat_cast_q(&k) {
            None => Ok(Vec::new()),
            Some(n) if n.is_zero() => Ok(Vec::new()),
            Some(_) => {
                let ne_one = closed!(Expr::r#const(
                    NAME_NE.get().clone(),
                    List::cons(Level::succ(Level::zero()), List::nil())
                ));
                let ne_zero = [int_ty(), k.clone(), zero()]
                    .into_iter()
                    .fold(ne_one, Expr::app);
                let pos = lt(&NAME_INT, &NAME_INT_INST_LT_INT, zero(), k.clone());
                // `Decidable (k ≠ 0)` and `Decidable (0 < k)`: the instances synthesis finds
                // (spec 027 FR18).
                let eq_zero = [int_ty(), k.clone(), zero()].into_iter().fold(
                    closed!(cnst(&NAME_EQ, vec![Level::succ(Level::zero())])),
                    Expr::app,
                );
                let dec_eq = app(&NAME_INT_INST_DECIDABLE_EQ, vec![], vec![k.clone(), zero()]);
                let p1 = super::core::decide_proof(
                    ne_zero,
                    app(&NAME_INST_DECIDABLE_NOT, vec![], vec![eq_zero, dec_eq]),
                );
                let a = app(
                    &NAME_INT_MUL_EDIV_SELF_LE,
                    vec![],
                    vec![x.clone(), k.clone(), p1],
                );
                let p2 = super::core::decide_proof(
                    pos,
                    app(&NAME_INT_DEC_LT, vec![], vec![zero(), k.clone()]),
                );
                let b = app(&NAME_INT_LT_MUL_EDIV_SELF_ADD, vec![], vec![x, k, p2]);
                Ok(vec![a, b])
            }
        };
    }
    if is(&f, &NAME_HMOD) && args.len() == 6 {
        let x = args[4].clone();
        let k = args[5].clone();
        let (kf, kargs) = app_fn_args(&k);
        if is(&kf, &NAME_HPOW) && kargs.len() == 6 {
            let b = kargs[4].clone();
            let exp = kargs[5].clone();
            return match nat_cast_q(&b) {
                None => Ok(Vec::new()),
                Some(n) if n.is_zero() => Ok(Vec::new()),
                Some(_) => {
                    let b_pos = lt(&NAME_INT, &NAME_INT_INST_LT_INT, zero(), b.clone());
                    let p = super::core::decide_proof(
                        b_pos,
                        app(&NAME_INT_DEC_LT, vec![], vec![zero(), b.clone()]),
                    );
                    let pow_pos = app(&NAME_OMEGA_INT_POS_POW_OF_POS, vec![], vec![b, exp, p]);
                    Ok(vec![
                        app(
                            &NAME_INT_EMOD_NONNEG,
                            vec![],
                            vec![
                                x.clone(),
                                k.clone(),
                                app(
                                    &NAME_INT_NE_OF_GT,
                                    vec![],
                                    vec![k.clone(), zero(), pow_pos.clone()],
                                ),
                            ],
                        ),
                        app(&NAME_INT_EMOD_LT_OF_POS, vec![], vec![x, k, pow_pos]),
                    ])
                }
            };
        }
        if is(&kf, &NAME_NAT_CAST) && kargs.len() == 3 {
            let int_head = match kargs[0].view() {
                ExprView::Const { decl_name, us } => {
                    calls::name_beq(decl_name, NAME_INT.get()) && us.is_nil()
                }
                _ => false,
            };
            if int_head {
                let k2 = kargs[2].clone();
                let (k2f, k2args) = app_fn_args(&k2);
                if is(&k2f, &NAME_HPOW) && k2args.len() == 6 {
                    let b = k2args[4].clone();
                    let exp = k2args[5].clone();
                    return match nat_cast_q(&b) {
                        None => Ok(Vec::new()),
                        Some(n) if n.is_zero() => Ok(Vec::new()),
                        Some(_) => {
                            let b_pos = lt(
                                &NAME_NAT,
                                &NAME_INST_LT_NAT,
                                nat_to_expr(&Nat::small(0)),
                                b.clone(),
                            );
                            let p = super::core::decide_proof(
                                b_pos,
                                app(
                                    &NAME_NAT_DEC_LT,
                                    vec![],
                                    vec![nat_to_expr(&Nat::small(0)), b.clone()],
                                ),
                            );
                            let pow_pos = app(&NAME_NAT_POW_POS, vec![], vec![b, exp, p]);
                            let cast_pos =
                                app(&NAME_INT_OF_NAT_POS_OF_POS, vec![], vec![k2, pow_pos]);
                            Ok(vec![
                                app(
                                    &NAME_INT_EMOD_NONNEG,
                                    vec![],
                                    vec![
                                        x.clone(),
                                        k.clone(),
                                        app(
                                            &NAME_INT_NE_OF_GT,
                                            vec![],
                                            vec![k.clone(), zero(), cast_pos.clone()],
                                        ),
                                    ],
                                ),
                                app(&NAME_INT_EMOD_LT_OF_POS, vec![], vec![x, k, cast_pos]),
                            ])
                        }
                    };
                }
                // Since coercions are pushed inside `%`, `(x : Int) % (y : Int)` is non-negative.
                let (xf, xargs) = app_fn_args(&x);
                if is(&xf, &NAME_NAT_CAST) && xargs.len() == 3 {
                    let x_int = match xargs[0].view() {
                        ExprView::Const { decl_name, us } => {
                            calls::name_beq(decl_name, NAME_INT.get()) && us.is_nil()
                        }
                        _ => false,
                    };
                    if x_int {
                        return Ok(vec![app(
                            &NAME_INT_EMOD_OF_NAT_NONNEG,
                            vec![],
                            vec![xargs[2].clone(), k],
                        )]);
                    }
                }
                return Ok(Vec::new());
            }
        }
        return Ok(Vec::new());
    }
    if is(&f, &NAME_MIN_MIN) && args.len() == 4 {
        let (x, y) = (args[2].clone(), args[3].clone());
        return Ok(vec![
            app(&NAME_INT_MIN_LE_LEFT, vec![], vec![x.clone(), y.clone()]),
            app(&NAME_INT_MIN_LE_RIGHT, vec![], vec![x, y]),
        ]);
    }
    if is(&f, &NAME_MAX_MAX) && args.len() == 4 {
        let (x, y) = (args[2].clone(), args[3].clone());
        return Ok(vec![
            app(&NAME_INT_LE_MAX_LEFT, vec![], vec![x.clone(), y.clone()]),
            app(&NAME_INT_LE_MAX_RIGHT, vec![], vec![x, y]),
        ]);
    }
    if is(&f, &NAME_ITE) && args.len() == 5 {
        if calls::expr_eqv(&args[0], &int_ty()) {
            return Ok(vec![app(
                &NAME_ITE_DISJUNCTION,
                vec![Level::zero()],
                args.clone(),
            )]);
        }
        return Ok(Vec::new());
    }
    Ok(Vec::new())
}

/// `lookup e`: the index of `e` (up to `canon`) among the atoms, recording it if new together
/// with its facts (`none` when it was already recorded).
pub fn lookup(m: &mut OmegaM<'_>, e: Expr) -> MetaResult<(Nat, Option<Vec<Expr>>)> {
    let c = m.inner_mut().get_state();
    let e = crate::meta::canonicalizer::exports::canon(canon_m(m), e)?;
    let found: lean_types::Option<Nat> = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_map::basic::hash_map_get_q(
            expr_beq(),
            expr_hashable(),
            ::lean_obj::retype_ref(c.atoms()),
            e.clone().into_obj(),
        ),
    );
    if let Some(i) = found.get() {
        return Ok((i.clone(), None));
    }
    crate::core::rt::trace::trace(meta(m), NAME_TRACE_OMEGA.get(), || {
        crate::m!("New atom: ", e.clone())
    })?;
    let facts = analyze_atom(m, &e)?;
    if {
        use crate::core::rt::trace::TraceM;
        crate::core::rt::trace::is_tracing_enabled_for(meta(m).trace_core(), NAME_TRACE_OMEGA.get())
    } && !facts.is_empty()
    {
        let mut tys = Vec::with_capacity(facts.len());
        for f in &facts {
            tys.push(crate::meta::basic::MetaOps::infer_type(meta(m), f.clone())?);
        }
        crate::core::rt::trace::trace(meta(m), NAME_TRACE_OMEGA.get(), || {
            crate::m!(
                "New facts: ",
                crate::core::rt::message::of_list(List::from_vec(
                    tys.iter()
                        .map(|t| crate::data::vocab::message_format::of_expr_port(t.clone()))
                        .collect(),
                ))
            )
        })?;
    }
    let mut st = m.inner_mut().state();
    let mut index = Nat::small(0);
    st.update(|c| {
        let atoms = c.atoms().clone();
        let size = slean_init::core_data::lean_std::data::hash_map::basic::hash_map_size(
            ::lean_obj::retype_ref(&expr_beq()),
            ::lean_obj::retype_ref(&expr_hashable()),
            ::lean_obj::retype_ref(&atoms),
        );
        index = size.clone();
        let atoms = ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
                expr_beq(),
                expr_hashable(),
                ::lean_obj::retype(atoms),
                e.clone().into_obj(),
                size.into_obj(),
            ),
        );
        lean_types::lean::elab::tactic::omega::omega_m::State::mk(atoms)
    });
    Ok((index, Some(facts)))
}

/// `OmegaM.run m cfg`: `m` with an empty cache and atom table, `cfg` as its configuration, under
/// `CanonM.run'` (transparency `instances`, an empty canonicalizer state).
pub fn run<R>(
    m: &mut MetaM<'_>,
    cfg: OmegaConfig,
    f: impl FnOnce(&mut OmegaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_obj::monad::{MonadHandle, ReaderLayer, ScalarReaderLayer, StateLayer};
    use lean_types::lean::elab::tactic::omega::omega_m::{Context, ContextApi, State, StateApi};
    let canon_init = crate::lean_globals::lean::meta::canonicalizer::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let empty = || {
        ::lean_obj::retype::<_, HashMap<Expr, Nat>>(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_empty_with_capacity(
                &expr_beq(),
                &expr_hashable(),
                &Nat::small(8),
            ),
        )
    };
    let ctx = Context::mk(cfg);
    StateLayer::run(canon_init, m.reborrow(), |canon_st| {
        // `TransparencyMode.instances`
        let mut canon = ScalarReaderLayer::new(3u8, canon_st.reborrow());
        let mut rl = ReaderLayer::new(&ctx, canon.reborrow());
        StateLayer::run(State::mk(empty()), rl.reborrow(), |st| {
            StateLayer::run(
                empty().into_obj(),
                st.reborrow(),
                |om| f(&mut om.reborrow()),
            )
            .0
        })
        .0
    })
    .0
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.OmegaM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn run(m: &mut MetaM<'_>, x: lean_obj::Obj, cfg: OmegaConfig) -> MetaResult<lean_obj::Obj> {
        use lean_obj::Value;
        crate::tactic::init_ports();
        let x = lean_obj::closure::Closure::from_obj(x);
        super::run(m, cfg, |m| {
            x.call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.natCast?")]
    pub fn nat_cast_q(n: Expr) -> lean_types::Option<Nat> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::nat_cast_q(&n))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.intCast?")]
    pub fn int_cast_q(n: Expr) -> lean_types::Option<Int> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::int_cast_q(&n))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.groundNat?")]
    pub fn ground_nat_q(e: Expr) -> lean_types::Option<Nat> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::ground_nat_q(&e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.groundInt?")]
    pub fn ground_int_q(e: Expr) -> lean_types::Option<Int> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::ground_int_q(&e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.mkEqReflWithExpectedType", boxed)]
    pub fn mk_eq_refl_with_expected_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_eq_refl_with_expected_type(m, a, b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.cfg", boxed, red_arg(x2 borrowed, void), red_arg_boxed)]
    pub fn cfg(m: &mut OmegaM<'_>) -> MetaResult<OmegaConfig> {
        crate::tactic::init_ports();
        Ok(super::cfg(m))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atoms", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn atoms(m: &mut OmegaM<'_>) -> MetaResult<LArray<Expr>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::atoms(m)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atomsList", boxed, red_arg(x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn atoms_list(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::atoms_list(m)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atomsCoeffs", boxed, red_arg(x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn atoms_coeffs(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::atoms_coeffs(m)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.analyzeAtom", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn analyze_atom(m: &mut OmegaM<'_>, e: Expr) -> MetaResult<List<Expr>> {
        crate::tactic::init_ports();
        Ok(List::from_vec(super::analyze_atom(m, &e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.lookup", boxed)]
    pub fn lookup(
        m: &mut OmegaM<'_>,
        e: Expr,
    ) -> MetaResult<Prod<Nat, lean_types::Option<List<Expr>>>> {
        crate::tactic::init_ports();
        let (i, facts) = super::lookup(m, e)?;
        Ok(Prod::new(
            i,
            lean_types::Option::from_option(facts.map(List::from_vec)),
        ))
    }
}
