//! `src/Lean/Elab/Tactic/Omega/OmegaM.lean` (Lean v4.37.0; Copyright (c) 2023 Lean FRO, LLC, Apache 2.0), for code that calls it by name:
//! `OmegaM`'s state as Lean has it, over the engine's algorithms.

use crate::meta::app_builder::mk_list_lit;
use crate::meta::form::nat_pow;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::monad::{MonadHandle as _, ReaderLayer, ScalarReaderLayer, StateLayer};
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::meta::defs::{OmegaConfig, OmegaConfigApi as _};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::elab::tactic::omega::omega_m::{
    Context, ContextApi as _, State, StateApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{MetaCanonM, MetaM, OmegaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_base::name;
use slean_base::names::NameLit;
use slean_base::number::Integer;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_meta_arena::omega::terms::Reads;
use slean_meta_arena::omega::{self as engine, Question};
use slean_rt::containers::HashMapExt as _;

/// `OmegaM.run x cfg`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.OmegaM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn run(m: &mut MetaM<'_>, x: Obj, cfg: OmegaConfig) -> MetaResult<Obj> {
    let ctx = Context::mk(cfg);
    let atoms = State::mk(HashMap::empty());
    let cache = HashMap::<Expr, Obj>::empty().into_obj();
    let canon = crate::meta::canonicalizer::exports::inst_inhabited_state();
    let r = StateLayer::run(canon, m.reborrow(), |m| {
        let mut m = ScalarReaderLayer::new(TransparencyMode::Instances as u8, m.reborrow());
        let m = ReaderLayer::new(&ctx, m.reborrow());
        let r = StateLayer::run(atoms, m, |m| {
            let r = StateLayer::run(cache, m.reborrow(), |m| {
                Closure::from_obj(x).into_call(&mut m.reborrow(), vec![])
            });
            r.0
        });
        r.0
    });
    r.0.map_err(Exception::from_obj)
}

/// `cfg`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.cfg", boxed, red_arg(x2 borrowed, void), red_arg_boxed)]
pub fn cfg(m: &mut OmegaM<'_>) -> MetaResult<OmegaConfig> {
    Ok(m.inner().inner().ctx().cfg().clone())
}

/// The configuration as the engine has it.
pub(super) fn engine_config(cfg: &OmegaConfig) -> engine::OmegaConfig {
    engine::OmegaConfig {
        split_disjunctions: cfg.split_disjunctions(),
        split_nat_sub: cfg.split_nat_sub(),
        split_nat_abs: cfg.split_nat_abs(),
        split_min_max: cfg.split_min_max(),
    }
}

/// `m`'s `CanonM` and its `MetaM`.
fn canon_m<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaCanonM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

pub(super) fn meta<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaM<'a> {
    canon_m(m).inner_mut().inner_mut()
}

/// `atoms`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atoms", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn atoms(m: &mut OmegaM<'_>) -> MetaResult<LArray<Expr>> {
    let add = |mut atoms: Vec<_>, e: &Expr, i: &Nat| {
        atoms.push((e.clone(), i.clone()));
        atoms
    };
    let mut atoms = m.inner().with_state(|s| s.atoms().fold(Vec::new(), add));
    slean_base::sort::qsort(&mut atoms, |a, b| a.1 < b.1);
    Ok(LArray::from_vec(atoms.into_iter().map(|a| a.0).collect()))
}

/// `atomsList`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atomsList", boxed, red_arg(x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn atoms_list(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
    let atoms: Vec<Expr> = atoms(m)?.iter().cloned().collect();
    mk_list_lit(meta(m), constant(name!("Int")), &atoms)
}

/// `atomsCoeffs`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.atomsCoeffs", boxed, red_arg(x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn atoms_coeffs(m: &mut OmegaM<'_>) -> MetaResult<Expr> {
    let of_list = constant(name!("Lean.Omega.Coeffs.ofList"));
    Ok(Expr::app(of_list, atoms_list(m)?))
}

/// `commitWhen t`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.commitWhen", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn commit_when(m: &mut OmegaM<'_>, t: Obj) -> MetaResult<Obj> {
    let before = (m.inner().get_state(), m.get_state());
    let r = Closure::from_obj(t).into_call(m, Vec::new());
    let r = Prod::<Obj, lean_types::Boxed<bool>>::from_obj(r.map_err(Exception::from_obj)?);
    if !r.snd().get() {
        restore(m, before);
    }
    Ok(r.fst().clone())
}

/// `withoutModifyingState t`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.withoutModifyingState", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn without_modifying_state(m: &mut OmegaM<'_>, t: Obj) -> MetaResult<Obj> {
    let before = (m.inner().get_state(), m.get_state());
    let r = Closure::from_obj(t).into_call(m, Vec::new());
    let r = r.map_err(Exception::from_obj)?;
    restore(m, before);
    Ok(r)
}

fn restore(m: &mut OmegaM<'_>, (atoms, cache): (State, Obj)) {
    m.inner_mut().state().set(atoms);
    m.state().set(cache);
}

/// `f` of the term `e` and of how [`Reads`] reads Lean's terms.
fn read<T>(
    e: &Expr,
    f: impl for<'a> FnOnce(Reads<Objects<'a>>, &mut Objects<'a>, Term<'a>) -> Option<T>,
) -> Option<T> {
    use crate::data::vocab::expr2::{int_q, nat_q};
    let reads = Reads {
        nat: |_: &mut Objects<'_>, e: Term<'_>| nat_q(e.0).get().map(Into::into),
        int: |_: &mut Objects<'_>, e: Term<'_>| int_q(e.0).get().map(Into::into),
        pow: nat_pow,
    };
    f(reads, &mut Objects::new(&mut Kept::default()), Term(e))
}

/// `natCast? n`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.natCast?")]
pub fn nat_cast_q(n: Expr) -> lean_types::Option<Nat> {
    let n = read(&n, |reads, terms, n| reads.nat_cast(terms, n));
    lean_types::Option::from_option(n.map(|n| (&n).into()))
}

/// `intCast? n`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.intCast?")]
pub fn int_cast_q(n: Expr) -> lean_types::Option<Int> {
    integer(read(&n, |reads, terms, n| reads.int_cast(terms, n)))
}

/// `groundNat? e`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.groundNat?")]
pub fn ground_nat_q(e: Expr) -> lean_types::Option<Nat> {
    let n = read(&e, |reads, terms, e| reads.ground_nat(terms, e));
    lean_types::Option::from_option(n.map(|n| (&n).into()))
}

/// `groundInt? e`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.groundInt?")]
pub fn ground_int_q(e: Expr) -> lean_types::Option<Int> {
    integer(read(&e, |reads, terms, e| reads.ground_int(terms, e)))
}

fn integer(i: Option<Integer>) -> lean_types::Option<Int> {
    lean_types::Option::from_option(i.map(|i| (&i).into()))
}

/// `mkEqReflWithExpectedType a b`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.mkEqReflWithExpectedType", boxed)]
pub fn mk_eq_refl_with_expected_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    proof(m, Question::Refl, &[&a, &b])
}

/// The one term that answers `question`.
pub(super) fn proof(m: &mut MetaM<'_>, question: Question, of: &[&Expr]) -> MetaResult<Expr> {
    let mut answer = crate::meta::arena::omega(m, question, of)?;
    Ok(answer.pop().expect("one term"))
}

/// `analyzeAtom e`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.analyzeAtom", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn analyze_atom(m: &mut OmegaM<'_>, e: Expr) -> MetaResult<List<Expr>> {
    let question = Question::Facts(engine_config(&cfg(m)?));
    let facts = crate::meta::arena::omega(meta(m), question, &[&e])?;
    Ok(List::from_vec(facts))
}

/// `lookup e`
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.lookup", boxed)]
pub fn lookup(
    m: &mut OmegaM<'_>,
    e: Expr,
) -> MetaResult<Prod<Nat, lean_types::Option<List<Expr>>>> {
    use lean_types::Option as LOption;
    let before = m.inner().get_state();
    let e = crate::meta::canonicalizer::canon(canon_m(m), &e)?;
    if let Some(i) = before.atoms().get(&e) {
        return Ok(Prod::new(i.clone(), LOption::none()));
    }
    let question = Question::NewAtom(engine_config(&cfg(m)?));
    let facts = crate::meta::arena::omega(meta(m), question, &[&e])?;
    let mut i = Nat::small(0);
    m.inner_mut().state().update(|s| {
        let atoms = s.into_atoms();
        i = Nat::small(atoms.size());
        State::mk(atoms.insert(e, i.clone()))
    });
    Ok(Prod::new(i, LOption::some(List::from_vec(facts))))
}

/// The constant `c`, without levels: a closed term, made once.
pub(super) fn constant(c: NameLit) -> Expr {
    use slean_term::form::Form as _;
    Objects::new(&mut Kept::default()).known_const(c).0.clone()
}
