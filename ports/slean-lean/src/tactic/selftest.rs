//! The differential tests' entry points (crates/slean-tactic/tests/lean): each `@[extern
//! "l_SleanTactic_*"]` declaration there is a `native` `export!` entry here, running a port or a
//! runtime operation on the handle the entry builds; the test compares it with Lean's compiled
//! counterpart. No `unsafe`: the entries are `export!`'s generated glue.

use crate::tactic::meta::tactic::{apply as apply_port, constructor as ctor_port, lets};
use crate::tactic::runtime::{TacticOps, TacticResult};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj};
use lean_types::init::meta::defs::ApplyConfig;
use lean_types::init::meta_types::{ExtractLetsConfig, LiftLetsConfig};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

type MetaResult<T> = Result<T, Exception>;

fn unit() -> Obj {
    Obj::boxed(0)
}

/// A `Bool` the test passes as a `Nat` (0 or 1).
fn flag(n: &Nat) -> bool {
    n.to_small() == Some(1)
}

// ---------------------------------------------------------------------------------------------
// Repeat (tests/lean/repeat.lean): the generic ports on the caller's dictionaries; the test's
// `Orig` declarations bind the generic symbols themselves (the generated entries). spec 023
// FR10.

lean_obj::export! {
    native fn l_SleanTactic_repeatCore(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::meta::tactic::repeat::repeat_core_export;
    native fn l_SleanTactic_repeat(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::meta::tactic::repeat::repeat_export;
    native fn l_SleanTactic_repeat1(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::meta::tactic::repeat::repeat1_export;
}

use lean_types::init::prelude::{Monad, MonadExcept};
use lean_types::lean::exception::MonadError;
use lean_types::lean::metavar_context::MonadMCtx;
use lean_types::lean::util::monad_backtrack::MonadBacktrack;

/// `repeat'Core` through its generic symbol (the compiled original or the generated entry).
pub fn repeat_core_orig(
    monad: Monad<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    crate::tactic::meta::tactic::repeat::repeat_core_export(
        monad, except, backtrack, mctx, f, goals, max_iters,
    )
}

/// `repeat'` through its generic symbol.
pub fn repeat_orig(
    monad: Monad<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    crate::tactic::meta::tactic::repeat::repeat_export(
        monad, except, backtrack, mctx, f, goals, max_iters,
    )
}

/// `repeat1'` through its generic symbol.
#[allow(clippy::too_many_arguments)]
pub fn repeat1_orig(
    monad: Monad<Obj>,
    error: MonadError<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    crate::tactic::meta::tactic::repeat::repeat1_export(
        monad, error, except, backtrack, mctx, f, goals, max_iters,
    )
}

lean_obj::export! {
    native fn l_SleanTactic_repeatCoreOrig(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::selftest::repeat_core_orig;
    native fn l_SleanTactic_repeatOrig(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::selftest::repeat_orig;
    native fn l_SleanTactic_repeat1Orig(_m: _ O, _e: _ O, _s: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>, backtrack: lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj>, mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>, f: lean_obj::Obj, goals: lean_types::List<lean_types::lean::expr::MVarId>, max_iters: lean_obj::Nat) -> lean_obj::Obj = crate::tactic::selftest::repeat1_orig;
}

// ---------------------------------------------------------------------------------------------
// The `TacticM` layer (crates/slean-tactic/src/runtime.rs) side by side with Lean's own
// combinators (tests/lean/tactic_ops.lean). spec 023 FR46, FR47.

/// Runs a `TacticM Unit` action (a closure awaiting the handle's slots and the world).
fn run(t: &mut TacticM<'_>, x: &Closure) -> TacticResult<()> {
    x.call(t, vec![]).map(drop).map_err(Exception::from_obj)
}

/// Runs a handler `Exception → TacticM Unit` on `e`.
fn handle(t: &mut TacticM<'_>, h: &Closure, e: Exception) -> TacticResult<()> {
    h.call(t, vec![e.into_obj()])
        .map(drop)
        .map_err(Exception::from_obj)
}

pub fn observing(t: &mut TacticM<'_>, x: Closure) -> TacticResult<Obj> {
    t.observing(|t| run(t, &x))
        .map(|o| LOption::<Obj>::from_option(o.map(|()| unit())).into_obj())
}

pub fn try_catch_restore(t: &mut TacticM<'_>, x: Closure, h: Closure) -> TacticResult<Obj> {
    t.try_catch_restore(|t| run(t, &x), |t, e| handle(t, &h, e))
        .map(|()| unit())
}

pub fn try_catch(t: &mut TacticM<'_>, x: Closure, h: Closure) -> TacticResult<Obj> {
    lean_obj::except::try_catch(t, |t| run(t, &x), |t, e| handle(t, &h, e)).map(|()| unit())
}

pub fn try_catch_runtime(t: &mut TacticM<'_>, x: Closure, h: Closure) -> TacticResult<Obj> {
    lean_obj::except::try_catch_runtime(t, |t| run(t, &x), |t, e| handle(t, &h, e)).map(|()| unit())
}

pub fn or_else(t: &mut TacticM<'_>, x: Closure, y: Closure) -> TacticResult<Obj> {
    t.or_else(|t| run(t, &x), |t| run(t, &y)).map(|()| unit())
}

pub fn save_restore(t: &mut TacticM<'_>, x: Closure, restore_info: Nat) -> TacticResult<Obj> {
    let s = t.save_state()?;
    run(t, &x)?;
    t.restore(&s, flag(&restore_info))?;
    Ok(unit())
}

pub fn without_recover(t: &mut TacticM<'_>, x: Closure) -> TacticResult<Obj> {
    t.without_recover(|t| run(t, &x)).map(|()| unit())
}

pub fn with_elaborator(t: &mut TacticM<'_>, n: Name, x: Closure) -> TacticResult<Obj> {
    t.with_elaborator(n, |t| run(t, &x)).map(|()| unit())
}

pub fn recover(t: &mut TacticM<'_>) -> TacticResult<Obj> {
    Ok(Obj::boxed(t.recover() as usize))
}

pub fn elaborator(t: &mut TacticM<'_>) -> TacticResult<Obj> {
    Ok(t.elaborator().clone().into_obj())
}

pub fn get_goals(t: &mut TacticM<'_>) -> TacticResult<Obj> {
    Ok(t.get_goals().into_obj())
}

pub fn set_goals(t: &mut TacticM<'_>, gs: List<MVarId>) -> TacticResult<Obj> {
    t.set_goals(gs);
    Ok(unit())
}

pub fn reverse_goals(t: &mut TacticM<'_>) -> TacticResult<Obj> {
    t.modify_goals(|gs| {
        let mut v: Vec<_> = gs.iter().cloned().collect();
        v.reverse();
        List::from_vec(v)
    });
    Ok(unit())
}

pub fn call_tactic(t: &mut TacticM<'_>, f: Closure, stx: Syntax) -> TacticResult<Obj> {
    t.call_tactic(&f, stx).map(|()| unit())
}

lean_obj::export! {
    native fn l_SleanTactic_observing(x: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::observing boxed l_SleanTactic_observing___boxed;
    native fn l_SleanTactic_tryCatchRestore(x: lean_obj::closure::Closure, h: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::try_catch_restore boxed l_SleanTactic_tryCatchRestore___boxed;
    native fn l_SleanTactic_tryCatch(x: lean_obj::closure::Closure, h: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::try_catch boxed l_SleanTactic_tryCatch___boxed;
    native fn l_SleanTactic_tryCatchRuntime(x: lean_obj::closure::Closure, h: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::try_catch_runtime boxed l_SleanTactic_tryCatchRuntime___boxed;
    native fn l_SleanTactic_orElse(x: lean_obj::closure::Closure, y: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::or_else boxed l_SleanTactic_orElse___boxed;
    native fn l_SleanTactic_saveRestore(x: lean_obj::closure::Closure, restore_info: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::save_restore boxed l_SleanTactic_saveRestore___boxed;
    native fn l_SleanTactic_withoutRecover(x: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::without_recover boxed l_SleanTactic_withoutRecover___boxed;
    native fn l_SleanTactic_withElaborator(n: lean_types::init::prelude::Name, x: lean_obj::closure::Closure, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::with_elaborator boxed l_SleanTactic_withElaborator___boxed;
    native fn l_SleanTactic_recover(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::recover boxed l_SleanTactic_recover___boxed;
    native fn l_SleanTactic_elaborator(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::elaborator boxed l_SleanTactic_elaborator___boxed;
    native fn l_SleanTactic_getGoals(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::get_goals boxed l_SleanTactic_getGoals___boxed;
    native fn l_SleanTactic_setGoals(gs: lean_types::List<lean_types::lean::expr::MVarId>, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::set_goals boxed l_SleanTactic_setGoals___boxed;
    native fn l_SleanTactic_reverseGoals(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::reverse_goals boxed l_SleanTactic_reverseGoals___boxed;
    native fn l_SleanTactic_callTactic(f: lean_obj::closure::Closure, stx: lean_types::init::prelude::Syntax, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::call_tactic boxed l_SleanTactic_callTactic___boxed;
}

// ---------------------------------------------------------------------------------------------
// Lets (tests/lean/lets_ops.lean): the exported port functions themselves.

pub fn extract_lets(
    m: &mut MetaM<'_>,
    g: MVarId,
    names: List<Name>,
    cfg: ExtractLetsConfig,
) -> MetaResult<Prod<Prod<lean_obj::LArray<FVarId>, List<Name>>, MVarId>> {
    lets::mvar_extract_lets(m, g, names, cfg)
}

pub fn extract_lets_local_decl(
    m: &mut MetaM<'_>,
    g: MVarId,
    fvar: FVarId,
    names: List<Name>,
    cfg: ExtractLetsConfig,
) -> MetaResult<Prod<Prod<lean_obj::LArray<FVarId>, List<Name>>, MVarId>> {
    lets::mvar_extract_lets_local_decl(m, g, fvar, names, cfg)
}

pub fn lift_lets(m: &mut MetaM<'_>, g: MVarId, cfg: LiftLetsConfig) -> MetaResult<MVarId> {
    lets::mvar_lift_lets(m, g, cfg)
}

pub fn lift_lets_local_decl(
    m: &mut MetaM<'_>,
    g: MVarId,
    fvar: FVarId,
    cfg: LiftLetsConfig,
) -> MetaResult<MVarId> {
    lets::mvar_lift_lets_local_decl(m, g, fvar, cfg)
}

pub fn meta_lift_lets(m: &mut MetaM<'_>, e: Expr, cfg: LiftLetsConfig) -> MetaResult<Expr> {
    lets::lift_lets(m, e, cfg)
}

pub fn let_to_have(m: &mut MetaM<'_>, g: MVarId, fail: Nat) -> MetaResult<MVarId> {
    lets::mvar_let_to_have(m, g, flag(&fail))
}

pub fn let_to_have_local_decl(
    m: &mut MetaM<'_>,
    g: MVarId,
    fvar: FVarId,
    fail: Nat,
) -> MetaResult<MVarId> {
    lets::mvar_let_to_have_local_decl(m, g, fvar, flag(&fail))
}

lean_obj::export! {
    native fn l_SleanTactic_extractLets(g: lean_types::lean::expr::MVarId, names: lean_types::List<lean_types::init::prelude::Name>, cfg: lean_types::init::meta_types::ExtractLetsConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::Prod<lean_types::Prod<lean_obj::LArray<lean_types::lean::expr::FVarId>, lean_types::List<lean_types::init::prelude::Name>>, lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::extract_lets boxed l_SleanTactic_extractLets___boxed;
    native fn l_SleanTactic_extractLetsLocalDecl(g: lean_types::lean::expr::MVarId, fvar: lean_types::lean::expr::FVarId, names: lean_types::List<lean_types::init::prelude::Name>, cfg: lean_types::init::meta_types::ExtractLetsConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::Prod<lean_types::Prod<lean_obj::LArray<lean_types::lean::expr::FVarId>, lean_types::List<lean_types::init::prelude::Name>>, lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::extract_lets_local_decl boxed l_SleanTactic_extractLetsLocalDecl___boxed;
    native fn l_SleanTactic_liftLets(g: lean_types::lean::expr::MVarId, cfg: lean_types::init::meta_types::LiftLetsConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::lift_lets boxed l_SleanTactic_liftLets___boxed;
    native fn l_SleanTactic_liftLetsLocalDecl(g: lean_types::lean::expr::MVarId, fvar: lean_types::lean::expr::FVarId, cfg: lean_types::init::meta_types::LiftLetsConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::lift_lets_local_decl boxed l_SleanTactic_liftLetsLocalDecl___boxed;
    native fn l_SleanTactic_metaLiftLets(e: lean_types::lean::expr::Expr, cfg: lean_types::init::meta_types::LiftLetsConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::Expr via lean_types::monad::MetaM<'_> = crate::tactic::selftest::meta_lift_lets boxed l_SleanTactic_metaLiftLets___boxed;
    native fn l_SleanTactic_letToHave(g: lean_types::lean::expr::MVarId, fail: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::let_to_have boxed l_SleanTactic_letToHave___boxed;
    native fn l_SleanTactic_letToHaveLocalDecl(g: lean_types::lean::expr::MVarId, fvar: lean_types::lean::expr::FVarId, fail: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::let_to_have_local_decl boxed l_SleanTactic_letToHaveLocalDecl___boxed;
}

// ---------------------------------------------------------------------------------------------
// Apply and Constructor (tests/lean/apply_ops.lean).

pub fn apply(m: &mut MetaM<'_>, g: MVarId, e: Expr, cfg: ApplyConfig) -> MetaResult<List<MVarId>> {
    crate::tactic::init_ports();
    apply_port::apply(m, &g, e, &cfg, None)
}

pub fn apply_const(
    m: &mut MetaM<'_>,
    g: MVarId,
    c: Name,
    cfg: ApplyConfig,
) -> MetaResult<List<MVarId>> {
    crate::tactic::init_ports();
    apply_port::apply_const(m, &g, &c, &cfg)
}

pub fn apply_n(
    m: &mut MetaM<'_>,
    g: MVarId,
    e: Expr,
    n: Nat,
    approx: Nat,
) -> MetaResult<List<MVarId>> {
    crate::tactic::init_ports();
    apply_port::apply_n(m, &g, e, &n, flag(&approx))
}

pub fn split_and(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<List<MVarId>> {
    crate::tactic::init_ports();
    apply_port::split_and(m, &g)
}

pub fn exfalso(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    apply_port::exfalso(m, &g)
}

pub fn nth_constructor(
    m: &mut MetaM<'_>,
    name: Name,
    idx: Nat,
    expected: LOption<Nat>,
    g: MVarId,
) -> MetaResult<List<MVarId>> {
    crate::tactic::init_ports();
    apply_port::nth_constructor(m, &name, &idx, expected.get(), &g)
}

pub fn iff_of_eq(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    apply_port::iff_of_eq(m, &g)
}

pub fn propext(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    apply_port::propext(m, &g)
}

pub fn proof_irrel_heq(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<Obj> {
    crate::tactic::init_ports();
    apply_port::proof_irrel_heq(m, &g).map(|b| Obj::boxed(b as usize))
}

pub fn subsingleton_elim(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<Obj> {
    crate::tactic::init_ports();
    apply_port::subsingleton_elim(m, &g).map(|b| Obj::boxed(b as usize))
}

pub fn constructor_core(
    m: &mut MetaM<'_>,
    g: MVarId,
    cfg: ApplyConfig,
    find_all: Nat,
) -> MetaResult<Prod<List<MVarId>, lean_obj::LArray<Name>>> {
    crate::tactic::init_ports();
    let (gs, ctors) = ctor_port::constructor_core(m, &g, &cfg, flag(&find_all))?;
    Ok(Prod::new(gs, lean_obj::LArray::from_vec(ctors)))
}

pub fn exists_intro(m: &mut MetaM<'_>, g: MVarId, w: Expr) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    ctor_port::exists_intro(m, &g, w)
}

lean_obj::export! {
    native fn l_SleanTactic_apply(g: lean_types::lean::expr::MVarId, e: lean_types::lean::expr::Expr, cfg: lean_types::init::meta::defs::ApplyConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::apply boxed l_SleanTactic_apply___boxed;
    native fn l_SleanTactic_applyConst(g: lean_types::lean::expr::MVarId, c: lean_types::init::prelude::Name, cfg: lean_types::init::meta::defs::ApplyConfig, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::apply_const boxed l_SleanTactic_applyConst___boxed;
    native fn l_SleanTactic_applyN(g: lean_types::lean::expr::MVarId, e: lean_types::lean::expr::Expr, n: lean_obj::Nat, approx: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::apply_n boxed l_SleanTactic_applyN___boxed;
    native fn l_SleanTactic_splitAnd(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::split_and boxed l_SleanTactic_splitAnd___boxed;
    native fn l_SleanTactic_exfalso(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::exfalso boxed l_SleanTactic_exfalso___boxed;
    native fn l_SleanTactic_nthConstructor(name: lean_types::init::prelude::Name, idx: lean_obj::Nat, expected: lean_types::Option<lean_obj::Nat>, g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::nth_constructor boxed l_SleanTactic_nthConstructor___boxed;
    native fn l_SleanTactic_iffOfEq(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::iff_of_eq boxed l_SleanTactic_iffOfEq___boxed;
    native fn l_SleanTactic_propext(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::propext boxed l_SleanTactic_propext___boxed;
    native fn l_SleanTactic_proofIrrelHeq(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::MetaM<'_> = crate::tactic::selftest::proof_irrel_heq boxed l_SleanTactic_proofIrrelHeq___boxed;
    native fn l_SleanTactic_subsingletonElim(g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::MetaM<'_> = crate::tactic::selftest::subsingleton_elim boxed l_SleanTactic_subsingletonElim___boxed;
    native fn l_SleanTactic_constructorCore(g: lean_types::lean::expr::MVarId, cfg: lean_types::init::meta::defs::ApplyConfig, find_all: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::Prod<lean_types::List<lean_types::lean::expr::MVarId>, lean_obj::LArray<lean_types::init::prelude::Name>> via lean_types::monad::MetaM<'_> = crate::tactic::selftest::constructor_core boxed l_SleanTactic_constructorCore___boxed;
    native fn l_SleanTactic_existsIntro(g: lean_types::lean::expr::MVarId, wit: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::MetaM<'_> = crate::tactic::selftest::exists_intro boxed l_SleanTactic_existsIntro___boxed;
}

// ---------------------------------------------------------------------------------------------
// Elab.Tactic.Basic (tests/lean/basic_ops.lean): the exported port functions themselves.

use crate::tactic::elab::tactic::basic::exports as basic;

pub fn tag_untagged_goals(
    t: &mut TacticM<'_>,
    parent: Name,
    suffix: Name,
    gs: List<MVarId>,
) -> TacticResult<()> {
    basic::tag_untagged_goals(t, parent, suffix, &gs)
}

pub fn close_main_goal(t: &mut TacticM<'_>, n: Name, val: Expr, check: Nat) -> TacticResult<()> {
    basic::close_main_goal(t, n, val, flag(&check))
}

pub fn unit_of(t: TacticResult<()>) -> TacticResult<Obj> {
    t.map(|()| unit())
}

pub fn done(t: &mut TacticM<'_>) -> TacticResult<Obj> {
    unit_of(basic::done(t))
}

pub fn replace_main_goal(t: &mut TacticM<'_>, gs: List<MVarId>) -> TacticResult<Obj> {
    unit_of(basic::replace_main_goal(t, gs))
}

pub fn push_goals(t: &mut TacticM<'_>, gs: List<MVarId>) -> TacticResult<Obj> {
    unit_of(basic::push_goals(t, gs))
}

pub fn append_goals(t: &mut TacticM<'_>, gs: List<MVarId>) -> TacticResult<Obj> {
    unit_of(basic::append_goals(t, gs))
}

pub fn tag_untagged_goals_probe(
    t: &mut TacticM<'_>,
    parent: Name,
    suffix: Name,
    gs: List<MVarId>,
) -> TacticResult<Obj> {
    unit_of(tag_untagged_goals(t, parent, suffix, gs))
}

pub fn close_main_goal_probe(
    t: &mut TacticM<'_>,
    n: Name,
    val: Expr,
    check: Nat,
) -> TacticResult<Obj> {
    unit_of(close_main_goal(t, n, val, check))
}

lean_obj::export! {
    native fn l_SleanTactic_getMainGoal(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::get_main_goal boxed l_SleanTactic_getMainGoal___boxed;
    native fn l_SleanTactic_popMainGoal(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::lean::expr::MVarId via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::pop_main_goal boxed l_SleanTactic_popMainGoal___boxed;
    native fn l_SleanTactic_getUnsolvedGoals(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::get_unsolved_goals boxed l_SleanTactic_getUnsolvedGoals___boxed;
    native fn l_SleanTactic_replaceMainGoal(gs: lean_types::List<lean_types::lean::expr::MVarId>, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::replace_main_goal boxed l_SleanTactic_replaceMainGoal___boxed;
    native fn l_SleanTactic_pushGoals(gs: lean_types::List<lean_types::lean::expr::MVarId>, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::push_goals boxed l_SleanTactic_pushGoals___boxed;
    native fn l_SleanTactic_appendGoals(gs: lean_types::List<lean_types::lean::expr::MVarId>, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::append_goals boxed l_SleanTactic_appendGoals___boxed;
    native fn l_SleanTactic_getMainTag(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::init::prelude::Name via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::get_main_tag boxed l_SleanTactic_getMainTag___boxed;
    native fn l_SleanTactic_getMainTarget(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::lean::expr::Expr via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::get_main_target boxed l_SleanTactic_getMainTarget___boxed;
    native fn l_SleanTactic_done(s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::done boxed l_SleanTactic_done___boxed;
    native fn l_SleanTactic_focus(x: lean_obj::Obj, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::focus boxed l_SleanTactic_focus___boxed;
    native fn l_SleanTactic_focusAndDone(x: lean_obj::Obj, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::focus_and_done boxed l_SleanTactic_focusAndDone___boxed;
    native fn l_SleanTactic_withMainContext(x: lean_obj::Obj, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::with_main_context boxed l_SleanTactic_withMainContext___boxed;
    native fn l_SleanTactic_tryTactic(x: lean_obj::Obj, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio bool via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::try_tactic boxed l_SleanTactic_tryTactic___boxed;
    native fn l_SleanTactic_tagUntaggedGoals(parent: lean_types::init::prelude::Name, suffix: lean_types::init::prelude::Name, gs: lean_types::List<lean_types::lean::expr::MVarId>, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::tag_untagged_goals_probe boxed l_SleanTactic_tagUntaggedGoals___boxed;
    native fn l_SleanTactic_closeMainGoal(n: lean_types::init::prelude::Name, val: lean_types::lean::expr::Expr, check: lean_obj::Nat, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_obj::Obj via lean_types::monad::TacticM<'_> = crate::tactic::selftest::close_main_goal_probe boxed l_SleanTactic_closeMainGoal___boxed;
    native fn l_SleanTactic_evalTacticAt(stx: lean_types::init::prelude::Syntax, g: lean_types::lean::expr::MVarId, s0: slot, s1: slot, s2: slot, s3: slot, s4: slot, s5: slot, s6: slot, s7: slot, w: void) -> eio lean_types::List<lean_types::lean::expr::MVarId> via lean_types::monad::TacticM<'_> = crate::tactic::elab::tactic::basic::exports::eval_tactic_at boxed l_SleanTactic_evalTacticAt___boxed;
}

/// The entries, referenced from the binary so the linker keeps them.
pub fn probes() -> Vec<*const ()> {
    vec![
        l_SleanTactic_repeatCore as *const (),
        l_SleanTactic_repeat as *const (),
        l_SleanTactic_repeat1 as *const (),
        l_SleanTactic_repeatCoreOrig as *const (),
        l_SleanTactic_repeatOrig as *const (),
        l_SleanTactic_repeat1Orig as *const (),
        l_SleanTactic_observing as *const (),
        l_SleanTactic_observing___boxed as *const (),
        l_SleanTactic_tryCatchRestore as *const (),
        l_SleanTactic_tryCatchRestore___boxed as *const (),
        l_SleanTactic_tryCatch as *const (),
        l_SleanTactic_tryCatch___boxed as *const (),
        l_SleanTactic_tryCatchRuntime as *const (),
        l_SleanTactic_tryCatchRuntime___boxed as *const (),
        l_SleanTactic_orElse as *const (),
        l_SleanTactic_orElse___boxed as *const (),
        l_SleanTactic_saveRestore as *const (),
        l_SleanTactic_saveRestore___boxed as *const (),
        l_SleanTactic_withoutRecover as *const (),
        l_SleanTactic_withoutRecover___boxed as *const (),
        l_SleanTactic_withElaborator as *const (),
        l_SleanTactic_withElaborator___boxed as *const (),
        l_SleanTactic_recover as *const (),
        l_SleanTactic_recover___boxed as *const (),
        l_SleanTactic_elaborator as *const (),
        l_SleanTactic_elaborator___boxed as *const (),
        l_SleanTactic_getGoals as *const (),
        l_SleanTactic_getGoals___boxed as *const (),
        l_SleanTactic_setGoals as *const (),
        l_SleanTactic_setGoals___boxed as *const (),
        l_SleanTactic_reverseGoals as *const (),
        l_SleanTactic_reverseGoals___boxed as *const (),
        l_SleanTactic_callTactic as *const (),
        l_SleanTactic_callTactic___boxed as *const (),
        l_SleanTactic_extractLets as *const (),
        l_SleanTactic_extractLets___boxed as *const (),
        l_SleanTactic_extractLetsLocalDecl as *const (),
        l_SleanTactic_extractLetsLocalDecl___boxed as *const (),
        l_SleanTactic_liftLets as *const (),
        l_SleanTactic_liftLets___boxed as *const (),
        l_SleanTactic_liftLetsLocalDecl as *const (),
        l_SleanTactic_liftLetsLocalDecl___boxed as *const (),
        l_SleanTactic_metaLiftLets as *const (),
        l_SleanTactic_metaLiftLets___boxed as *const (),
        l_SleanTactic_letToHave as *const (),
        l_SleanTactic_letToHave___boxed as *const (),
        l_SleanTactic_letToHaveLocalDecl as *const (),
        l_SleanTactic_letToHaveLocalDecl___boxed as *const (),
        l_SleanTactic_apply as *const (),
        l_SleanTactic_apply___boxed as *const (),
        l_SleanTactic_applyConst as *const (),
        l_SleanTactic_applyConst___boxed as *const (),
        l_SleanTactic_applyN as *const (),
        l_SleanTactic_applyN___boxed as *const (),
        l_SleanTactic_splitAnd as *const (),
        l_SleanTactic_splitAnd___boxed as *const (),
        l_SleanTactic_exfalso as *const (),
        l_SleanTactic_exfalso___boxed as *const (),
        l_SleanTactic_nthConstructor as *const (),
        l_SleanTactic_nthConstructor___boxed as *const (),
        l_SleanTactic_iffOfEq as *const (),
        l_SleanTactic_iffOfEq___boxed as *const (),
        l_SleanTactic_propext as *const (),
        l_SleanTactic_propext___boxed as *const (),
        l_SleanTactic_proofIrrelHeq as *const (),
        l_SleanTactic_proofIrrelHeq___boxed as *const (),
        l_SleanTactic_subsingletonElim as *const (),
        l_SleanTactic_subsingletonElim___boxed as *const (),
        l_SleanTactic_constructorCore as *const (),
        l_SleanTactic_constructorCore___boxed as *const (),
        l_SleanTactic_existsIntro as *const (),
        l_SleanTactic_existsIntro___boxed as *const (),
        l_SleanTactic_getMainGoal as *const (),
        l_SleanTactic_getMainGoal___boxed as *const (),
        l_SleanTactic_popMainGoal as *const (),
        l_SleanTactic_popMainGoal___boxed as *const (),
        l_SleanTactic_getUnsolvedGoals as *const (),
        l_SleanTactic_getUnsolvedGoals___boxed as *const (),
        l_SleanTactic_replaceMainGoal as *const (),
        l_SleanTactic_replaceMainGoal___boxed as *const (),
        l_SleanTactic_pushGoals as *const (),
        l_SleanTactic_pushGoals___boxed as *const (),
        l_SleanTactic_appendGoals as *const (),
        l_SleanTactic_appendGoals___boxed as *const (),
        l_SleanTactic_getMainTag as *const (),
        l_SleanTactic_getMainTag___boxed as *const (),
        l_SleanTactic_getMainTarget as *const (),
        l_SleanTactic_getMainTarget___boxed as *const (),
        l_SleanTactic_done as *const (),
        l_SleanTactic_done___boxed as *const (),
        l_SleanTactic_focus as *const (),
        l_SleanTactic_focus___boxed as *const (),
        l_SleanTactic_focusAndDone as *const (),
        l_SleanTactic_focusAndDone___boxed as *const (),
        l_SleanTactic_withMainContext as *const (),
        l_SleanTactic_withMainContext___boxed as *const (),
        l_SleanTactic_tryTactic as *const (),
        l_SleanTactic_tryTactic___boxed as *const (),
        l_SleanTactic_tagUntaggedGoals as *const (),
        l_SleanTactic_tagUntaggedGoals___boxed as *const (),
        l_SleanTactic_closeMainGoal as *const (),
        l_SleanTactic_closeMainGoal___boxed as *const (),
        l_SleanTactic_evalTacticAt as *const (),
        l_SleanTactic_evalTacticAt___boxed as *const (),
    ]
}
