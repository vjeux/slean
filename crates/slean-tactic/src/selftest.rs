//! Differential tests' entry points (`cargo xtask tactic-selftest`,
//! crates/slean-tactic/tests/lean/*.lean): `@[extern]` declarations of `namespace SleanTactic`
//! reach a port's generic symbol and, side by side, the original compiled code it replaced
//! (`slean_lean_<symbol>`, renamed by `cargo xtask slean` and found at run time). Generic symbols
//! need this: Lean code calling `Lean.Meta.repeat'` directly gets a specialized copy at its call
//! site, never the generic code (the specializer copies any callee given a higher-order argument).
//!
//! spec 022 FR10: generic code through dictionaries (crates/slean-tactic/tests/lean/repeat.lean).

use slean_rt::lean::lean_object;

type O = *mut lean_object;

unsafe extern "C" {
    fn l_Lean_Meta_repeat_x27Core(
        m: O,
        e: O,
        s: O,
        monad: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
    fn l_Lean_Meta_repeat_x27(
        m: O,
        e: O,
        s: O,
        monad: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
    fn l_Lean_Meta_repeat1_x27(
        m: O,
        e: O,
        s: O,
        monad: O,
        error: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
}

macro_rules! pair {
    ($port:ident, $orig:ident, $target:ident, ($($a:ident),*)) => {
        /// The port's generic symbol (the original's when the port is disabled).
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $port($($a: O),*) -> O {
            unsafe { $target($($a),*) }
        }
        /// Lean's compiled generic code.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $orig($($a: O),*) -> O {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($crate::selftest::__o!($a)),*) -> O;
            unsafe {
                slean_leanobj::port::original_cached::<F>(&ORIGINAL, stringify!($target))($($a),*)
            }
        }
    };
}

macro_rules! __o {
    ($a:ident) => {
        O
    };
}
pub(crate) use __o;

pair!(
    l_SleanTactic_repeatCore,
    l_SleanTactic_repeatCoreOrig,
    l_Lean_Meta_repeat_x27Core,
    (m, e, s, monad, except, backtrack, mctx, f, goals, max_iters)
);
pair!(
    l_SleanTactic_repeat,
    l_SleanTactic_repeatOrig,
    l_Lean_Meta_repeat_x27,
    (m, e, s, monad, except, backtrack, mctx, f, goals, max_iters)
);
pair!(
    l_SleanTactic_repeat1,
    l_SleanTactic_repeat1Orig,
    l_Lean_Meta_repeat1_x27,
    (
        m, e, s, monad, error, except, backtrack, mctx, f, goals, max_iters
    )
);

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_SleanTactic_repeatCore as *const (),
        l_SleanTactic_repeatCoreOrig as *const (),
        l_SleanTactic_repeat as *const (),
        l_SleanTactic_repeatOrig as *const (),
        l_SleanTactic_repeat1 as *const (),
        l_SleanTactic_repeat1Orig as *const (),
    ]
}

// ---------------------------------------------------------------------------------------------
// The `TacticM` layer (crates/slean-tactic/src/runtime.rs) side by side with Lean's own
// combinators (crates/slean-tactic/tests/lean/tactic_ops.lean). spec 022 FR6, FR7.

use crate::runtime::{TacticOps, TacticResult};
use lean_obj::closure::{Closure, est_out};
use lean_obj::ffi::{from_raw, into_raw};
use lean_obj::monad::FromArgs;
use lean_obj::{Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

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

fn unit() -> Obj {
    Obj::boxed(0)
}

/// A `TacticM` entry point called by compiled Lean: own arguments (objects owned, scalars as C
/// types), then the handle's eight slots, borrowed; the result is an `EST.Out`.
macro_rules! tactic_probe {
    ($name:ident($($a:ident: $ty:ty),*) |$t:ident| $body:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            $($a: $ty,)*
            s0: O, s1: O, s2: O, s3: O, s4: O, s5: O, s6: O, s7: O,
        ) -> O {
            let slots = [s0, s1, s2, s3, s4, s5, s6, s7];
            let mut handle = handle_from::<TacticM<'_>>(&slots);
            let $t = &mut handle;
            let r: TacticResult<Obj> = $body;
            into_raw(est_out(r.map_err(Exception::into_obj)))
        }
    };
}

/// The handle over the slots a probe's compiled caller passed.
fn handle_from<'a, H: FromArgs<'a>>(slots: &'a [O]) -> H {
    // SAFETY: the probes are called only by compiled Lean (their `@[extern]` declarations in
    // crates/slean-tactic/tests/lean), which passes the monad's slots borrowed, in compiled
    // order, alive during the call.
    unsafe { H::from_args(slots) }
}
/// An owned object argument.
fn own<T: Value>(p: O) -> T {
    // SAFETY: compiled Lean passes the probes' object arguments owned.
    unsafe { from_raw(p) }
}

tactic_probe!(l_SleanTactic_observing(x: O) |t| {
    let x: Closure = own(x);
    t.observing(|t| run(t, &x))
        .map(|o| lean_types::Option::<Obj>::from_option(o.map(|()| unit())).into_obj())
});

tactic_probe!(l_SleanTactic_tryCatchRestore(x: O, h: O) |t| {
    let (x, h): (Closure, Closure) = (own(x), own(h));
    t.try_catch_restore(|t| run(t, &x), |t, e| handle(t, &h, e)).map(|()| unit())
});

tactic_probe!(l_SleanTactic_tryCatch(x: O, h: O) |t| {
    let (x, h): (Closure, Closure) = (own(x), own(h));
    lean_obj::except::try_catch(t, |t| run(t, &x), |t, e| handle(t, &h, e)).map(|()| unit())
});

tactic_probe!(l_SleanTactic_tryCatchRuntime(x: O, h: O) |t| {
    let (x, h): (Closure, Closure) = (own(x), own(h));
    lean_obj::except::try_catch_runtime(t, |t| run(t, &x), |t, e| handle(t, &h, e))
        .map(|()| unit())
});

tactic_probe!(l_SleanTactic_orElse(x: O, y: O) |t| {
    let (x, y): (Closure, Closure) = (own(x), own(y));
    t.or_else(|t| run(t, &x), |t| run(t, &y)).map(|()| unit())
});

// `restoreInfo` comes as a `Nat` (0 or 1), not a `Bool`: the interpreter that runs the test file
// calls an `@[extern]` symbol with its arguments boxed, and a `uint8_t` parameter would receive
// `box(b)`. Objects arrive the same either way.
tactic_probe!(l_SleanTactic_saveRestore(x: O, restore_info: O) |t| {
    let x: Closure = own(x);
    let restore_info = own::<lean_obj::Nat>(restore_info).to_small() == Some(1);
    (|| {
        let s = t.save_state()?;
        run(t, &x)?;
        t.restore(&s, restore_info)
    })()
    .map(|()| unit())
});

tactic_probe!(l_SleanTactic_withoutRecover(x: O) |t| {
    let x: Closure = own(x);
    t.without_recover(|t| run(t, &x)).map(|()| unit())
});

tactic_probe!(l_SleanTactic_withElaborator(n: O, x: O) |t| {
    let (n, x): (lean_types::init::prelude::Name, Closure) = (own(n), own(x));
    t.with_elaborator(n, |t| run(t, &x)).map(|()| unit())
});

tactic_probe!(l_SleanTactic_recover() | t | Ok(Obj::boxed(t.recover() as usize)));

tactic_probe!(l_SleanTactic_elaborator() | t | Ok(t.elaborator().clone().into_obj()));

tactic_probe!(l_SleanTactic_getGoals() | t | Ok(t.get_goals().into_obj()));

tactic_probe!(l_SleanTactic_setGoals(gs: O) |t| {
    t.set_goals(own(gs));
    Ok(unit())
});

tactic_probe!(
    l_SleanTactic_reverseGoals() | t | {
        t.modify_goals(|gs| {
            let mut v: Vec<_> = gs.iter().cloned().collect();
            v.reverse();
            lean_types::List::from_vec(v)
        });
        Ok(unit())
    }
);

tactic_probe!(l_SleanTactic_callTactic(f: O, stx: O) |t| {
    let f: Closure = own(f);
    t.call_tactic(&f, own(stx)).map(|()| unit())
});

/// The `TacticM` probes, referenced from the binary so the linker keeps them.
pub fn tactic_probes() -> Vec<*const ()> {
    vec![
        l_SleanTactic_observing as *const (),
        l_SleanTactic_tryCatchRestore as *const (),
        l_SleanTactic_tryCatch as *const (),
        l_SleanTactic_tryCatchRuntime as *const (),
        l_SleanTactic_orElse as *const (),
        l_SleanTactic_saveRestore as *const (),
        l_SleanTactic_withoutRecover as *const (),
        l_SleanTactic_withElaborator as *const (),
        l_SleanTactic_recover as *const (),
        l_SleanTactic_elaborator as *const (),
        l_SleanTactic_getGoals as *const (),
        l_SleanTactic_setGoals as *const (),
        l_SleanTactic_reverseGoals as *const (),
        l_SleanTactic_callTactic as *const (),
    ]
}

// ---------------------------------------------------------------------------------------------
// The Lets port (crates/slean-tactic/src/meta/tactic/lets.rs) side by side with Lean's
// `Lean.Meta.Tactic.Lets` (crates/slean-tactic/tests/lean/lets_ops.lean), until `export!` swaps
// the port in for Lean's own callers.

use crate::meta::tactic::lets;
use lean_types::List;
use lean_types::init::meta_types::{ExtractLetsConfig, LiftLetsConfig, LiftLetsConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::monad::MetaM;

/// A `MetaM` entry point called by compiled Lean: own arguments (objects owned), then the
/// handle's four slots, borrowed; the result is an `EST.Out`.
macro_rules! meta_probe {
    ($name:ident($($a:ident: $ty:ty),*) |$m:ident| $body:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name($($a: $ty,)* s0: O, s1: O, s2: O, s3: O) -> O {
            crate::init_ports();
            let slots = [s0, s1, s2, s3];
            let mut handle = handle_from::<MetaM<'_>>(&slots);
            let $m = &mut handle;
            let r: TacticResult<Obj> = $body;
            into_raw(est_out(r.map_err(Exception::into_obj)))
        }
    };
}

/// A `Bool` passed as a `Nat` (see `l_SleanTactic_saveRestore`).
fn flag(p: O) -> bool {
    own::<lean_obj::Nat>(p).to_small() == Some(1)
}

fn extract_result(((ids, names), g): ((Vec<FVarId>, List<Name>), MVarId)) -> Obj {
    let pair = lean_types::Prod::<lean_obj::LArray<FVarId>, List<Name>>::new(
        lean_obj::LArray::from_vec(ids),
        names,
    );
    lean_types::Prod::new(pair, g).into_obj()
}

meta_probe!(l_SleanTactic_extractLets(g: O, names: O, cfg: O) |m| {
    let cfg = lets::Config::of(&own::<ExtractLetsConfig>(cfg));
    lets::mvar_extract_lets(m, own(g), own(names), cfg).map(extract_result)
});

meta_probe!(l_SleanTactic_extractLetsLocalDecl(g: O, fvar: O, names: O, cfg: O) |m| {
    let cfg = lets::Config::of(&own::<ExtractLetsConfig>(cfg));
    lets::mvar_extract_lets_local_decl(m, own(g), own(fvar), own(names), cfg).map(extract_result)
});

meta_probe!(l_SleanTactic_liftLets(g: O, cfg: O) |m| {
    let cfg = lets::Config::of(own::<LiftLetsConfig>(cfg).to_extract_lets_config());
    lets::mvar_lift_lets(m, own(g), cfg).map(Value::into_obj)
});

meta_probe!(l_SleanTactic_liftLetsLocalDecl(g: O, fvar: O, cfg: O) |m| {
    let cfg = lets::Config::of(own::<LiftLetsConfig>(cfg).to_extract_lets_config());
    lets::mvar_lift_lets_local_decl(m, own(g), own(fvar), cfg).map(Value::into_obj)
});

meta_probe!(l_SleanTactic_metaLiftLets(e: O, cfg: O) |m| {
    let cfg = lets::Config::of(own::<LiftLetsConfig>(cfg).to_extract_lets_config());
    lets::lift_lets(m, own::<Expr>(e), cfg).map(Value::into_obj)
});

meta_probe!(l_SleanTactic_letToHave(g: O, fail: O) |m| {
    lets::mvar_let_to_have(m, own(g), flag(fail)).map(Value::into_obj)
});

meta_probe!(l_SleanTactic_letToHaveLocalDecl(g: O, fvar: O, fail: O) |m| {
    lets::mvar_let_to_have_local_decl(m, own(g), own(fvar), flag(fail)).map(Value::into_obj)
});

/// The Lets probes, referenced from the binary so the linker keeps them.
pub fn lets_probes() -> Vec<*const ()> {
    vec![
        l_SleanTactic_extractLets as *const (),
        l_SleanTactic_extractLetsLocalDecl as *const (),
        l_SleanTactic_liftLets as *const (),
        l_SleanTactic_liftLetsLocalDecl as *const (),
        l_SleanTactic_metaLiftLets as *const (),
        l_SleanTactic_letToHave as *const (),
        l_SleanTactic_letToHaveLocalDecl as *const (),
    ]
}
