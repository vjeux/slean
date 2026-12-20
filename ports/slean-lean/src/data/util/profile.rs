//! Port of Lean v4.37.0's `src/Lean/Util/Profile.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: `profileitIOUnsafe`, the `EIO` form of `profileit` (the runtime's
//! `lean_profileit` times the action).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::ExceptApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;

lean_obj::import! {
    /// `profileit category opts fn decl` (`@[extern "lean_profileit"]`).
    fn profileit(category: &LString, opts: &Options, f: Obj, decl: Name) -> Obj = "lean_profileit";
}

/// [`profileit_io_unsafe`] at the result's and the error's views, for Rust callers holding typed views (spec 016: Rust callers call it directly; the export keeps the `Obj` signature).
pub fn profileit_io_unsafe_as<E: lean_obj::Value, T: lean_obj::Value>(
    category: &LString,
    opts: &Options,
    act: Obj,
    decl: Name,
) -> Result<T, E> {
    profileit_io_unsafe(category, opts, act, decl)
        .map(lean_obj::Value::from_obj)
        .map_err(lean_obj::Value::from_obj)
}

/// `profileitIOUnsafe category opts act decl`: `profileit` of the thunk running `act` (`unsafeEIO`:
/// its result or error as an `Except`), whose result is returned or thrown.
#[lean_obj::lean_export("Lean.profileitIOUnsafe", erased = [0, 1], io, boxed, red_arg(x2 borrowed, x3 borrowed, x4, x5, void), red_arg_boxed)]
pub fn profileit_io_unsafe(
    category: &LString,
    opts: &Options,
    act: Obj,
    decl: Name,
) -> Result<Obj, Obj> {
    let thunk = Closure::from_fn_with(vec![act], 1, |caps, _unit| {
        type E = lean_types::init::prelude::Except<Obj, Obj>;
        let out = Closure::cast_ref(&caps[0]).apply1(Obj::boxed(0));
        // `unsafeEIO prog`, its exception thrown again after the profile:
        // Lean catches every exception here.
        match lean_obj::closure::decode_est_out(out) {
            Ok(a) => E::ok(a).into_obj(),
            Err(e) => E::error(e).into_obj(),
        }
    });
    let r = profileit(category, opts, thunk.into_obj(), decl);
    match lean_types::init::prelude::Except::<Obj, Obj>::cast_ref(&r).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
        lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!("Except: not an Except"),
    }
}

static N_PROFILER: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::data::data::options::name("profiler"));
static N_PROFILER_THRESHOLD: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::data::data::options::name("profiler.threshold"));

/// `get_profiler o` (private, `@[export lean_get_profiler]`): the `profiler` option (default
/// `false`), which the runtime's timing of `profileit` reads.
pub fn get_profiler(o: Options) -> bool {
    crate::data::data::options::get_bool(&o, N_PROFILER.get(), false)
}

#[lean_obj::lean_export(
    "_private.Lean.Util.Profile.0.Lean.get_profiler",
    symbol = "lean_get_profiler",
    boxed
)]
pub fn get_profiler_export(o: &Options) -> bool {
    crate::data::data::options::get_bool(o, N_PROFILER.get(), false)
}

/// `profiler.threshold.getSecs o` (`@[export lean_get_profiler_threshold]`): the
/// `profiler.threshold` option (default 100 ms), `Nat.toFloat` of it over 1000.
#[lean_obj::lean_export(
    "Lean.profiler.threshold.getSecs",
    symbol = "lean_get_profiler_threshold",
    boxed
)]
pub fn profiler_threshold_get_secs(o: &Options) -> f64 {
    let o = o.clone();
    let n = crate::data::data::options::get_nat(&o, N_PROFILER_THRESHOLD.get(), 100);
    // `Nat.toFloat`: exact below 2^53, else the nearest float (a decimal parse rounds to nearest).
    let f = match n.to_u64() {
        Some(x) => x as f64,
        None => n.to_string().parse::<f64>().unwrap_or(f64::INFINITY),
    };
    f / 1000.0
}
