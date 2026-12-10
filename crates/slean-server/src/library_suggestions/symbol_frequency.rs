//! Port of `Lean.LibrarySuggestions.SymbolFrequency` (`src/Lean/LibrarySuggestions/SymbolFrequency.lean`):
//! the relevant constants of the imported theorems and their symbol frequencies, computed on
//! first use in parallel tasks outside the heartbeat budget and cached for the process, in the
//! module's own `SharedCache` references (`importedRelevantConstantsRef`, `symbolFrequencyMapRef`);
//! until lean-calls reads those, the three functions stay compiled and SineQuaNon uses the
//! cache machinery here.

use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps as _;

type R<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;

/// A `SharedCache` reference (a `builtin_initialize` global, persistent).
fn cache_ref(r: &Obj) -> LeanRef<Obj> {
    LeanRef::new(r.clone()).expect("an IO.Ref")
}

fn interrupt() -> Exception {
    use lean_types::lean::exception::ExceptionApi as _;
    let id = lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
        .get()
        .clone();
    Exception::internal(id, Value::from_obj(Obj::boxed(0)))
}

/// `withUncountedHeartbeats x`: `x` without a heartbeat limit, the heartbeat counter restored
/// afterwards; cancellation still checked first.
pub(super) fn with_uncounted_heartbeats<T>(
    c: &mut CoreM<'_>,
    x: impl FnOnce(&mut CoreM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    c.check_system("library suggestion initialization")?;
    let heartbeats = lean_calls::init::system::io::get_num_heartbeats();
    let ctx = c.ctx();
    let cold = ctx.to_cold().clone().with_max_heartbeats(Nat::small(0));
    let inner = slean_core::rt::core_m::copy_of(ctx).with_to_cold(cold);
    let r = c.with_ctx(&inner, x);
    lean_calls::init::system::io::set_num_heartbeats(heartbeats);
    r
}

/// A `BaseIO Unit` action from a Rust function (its world argument ignored).
fn base_io(f: impl Fn() + Send + Sync + 'static) -> Obj {
    crate::support::closure_fn(1, move |_| {
        f();
        Obj::boxed(0)
    })
    .into_obj()
}

/// `waitInterruptibly t`: `t`'s value, or an interrupt as soon as the caller is cancelled.
fn wait_interruptibly(c: &mut CoreM<'_>, t: lean_types::Task<LOption<Obj>>) -> R<LOption<Obj>> {
    use lean_calls::init::system::{cancel_token, io, promise};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if io::has_finished(&t) {
        return Ok(t.get().clone());
    }
    let Some(tk) = c.ctx().to_cold().cancel_tk_q().get().cloned() else {
        return Ok(io::io_wait(t));
    };
    let result = promise::new::<LOption<LOption<Obj>>>();
    // The callbacks run on other threads: what they capture is marked multi-threaded first.
    let r1 = Shared::new(result.clone());
    cancel_token::on_set(
        &tk,
        base_io(move || {
            promise::resolve(LOption::none(), r1.get());
        }),
    );
    let r2 = Shared::new(result.clone());
    let k = crate::support::closure_fn(2, move |a| {
        promise::resolve(
            LOption::some(LOption::<Obj>::from_obj(a[0].clone())),
            r2.get(),
        );
        Obj::boxed(0)
    });
    io::base_io_chain_task(t, k.into_obj(), Nat::small(0), true);
    // `IO.wait (result.resultD none)`.
    match io::io_wait(promise::result_q(&result))
        .get()
        .and_then(|v| v.get().cloned())
    {
        Some(r) => Ok(r),
        None => Err(interrupt()),
    }
}

/// `SharedCache.getOrCompute cache x`: the cached value, else `x`'s, computed once at a time
/// (concurrent callers wait for the first one's); a computation that fails or is interrupted is
/// not cached, and its waiters compute the value themselves.
pub(super) fn get_or_compute(
    c: &mut CoreM<'_>,
    cache: &Obj,
    x: &dyn Fn(&mut CoreM<'_>) -> R<Obj>,
) -> R<Obj> {
    use lean_calls::init::system::promise;
    loop {
        let r = cache_ref(cache);
        let p = promise::new::<LOption<Obj>>();
        // `cache.modifyGet`: the running task, or ours (`promise.resultD none`) installed.
        let mut running: Option<lean_types::Task<LOption<Obj>>> = None;
        let mine =
            lean_calls::init::system::io::base_io_map_task::<LOption<LOption<Obj>>, LOption<Obj>>(
                crate::support::closure_fn(2, |a| {
                    LOption::<LOption<Obj>>::from_obj(a[0].clone())
                        .get()
                        .cloned()
                        .unwrap_or_else(LOption::none)
                        .into_obj()
                })
                .into_obj(),
                promise::result_q(&p),
                Nat::small(0),
                true,
            );
        r.modify(|cur| {
            match LOption::<lean_types::Task<LOption<Obj>>>::from_obj(cur.clone()).get() {
                Some(t) => {
                    running = Some(t.clone());
                    cur
                }
                None => LOption::some(lean_types::Task::<LOption<Obj>>::from_obj(mine.into_obj()))
                    .into_obj(),
            }
        });
        if let Some(t) = running {
            if let Some(v) = wait_interruptibly(c, t)?.get() {
                return Ok(v.clone());
            }
            continue;
        }
        let out = x(c);
        if let Ok(v) = &out {
            r.set(
                LOption::some(lean_types::Task::<LOption<Obj>>::pure(LOption::some(
                    v.clone(),
                )))
                .into_obj(),
            );
            promise::resolve(LOption::some(v.clone()), &p);
        }
        if !promise::is_resolved(&p) {
            r.set(Obj::boxed(0));
            promise::resolve(LOption::none(), &p);
        }
        return out;
    }
}

lean_obj::import! {
    fn imported_relevant_constants_compiled(m: &mut CoreM<'_>) -> Result<LArray<lean_types::Prod<Name, LArray<Name>>>, Exception> =
        "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants"(m..2);
    fn symbol_frequency_map_compiled(m: &mut CoreM<'_>) -> Result<Obj, Exception> =
        "l_Lean_LibrarySuggestions_symbolFrequencyMap"(m..2);
    fn symbol_frequency_compiled(m: &mut CoreM<'_>, n: &Name) -> Result<Nat, Exception> =
        "l_Lean_LibrarySuggestions_symbolFrequency"(n, m..2);
}

/// `importedRelevantConstants` (the compiled original: its cache is the module's
/// `importedRelevantConstantsRef`, which tests read, until lean-calls has it).
pub fn imported_relevant_constants(
    c: &mut CoreM<'_>,
) -> R<LArray<lean_types::Prod<Name, LArray<Name>>>> {
    imported_relevant_constants_compiled(c)
}

/// `Lean.LibrarySuggestions.symbolFrequencyMap` (the compiled original, as above).
pub fn symbol_frequency_map(c: &mut CoreM<'_>) -> R<TreeMap<Name, Nat>> {
    symbol_frequency_map_compiled(c).map(Value::from_obj)
}

/// `Lean.LibrarySuggestions.symbolFrequency n` (the compiled original, as above).
pub fn symbol_frequency(c: &mut CoreM<'_>, n: &Name) -> R<Nat> {
    symbol_frequency_compiled(c, n)
}
