//! Port of `Lean.LibrarySuggestions.SymbolFrequency` (`src/Lean/LibrarySuggestions/SymbolFrequency.lean`):
//! the relevant constants of the imported theorems and their symbol frequencies, computed on
//! first use in parallel tasks outside the heartbeat budget and cached for the process, in the
//! module's own `SharedCache` references (`importedRelevantConstantsRef`, `symbolFrequencyMapRef`).

use crate::core::rt::core_m::CoreOps as _;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt as _;

type R<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;

/// A `SharedCache` reference (a `builtin_initialize` global, persistent).
fn cache_ref(r: &Obj) -> LeanRef<Obj> {
    LeanRef::new(r.clone()).expect("an IO.Ref")
}

fn interrupt() -> Exception {
    use lean_types::lean::exception::ExceptionApi as _;
    let id = crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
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
    let heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
    let ctx = c.ctx();
    let cold = ctx.to_cold().clone().with_max_heartbeats(Nat::small(0));
    let inner = crate::core::rt::core_m::copy_of(ctx).with_to_cold(cold);
    let r = c.with_ctx(&inner, x);
    lean_types::externs::init::system::io::set_num_heartbeats(heartbeats);
    r
}

/// A `BaseIO Unit` action from a Rust function (its world argument ignored).
fn base_io(f: impl Fn() + Send + Sync + 'static) -> Obj {
    crate::server::support::closure_fn(1, move |_| {
        f();
        Obj::boxed(0)
    })
    .into_obj()
}

/// `waitInterruptibly t`: `t`'s value, or an interrupt as soon as the caller is cancelled.
fn wait_interruptibly(c: &mut CoreM<'_>, t: lean_types::Task<LOption<Obj>>) -> R<LOption<Obj>> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if slean_init::system::init::system::io::has_finished(::lean_obj::retype_ref(&t)) {
        return Ok(t.get().clone());
    }
    let Some(tk) = c.ctx().to_cold().cancel_tk_q().get().cloned() else {
        return Ok(lean_types::externs::init::system::io::io_wait(t));
    };
    let result = lean_types::externs::init::system::promise::new::<LOption<LOption<Obj>>>();
    // The callbacks run on other threads: what they capture is marked multi-threaded first.
    let r1 = Shared::new(result.clone());
    slean_init::system::init::system::cancel_token::on_set(
        &tk,
        base_io(move || {
            lean_types::externs::init::system::promise::resolve(LOption::none(), r1.get());
        }),
    );
    let r2 = Shared::new(result.clone());
    let k = crate::server::support::closure_fn(2, move |a| {
        lean_types::externs::init::system::promise::resolve(
            LOption::some(LOption::<Obj>::from_obj(a[0].clone())),
            r2.get(),
        );
        Obj::boxed(0)
    });
    slean_init::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(t),
        k.into_obj(),
        Nat::small(0),
        true,
    );
    // `IO.wait (result.resultD none)`.
    match lean_types::externs::init::system::io::io_wait(
        lean_types::externs::init::system::promise::result_q(&result),
    )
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
    loop {
        let r = cache_ref(cache);
        let p = lean_types::externs::init::system::promise::new::<LOption<Obj>>();
        // `cache.modifyGet`: the running task, or ours (`promise.resultD none`) installed.
        let mut running: Option<lean_types::Task<LOption<Obj>>> = None;
        let mine = lean_types::externs::init::system::io::base_io_map_task::<
            LOption<LOption<Obj>>,
            LOption<Obj>,
        >(
            crate::server::support::closure_fn(2, |a| {
                LOption::<LOption<Obj>>::from_obj(a[0].clone())
                    .get()
                    .cloned()
                    .unwrap_or_else(LOption::none)
                    .into_obj()
            })
            .into_obj(),
            lean_types::externs::init::system::promise::result_q(&p),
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
            lean_types::externs::init::system::promise::resolve(LOption::some(v.clone()), &p);
        }
        if !slean_init::system::init::system::promise::is_resolved(::lean_obj::retype_ref(&p)) {
            r.set(Obj::boxed(0));
            lean_types::externs::init::system::promise::resolve(LOption::none(), &p);
        }
        return out;
    }
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `Lean.LibrarySuggestions.importedRelevantConstants`: the relevant constants of each imported
/// theorem library suggestions consider, in `env.constants.map₁`'s order, computed in parallel
/// tasks (one chunk per hardware thread) and cached.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.importedRelevantConstants",
    boxed
)]
pub fn imported_relevant_constants(
    c: &mut CoreM<'_>,
) -> R<LArray<lean_types::Prod<Name, LArray<Name>>>> {
    let r = get_or_compute(c, crate::lean_globals::lean::library_suggestions::symbol_frequency::IMPORTED_RELEVANT_CONSTANTS_REF.get(), &|c| {
        with_uncounted_heartbeats(c, |c| {
            compute_imported_relevant_constants(c).map(Value::into_obj)
        })
    })?;
    Ok(Value::from_obj(r))
}

fn compute_imported_relevant_constants(
    c: &mut CoreM<'_>,
) -> R<LArray<lean_types::Prod<Name, LArray<Name>>>> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let env = c.env();
    let constants = crate::env::environment::constants(env.clone());
    // `env.constants.map₁.keysArray.filter`; from v4.37 `env.constants.map₁.foldl (fun cs n _ =>
    // cs.push n) #[] |>.filter` (the imported constants in their tries' order).
    let keys: Vec<Name> = {
        use lean_types::lean::data::s_map::SMapApi as _;
        slean_rt::containers::hash_map::raw::fold(
            constants.map1().as_obj(),
            Vec::new(),
            |mut v, k, _| {
                v.push(Name::cast_ref(k).clone());
                v
            },
        )
    };
    let names: Vec<Name> = keys
        .into_iter()
        .filter(|n| {
            !super::basic::is_denied_premise(env.clone(), n.clone(), false)
                && crate::core::original_const_kind::was_originally_theorem(env.clone(), n.clone())
        })
        .collect();
    let cancel_tk = c.ctx().to_cold().cancel_tk_q().clone();
    let tk_for_chunks = Shared::new(cancel_tk.clone());
    let visit_chunk = crate::server::support::closure_monadic_fn::<lean_types::monad::CoreFamily>(
        1,
        move |c, args| {
            let chunk = LArray::<Name>::from_obj(args[0].clone());
            let tk = tk_for_chunks.get().clone();
            run_meta(c, |m| {
                crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
                    let mut types = Vec::with_capacity(chunk.len());
                    for n in chunk.iter() {
                        // `getConstInfo name`.
                        let env = crate::meta::basic::MetaOps::env(m);
                        let Some(ci) = crate::env::environment::find_q(env, n.clone(), false)
                            .get()
                            .cloned()
                        else {
                            return crate::meta::imports::throw_unknown_constant(m, n.clone());
                        };
                        types.push(crate::data::vocab::declaration::ci_type(&ci));
                    }
                    let consts = super::basic::relevant_constants_of_each_unsafe(
                        m,
                        &LArray::from_vec(types),
                        &tk,
                    )?;
                    let pairs: Vec<lean_types::Prod<Name, LArray<Name>>> = chunk
                        .iter()
                        .cloned()
                        .zip(consts.iter().cloned())
                        .map(|(n, cs)| lean_types::Prod::new(n, cs))
                        .collect();
                    Ok(LArray::from_vec(pairs).into_obj())
                })
            })
            .map_err(Value::into_obj)
        },
    );
    // Chunks bound the size of each task's `MetaM` caches; more chunks repeat more work.
    let n_tasks =
        (lean_types::externs::init::system::platform::get_hardware_concurrency(Obj::boxed(0))
            as usize)
            .max(1);
    let chunk_size = names.len().div_ceil(n_tasks).max(1);
    let mut tasks = Vec::new();
    for i in 0..n_tasks {
        let lo = (i * chunk_size).min(names.len());
        let hi = ((i + 1) * chunk_size).min(names.len());
        if lo >= hi {
            continue;
        }
        let chunk = LArray::from_vec(names[lo..hi].to_vec());
        // `Core.wrapAsync visitChunk none`, then `EIO.asTask (act chunk)`.
        let act =
            crate::env::core_m_ops::wrap_async(c, visit_chunk.clone().into_obj(), LOption::none())?;
        let applied = Closure::from_obj(act).apply1(chunk.into_obj());
        tasks.push(lean_obj::retype::<
            _,
            lean_types::Task<lean_types::init::prelude::Except<Exception, Obj>>,
        >(slean_init::system::init::system::io::eio_as_task(
            applied,
            Nat::small(0),
        )));
    }
    let mut consts: Vec<lean_types::Prod<Name, LArray<Name>>> = Vec::with_capacity(names.len());
    for t in tasks {
        use lean_types::init::prelude::ExceptView;
        match lean_types::externs::init::system::io::io_wait(t).view() {
            ExceptView::Ok { a0 } => consts.extend(
                LArray::<lean_types::Prod<Name, LArray<Name>>>::from_obj(a0.clone())
                    .iter()
                    .cloned(),
            ),
            ExceptView::Error { a0 } => return Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    let _ = cancel_tk;
    Ok(LArray::from_vec(consts))
}

/// `Lean.LibrarySuggestions.symbolFrequencyMap`: how many imported theorem statements each constant
/// is relevant to, computed and cached on first use.
#[lean_obj::lean_export("Lean.LibrarySuggestions.symbolFrequencyMap", boxed)]
pub fn symbol_frequency_map(c: &mut CoreM<'_>) -> R<TreeMap<Name, Nat>> {
    let r = get_or_compute(
        c,
        crate::lean_globals::lean::library_suggestions::symbol_frequency::SYMBOL_FREQUENCY_MAP_REF
            .get(),
        &|c| {
            with_uncounted_heartbeats(c, |c| {
                let consts = imported_relevant_constants(c)?;
                let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
                let mut acc = TreeMap::<Name, Nat>::empty();
                for p in consts.iter() {
                    for n in p.snd().iter() {
                        // `acc.alter n fun count => some (count.getD 0 + 1)`.
                        let count = acc.get(cmp, n).cloned().unwrap_or_else(|| Nat::small(0));
                        acc = acc.insert(cmp, n.clone(), count.add(&Nat::small(1)));
                    }
                }
                Ok(acc.into_obj())
            })
        },
    )?;
    Ok(Value::from_obj(r))
}

/// `Lean.LibrarySuggestions.symbolFrequency n`: `n`'s count in `symbolFrequencyMap`, else 0.
#[lean_obj::lean_export("Lean.LibrarySuggestions.symbolFrequency", boxed)]
pub fn symbol_frequency(c: &mut CoreM<'_>, n: &Name) -> R<Nat> {
    let map = symbol_frequency_map(c)?;
    Ok(map
        .get(
            |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
            n,
        )
        .cloned()
        .unwrap_or_else(|| Nat::small(0)))
}

/// Runs the `CoreM` action `x` (a closure over the handle's context and state).
fn run_action(c: &mut CoreM<'_>, x: &Obj) -> R<Obj> {
    lean_obj::closure::Closure::from_obj(x.clone())
        .call(c, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withUncountedHeartbeats x` (private; compiled code calls it with its action): `x` without a
/// heartbeat limit, the heartbeat counter restored after.
#[lean_obj::lean_export("_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.withUncountedHeartbeats", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn with_uncounted_heartbeats_export(c: &mut CoreM<'_>, x: Obj) -> R<Obj> {
    with_uncounted_heartbeats(c, |c| run_action(c, &x))
}

/// `SharedCache.getOrCompute cache x` (private, its `_redArg` form): the cached value, else `x`'s,
/// computed once while concurrent callers wait.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.SharedCache.getOrCompute._redArg",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn get_or_compute_export(c: &mut CoreM<'_>, cache: &Obj, x: Obj) -> R<Obj> {
    get_or_compute(c, cache, &|c| run_action(c, &x))
}

/// `(symbolFrequencyMap).getD n 0`'s lookup, specialized in `symbolFrequency`: `m`'s value at
/// `k` (`Name.quickCmp`), else `default`.
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.Const.getD._at_.Lean.LibrarySuggestions.symbolFrequency.spec_0._redArg",
    boxed
)]
pub fn frequency_get_d(m: &Obj, k: &Obj, default: &Obj) -> Obj {
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    slean_rt::containers::tree_map::raw::get_entry(&cmp, m, k)
        .map_or_else(|| default.clone(), |(_, v)| v.clone())
}
