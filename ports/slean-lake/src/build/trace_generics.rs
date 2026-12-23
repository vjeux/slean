//! Lake.Build.Trace's instance-generic helpers (`Lake/Build/Trace.lean`): hashing through
//! `Hashable`/`ComputeHash` instances, trace mixing over `MixTrace`/`NilTrace` instances, and
//! the modification-time and hash checks over `GetMTime`/`CheckExists` instances.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::Boxed;
use lean_types::containers::{BoxedApi, ListApi};

use crate::build::trace::{NIL, mix};

fn unbox_u64(o: &Obj) -> u64 {
    Boxed::<u64>::cast_ref(o).get()
}

/// `Lake.Hash.ofHashable a` with the `Hashable` instance's function.
#[lean_obj::lean_export("Lake.Hash.ofHashable._redArg", boxed, types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.Hash.ofHashable", erased = [0], boxed, types(x1 = "lean_types::init::prelude::Hashable<lean_obj::Obj>"))]
pub fn hash_of_hashable(inst: impl Value, a: Obj) -> u64 {
    mix(NIL, unbox_u64(&Closure::cast_ref(inst.as_obj()).apply1(a)))
}

/// `Lake.pureHash a` with a `ComputeHash α Id` instance's function.
#[lean_obj::lean_export("Lake.pureHash._redArg", boxed, types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.pureHash", erased = [0], boxed, types(x1 = "lean_obj::Obj"))]
pub fn pure_hash(inst: impl Value, a: Obj) -> u64 {
    unbox_u64(&Closure::cast_ref(inst.as_obj()).apply1(a))
}

/// `Lake.instComputeHashIdOfHashable`: `Hash.ofHashable` as the instance's function.
#[lean_obj::lean_export(
    "Lake.instComputeHashIdOfHashable._redArg",
    types(x0 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.instComputeHashIdOfHashable", erased = [0], types(x1 = "lean_types::init::prelude::Hashable<lean_obj::Obj>"))]
pub fn inst_compute_hash_id_of_hashable(inst: impl Value) -> Obj {
    let h = lean_obj::Shared::new(inst.into_obj());
    Closure::from_fn(1, move |args| {
        Boxed::new(hash_of_hashable(h.get().clone(), args[0].clone())).into_obj()
    })
    .into_obj()
}

/// `Lake.instComputeTraceHashOfComputeHash`: the `ComputeHash` instance's function itself.
#[lean_obj::lean_export(
    "Lake.instComputeTraceHashOfComputeHash._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.instComputeTraceHashOfComputeHash", erased = [0, 1], boxed, types(x2 = "&lean_obj::Obj"))]
pub fn inst_compute_trace_hash_of_compute_hash<T: Value>(inst: &T) -> Obj {
    inst.as_obj().clone()
}

/// `Lake.inhabitedOfNilTrace`: the nil trace itself.
#[lean_obj::lean_export(
    "Lake.inhabitedOfNilTrace._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.inhabitedOfNilTrace", erased = [0], boxed, types(x1 = "&lean_obj::Obj"))]
pub fn inhabited_of_nil_trace<T: Value>(inst: &T) -> Obj {
    inst.as_obj().clone()
}

/// `Lake.instDecidableEqHash.decEq a b`.
pub fn hash_dec_eq(a: u64, b: u64) -> bool {
    a == b
}

/// `Lake.mixTraceList traces`: the traces mixed from the nil trace, left to right.
#[lean_obj::lean_export(
    "Lake.mixTraceList._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.mixTraceList", erased = [0], types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_types::List<lean_obj::Obj>"))]
pub fn mix_trace_list(mix_inst: impl Value, nil_inst: impl Value, traces: impl Value) -> Obj {
    let f = Closure::cast_ref(mix_inst.as_obj());
    lean_types::List::<Obj>::cast_ref(traces.as_obj())
        .iter()
        .fold(nil_inst.into_obj(), |acc, t| f.apply2(acc, t.clone()))
}

/// `Lake.mixTraceArray traces`.
#[lean_obj::lean_export("Lake.mixTraceArray", erased = [0], red_arg(x1, x2, x3), types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::LArray<lean_obj::Obj>"))]
pub fn mix_trace_array(mix_inst: impl Value, nil_inst: impl Value, traces: impl Value) -> Obj {
    let f = Closure::cast_ref(mix_inst.as_obj());
    LArray::<Obj>::cast_ref(traces.as_obj())
        .iter()
        .fold(nil_inst.into_obj(), |acc, t| f.apply2(acc, t.clone()))
}

/// `Lake.MTime.checkUpToDate info self`: whether the info's modification time (through the
/// `GetMTime` instance, an `IO` function) is after `self`; false on error.
#[lean_obj::lean_export("Lake.MTime.checkUpToDate", erased = [0], world, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed, types(x1 = "lean_obj::Obj", x3 = "&lean_types::init::system::io::SystemTime"))]
pub fn mtime_check_up_to_date(get_mtime: impl Value, info: Obj, mtime: &impl Value) -> bool {
    let r = Closure::cast_ref(get_mtime.as_obj()).apply2(info, Obj::boxed(0));
    // not a Lean exception: `getMTime`'s `IO` error.
    match lean_obj::closure::decode_est_out(r) {
        Ok(t) => crate::build::trace::mtime_cmp_pub(mtime.as_obj(), &t) == std::cmp::Ordering::Less,
        Err(_) => false,
    }
}

/// `Lake.BuildTrace.checkAgainstHash info hash self`: the hash matches and the info exists
/// (the `CheckExists` instance, a `BaseIO` function, checked only on a match).
#[lean_obj::lean_export("Lake.BuildTrace.checkAgainstHash", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, void), red_arg_boxed, types(x1 = "lean_obj::Obj"))]
pub fn check_against_hash(check_exists: impl Value, info: Obj, hash: u64, this: &Obj) -> bool {
    hash == crate::build::trace::fields(this).3 && {
        let r = Closure::cast_ref(check_exists.as_obj()).apply2(info, Obj::boxed(0));
        r.unbox() == Some(1)
    }
}

/// `Lake.BuildTrace.checkAgainstTime info self`: `self.mtime.checkUpToDate info`.
#[lean_obj::lean_export("Lake.BuildTrace.checkAgainstTime", erased = [0], world, boxed, types(x1 = "lean_obj::Obj"))]
pub fn check_against_time(get_mtime: impl Value, info: Obj, this: &Obj) -> bool {
    mtime_check_up_to_date(get_mtime, info, crate::build::trace::fields(this).2)
}

// ----- Monadic hashing and tracing over `Monad` instances (`[toApplicative, toBind]`).

fn monad_bind_pure(monad: &Obj) -> (Obj, Obj) {
    let m = monad.ctor().expect("a Monad");
    (
        m.field(1).clone(),
        m.field(0).ctor().expect("an Applicative").field(1).clone(),
    )
}

fn bind(b: &Obj, x: Obj, k: Obj) -> Obj {
    Closure::cast_ref(b).apply(vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

fn pure(p: &Obj, v: Obj) -> Obj {
    Closure::cast_ref(p).apply2(Obj::boxed(0), v)
}

/// `Lake.computeHash a`: `liftM (ComputeHash.computeHash a)`.
#[lean_obj::lean_export(
    "Lake.computeHash._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.computeHash", erased = [0, 1, 2], types(x3 = "lean_obj::Obj", x4 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>"))]
pub fn compute_hash(ch: impl Value, lift: impl Value, a: Obj) -> Obj {
    let x = Closure::cast_ref(ch.as_obj()).apply1(a);
    Closure::cast_ref(lift.as_obj()).apply2(Obj::boxed(0), x)
}

/// `Lake.computeTrace a`: `liftM (ComputeTrace.computeTrace a)`.
#[lean_obj::lean_export(
    "Lake.computeTrace._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.computeTrace", erased = [0, 1, 2, 3], types(x4 = "lean_obj::Obj", x5 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>"))]
pub fn compute_trace(ct: impl Value, lift: impl Value, a: Obj) -> Obj {
    compute_hash(ct, lift, a)
}

/// `foldlM (fun ts t => return mix ts (← step t)) init items` in the monad, as
/// `Array.foldlMUnsafe` unrolls it: `pure init` when done, else a `bind` of the step's result.
fn fold_m(
    bind_f: lean_obj::Shared<Obj>,
    pure_f: lean_obj::Shared<Obj>,
    step: std::sync::Arc<dyn Fn(Obj) -> Obj + Send + Sync>,
    mix_f: std::sync::Arc<dyn Fn(Obj, Obj) -> Obj + Send + Sync>,
    items: std::sync::Arc<Vec<lean_obj::Shared<Obj>>>,
    i: usize,
    acc: Obj,
) -> Obj {
    if i == items.len() {
        return pure(pure_f.get(), acc);
    }
    let t = items[i].get().clone();
    let (b2, p2, mix2) = (bind_f.clone(), pure_f.clone(), mix_f.clone());
    let acc_s = lean_obj::Shared::new(acc);
    // `f ts t = do let h ← step t; pure (mix ts h)`.
    let k_mix = Closure::from_fn(1, move |args| {
        pure(p2.get(), mix2(acc_s.get().clone(), args[0].clone()))
    })
    .into_obj();
    let f = bind(bind_f.get(), step(t), k_mix);
    let (b3, p3, step3, mix3, items3) = (
        b2.clone(),
        pure_f.clone(),
        step.clone(),
        mix_f.clone(),
        items.clone(),
    );
    let k_next = Closure::from_fn(1, move |args| {
        fold_m(
            b3.clone(),
            p3.clone(),
            step3.clone(),
            mix3.clone(),
            items3.clone(),
            i + 1,
            args[0].clone(),
        )
    })
    .into_obj();
    bind(b2.get(), f, k_next)
}

#[allow(clippy::too_many_arguments)]
fn compute_traces(
    mix_inst: Obj,
    nil_inst: Obj,
    ct: Obj,
    lift: Obj,
    monad: Obj,
    items: Vec<Obj>,
) -> Obj {
    let (b, p) = monad_bind_pure(&monad);
    let (ct, lift, mix_inst) = (
        lean_obj::Shared::new(ct),
        lean_obj::Shared::new(lift),
        lean_obj::Shared::new(mix_inst),
    );
    let step: std::sync::Arc<dyn Fn(Obj) -> Obj + Send + Sync> =
        std::sync::Arc::new(move |t| compute_hash(ct.get().clone(), lift.get().clone(), t));
    let mix_f: std::sync::Arc<dyn Fn(Obj, Obj) -> Obj + Send + Sync> =
        std::sync::Arc::new(move |a, h| Closure::cast_ref(mix_inst.get()).apply2(a, h));
    let items = std::sync::Arc::new(items.into_iter().map(lean_obj::Shared::new).collect());
    fold_m(
        lean_obj::Shared::new(b),
        lean_obj::Shared::new(p),
        step,
        mix_f,
        items,
        0,
        nil_inst,
    )
}

/// `Lake.computeListTrace as`: the elements' traces mixed from the nil trace, in the monad.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lake.computeListTrace._redArg",
    types(
        x0 = "lean_obj::Obj",
        x1 = "lean_obj::Obj",
        x2 = "lean_obj::Obj",
        x3 = "lean_obj::Obj",
        x4 = "lean_obj::Obj",
        x5 = "lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.computeListTrace", erased = [0, 1, 2, 6], types(x3 = "lean_obj::Obj", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj", x7 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x8 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x9 = "lean_types::List<lean_obj::Obj>"))]
pub fn compute_list_trace(
    mix_inst: impl Value,
    nil_inst: impl Value,
    ct: impl Value,
    lift: impl Value,
    monad: impl Value,
    items: impl Value,
) -> Obj {
    let v: Vec<Obj> = lean_types::List::<Obj>::cast_ref(items.as_obj())
        .iter()
        .cloned()
        .collect();
    compute_traces(
        mix_inst.into_obj(),
        nil_inst.into_obj(),
        ct.into_obj(),
        lift.into_obj(),
        monad.into_obj(),
        v,
    )
}

/// `Lake.computeArrayTrace as`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lake.computeArrayTrace._redArg",
    types(
        x0 = "lean_obj::Obj",
        x1 = "lean_obj::Obj",
        x2 = "lean_obj::Obj",
        x3 = "lean_obj::Obj",
        x4 = "lean_obj::Obj",
        x5 = "lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.computeArrayTrace", erased = [0, 1, 2, 6], types(x3 = "lean_obj::Obj", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj", x7 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x8 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x9 = "lean_obj::LArray<lean_obj::Obj>"))]
pub fn compute_array_trace(
    mix_inst: impl Value,
    nil_inst: impl Value,
    ct: impl Value,
    lift: impl Value,
    monad: impl Value,
    items: impl Value,
) -> Obj {
    let v: Vec<Obj> = LArray::<Obj>::cast_ref(items.as_obj())
        .iter()
        .cloned()
        .collect();
    compute_traces(
        mix_inst.into_obj(),
        nil_inst.into_obj(),
        ct.into_obj(),
        lift.into_obj(),
        monad.into_obj(),
        v,
    )
}

fn id_lift() -> Obj {
    Closure::from_fn(2, |args| args[1].clone()).into_obj()
}

fn hash_mix_closure() -> Obj {
    Closure::from_fn(2, |args| {
        Boxed::new(mix(unbox_u64(&args[0]), unbox_u64(&args[1]))).into_obj()
    })
    .into_obj()
}

/// `Lake.computeArrayHash as`: the elements' hashes mixed from `Hash.nil`, in the monad.
#[lean_obj::lean_export(
    "Lake.computeArrayHash._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.computeArrayHash", erased = [0, 1], types(x2 = "lean_obj::Obj", x3 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x4 = "lean_obj::LArray<lean_obj::Obj>"))]
pub fn compute_array_hash(ch: impl Value, monad: impl Value, items: impl Value) -> Obj {
    let v: Vec<Obj> = LArray::<Obj>::cast_ref(items.as_obj())
        .iter()
        .cloned()
        .collect();
    compute_traces(
        hash_mix_closure(),
        Boxed::new(NIL).into_obj(),
        ch.into_obj(),
        id_lift(),
        monad.into_obj(),
        v,
    )
}

/// `Lake.instComputeHashArrayOfMonad`: `computeArrayHash` as the instance's function.
#[lean_obj::lean_export(
    "Lake.instComputeHashArrayOfMonad._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.instComputeHashArrayOfMonad", erased = [0, 1], types(x2 = "lean_obj::Obj", x3 = "lean_types::init::prelude::Monad<lean_obj::Obj>"))]
pub fn inst_compute_hash_array_of_monad(ch: impl Value, monad: impl Value) -> Obj {
    let (c, m) = (
        lean_obj::Shared::new(ch.into_obj()),
        lean_obj::Shared::new(monad.into_obj()),
    );
    Closure::from_fn(1, move |args| {
        compute_array_hash(c.get().clone(), m.get().clone(), args[0].clone())
    })
    .into_obj()
}

/// `Lake.instComputeTraceArrayOfMonad`: `computeArrayTrace` in the instance's monad.
#[lean_obj::lean_export("Lake.instComputeTraceArrayOfMonad", erased = [0, 1, 2], red_arg(x3, x4, x5, x6), types(x3 = "lean_obj::Obj", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj", x6 = "lean_types::init::prelude::Monad<lean_obj::Obj>"))]
pub fn inst_compute_trace_array_of_monad(
    mix_inst: impl Value,
    nil_inst: impl Value,
    ct: impl Value,
    monad: impl Value,
) -> Obj {
    let s = |v: Obj| lean_obj::Shared::new(v);
    let (x, n, c, m) = (
        s(mix_inst.into_obj()),
        s(nil_inst.into_obj()),
        s(ct.into_obj()),
        s(monad.into_obj()),
    );
    Closure::from_fn(1, move |args| {
        compute_array_trace(
            x.get().clone(),
            n.get().clone(),
            c.get().clone(),
            id_lift(),
            m.get().clone(),
            args[0].clone(),
        )
    })
    .into_obj()
}

/// `Lake.instComputeTraceListOfMonad`: `computeListTrace` in the instance's monad.
#[lean_obj::lean_export("Lake.instComputeTraceListOfMonad", erased = [0, 1, 2], red_arg(x3, x4, x5, x6), types(x3 = "lean_obj::Obj", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj", x6 = "lean_types::init::prelude::Monad<lean_obj::Obj>"))]
pub fn inst_compute_trace_list_of_monad(
    mix_inst: impl Value,
    nil_inst: impl Value,
    ct: impl Value,
    monad: impl Value,
) -> Obj {
    let s = |v: Obj| lean_obj::Shared::new(v);
    let (x, n, c, m) = (
        s(mix_inst.into_obj()),
        s(nil_inst.into_obj()),
        s(ct.into_obj()),
        s(monad.into_obj()),
    );
    Closure::from_fn(1, move |args| {
        compute_list_trace(
            x.get().clone(),
            n.get().clone(),
            c.get().clone(),
            id_lift(),
            m.get().clone(),
            args[0].clone(),
        )
    })
    .into_obj()
}

/// `Lake.BuildTrace.compute info` (`IO`): the info's string as the caption, its hash (the
/// `ComputeHash` action lifted to `IO`) and its modification time (`GetMTime`).
#[lean_obj::lean_export("Lake.BuildTrace.compute", erased = [0, 1], io, boxed, red_arg(x2, x3, x4, x5, x6, void), red_arg_boxed, types(x2 = "lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj"))]
pub fn build_trace_compute(
    to_string: impl Value,
    ch: impl Value,
    lift: impl Value,
    get_mtime: impl Value,
    info: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::io_error::Error;
    let caption =
        lean_obj::LString::from_obj(Closure::cast_ref(to_string.as_obj()).apply1(info.clone()));
    let act = compute_hash(ch, lift, info.clone());
    let hash = unbox_u64(
        &lean_obj::closure::decode_est_out(Closure::from_obj(act).into_apply1(Obj::boxed(0)))
            .map_err(Error::from_obj)?,
    );
    let mtime = lean_obj::closure::decode_est_out(
        Closure::cast_ref(get_mtime.as_obj()).apply2(info, Obj::boxed(0)),
    )
    .map_err(Error::from_obj)?;
    Ok(crate::build::trace::trace(
        caption,
        crate::build::trace::no_inputs(),
        hash,
        mtime,
    ))
}

/// `Lake.BuildTrace.instComputeTraceIO…`: `BuildTrace.compute` as the instance's `IO` function.
#[lean_obj::lean_export(
    "Lake.BuildTrace.instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime._redArg",
    types(
        x0 = "lean_obj::Obj",
        x1 = "lean_obj::Obj",
        x2 = "lean_obj::Obj",
        x3 = "lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.BuildTrace.instComputeTraceIOOfToStringOfComputeHashOfMonadLiftTOfGetMTime", erased = [0, 1], types(x2 = "lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj"))]
pub fn inst_compute_trace_io(
    to_string: impl Value,
    ch: impl Value,
    lift: impl Value,
    get_mtime: impl Value,
) -> Obj {
    let s = |v: Obj| lean_obj::Shared::new(v);
    let (t, c, l, g) = (
        s(to_string.into_obj()),
        s(ch.into_obj()),
        s(lift.into_obj()),
        s(get_mtime.into_obj()),
    );
    Closure::from_fn(2, move |args| {
        let r = build_trace_compute(
            t.get().clone(),
            c.get().clone(),
            l.get().clone(),
            g.get().clone(),
            args[0].clone(),
        );
        lean_obj::closure::est_out(r.map_err(|e| e.into_obj()))
    })
    .into_obj()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "trace_generics/derived.rs"]
pub mod derived;
