//! Tests of the monad handles, state guards and closures (spec 023), on slean-rt alone.

// The runtime functions on the safe API, whose C entries the inline arithmetic calls.
use lean_obj::closure::{Closure, MonadFamily};
use lean_obj::monad::{FromArgs, Io, Layer};
use lean_obj::{Obj, Value};
use slean_rt::lean::{lean_object, lean_st_mk_ref};
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    slean_rt::lean::lean_box(0)
}

type TestM<'a> = Layer<'a, Obj, Obj, Io<'a>>;

struct TestFamily;
impl MonadFamily for TestFamily {
    type Handle<'a> = TestM<'a>;
}

fn state(v: usize) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(v)], 0).finish()
}

/// A context and a state cell holding `state v`, as raw pointers owned by the test.
fn cell(v: usize) -> [*mut lean_object; 2] {
    // SAFETY: `lean_st_mk_ref` takes the state's reference and returns an owned cell.
    let r = unsafe { lean_st_mk_ref(lean_obj::ffi::into_raw(state(v))) };
    [lean_obj::ffi::into_raw(Obj::boxed(0)), r]
}

fn release(slots: [*mut lean_object; 2]) {
    for p in slots {
        // SAFETY: the test owns one reference to each.
        drop(unsafe { lean_obj::ffi::from_raw::<Obj>(p) });
    }
}

fn field0(s: &Obj) -> usize {
    s.ctor().unwrap().field(0).unbox().unwrap()
}

/// spec 023 FR12: a guard takes the state out, updates it in place, and puts it back.
#[test]
fn state_guard_updates_in_place() {
    let slots = cell(1);
    // SAFETY: a context and a state cell, alive until `release`.
    let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
    let before = m.with_state(|s| s.addr());
    {
        let mut g = m.state();
        g.update(|mut s| {
            s.make_mut().unwrap().set(0, Obj::boxed(2));
            s
        });
    }
    assert_eq!(m.with_state(field0), 2);
    assert_eq!(m.with_state(|s| s.addr()), before, "updated in place");
    release(slots);
}

/// spec 023 FR12: a guard puts the state back when a panic unwinds through it.
#[test]
fn state_guard_puts_back_on_unwind() {
    let slots = cell(7);
    // SAFETY: as above.
    let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _g = m.state();
        panic!("unwinding with the state taken");
    }));
    assert!(r.is_err());
    assert_eq!(m.with_state(field0), 7);
    release(slots);
}

/// spec 023 FR13: a borrowed read takes no reference, so the next guard still finds the state
/// exclusive (an update in place, not a copy).
#[test]
fn borrowed_read_keeps_state_exclusive() {
    let slots = cell(3);
    // SAFETY: as above.
    let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
    assert_eq!(m.with_state(field0), 3);
    assert!(m.state().is_exclusive());
    let copy = m.get_state();
    assert!(!m.state().is_exclusive(), "a clone shares the state");
    drop(copy);
    release(slots);
}

/// spec 023 FR11: a nested context reborrows the handle, over the same state cell.
#[test]
fn with_ctx_shares_the_state_cell() {
    let slots = cell(4);
    // SAFETY: as above.
    let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
    let ctx2 = Obj::boxed(9);
    m.with_ctx(&ctx2, |m2| {
        assert_eq!(m2.ctx().unbox(), Some(9));
        m2.state().set(state(5));
    });
    assert_eq!(m.ctx().unbox(), Some(0));
    assert_eq!(m.with_state(field0), 5);
    release(slots);
}

/// spec 023 FR17: a monadic closure is applied to its arguments, the handle's context arguments
/// and the world, and its `EST.Out` is decoded (a missing world would leave a partial
/// application, not an `EST.Out`).
#[test]
fn closure_call_passes_the_world() {
    let slots = cell(1);
    // SAFETY: as above.
    let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
    let f = Closure::from_monadic_fn::<TestFamily>(1, |m, args| {
        let n = args[0].unbox().unwrap();
        m.state().set(state(n));
        if n == 0 {
            Err(Obj::boxed(42))
        } else {
            Ok(Obj::boxed(n + 1))
        }
    });
    assert_eq!(
        f.call(&mut m, vec![Obj::boxed(5)]).unwrap().unbox(),
        Some(6)
    );
    assert_eq!(m.with_state(field0), 5);
    assert_eq!(
        f.call(&mut m, vec![Obj::boxed(0)]).unwrap_err().unbox(),
        Some(42)
    );
    release(slots);
}

/// spec 023 FR18: a Rust closure may be applied re-entrantly (it applies itself through the
/// argument Lean passes it).
#[test]
fn closure_reentrant_application() {
    let f = Closure::from_fn(2, |args| {
        let n = args[0].unbox().unwrap();
        if n == 0 {
            Obj::boxed(100)
        } else {
            let me = Closure::from_obj(args[1].clone());
            let r = me.apply(vec![Obj::boxed(n - 1), args[1].clone()]);
            Obj::boxed(r.unbox().unwrap() + 1)
        }
    });
    let r = f.apply(vec![Obj::boxed(5), f.clone().into_obj()]);
    assert_eq!(r.unbox(), Some(105));
}

/// spec 023 FR20: decoding an exclusive `EST.Out` keeps its cell for the next encoded result, as
/// Lean's reset/reuse does, so a decode-then-encode boundary allocates no new cell.
#[test]
fn est_out_reuses_the_decoded_cell() {
    use lean_obj::closure::{decode_est_out, est_out};
    let out = est_out(Ok(Obj::boxed(1)));
    let addr = out.addr();
    assert_eq!(decode_est_out(out).unwrap().unbox(), Some(1));
    let again = est_out(Err(Obj::boxed(2)));
    assert_eq!(again.addr(), addr, "the decoded cell is reused");
    assert_eq!(again.tag(), Some(1));
    // A shared result is read without taking its cell.
    let shared = est_out(Ok(Obj::boxed(3)));
    let keep = shared.clone();
    assert_eq!(decode_est_out(shared).unwrap().unbox(), Some(3));
    assert_eq!(keep.ctor().unwrap().field(0).unbox(), Some(3));
}

/// spec 023 FR11: reader-only and state-only layers (grind's `ReaderT MethodsRef` and
/// `StateRefT Goal`) take one argument each, in compiled order, over the inner layer.
#[test]
fn reader_and_state_layers_compose() {
    use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
    type Goal<'a> = StateLayer<'a, Obj, ReaderLayer<'a, Obj, TestM<'a>>>;
    assert_eq!(<Goal<'static> as MonadHandle>::ARGS, 4);
    let [ctx, inner_cell] = cell(1);
    let [methods, goal_cell] = cell(2);
    let slots = [goal_cell, methods, ctx, inner_cell];
    // SAFETY: a goal cell, a methods context, a context and a cell, alive until released.
    let mut g: Goal<'_> = unsafe { FromArgs::from_args(&slots) };
    assert_eq!(g.with_state(field0), 2);
    g.state().set(state(3));
    assert_eq!(g.inner().ctx().ptr_eq(&g.inner().ctx().clone()), true);
    assert_eq!(g.inner_mut().inner_mut().with_state(field0), 1);
    assert_eq!(g.abi_args().as_slice(), &slots);
    assert_eq!(g.with_state(field0), 3);
    release([ctx, inner_cell]);
    release([methods, goal_cell]);
}

/// The handle `StateLayer::run` builds over `Io`.
type RunM<'a> = lean_obj::monad::StateLayer<'a, Obj, Io<'a>>;

struct RunFamily;
impl MonadFamily for RunFamily {
    type Handle<'a> = RunM<'a>;
}

/// spec 023 FR21: `StateLayer::run` runs on a fresh cell holding the initial state: a Lean call
/// through the handle (a closure applied by the runtime) reads and updates that cell, the final
/// state comes back with the cell released (one owner left), and a panic inside the run releases
/// the cell too.
#[test]
fn state_layer_run_owns_a_fresh_cell() {
    use lean_obj::monad::StateLayer;
    let f = Closure::from_monadic_fn::<RunFamily>(1, |m, args| {
        let n = args[0].unbox().unwrap();
        let before = m.with_state(field0);
        m.state().set(state(before + n));
        Ok(Obj::boxed(before))
    });
    // SAFETY: `Io` takes no argument.
    let io: Io<'_> = unsafe { FromArgs::from_args(&[]) };
    let (r, s) = StateLayer::run(state(1), io, |m| {
        let r = f.call(m, vec![Obj::boxed(10)]).unwrap();
        assert_eq!(m.with_state(field0), 11);
        r
    });
    assert_eq!(r.unbox(), Some(1));
    assert_eq!(field0(&s), 11);
    assert!(
        s.is_exclusive(),
        "the cell was released: the final state has one owner"
    );
    let init = state(5);
    let keep = init.clone();
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // SAFETY: as above.
        let io: Io<'_> = unsafe { FromArgs::from_args(&[]) };
        StateLayer::run(init, io, |_| -> Obj { panic!("unwinding inside the run") })
    }));
    assert!(unwound.is_err());
    assert!(keep.is_exclusive(), "the cell was released on unwind");
}

/// spec 023 FR21: `Layer::run_io` runs a `ReaderT C (StateRefT S IO)` computation (`CoreM.toIO`)
/// from Rust code already in `IO`, which has no handle: over its context and a fresh reference
/// holding the initial state, returning the final state.
#[test]
fn layer_run_io_runs_over_io() {
    let ctx = state(5);
    let (r, s) = Layer::run_io(&ctx, state(2), |m| {
        let c = field0(m.ctx());
        m.state().set(state(c * 2));
        c + 1
    });
    assert_eq!(r, 6);
    assert_eq!(field0(&s), 10);
}

/// spec 023 FR21: `Layer::run` runs a `ReaderT C (StateRefT S I)` computation from the inner monad
/// over its context and a fresh reference holding the initial state; it returns the final state
/// and releases the reference, on unwind too.
#[test]
fn layer_run_owns_a_fresh_cell() {
    let ctx = state(7);
    // SAFETY: `Io` takes no argument.
    let io: Io<'_> = unsafe { FromArgs::from_args(&[]) };
    let (r, s) = Layer::run(&ctx, state(1), io, |m| {
        let c = field0(m.ctx());
        m.state().set(state(c + 1));
        c
    });
    assert_eq!(r, 7);
    assert_eq!(field0(&s), 8);
    assert!(
        s.is_exclusive(),
        "the cell was released: the final state has one owner"
    );
    let init = state(5);
    let keep = init.clone();
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // SAFETY: as above.
        let io: Io<'_> = unsafe { FromArgs::from_args(&[]) };
        Layer::run(&ctx, init, io, |_| -> Obj {
            panic!("unwinding inside the run")
        })
    }));
    assert!(unwound.is_err());
    assert!(keep.is_exclusive(), "the cell was released on unwind");
}

/// spec 023 FR22: a `LeanRef` reads and writes an `ST.Ref` as `ST.Ref.get`, `set` and `modify`
/// do (`modify` takes the value out, so an exclusive value is updated in place); an object that is
/// not a reference is refused.
#[test]
fn lean_ref_gets_sets_and_modifies() {
    use lean_obj::monad::LeanRef;
    assert!(
        LeanRef::<Obj>::new(state(1)).is_none(),
        "a constructor is not a reference"
    );
    let r = LeanRef::alloc(state(1));
    assert_eq!(field0(&r.get()), 1);
    r.set(state(2));
    assert_eq!(field0(&r.get()), 2);
    r.modify(|s| {
        assert!(
            s.is_exclusive(),
            "modify takes the value out of the reference"
        );
        state(field0(&s) + 1)
    });
    assert_eq!(field0(&r.get()), 3);
    let same = LeanRef::<Obj>::new(r.as_obj().clone()).expect("a reference");
    assert_eq!(field0(&same.get()), 3);
}

/// spec 023 FR20: a lazily built constant (a name a port uses) is built outside the heartbeat
/// budget, as Lean's closed terms are, and only once.
#[test]
fn lean_lazy_is_heartbeat_neutral() {
    use lean_obj::LeanLazy;
    static CONST: LeanLazy<Obj> = LeanLazy::new(|| state(11));
    let before = slean_rt::lean::get_num_heartbeats();
    let a = CONST.get();
    assert_eq!(
        slean_rt::lean::get_num_heartbeats(),
        before,
        "no heartbeat charged"
    );
    assert_eq!(field0(a), 11);
    assert!(a.ptr_eq(CONST.get()), "built once");
    // Positive control: the same allocation outside costs heartbeats.
    let _x = state(12);
    assert!(slean_rt::lean::get_num_heartbeats() > before);
}

/// spec 023 FR20: `LeanLazyWith`, a shared builder applied to the static's own data (generated
/// formatters' closures, names and strings), is built from that data, once and outside the
/// heartbeat budget, as `LeanLazy` is.
#[test]
fn lean_lazy_with_builds_from_its_data_once() {
    use lean_obj::LeanLazyWith;
    static A: LeanLazyWith<usize, Obj> = LeanLazyWith::new(state, 21);
    static B: LeanLazyWith<usize, Obj> = LeanLazyWith::new(state, 22);
    let before = slean_rt::lean::get_num_heartbeats();
    let a = A.get();
    assert_eq!(
        slean_rt::lean::get_num_heartbeats(),
        before,
        "no heartbeat charged"
    );
    assert_eq!((field0(a), field0(B.get())), (21, 22), "each from its data");
    assert!(a.ptr_eq(A.get()), "built once");
}

type ScalarM<'a> = lean_obj::monad::ScalarReaderLayer<u8, TestM<'a>>;

struct ScalarFamily;
impl MonadFamily for ScalarFamily {
    type Handle<'a> = ScalarM<'a>;
}

/// spec 023 FR17, FR18: a scalar context argument (a `ReaderT` over a `TransparencyMode`, say) is
/// unboxed in direct calls but boxed in closure application, both when Rust applies a Lean
/// closure and when Lean applies a Rust closure.
#[test]
fn closure_scalar_context_is_boxed() {
    let [ctx, st] = cell(1);
    let f = Closure::from_monadic_fn::<ScalarFamily>(0, |m, _| Ok(Obj::boxed(m.val() as usize)));
    for v in [2u8, 3] {
        let slots = [v as usize as *mut lean_object, ctx, st];
        // SAFETY: the slots are a scalar, then a context and a state cell the test owns.
        let mut m: ScalarM<'_> = unsafe { FromArgs::from_args(&slots) };
        assert_eq!(
            f.call(&mut m, Vec::new()).unwrap().unbox(),
            Some(v as usize)
        );
        // As compiled Lean applies it: every argument boxed, then the world. The application
        // consumes one more reference to the state cell; the test keeps its own.
        // SAFETY: the test owns a reference to the cell, given back by the `forget` below.
        let owned = unsafe { lean_obj::ffi::from_raw::<Obj>(st) };
        let cell_ref = owned.clone();
        std::mem::forget(owned);
        let args = vec![
            Obj::boxed(v as usize),
            Obj::boxed(0),
            cell_ref,
            Obj::boxed(0),
        ];
        let out = lean_obj::closure::decode_est_out(f.apply(args));
        assert_eq!(out.unwrap().unbox(), Some(v as usize));
    }
    release([ctx, st]);
}

/// spec 003 FR31: Lean's runtime reads a function's code and its arguments of the object that's applied, so one that is no
/// function, as a module's file can have in place of one, isn't applied. (A scalar is a proof, which is its own application.)
#[test]
fn only_a_function_is_applied() {
    type Applied<'a> = &'a dyn Fn(&Closure) -> Obj;
    let a = || Obj::boxed(3);
    let applied: [Applied<'_>; 6] = [
        &|f| f.apply1(a()),
        &|f| f.apply2(a(), a()),
        &|f| f.apply3(a(), a(), a()),
        &|f| f.apply4(a(), a(), a(), a()),
        &|f| f.apply(vec![a(); 5]),
        &|f| {
            // SAFETY: `IO` has no arguments of its own.
            let mut io: Io<'_> = unsafe { FromArgs::from_args(&[]) };
            f.call(&mut io, vec![a()]).unwrap()
        },
    ];
    for (i, apply) in applied.into_iter().enumerate() {
        if i < 5 {
            assert_eq!(apply(&Closure::from_obj(Obj::boxed(0))).unbox(), Some(0));
        }
        let what = std::panic::AssertUnwindSafe(|| apply(&Closure::from_obj(state(1))));
        let said = std::panic::catch_unwind(what).unwrap_err();
        let said = said.downcast_ref::<String>().unwrap();
        assert!(said.starts_with("function: not a function"), "{i}: {said}");
    }
}
