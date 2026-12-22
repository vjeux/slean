//! The C entries `export!` generates and the calls `import!` generates, against each other (spec 002
//! FR3): each function below is called directly, and through its import, which goes to the C entry of
//! its export and back into it. An argument or a result of every kind has to survive both: owned and
//! borrowed objects, `Bool`, `UInt64` and `Float` unboxed and boxed, a monad's context and state, its
//! value or its exception, a partial application.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::monad::{FromArgs, Io, Layer};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::{Boxed, BoxedApi as _};
use slean_rt as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// A monad of a context (a number) and a state (a number), as `ReaderT Nat (StateRefT Nat (EIO _))`.
type TestM<'a> = Layer<'a, Nat, Nat, Io<'a>>;

lean_obj::export! {
    native fn slean_glue_append(a: lean_obj::LString, b: lean_obj::LString) -> lean_obj::LString = crate::append boxed slean_glue_append___boxed;
    native fn slean_glue_starts(a: &lean_obj::LString, b: &lean_obj::LString) -> bool = crate::starts boxed slean_glue_starts___boxed;
    native fn slean_glue_hash(a: &lean_obj::LString) -> u64 = crate::hash boxed slean_glue_hash___boxed;
    native fn slean_glue_half(x: f64) -> f64 = crate::half boxed slean_glue_half___boxed;
    native fn slean_glue_step(a: lean_obj::LString, s0: slot, s1: slot, w: void) -> eio lean_obj::LString via crate::TestM<'_> = crate::step;
    native fn slean_glue_even(a: &lean_obj::LString, s0: slot, s1: slot, w: void) -> eio bool via crate::TestM<'_> = crate::even;
    native fn slean_glue_hash_m(a: &lean_obj::LString, s0: slot, s1: slot, w: void) -> eio u64 via crate::TestM<'_> = crate::hash_m boxed slean_glue_hash_m___boxed;
}

mod through_c {
    use super::TestM;
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Obj};
    lean_obj::import! {
        pub fn append(a: LString, b: LString) -> LString = "slean_glue_append";
        pub fn starts(a: &LString, b: &LString) -> bool = "slean_glue_starts";
        pub fn hash(a: &LString) -> u64 = "slean_glue_hash";
        pub fn half(x: f64) -> f64 = "slean_glue_half";
        pub fn step(m: &mut TestM<'_>, a: LString) -> Result<LString, Obj> = "slean_glue_step"(a, m..2);
        pub fn even(m: &mut TestM<'_>, a: &LString) -> Result<bool, Obj> = "slean_glue_even"(a, m..2);
        pub pap fn append_pap(a: LString) -> Closure = "slean_glue_append___boxed" / 2;
        pub pap fn starts_pap(a: LString) -> Closure = "slean_glue_starts___boxed" / 2;
        pub pap fn hash_pap() -> Closure = "slean_glue_hash___boxed" / 1;
        pub pap fn half_pap() -> Closure = "slean_glue_half___boxed" / 1;
        pub pap fn hash_m_pap() -> Closure = "slean_glue_hash_m___boxed" / 4;
    }
}

fn append(a: LString, b: LString) -> LString {
    LString::new(&format!("{}{}", a.as_str(), b.as_str()))
}

fn starts(a: &LString, b: &LString) -> bool {
    b.as_str().starts_with(a.as_str())
}

/// Every bit of the result counts.
fn hash(a: &LString) -> u64 {
    a.as_str()
        .bytes()
        .fold(u64::MAX - 6, |h, b| h.rotate_left(9) ^ u64::from(b))
}

fn half(x: f64) -> f64 {
    x / 2.0
}

/// Counts in the state, and throws the text where it is longer than the context says.
fn step(m: &mut TestM<'_>, a: LString) -> Result<LString, Obj> {
    let (most, seen) = (m.ctx().to_small(), m.with_state(|s| s.to_small()));
    m.state()
        .set(Nat::from_u64(seen.expect("small") as u64 + 1));
    if Some(a.as_str().len()) > most {
        return Err(a.into_obj());
    }
    Ok(append(a, LString::new("!")))
}

fn even(m: &mut TestM<'_>, a: &LString) -> Result<bool, Obj> {
    step(m, a.clone()).map(|a| a.as_str().len() % 2 == 0)
}

fn hash_m(m: &mut TestM<'_>, a: &LString) -> Result<u64, Obj> {
    step(m, a.clone()).map(|a| hash(&a))
}

const TEXTS: [&str; 10] = [
    "",
    "a",
    "ab",
    "b",
    "é",
    "Nat.succ",
    "x\0y",
    "∀ x, p x",
    "1234567",
    "12345678",
];

/// spec 002 FR3: a function's C entry takes and gives what the function does, unboxed and boxed, and
/// leaves a borrowed argument to its caller.
#[test]
fn an_entry_passes_every_kind_of_value() {
    let text = LString::new;
    let sole = |s: &LString| s.as_obj().is_exclusive();
    for a in TEXTS {
        assert_eq!(through_c::hash(&text(a)), hash(&text(a)), "{a:?}");
        let boxed = through_c::hash_pap().apply1(text(a).into_obj());
        assert_eq!(Boxed::<u64>::from_obj(boxed).get(), hash(&text(a)));
        for b in TEXTS {
            let both = append(text(a), text(b));
            assert_eq!(through_c::append(text(a), text(b)).as_str(), both.as_str());
            let boxed = through_c::append_pap(text(a)).apply1(text(b).into_obj());
            assert_eq!(LString::from_obj(boxed).as_str(), both.as_str());
            let (a, b) = (text(a), text(b));
            assert_eq!(through_c::starts(&a, &both), true);
            assert_eq!(through_c::starts(&a, &b), starts(&a, &b));
            assert!(sole(&a) && sole(&b), "borrowed, not taken");
            let boxed = through_c::starts_pap(a.clone()).apply1(b.clone().into_obj());
            assert_eq!(boxed.unbox(), Some(usize::from(starts(&a, &b))));
            assert!(sole(&a) && sole(&b), "each released once");
        }
    }
    for x in [0.0, 3.0, -1.5, 1e300, f64::MIN_POSITIVE, f64::INFINITY] {
        assert_eq!(through_c::half(x).to_bits(), half(x).to_bits());
        let boxed = through_c::half_pap().apply1(Boxed::new(x).into_obj());
        let boxed = Boxed::<f64>::from_obj(boxed).get();
        assert_eq!(boxed.to_bits(), half(x).to_bits());
    }
}

/// spec 002 FR3: an entry in a monad runs on its caller's context and state, and gives its value or
/// its exception.
#[test]
fn an_entry_in_a_monad_runs_on_its_callers_context_and_state() {
    /// What `f` gives on each text in turn, with the state after each.
    fn run<T: std::fmt::Debug>(
        f: impl Fn(&mut TestM<'_>, LString) -> Result<T, Obj>,
    ) -> Vec<String> {
        // SAFETY: `lean_st_mk_ref` takes the state's reference and returns an owned cell.
        let state = unsafe {
            slean_rt_core::lean::lean_st_mk_ref(lean_obj::ffi::into_raw(Nat::from_u64(40)))
        };
        let slots = [lean_obj::ffi::into_raw(Nat::from_u64(7)), state];
        let mut out = Vec::new();
        {
            // SAFETY: a context and a state cell, alive until they are released below.
            let mut m: TestM<'_> = unsafe { FromArgs::from_args(&slots) };
            for a in TEXTS {
                let r = f(&mut m, LString::new(a));
                let r = r.map_err(|e| LString::from_obj(e).as_str().to_string());
                out.push(format!("{r:?} {}", m.with_state(|s| s.to_string())));
            }
        }
        for p in slots {
            // SAFETY: the test owns one reference to each.
            drop(unsafe { lean_obj::ffi::from_raw::<Obj>(p) });
        }
        out
    }
    let step_text = |r: Result<LString, Obj>| r.map(|a| a.as_str().to_string());
    let direct = run(|m, a| step_text(step(m, a)));
    assert_eq!(run(|m, a| step_text(through_c::step(m, a))), direct);
    assert!(direct.iter().any(|r| r.starts_with("Err")), "{direct:?}");
    assert!(direct.iter().any(|r| r.starts_with("Ok")), "{direct:?}");
    assert_eq!(run(|m, a| through_c::even(m, &a)), run(|m, a| even(m, &a)));
    // A `UInt64` in a monad, boxed: through a closure, as compiled code calls one.
    let boxed = run(|m, a| {
        let r = through_c::hash_m_pap().call(m, vec![a.into_obj()])?;
        Ok(Boxed::<u64>::from_obj(r).get())
    });
    assert_eq!(boxed, run(|m, a| hash_m(m, &a)));
}
