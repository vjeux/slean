//! spec 044 FR9: whether a thread's work is to stop, for everything that asks. A process of its own: it sets the limit
//! of `lean -M`, which is the process's.

use lean_obj::Obj;
use slean_rt::wanted::{Steps, Stop, should_stop};
use slean_rt_core::session::Session;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// An `IO.CancelToken`, whose promise nothing here looks at, and what sets it.
fn token() -> (Obj, impl Fn()) {
    lean_obj::import! {
        fn mk(v: Obj) -> Obj = "lean_st_mk_ref";
        fn swap(r: &Obj, v: Obj) -> Obj = "lean_st_ref_swap";
    }
    let flag = mk(Obj::boxed(0));
    let set = flag.clone();
    let token = Obj::new_ctor(0, [Obj::boxed(0), flag], 0).finish();
    (token, move || drop(swap(&set, Obj::boxed(1))))
}

/// Sets the limit of `lean -M`, in bytes; 0 for none.
fn set_max_memory(bytes: usize) {
    // SAFETY: a number, stored.
    unsafe { slean_rt_core::init::lean_internal_set_max_memory(bytes) };
}

/// spec 044 FR9: work stops once its own token is set, or once its session was canceled or has ended, whether it has a token or not,
/// and none of another session's.
#[test]
fn work_stops_with_its_token_or_its_session() {
    let (mine, set) = token();
    let (other, _) = token();
    assert_eq!(should_stop(None, 0), None);
    assert_eq!(should_stop(Some(&mine), 0), None);
    set();
    assert_eq!(should_stop(Some(&mine), 0), Some(Stop::Cancelled));
    assert_eq!(should_stop(Some(&other), 0), None);
    let (gone, over, stays) = (Session::new(), Session::new(), Session::new());
    gone.interrupt();
    over.end();
    let asked = |s: &std::sync::Arc<Session>| {
        s.run(|| [should_stop(None, 0), should_stop(Some(&other), 0)])
    };
    assert_eq!(asked(&gone).unwrap(), [Some(Stop::Cancelled); 2]);
    assert_eq!(asked(&over).unwrap(), [Some(Stop::Cancelled); 2]);
    assert_eq!(asked(&stays).unwrap(), [None; 2]);
}

/// spec 044 FR9: what goes on in steps asks at the first one, and again within 4,096.
#[test]
fn steps_ask_at_the_first_and_once_in_a_while() {
    let (token, set) = token();
    let steps = Steps::new();
    let asked = |steps: &Steps| steps.should_stop(Some(&token)).is_some();
    assert!(!asked(&steps));
    set();
    let more = (1..).find(|_| asked(&steps)).unwrap();
    assert_eq!(more, 4096);
    assert!(asked(&Steps::new()), "another question asks at once");
}

/// spec 014 FR31, spec 044 FR9: past the limit of `lean -M` a thread hears it at one of 200 of Lean's calls, and never
/// where Lean doesn't look.
#[test]
fn work_stops_at_the_limit_of_the_memory() {
    set_max_memory(1);
    let asked = |calls| {
        std::thread::spawn(move || should_stop(None, calls))
            .join()
            .unwrap()
    };
    assert_eq!(asked(200), Some(Stop::OutOfMemory));
    assert_eq!((asked(199), asked(0)), (None, None));
    set_max_memory(0);
    assert_eq!(asked(200), None);
}
