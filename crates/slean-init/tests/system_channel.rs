//! `Std.Sync.Channel`'s ports (slean-init's system lane) on slean-rt alone: unbounded, bounded and
//! zero-capacity channels deliver in order, block and wake as Std/Sync/Channel.lean defines them.

use lean_obj::closure::Closure;
use lean_obj::{LTask, Nat, Obj, Value as _};
use lean_types::init::prelude::Inhabited;
use lean_types::{Option as LOption, OptionApi as _, Task};
use slean_init::system::lean_std::sync::channel;
use std::sync::Mutex;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// The runtime and a task manager of four workers, initialized once.
fn init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    // SAFETY: initializes slean-rt and its task manager once for the test process, before any test
    // uses them.
    INIT.call_once(|| unsafe {
        slean_rt::lean::lean_initialize_runtime_module();
        slean_rt::task::lean_init_task_manager_using(4);
    });
}

fn n(v: usize) -> Obj {
    Obj::boxed(v)
}

fn inhabited() -> Inhabited<Obj> {
    Inhabited::from_obj(Obj::boxed(0))
}

/// A task's value, waited for.
fn wait(t: Task<Obj>) -> Option<usize> {
    LTask::<Obj>::cast_ref(t.as_obj()).get().unbox()
}

/// Whether a task has finished, after giving the workers a moment.
fn finished(t: &Task<Obj>) -> bool {
    std::thread::sleep(std::time::Duration::from_millis(50));
    LTask::<Obj>::cast_ref(t.as_obj()).try_get().is_some()
}

/// spec 002 FR29: an unbounded channel delivers its values in order, and a receive made before the
/// send gets the value once it is sent (`Channel.Sync.send` through `Channel.sync`).
#[test]
fn unbounded_channels_deliver_in_order() {
    init();
    let ch = channel::new(LOption::none());
    for i in 0..3 {
        assert_eq!(
            wait(channel::send(ch.clone(), n(i))),
            Some(0),
            "sent at once"
        );
    }
    for i in 0..3 {
        assert_eq!(wait(channel::recv(inhabited(), ch.clone())), Some(i));
    }
    let waiting = channel::recv(inhabited(), ch.clone());
    assert!(!finished(&waiting), "nothing to receive yet");
    channel::sync_send(channel::sync(&ch), n(7));
    assert_eq!(wait(waiting), Some(7));
}

/// spec 002 FR29: a bounded channel holds `capacity` values; a send to a full one waits until a
/// receive frees a slot, and the values arrive in order.
#[test]
fn bounded_channels_wait_when_full() {
    init();
    let ch = channel::new(LOption::some(Nat::small(2)));
    let first = channel::send(ch.clone(), n(1));
    let second = channel::send(ch.clone(), n(2));
    let third = channel::send(ch.clone(), n(3));
    assert!(finished(&first) && finished(&second));
    assert!(!finished(&third), "the buffer is full");
    assert_eq!(wait(channel::recv(inhabited(), ch.clone())), Some(1));
    assert_eq!(wait(third), Some(0), "a slot was freed");
    assert_eq!(wait(channel::recv(inhabited(), ch.clone())), Some(2));
    assert_eq!(wait(channel::recv(inhabited(), ch.clone())), Some(3));
    let waiting = channel::recv(inhabited(), ch.clone());
    assert!(!finished(&waiting), "the buffer is empty");
    assert_eq!(wait(channel::send(ch.clone(), n(4))), Some(0));
    assert_eq!(wait(waiting), Some(4));
}

/// spec 002 FR29: a zero-capacity channel hands each value from a sender to a receiver: a send
/// waits for its receive.
#[test]
fn zero_channels_hand_values_over() {
    init();
    let ch = channel::new(LOption::some(Nat::small(0)));
    let sent = channel::send(ch.clone(), n(5));
    assert!(!finished(&sent), "no receiver yet");
    assert_eq!(wait(channel::recv(inhabited(), ch.clone())), Some(5));
    assert_eq!(wait(sent), Some(0));
    let waiting = channel::recv(inhabited(), ch.clone());
    assert!(!finished(&waiting), "no sender yet");
    assert_eq!(wait(channel::send(ch.clone(), n(6))), Some(0));
    assert_eq!(wait(waiting), Some(6));
}

/// spec 002 FR29: `Channel.forAsync f ch` calls `f` on every value received, in order.
#[test]
fn for_async_calls_f_on_every_value() {
    init();
    static SEEN: Mutex<Vec<usize>> = Mutex::new(Vec::new());
    let ch = channel::new(LOption::none());
    // a `BaseIO Unit` of the value: the value, then the world
    let f = Closure::from_fn(2, |a| {
        SEEN.lock()
            .unwrap()
            .push(a[0].unbox().expect("a small value"));
        Obj::boxed(0)
    });
    let _loop = channel::for_async(inhabited(), f.into_obj(), ch.clone(), Nat::small(0));
    for i in 10..15 {
        channel::sync_send(channel::sync(&ch), n(i));
    }
    for _ in 0..100 {
        if SEEN.lock().unwrap().len() == 5 {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    assert_eq!(*SEEN.lock().unwrap(), vec![10, 11, 12, 13, 14]);
}
