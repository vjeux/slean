//! spec 010 FR77: `IO.sleep`'s port lends its worker as `dbgSleep` does. Its own process: the task manager is
//! global, made here with one worker that modules share.

use lean_obj::closure::Closure;
use lean_obj::{LTask, Nat, Obj, Value as _};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// `BaseIO.asTask`.
fn task(run: impl Fn() + Send + Sync + 'static) -> LTask<Obj> {
    let act = Closure::from_fn_with(vec![], 1, move |_, _| {
        run();
        Obj::boxed(0)
    });
    let t = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
        act.into_obj(),
        Nat::from_u64(0),
    );
    LTask::from_obj(t.into_obj())
}

/// spec 010 FR77: a task that sleeps in a loop until one queued after it has run lets it run at once (a module's
/// `initialize` that leaves one held up every later task of a `lake build` with one worker).
#[test]
fn a_task_asleep_lets_the_next_one_run() {
    static LAST_RAN: AtomicBool = AtomicBool::new(false);
    // SAFETY: initializes slean-rt and its task manager, before anything uses them.
    unsafe { slean_rt::lean::lean_initialize_runtime_module() };
    slean_rt::task::lean_init_task_manager_using(1);
    slean_rt::task::keep_or_init_task_manager(4, true); // (a `lean`'s shell, `-j4`)
    let start = Instant::now();
    let sleeps = task(|| {
        while !LAST_RAN.load(Ordering::SeqCst) {
            slean_init::system::init::system::io::sleep(20);
        }
    });
    task(|| LAST_RAN.store(true, Ordering::SeqCst)).get();
    sleeps.get();
    assert!(start.elapsed() < Duration::from_secs(30));
}
