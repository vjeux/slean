//! What a recording kept of an environment that the command freed since: in a process of its own, since what any test here frees counts for all of it.
#![cfg(feature = "keyed")]

use lean_obj::{LArray, Obj, Value};
use slean_record::{Read, keyed, recording};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// The test environments are arrays of extension states.
fn state_at(env: &Obj, idx: usize) -> Option<Obj> {
    LArray::<Obj>::cast_ref(env).get(idx).cloned()
}

fn env_of(states: Vec<Obj>) -> Obj {
    LArray::from_vec(states).into_obj()
}

/// spec 003 FR17: a state of an environment that the command freed since isn't looked at any more, nor let go of: its counts may lie in the bytes
/// of another file by now. The command's write stays. (Red first: the editor's worker ended by a signal at such a command's end.)
#[test]
fn a_state_from_before_a_free_is_forgotten() {
    keyed::set_state_fn(state_at);
    let state = || Obj::new_ctor(0, [Obj::boxed(1)], 0).finish();
    let (before, env) = (state(), env_of(vec![state()]));
    let ((), mut rec) = recording(|| keyed::write_state(43, 0, before.clone()));
    let held = before.rc();
    slean_base::regions::count_freed();
    assert_eq!(keyed::drop_noop_states(Some(&mut rec), 1, &env), 0);
    assert_eq!(rec.writes, vec![Read::Ext { ext: 43 }]);
    assert_eq!(
        before.rc(),
        held,
        "forgotten: nothing was written to its count"
    );
}
