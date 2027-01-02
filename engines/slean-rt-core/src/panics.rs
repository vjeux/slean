//! spec 015 FR9: how many panics have said their message on this thread, for slean-ir, which doesn't need the runtime: a program's constant that says
//! one as it's computed is computed again by each evaluation, which says it again. Whoever reads such a constant has come to that panic, too.

std::thread_local! {
    static SAID: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

/// A panic says its message, or somebody reads what was computed as one did.
pub fn says() {
    SAID.set(SAID.get() + 1);
}

/// How many have.
pub fn said() -> u64 {
    SAID.get()
}
