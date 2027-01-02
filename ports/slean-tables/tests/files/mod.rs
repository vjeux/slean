//! What the tests of files' tables share: an import's entries, and the end of a session.

use lean_obj::session::{Session, on_session_end};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi};
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances, InstancesApi};
use lean_types::lean::scoped_env_extension::{Entry, EntryApi};
use lean_types::prelude::*;
use slean_base::sync::{Arc, Mutex, MutexGuard, PoisonError};

// Lean's library isn't linked: `==` of terms needs this symbol for metadata, which no term here has.
#[unsafe(no_mangle)]
pub extern "C" fn lean_data_value_beq(_: Obj, _: Obj) -> u8 {
    unreachable!("terms without metadata")
}

/// An import's entries for the extension: one instance of one module.
pub fn entries(n: usize) -> LArray<LArray<Entry<Obj>>> {
    let name = |s: &str, n| Name::num(Name::str(Name::anonymous(), LString::new(s)), Nat::small(n));
    let keys = LArray::from_vec(vec![Key::r#const(name("s", n), Nat::small(0))]);
    let val = lean_types::lean::expr::Expr::r#const(name("i", n), lean_types::List::nil());
    let named = lean_types::Option::some(name("i", n));
    let (priority, kind) = (Nat::small(1000), AttributeKind::Global);
    let i = InstanceEntry::mk(keys, val, priority, named, LArray::new(), kind);
    let module = LArray::from_vec(vec![Entry::global(i.into_obj())]);
    module.as_obj().mark_persistent();
    LArray::from_vec(vec![module])
}

/// What was freed of sessions that ended, by their ids.
static FREED: Mutex<Vec<u64>> = Mutex::new(Vec::new());

fn freed() -> MutexGuard<'static, Vec<u64>> {
    FREED.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The session `s` ends, and all that it left is freed. (Any of slean's threads may do that, and what another session left that ended later may be gone before: so who waits has to say for which one.)
pub fn ends(s: Arc<Session>) {
    on_session_end(|id| freed().extend(id));
    let id = s.id();
    drop(s);
    while !freed().contains(&id) {
        std::thread::yield_now();
    }
}

/// The tree of the table that an import made this state of.
pub fn tree_of(state: &Obj) -> Obj {
    let tree = Instances::cast_ref(state).discr_tree().root();
    tree.as_obj().clone()
}

/// How many hold it, the caller among them.
pub fn holders(o: &Obj) -> u32 {
    o.rc().unsigned_abs()
}
