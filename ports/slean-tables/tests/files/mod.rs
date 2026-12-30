//! What the tests of files' tables share: an import's entries, and when all that ended sessions left is freed.

use lean_obj::session::{Session, SessionLocal};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi};
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances, InstancesApi};
use lean_types::lean::scoped_env_extension::{Entry, EntryApi};
use lean_types::prelude::*;
use std::sync::atomic::{AtomicUsize, Ordering};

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

static GONE: AtomicUsize = AtomicUsize::new(0);

struct Last;

impl Default for Last {
    fn default() -> Last {
        Last
    }
}

impl Drop for Last {
    fn drop(&mut self) {
        GONE.fetch_add(1, Ordering::SeqCst);
    }
}

/// Waits until what all sessions left that ended before is freed: one thread does it, the first to end first.
pub fn all_is_freed() {
    static LAST: SessionLocal<Last> = SessionLocal::new();
    let before = GONE.load(Ordering::SeqCst);
    let s = Session::new();
    s.run(|| LAST.with(|_| ())).ok().expect("it ran");
    drop(s);
    while GONE.load(Ordering::SeqCst) == before {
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
