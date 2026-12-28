//! spec 003 FR17: a file's tables end after a program has freed an environment and written over its files. A process of its own: how many regions were
//! freed is the whole process's.

use lean_obj::session::{Session, SessionLocal};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi};
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances, InstancesApi};
use lean_types::lean::scoped_env_extension::{Entry, EntryApi};
use lean_types::prelude::*;
use slean_base::sync::Arc;
use slean_rt::containers::regions::note_freed;
use slean_tables::INSTANCES;
use std::sync::atomic::{AtomicUsize, Ordering};

// Lean's library isn't linked: `==` of terms needs this symbol for metadata, which no term here has.
#[unsafe(no_mangle)]
pub extern "C" fn lean_data_value_beq(_: Obj, _: Obj) -> u8 {
    unreachable!("terms without metadata")
}

/// An import's entries for the extension: one instance of one module.
fn entries(n: usize) -> LArray<LArray<Entry<Obj>>> {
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
fn all_is_freed() {
    static LAST: SessionLocal<Last> = SessionLocal::new();
    let before = GONE.load(Ordering::SeqCst);
    let s = Session::new();
    s.run(|| LAST.with(|_| ())).ok().expect("it ran");
    drop(s);
    while GONE.load(Ordering::SeqCst) == before {
        std::thread::yield_now();
    }
}

/// The table's tree as an import in a session of its own has it, and how many others hold it: the session's table while it runs.
fn in_a_session(n: usize) -> (Obj, Arc<Session>) {
    let s = Session::new();
    let made = s.run(|| INSTANCES.import(0, &entries(n)).expect("it's made here"));
    let state = made.ok().expect("it ran").state;
    let tree = Instances::cast_ref(&state).discr_tree().root();
    (tree.as_obj().clone(), s)
}

fn holders(o: &Obj) -> u32 {
    o.rc().unsigned_abs()
}

/// spec 003 FR17: a table is released as any other object at its session's end, and forgotten, no count in it read, once a program has freed a region:
/// the entries that it leads to may lie in a file that's written over by then. (tactics, Dec 27, 2026: of 30 builds with nine such files 12 ended by a
/// signal.) After that a file's tables aren't made here any more.
#[test]
fn a_table_is_forgotten_once_a_region_was_freed() {
    // (a file beside the others, without which they'd make their tables as Lean does)
    let beside = Session::new();
    let alone = beside.run(|| INSTANCES.import(0, &entries(0)).is_none());
    assert_eq!(alone.ok(), Some(true));
    let (tree, s) = in_a_session(1);
    assert_eq!(holders(&tree), 2, "ours, and the table's");
    drop(s);
    all_is_freed();
    assert_eq!(holders(&tree), 1, "released");

    let (tree, s) = in_a_session(2);
    assert_eq!(holders(&tree), 2);
    note_freed();
    drop(s);
    all_is_freed();
    assert_eq!(holders(&tree), 2, "read after a free");

    let s = Session::new();
    let none = s.run(|| INSTANCES.import(0, &entries(3)).is_none());
    assert_eq!(
        none.ok(),
        Some(true),
        "made of what another file's modules said"
    );
}
