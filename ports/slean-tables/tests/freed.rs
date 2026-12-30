//! spec 003 FR17: a file's tables end after a program has freed an environment and written over its files. A process of its own: how many regions were
//! freed is the whole process's.

mod files;

use files::{all_is_freed, entries, holders, tree_of};
use lean_obj::Obj;
use lean_obj::session::Session;
use slean_base::sync::Arc;
use slean_rt::containers::regions::note_freed;
use slean_tables::INSTANCES;

/// The table's tree as an import in a session of its own has it, and how many others hold it: the session's table while it runs.
fn in_a_session(n: usize) -> (Obj, Arc<Session>) {
    let s = Session::new();
    let made = s.run(|| INSTANCES.import(0, &entries(n)).expect("it's made here"));
    (tree_of(&made.ok().expect("it ran").state), s)
}

/// spec 003 FR17: a table is released as any other object at its session's end, and forgotten, no count in it read, once a program has freed a region:
/// the entries that it leads to may lie in a file that's written over by then. (tactics, Dec 27, 2026: of 30 builds with nine such files 12 ended by a
/// signal.) After that a file's tables aren't made here any more.
#[test]
fn a_table_is_forgotten_once_a_region_was_freed() {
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
