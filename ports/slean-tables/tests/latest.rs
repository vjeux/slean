//! spec 012 FR16: the tables that were made last are held by all files that run, and go with the last of these.
//! A process of its own: how many regions were freed is the whole process's.

mod files;

use files::{all_is_freed, entries, holders, tree_of};
use lean_obj::session::Session;
use lean_obj::{LArray, Obj};
use lean_types::lean::scoped_env_extension::Entry;
use slean_base::sync::Arc;
use slean_rt::containers::regions::note_freed;
use slean_tables::{INSTANCES, begins};

type Module = LArray<Entry<Obj>>;

/// A file of a build's that has begun its import, and runs until it `ends`.
fn file() -> Arc<Session> {
    let s = Session::new();
    s.shares_process(false);
    s.run(begins).ok().expect("it ran");
    s
}

fn ends(file: Arc<Session>) {
    drop(file);
    all_is_freed();
}

/// The tree of the file's table, whose import has these modules.
fn table(of: &Arc<Session>, modules: &[&Module]) -> Obj {
    let all = modules.iter().map(|m| (*m).clone()).collect();
    let made = of.run(|| {
        INSTANCES
            .import(0, &LArray::from_vec(all))
            .expect("it's made here")
    });
    tree_of(&made.ok().expect("it ran").state)
}

/// spec 012 FR16: a file finds a table to go on from though the file that it's of has ended, as long as each
/// began before all others had ended. There's one of each extension at a time, and none is left once no file
/// runs. (Before, small files hardly ever found one: each had its own for the moment between its import and its
/// end.)
///
/// spec 003 FR17: once a program has freed a region, nobody reads the table that a file holds of another one,
/// nor counts who has what in it: it leads into modules which only that one had, whose files may be written over
/// by then.
#[test]
fn the_last_table_is_there_for_whoever_runs() {
    let [a, b, c, d] = [1, 2, 3, 4].map(|n| entries(n).get(0).expect("one module").clone());
    let (first, second) = (file(), file());
    let old = table(&first, &[&a]);
    assert_eq!(holders(&old), 2, "ours, and the table's");
    ends(first);
    assert_eq!(
        holders(&old),
        2,
        "its file has ended, and another one holds the table"
    );

    // (the second one goes on from it: what both have is one)
    let same = table(&second, &[&a]);
    assert!(same.ptr_eq(&old), "made anew");
    drop(same);
    let new = table(&second, &[&a, &b]);
    assert!(!new.ptr_eq(&old));
    assert_eq!(
        [holders(&old), holders(&new)],
        [1, 2],
        "one of an extension's at a time"
    );
    ends(second);
    assert_eq!(holders(&new), 1, "none is left once no file runs");

    let (first, second) = (file(), file());
    let tree = table(&second, &[&c]);
    ends(second);
    assert_eq!(holders(&tree), 2);
    note_freed();
    let none = first.run(|| {
        INSTANCES
            .import(0, &LArray::from_vec(vec![d.clone()]))
            .is_none()
    });
    assert_eq!(
        none.ok(),
        Some(true),
        "it went on from what a freed module may have said"
    );
    ends(first);
    assert_eq!(holders(&tree), 2, "read after a free");
}
