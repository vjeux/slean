//! spec 031 FR115: which waiting module's `lean` gets the next process slot. A build's modules
//! wait for its slots (FR66), and granting them in the order asked starts the modules whose
//! imports finished first, whatever waits on them: FLT's chain of thirteen modules from its
//! restricted products to its quaternion algebras, 96 s of its 114 s build at
//! `LEAN_NUM_THREADS=16`, waited behind modules no other module imports. A module's priority is
//! the length of the longest chain of the build's modules importing it (itself 1), from the
//! imports each module's header names as Lake fetches it ([`note_imports`]), as far as it's known
//! when the module asks for its slot; the waiting module with the highest goes first, the order
//! asked among equals. (Places that follow what Lake finds later were measured, and win nothing.)

use slean_base::names::Name;
use slean_base::sync::Mutex;
use std::collections::{HashMap, HashSet};

/// The modules fetched so far, each with the modules importing it (thousands, for some of a large library's), and the priorities computed
/// from them (cleared whenever an import is added).
#[derive(Default)]
struct Graph {
    importers: HashMap<Name, HashSet<Name>>,
    depth: HashMap<Name, u32>,
}

static GRAPH: Mutex<Option<Graph>> = Mutex::new(None);

/// Records that `module` imports each of `imports` (the build's modules its header names).
pub fn note_imports(module: &Name, imports: impl IntoIterator<Item = Name>) {
    let mut g = GRAPH.lock().unwrap_or_else(|e| e.into_inner());
    let g = g.get_or_insert_with(Graph::default);
    let mut added = false;
    for imp in imports {
        added |= g.importers.entry(imp).or_default().insert(module.clone());
    }
    if added {
        g.depth.clear();
    }
}

/// The length of the longest chain of the build's modules importing `module`, itself included.
pub fn priority(module: &Name) -> u32 {
    let mut g = GRAPH.lock().unwrap_or_else(|e| e.into_inner());
    let g = g.get_or_insert_with(Graph::default);
    depth(g, module)
}

/// [`priority`], memoized, without recursion (Mathlib's chains are hundreds of modules long).
fn depth(g: &mut Graph, module: &Name) -> u32 {
    if let Some(&d) = g.depth.get(module) {
        return d;
    }
    // Post-order over the importers: a module's depth once all of its importers' are known. An
    // import cycle (which Lake reports) counts the module closing it as 0.
    let mut visiting = HashSet::new();
    let mut stack: Vec<(Name, bool)> = vec![(module.clone(), false)];
    while let Some((m, expanded)) = stack.pop() {
        if g.depth.contains_key(&m) {
            continue;
        }
        let users = g.importers.get(&m).cloned().unwrap_or_default();
        if expanded {
            let d = 1 + users
                .iter()
                .map(|u| g.depth.get(u).copied().unwrap_or(0))
                .max()
                .unwrap_or(0);
            visiting.remove(&m);
            g.depth.insert(m, d);
        } else if visiting.insert(m.clone()) {
            stack.push((m, true));
            // order: a module's priority is the longest way's, whichever is looked at first
            for u in users {
                if !g.depth.contains_key(&u) && !visiting.contains(&u) {
                    stack.push((u, false));
                }
            }
        }
    }
    g.depth.get(module).copied().unwrap_or(1)
}

thread_local! {
    /// The priority of the process the job on this thread runs next ([`with_priority`]).
    static CURRENT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Runs `f` with `p` as the priority of the processes it runs in their slots
/// ([`crate::build::lake_workers::with_slot`]).
pub fn with_priority<R>(p: u32, f: impl FnOnce() -> R) -> R {
    let prev = CURRENT.with(|c| c.replace(p));
    struct Restore(u32);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.with(|c| c.set(self.0));
        }
    }
    let _restore = Restore(prev);
    f()
}

/// The priority [`with_priority`] set on this thread (0 outside it).
pub fn current() -> u32 {
    CURRENT.with(|c| c.get())
}
