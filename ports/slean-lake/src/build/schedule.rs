//! spec 031 FR115: which waiting module's `lean` gets the next process slot. A build's modules
//! wait for its slots (FR66), and granting them in the order asked starts the modules whose
//! imports finished first, whatever waits on them: FLT's chain of thirteen modules from its
//! restricted products to its quaternion algebras, 96 s of its 114 s build at
//! `LEAN_NUM_THREADS=16`, waited behind modules no other module imports. A module's priority is
//! the length of the longest chain of the build's modules importing it (itself 1), from the
//! imports each module's header names as Lake fetches it ([`note_imports`]); the waiting module
//! with the highest goes first, the order asked among equals.

use std::collections::HashMap;
use std::sync::Mutex;

/// The modules fetched so far, each with the modules importing it, and the priorities computed
/// from them (cleared whenever an import is added).
#[derive(Default)]
struct Graph {
    importers: HashMap<String, Vec<String>>,
    depth: HashMap<String, u32>,
}

static GRAPH: Mutex<Option<Graph>> = Mutex::new(None);

/// Records that `module` imports each of `imports` (the build's modules its header names).
pub fn note_imports(module: &str, imports: impl IntoIterator<Item = String>) {
    let mut g = GRAPH.lock().unwrap_or_else(|e| e.into_inner());
    let g = g.get_or_insert_with(Graph::default);
    let mut added = false;
    for imp in imports {
        let users = g.importers.entry(imp).or_default();
        if !users.iter().any(|u| u == module) {
            users.push(module.to_string());
            added = true;
        }
    }
    if added {
        g.depth.clear();
    }
}

/// The length of the longest chain of the build's modules importing `module`, itself included.
pub fn priority(module: &str) -> u32 {
    let mut g = GRAPH.lock().unwrap_or_else(|e| e.into_inner());
    let g = g.get_or_insert_with(Graph::default);
    depth(g, module)
}

/// [`priority`], memoized, without recursion (Mathlib's chains are hundreds of modules long).
fn depth(g: &mut Graph, module: &str) -> u32 {
    if let Some(&d) = g.depth.get(module) {
        return d;
    }
    // Post-order over the importers: a module's depth once all of its importers' are known. An
    // import cycle (which Lake reports) counts the module closing it as 0.
    let mut visiting = std::collections::HashSet::new();
    let mut stack: Vec<(String, bool)> = vec![(module.to_string(), false)];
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

/// spec 045 FR6: a module's pre-import, asked for once exactly one of its imports is left to finish
/// and that import's `lean` has started (so the module will be built after it: spec 045 DEC-3, the
/// window a pre-import then has before the module starts, a median 1.67 s): the module's import
/// statements before that import, then that import's own statements. Their import order is the
/// module's cold one up to that import (an import's ancestors are all built before it: the module's
/// post-order over its statements reaches them first), so the module's own import extends it with
/// that import and the statements after it (spec 011 FR31, spec 044 FR21; spec 045 DEC-3: 99.8% of
/// the closure, the median on Mathlib's longest chain).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreImport {
    /// The module the pre-import is for.
    pub module: String,
    /// Its import left to finish.
    pub last: String,
    /// The statements to import now, in order.
    pub header: Vec<String>,
}

/// Each module's import statements (in its header's order), the ones not finished yet, the modules
/// importing each, the modules whose `lean` started, and the modules whose pre-import was asked for.
#[derive(Default)]
struct Waits {
    headers: HashMap<String, Vec<String>>,
    pending: HashMap<String, std::collections::HashSet<String>>,
    importers: HashMap<String, Vec<String>>,
    started: std::collections::HashSet<String>,
    asked: std::collections::HashSet<String>,
}

impl Waits {
    /// `module`'s pre-import, when exactly one of its imports is left to finish, that import's
    /// `lean` has started and its header is known, once.
    fn pre_import(&mut self, module: &str) -> Option<PreImport> {
        let left = self.pending.get(module)?;
        if left.len() != 1 || self.asked.contains(module) {
            return None;
        }
        let last = left.iter().next()?.clone();
        if !self.started.contains(&last) {
            return None;
        }
        let statements = self.headers.get(module)?;
        let at = statements.iter().position(|s| *s == last)?;
        let mut header = statements[..at].to_vec();
        header.extend(self.headers.get(&last)?.iter().cloned());
        self.asked.insert(module.to_string());
        Some(PreImport {
            module: module.to_string(),
            last,
            header,
        })
    }
}

static WAITS: Mutex<Option<Waits>> = Mutex::new(None);

fn with_waits<R>(f: impl FnOnce(&mut Waits) -> R) -> R {
    let mut w = WAITS.lock().unwrap_or_else(|e| e.into_inner());
    f(w.get_or_insert_with(Waits::default))
}

/// Records `module`'s header: its import statements, in order, none of them finished yet.
pub fn note_header(module: &str, imports: Vec<String>) {
    with_waits(|w| {
        if w.headers.contains_key(module) {
            return;
        }
        for i in &imports {
            w.importers
                .entry(i.clone())
                .or_default()
                .push(module.to_string());
        }
        w.pending
            .insert(module.to_string(), imports.iter().cloned().collect());
        w.headers.insert(module.to_string(), imports);
    })
}

/// Records that `module`'s import `import` finished; `module`'s pre-import when that leaves it one
/// ([`PreImport`]).
pub fn import_finished(module: &str, import: &str) -> Option<PreImport> {
    with_waits(|w| {
        w.pending.get_mut(module)?.remove(import);
        w.pre_import(module)
    })
}

/// Records that `module`'s `lean` started; the pre-imports of the modules left waiting on it alone
/// ([`PreImport`]).
pub fn note_started(module: &str) -> Vec<PreImport> {
    with_waits(|w| {
        w.started.insert(module.to_string());
        let users = w.importers.get(module).cloned().unwrap_or_default();
        users.iter().filter_map(|u| w.pre_import(u)).collect()
    })
}
