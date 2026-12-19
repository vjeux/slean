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

/// One statement of a module's header: the module it imports, and its flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub module: String,
    /// `public` (in a module file: the import is re-exported).
    pub public: bool,
    /// `meta`.
    pub meta: bool,
    /// `import all`.
    pub all: bool,
    /// The module is one of the workspace's (Lake finds its artifacts), not the toolchain's.
    pub workspace: bool,
}

/// spec 045 FR6: a module's pre-import, asked for once exactly one of its imports is left to finish
/// and that import's `lean` has started (so the module will be built after it: spec 045 DEC-3, the
/// window a pre-import then has before the module starts, a median 2.06 s): the module's import
/// statements before that import, then that import's own statements. Their import order is the
/// module's cold one up to that import (an import's ancestors are all built before it: the module's
/// post-order over its statements reaches them first), so the module's own import extends it with
/// that import and the statements after it (spec 011 FR31, spec 044 FR21 and FR26; spec 045 DEC-3:
/// 99.8% of the closure, the median on Mathlib's longest chain), read with Lake's import artifacts
/// for them: the last import's setup (its `importArts` those of every module its statements reach),
/// named and flagged as the module (a pre-import found on the search path reads other part files
/// than the module's own import, which then cannot extend it). None for a module file whose last
/// import, a module file, imports a module other than `public`ly (a module reached through that
/// import is read with other parts than when the pre-import names it), and for a module one of
/// whose statements before its last import names a module outside the last import's artifacts, or
/// under `import all` or `meta`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreImport {
    /// The module the pre-import is for.
    pub module: String,
    /// Its import left to finish.
    pub last: String,
    /// Whether the module is a module file (its header starts with `module`).
    pub is_module: bool,
    /// The statements to import now, in order.
    pub header: Vec<Statement>,
    /// Their setup (Lake's `--setup` file, as JSON).
    pub setup: String,
}

impl PreImport {
    /// The pre-import as the source of a file of its own, which a worker imports ahead of the
    /// module: `module` when the module is a module file, then the statements with their flags.
    pub fn source(&self) -> String {
        let mut text = String::new();
        if self.is_module {
            text.push_str("module\n");
        }
        for st in &self.header {
            if self.is_module && st.public {
                text.push_str("public ");
            }
            if self.is_module && st.meta {
                text.push_str("meta ");
            }
            text.push_str("import ");
            if st.all {
                text.push_str("all ");
            }
            text.push_str(&st.module);
            text.push('\n');
        }
        text
    }
}

/// Each module's header (whether it is a module file, and its statements in order), the imports
/// not finished yet, the modules importing each, the modules whose `lean` started, and the modules
/// whose pre-import was decided.
#[derive(Default)]
struct Waits {
    headers: HashMap<String, (bool, Vec<Statement>)>,
    /// The setups of the modules whose `lean` started.
    setups: HashMap<String, String>,
    pending: HashMap<String, std::collections::HashSet<String>>,
    importers: HashMap<String, Vec<String>>,
    started: std::collections::HashSet<String>,
    asked: std::collections::HashSet<String>,
}

impl Waits {
    /// `module`'s pre-import ([`PreImport`]), once: when exactly one of its imports is left to
    /// finish, that import's `lean` has started and its header is known.
    fn pre_import(&mut self, module: &str) -> Option<PreImport> {
        let left = self.pending.get(module)?;
        if left.len() != 1 || self.asked.contains(module) {
            return None;
        }
        let last = left.iter().next()?.clone();
        if !self.started.contains(&last) {
            return None;
        }
        let (is_module, statements) = self.headers.get(module)?;
        let at = statements.iter().position(|s| s.module == last)?;
        let (last_is_module, own) = self.headers.get(&last)?;
        let header =
            (!(*is_module && *last_is_module && own.iter().any(|s| !s.public))).then(|| {
                let mut header = statements[..at].to_vec();
                header.extend(own.iter().cloned());
                header
            });
        let setup = self
            .setups
            .get(&last)
            .and_then(|u| pre_import_setup(module, *is_module, &statements[..at], u));
        let is_module = *is_module;
        self.asked.insert(module.to_string());
        Some(PreImport {
            module: module.to_string(),
            last,
            is_module,
            header: header?,
            setup: setup?,
        })
    }
}

/// The setup of `module`'s pre-import, from the setup of its last import (`last_setup`, as JSON):
/// those import artifacts, the module's name and `isModule`; None when one of the statements
/// `before` the last import names a workspace module outside them, or under `import all` or
/// `meta` (the toolchain's modules, `Init`'s implicit `import` and `meta import` included, are
/// found on the search path, as the module's own import finds them).
fn pre_import_setup(
    module: &str,
    is_module: bool,
    before: &[Statement],
    last_setup: &str,
) -> Option<String> {
    let mut v: serde_json::Value = serde_json::from_str(last_setup).ok()?;
    let arts = v.get("importArts")?.as_object()?;
    if before
        .iter()
        .any(|s| s.workspace && (s.all || s.meta || !arts.contains_key(&s.module)))
    {
        return None;
    }
    v["name"] = serde_json::json!(module);
    v["isModule"] = serde_json::json!(is_module);
    Some(v.to_string())
}

static WAITS: Mutex<Option<Waits>> = Mutex::new(None);

fn with_waits<R>(f: impl FnOnce(&mut Waits) -> R) -> R {
    let mut w = WAITS.lock().unwrap_or_else(|e| e.into_inner());
    f(w.get_or_insert_with(Waits::default))
}

/// Records `module`'s header: whether it is a module file, and its statements, in order, none of
/// them finished yet; `module`'s pre-import when its one import has started already
/// ([`PreImport`]).
pub fn note_header(module: &str, is_module: bool, statements: Vec<Statement>) -> Option<PreImport> {
    with_waits(|w| {
        if w.headers.contains_key(module) {
            return None;
        }
        for s in &statements {
            w.importers
                .entry(s.module.clone())
                .or_default()
                .push(module.to_string());
        }
        w.pending.insert(
            module.to_string(),
            statements.iter().map(|s| s.module.clone()).collect(),
        );
        w.headers
            .insert(module.to_string(), (is_module, statements));
        w.pre_import(module)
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

/// Whether `module`'s `lean` started (its pre-import would come too late).
pub fn started(module: &str) -> bool {
    with_waits(|w| w.started.contains(module))
}

/// Records that `module`'s `lean` started, with its setup (Lake's `--setup` file, as JSON); the
/// pre-imports of the modules left waiting on it alone ([`PreImport`]).
pub fn note_started(module: &str, setup: &str) -> Vec<PreImport> {
    with_waits(|w| {
        w.started.insert(module.to_string());
        w.setups.insert(module.to_string(), setup.to_string());
        let users = w.importers.get(module).cloned().unwrap_or_default();
        users.iter().filter_map(|u| w.pre_import(u)).collect()
    })
}
