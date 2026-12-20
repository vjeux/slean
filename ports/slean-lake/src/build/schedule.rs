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

/// A module's header as the build's schedule knows it.
#[derive(Debug)]
struct Header {
    /// A module file (its header starts with `module`).
    is_module: bool,
    /// Its package's name.
    package: String,
    /// Its statements, in order.
    statements: Vec<Statement>,
}

/// The modules' headers and their import artifacts (Lake's JSON of each module's `arts` and
/// `allArts`, its `metaExportInfo`'s), as the build fetched them: the graph a pre-import's
/// artifacts are found in ([`trans_import_arts`]).
#[derive(Default)]
struct Known {
    headers: HashMap<String, std::sync::Arc<Header>>,
    arts: HashMap<String, (serde_json::Value, serde_json::Value)>,
}

static KNOWN: std::sync::RwLock<Option<Known>> = std::sync::RwLock::new(None);

/// Whether `module`'s import artifacts are recorded ([`note_arts`]).
pub fn knows_arts(module: &str) -> bool {
    let k = KNOWN.read().unwrap_or_else(|e| e.into_inner());
    k.as_ref().is_some_and(|k| k.arts.contains_key(module))
}

/// Records `module`'s import artifacts (Lake's JSON of its `arts` and `allArts`), once.
pub fn note_arts(module: &str, public: serde_json::Value, all: serde_json::Value) {
    let mut k = KNOWN.write().unwrap_or_else(|e| e.into_inner());
    k.get_or_insert_with(Known::default)
        .arts
        .entry(module.to_string())
        .or_insert((public, all));
}

/// spec 045 FR6: Lake's `fetchTransImportArts` for a module's statements `direct` (the module a
/// file when `non_module` is false), their own artifacts those of every statement but
/// `direct[last]` (`addImport`'s: all of them for a file that is no module file or under `import
/// all`, never demoting one so imported): each module the statements reach (re-exported, under
/// `import all`, or needed as `meta`) with its artifacts (all of them when reached under `import
/// all`), from the headers and artifacts the build fetched. `direct[last]`, and any other statement
/// of its module (`import U` then `meta import U`), stands for its own statements (spec 044 FR26's
/// stub): its artifacts are not needed, its statements' are. None when a module's header or
/// artifacts are not known.
fn trans_import_arts(
    non_module: bool,
    direct: &[Statement],
    last: usize,
) -> Option<serde_json::Map<String, serde_json::Value>> {
    let k = KNOWN.read().unwrap_or_else(|e| e.into_inner());
    let k = k.as_ref()?;
    // `arts.toArrays[0]?.bind (·[i]?)` is present.
    let olean_part = |a: &serde_json::Value, i: usize| a.get(0).and_then(|p| p.get(i)).is_some();
    let mut s = serde_json::Map::new();
    let stub = &direct[last].module;
    for st in direct
        .iter()
        .filter(|st| st.workspace && &st.module != stub)
    {
        let (public, all) = k.arts.get(&st.module)?;
        if non_module || st.all {
            s.insert(st.module.clone(), all.clone());
        } else if !s.contains_key(&st.module) {
            s.insert(st.module.clone(), public.clone());
        }
    }
    struct Entry {
        module: String,
        import_all: bool,
        needs_meta: bool,
    }
    // `enqueue importAll needsMeta input q`: the module's statements, right to left, that are
    // reachable (exported, or under `import all`) or needed as meta.
    let enqueue = |q: &mut Vec<Entry>, import_all: bool, needs_meta: bool, of: &str| {
        let h = k.headers.get(of)?;
        for st in h.statements.iter().rev().filter(|st| st.workspace) {
            let reachable = import_all || st.public;
            let meta = needs_meta || (reachable && st.meta);
            if reachable || meta {
                q.push(Entry {
                    module: st.module.clone(),
                    import_all: non_module || (import_all && st.all),
                    needs_meta: meta,
                });
            }
        }
        Some(())
    };
    let mut q = Vec::new();
    for st in direct.iter().rev().filter(|st| st.workspace) {
        enqueue(&mut q, non_module || st.all, st.meta, &st.module)?;
    }
    let mut all_visited = std::collections::HashSet::new();
    let mut meta_visited = std::collections::HashSet::new();
    while let Some(e) = q.pop() {
        let do_all = e.import_all && !all_visited.contains(&e.module);
        let do_meta = e.needs_meta && !meta_visited.contains(&e.module);
        let existing = s.get(&e.module).cloned();
        if let Some(a) = &existing
            && !(olean_part(a, 1) && (do_all || do_meta))
        {
            continue;
        }
        if e.import_all {
            all_visited.insert(e.module.clone());
        }
        if e.needs_meta {
            meta_visited.insert(e.module.clone());
        }
        let want_all =
            all_visited.contains(&e.module) || existing.as_ref().is_some_and(|a| olean_part(a, 2));
        let (public, all) = k.arts.get(&e.module)?;
        s.insert(
            e.module.clone(),
            if want_all {
                all.clone()
            } else {
                public.clone()
            },
        );
        enqueue(&mut q, e.import_all, e.needs_meta, &e.module)?;
    }
    Some(s)
}

/// spec 045 FR6: a module's pre-import, asked for once exactly one of its imports is left to finish
/// and that import's `lean` has started (so the module will be built after it: spec 045 DEC-3, the
/// window a pre-import then has before the module starts, a median 2.06 s), when the module
/// continues that import's longest chain of importers (FR115's priority): the module's statements
/// up to that import, which stands for its own statements (spec 044 FR26's stub: the worker imports
/// them as that import does, without it). Their import order is the module's cold one up to that
/// import (an import's ancestors are all built before it: the module's post-order over its
/// statements reaches them first), so the module's own import extends it with that import and the
/// statements after it (spec 011 FR31, spec 044 FR21 and FR26; spec 045 DEC-3: 99.8% of the
/// closure, the median on Mathlib's longest chain). It is read with the import artifacts Lake will
/// give the module for those statements ([`trans_import_arts`]: a pre-import found on the search
/// path reads other part files than the module's own import, which then cannot extend it), in the
/// last import's setup under the module's name (the same package's).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreImport {
    /// The module the pre-import is for.
    pub module: String,
    /// Its import left to finish.
    pub last: String,
    /// Whether the module is a module file (its header starts with `module`).
    pub is_module: bool,
    /// The statements to import now, in order, the last import's last.
    pub header: Vec<Statement>,
    /// The last import's own statements (what it stands for).
    pub stub: Vec<Statement>,
    /// The module's statements after the last import: walked for the flags they raise the
    /// pre-import's modules to (spec 045 DEC-7).
    pub after: Vec<Statement>,
    /// The last import's setup without its import artifacts (Lake's `--setup` file, as JSON).
    template: String,
}

impl PreImport {
    /// The last import's stub for the `prepare` request (spec 044 FR26): its module, and its
    /// statements as Lean's `Import`s.
    pub fn stub_json(&self) -> serde_json::Value {
        let json = |sts: &[Statement]| -> Vec<serde_json::Value> {
            sts.iter()
                .map(|s| {
                    serde_json::json!({
                        "module": s.module,
                        "isExported": s.public,
                        "importAll": s.all,
                        "isMeta": s.meta,
                    })
                })
                .collect()
        };
        serde_json::json!({"module": self.last, "imports": json(&self.stub), "after": json(&self.after)})
    }

    /// The pre-import as the source of a file of its own, which a worker imports ahead of the
    /// module: `module` when the module is a module file, `prelude` (Lake's statements name the
    /// imports Lean adds to a file that is no `prelude`, `Init`: none other is added), then the
    /// statements with their flags.
    pub fn source(&self) -> String {
        let mut text = String::new();
        if self.is_module {
            text.push_str("module\n");
        }
        text.push_str("prelude\n");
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

    /// The pre-import's setup (Lake's `--setup` file, as JSON): the last import's, named and
    /// flagged as the module, with the import artifacts Lake will give the module for its
    /// statements ([`trans_import_arts`]: those after the last import too, whose walk reads the
    /// parts of the modules whose flags they raise, spec 045 DEC-7), but the last import's own; None
    /// when one of the modules they reach is not known.
    pub fn setup(&self) -> Option<String> {
        let all: Vec<Statement> = self.header.iter().chain(&self.after).cloned().collect();
        let arts = trans_import_arts(!self.is_module, &all, self.header.len() - 1)?;
        let mut v: serde_json::Value = serde_json::from_str(&self.template).ok()?;
        v["name"] = serde_json::json!(self.module);
        v["isModule"] = serde_json::json!(self.is_module);
        v["importArts"] = serde_json::Value::Object(arts);
        Some(v.to_string())
    }
}

/// The imports not finished yet of each module, the modules importing each, the modules whose
/// `lean` started (with their setups, without their import artifacts), and the modules whose
/// pre-import was decided.
#[derive(Default)]
struct Waits {
    pending: HashMap<String, std::collections::HashSet<String>>,
    importers: HashMap<String, Vec<String>>,
    started: HashMap<String, String>,
    /// The modules whose jobs finished, as their importers saw them (an up-to-date module's
    /// `lean` never starts).
    done: std::collections::HashSet<String>,
    asked: std::collections::HashSet<String>,
}

impl Waits {
    /// The longest chain of importers ([`priority`]) of the modules whose headers are known, whose
    /// `lean` has not started and whose jobs have not finished.
    fn longest_left(&self) -> u32 {
        let mut g = GRAPH.lock().unwrap_or_else(|e| e.into_inner());
        let g = g.get_or_insert_with(Graph::default);
        self.pending
            .keys()
            .filter(|m| !self.started.contains_key(*m) && !self.done.contains(*m))
            .map(|m| depth(g, m))
            .max()
            .unwrap_or(0)
    }

    /// `module`'s pre-import ([`PreImport`]), once: when exactly one of its imports is left to
    /// finish, that import's `lean` has started, the module continues its longest chain of
    /// importers, both their headers are known and they are of the same package.
    fn pre_import(&mut self, module: &str) -> Option<PreImport> {
        let left = self.pending.get(module)?;
        if left.len() != 1 || self.asked.contains(module) {
            return None;
        }
        let last = left.iter().next()?.clone();
        let template = self.started.get(&last)?.clone();
        // Only for the module continuing its last import's longest chain of importers (FR115's
        // priority, one less than the last import's) that heads the longest chain of the modules
        // left to start (none of them has a longer one): the build's wall time is that chain's,
        // and a pre-import off it costs an import for nothing (spec 045 DEC-6).
        self.asked.insert(module.to_string());
        let mine = priority(module);
        if mine + 1 != priority(&last) || self.longest_left() > mine {
            return None;
        }
        let k = KNOWN.read().unwrap_or_else(|e| e.into_inner());
        let k = k.as_ref()?;
        let (h, u) = (k.headers.get(module)?, k.headers.get(&last)?);
        let at = h.statements.iter().position(|s| s.module == last)?;
        if h.package != u.package {
            return None;
        }
        Some(PreImport {
            module: module.to_string(),
            last,
            is_module: h.is_module,
            header: h.statements[..=at].to_vec(),
            stub: u.statements.clone(),
            after: h.statements[at + 1..].to_vec(),
            template,
        })
    }
}

static WAITS: Mutex<Option<Waits>> = Mutex::new(None);

fn with_waits<R>(f: impl FnOnce(&mut Waits) -> R) -> R {
    let mut w = WAITS.lock().unwrap_or_else(|e| e.into_inner());
    f(w.get_or_insert_with(Waits::default))
}

/// Records `module`'s header: whether it is a module file, its package, and its statements, in
/// order, none of them finished yet; `module`'s pre-import when its one import has started already
/// ([`PreImport`]).
pub fn note_header(
    module: &str,
    is_module: bool,
    package: &str,
    statements: Vec<Statement>,
) -> Option<PreImport> {
    {
        let mut k = KNOWN.write().unwrap_or_else(|e| e.into_inner());
        let k = k.get_or_insert_with(Known::default);
        if k.headers.contains_key(module) {
            return None;
        }
        k.headers.insert(
            module.to_string(),
            std::sync::Arc::new(Header {
                is_module,
                package: package.to_string(),
                statements: statements.clone(),
            }),
        );
    }
    with_waits(|w| {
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
        w.pre_import(module)
    })
}

/// Records that `module`'s import `import` finished; `module`'s pre-import when that leaves it one
/// ([`PreImport`]).
pub fn import_finished(module: &str, import: &str) -> Option<PreImport> {
    with_waits(|w| {
        w.done.insert(import.to_string());
        w.pending.get_mut(module)?.remove(import);
        w.pre_import(module)
    })
}

/// Whether `module`'s `lean` started (its pre-import would come too late).
pub fn started(module: &str) -> bool {
    with_waits(|w| w.started.contains_key(module))
}

/// Records that `module`'s `lean` started, with its setup without its import artifacts (Lake's
/// `--setup` file, as JSON); the pre-imports of the modules left waiting on it alone
/// ([`PreImport`]).
pub fn note_started(module: &str, template: String) -> Vec<PreImport> {
    with_waits(|w| {
        w.started.insert(module.to_string(), template);
        let users = w.importers.get(module).cloned().unwrap_or_default();
        users.iter().filter_map(|u| w.pre_import(u)).collect()
    })
}
