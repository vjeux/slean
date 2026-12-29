//! `cargo xtask global-state` (spec 044 FR13, FR14): the gates that prove session isolation
//! exhaustive by machine (spec 044 DEC-3). Every global the code base defines and every
//! operating-system primitive the runtime calls must be classed by a line of an allowlist, and a
//! line that classes nothing fails too, so the next global someone adds cannot go unseen.
//!
//! **Globals (FR13).** Every `.rs` file under `engines/*/src`, `ports/*/src` and `crates/*/src`
//! is parsed with `syn` (a crate's `tests/` and `benches/` lie outside `src/`; code under
//! `#[cfg(test)]` or `#[test]` is left out, as no session runs it). An item is every `static` and
//! `static mut` at any depth (in functions, impls, inline modules and initializers, and those an
//! `extern` block declares, but for a Lean symbol's, whose storage is a static where it is
//! defined) and every `thread_local!` entry. Its key is
//! `crate<TAB>path<TAB>name<TAB>kind`:
//! - `crate`: the crate's directory name;
//! - `path`: its modules from the crate root, as `mod` declarations reach its file (`#[path]` and
//!   `include!` followed), then the items enclosing it in the file (an impl's type, a function, a
//!   static whose initializer holds it), `::`-separated; `crate` at the root, `main` and
//!   `bin::<name>` in binaries;
//! - `name`: its identifier;
//! - `kind`: the first that applies of `static-mut`, `thread-local`, `session-cache` (a
//!   `session_cache!` entry), `lock` (its type names a
//!   `Mutex`, `RwLock` or `Condvar`), `atomic` (`Atomic*`), `cell` (`Cell`, `RefCell`,
//!   `UnsafeCell`), `once` (`OnceLock`, `OnceCell`, `Once`), `lazy` (`LazyLock`, `Lazy`,
//!   `LeanLazy`), else `static`.
//!
//! No line number: a key survives edits around its item.
//!
//! **Macros.** The statics a macro writes are read where the scan can see them:
//! - A workspace `macro_rules!` (the file's own, its crate's, or another crate's through its path
//!   or a `use`) is expanded at each invocation with xtask's macro-by-example expander (`mbe.rs`,
//!   the one `abi-verify` reads `#[lean_export]` with), to a depth of 8, and the expansion is
//!   scanned as source: the statics `global!` writes carry their own names. An invocation that
//!   does not expand, of a macro whose definition writes a `static` or a `thread_local!`, is one
//!   item named after the macro (`name!`), of the strongest kind the definition writes.
//! - A proc macro's statics are its templates: each `static` in a `quote!` (`quote_spanned!`,
//!   `parse_quote!`) is one item, named as written (`#symbol`, `__SLOT`), whose class holds for
//!   every expansion; so is each `thread_local!` entry in one, and each invocation of a
//!   static-writing `macro_rules!` in one (`module_init!`).
//! - Any other macro's input is scanned when it parses as statements or expressions (`lean_items!`,
//!   `println!`).
//!
//! **The allowlist**, `specs/044-session-isolated-refs/global-state.tsv`, has one line per item
//! or family: `key<TAB>class<TAB>reason`. A key field may use `*` (any run of characters, `::`
//! included): the line then classes a family (every reader of a generated table, every closed
//! term of a module). An exact line wins over a pattern; two patterns may not class one item. The
//! class is `immutable` (the value never changes after the pristine phase, or it is a cache whose
//! every observable result is the same whatever ran before), `session-scoped` (it lives in the
//! session: a `session_local!` item, or a Lean global cell under FR3), `subprocess-only`; for a
//! `thread_local!` entry only, `thread` (the thread's own, as Lean's C++ keeps such state in a
//! `thread_local`: the state of the call running on the thread, restored or cleared when it
//! returns; a scratch table or buffer reused empty; a counter or flag of the thread's calls; the
//! runtime's per-thread machinery; or what a session switch hook resets); or, for a global only,
//! `process` (shared by every session by design, none observing it as its own: the runtime's
//! machinery, a counter that only needs to be unique or is read for a log, work in progress each
//! item of which is its own run's, or state set by an option a process of sessions declines, FR12),
//! with a reason. `TODO` is no class: `--write` appends each unclassified item as a `TODO` line, which the
//! gate refuses, so the file says what remains.
//!
//! **Session caches (spec 003 FR22).** A `slean_rt::session_cache!` entry is an item of kind
//! `session-cache`, session-scoped by construction (it starts over whenever its thread runs
//! another session's work), and needs no line. A `thread_local!` entry may not be
//! `session-scoped`: a thread's copy of a session's objects, or of values keyed by them, is a
//! session cache ([`thread_locals`]).
//!
//! **Operating-system primitives (FR14).** In slean-rt-core, slean-rt and slean-init, a use is: a
//! path under `std::env`, `std::process`, `std::fs`, `libc` or `nix` that is called or is a value
//! with a lowercase name (a function or a static, `libc::environ`; not a constant or a type), or
//! one of `std::io::{stdin, stdout, stderr}`, resolved through the `use` items in scope; a glob
//! `use` of one of those modules; `print!`, `println!`, `eprint!`, `eprintln!` and `dbg!`; and
//! each declaration of an `extern` block that is neither Lean's nor slean's own (a symbol not
//! starting `lean_`, `l_`, `initialize_` or `slean_`). Its key is `file<TAB>function<TAB>path`
//! (the function: the items enclosing the use in its file, `-` at its top level), and
//! `os-surface.tsv` lists it, under the same rules, as `session` (the note starts with the session
//! field the use will read: `cwd`, `env`, `stdout`, …), `subprocess-only` or `process` (no state
//! a session has its own of: the process's memory, threads, signals, clocks and event loop, which
//! every session shares by design; an object the run holds, a handle or a socket; or the pristine
//! phase; the note says which).

//!
//! **What a call leaves behind (spec 015 FR90).** An error can leave an evaluation for good, with frames
//! that never return. Two things of those frames would last: a guard whose `drop` never runs, and a
//! thread-local that a call changes for its extent. So every `impl Drop` of a crate whose code a session can
//! run, and every `thread_local!` entry of class `thread`, has a line in [`LEFT_TSV`],
//! `crate<TAB>path<TAB>name<TAB>drop|thread-local<TAB>class<TAB>reason`, under the same rules, as `noted` (put back
//! from what was noted before the evaluation: `slean_base::noted!`, or a function of the entry's file whose
//! name starts with `note`, must name the thread-local, and something must call its module's `note` -- a
//! `note` function that no registration list has notes nothing, however complete it is), `undone`
//! (by `slean_base::scoped::if_left`),
//! `refused` (the evaluation isn't left then), `memory` (only memory is lost, until the session ends),
//! `apart` (no code of a user's runs while it lives), `as-stock` (stock Lean leaves it changed too) or
//! `thread` (the thread's, not a call's).

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};

pub const USAGE: &str = "  global-state [--write]
      spec 044 FR13/FR14, spec 003 FR22 (pre-push and CI): every global of engines/, ports/ and crates/
      (static, static mut, thread_local!, once and lazy cells, locks, atomics, cells) must be classed by a
      line of specs/044-session-isolated-refs/global-state.tsv, and every operating-system primitive that
      slean-os, slean-rt-core, slean-rt and slean-init use by a line of os-surface.tsv; fails listing each
      unclassified item and each stale, malformed or TODO line. A session_cache! entry needs no line, and a
      thread_local! entry may be neither session-scoped nor hold Lean objects past its call. --write appends
      each unclassified item as a TODO line, keeping the others.
";

/// The allowlists, under the repository root.
pub(crate) const GLOBALS_TSV: &str = "specs/044-session-isolated-refs/global-state.tsv";
const OS_TSV: &str = "specs/044-session-isolated-refs/os-surface.tsv";

/// spec 015 FR90's list, and the crates it leaves out: no evaluation runs in them.
const LEFT_TSV: &str = "specs/015-interpreter-jit-aot/left-frames.tsv";
const NEVER_LEFT: &[&str] = &[
    "lean-abi",
    "lean-obj-macros",
    "slean-cadical",
    "slean-fuzz",
    "slean-install",
    "slean-leanexport",
    "slean-oracle",
    "slean-snapshot",
    "slean-test-env",
];

/// spec 044 FR14: the crates whose operating-system primitives are routed.
const OS_CRATES: &[&str] = &["slean-os", "slean-rt-core", "slean-rt", "slean-init"];

/// spec 044 FR13's classes.
const GLOBAL_CLASSES: &[&str] = &[
    "immutable",
    "session-scoped",
    "subprocess-only",
    "thread",
    "process",
];
/// spec 015 FR90's classes.
const LEFT_CLASSES: &[&str] = &[
    "noted", "undone", "refused", "memory", "apart", "as-stock", "thread",
];
/// spec 044 FR14's classes.
const OS_CLASSES: &[&str] = &["session", "subprocess-only", "process"];
/// The session fields a `session` line of os-surface.tsv may name: the state spec 044 FR7 to
/// FR11 make per session.
const SESSION_FIELDS: &[&str] = &[
    "stdin",
    "stdout",
    "stderr",
    "cwd",
    "env",
    "heartbeats",
    "cancel",
    "interrupt",
    "exit",
    "panic",
    "rng",
];
/// The module paths whose uses FR14 routes (a use is one of them or under one).
const OS_MODULES: &[&str] = &["std::env", "std::process", "std::fs", "libc", "nix"];
/// The standard streams' constructors.
const OS_STREAMS: &[&str] = &["std::io::stdin", "std::io::stdout", "std::io::stderr"];
/// The macros that write to the process's standard streams.
const PRINT_MACROS: &[&str] = &["print", "println", "eprint", "eprintln", "dbg"];
/// The macros whose input is a code template (a proc macro's output).
const TEMPLATE_MACROS: &[&str] = &[
    "quote",
    "quote_spanned",
    "parse_quote",
    "parse_quote_spanned",
];
/// How deep a macro's expansion may invoke macros before the scan stops expanding.
const MAX_DEPTH: usize = 8;

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &[])?;
    args.check(&["write"])?;
    let root = crate::util::repo_root();
    if args.has("write") {
        let [globals, os, left] = write(&root)?;
        eprintln!(
            "global-state: appended {globals} TODO line(s) to {GLOBALS_TSV}, {os} to {OS_TSV} and {left} to {LEFT_TSV}"
        );
    }
    let outcome = check(&root)?;
    eprint!("{}", outcome.summary);
    match outcome.verdict() {
        // `--write` leaves TODO lines for people to class: report, but don't fail the write.
        Err(msg) if args.has("write") => {
            eprintln!("{msg}");
            Ok(())
        }
        verdict => verdict,
    }
}

// ---------------------------------------------------------------------------------------------
// Kinds

/// A global's kind, weakest first: a static's is the strongest its declaration and type give.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Kind {
    Static,
    Lazy,
    Once,
    Cell,
    Atomic,
    Lock,
    SessionCache,
    ThreadLocal,
    StaticMut,
}

impl Kind {
    const ALL: [Kind; 9] = [
        Kind::Static,
        Kind::Lazy,
        Kind::Once,
        Kind::Cell,
        Kind::Atomic,
        Kind::Lock,
        Kind::SessionCache,
        Kind::ThreadLocal,
        Kind::StaticMut,
    ];

    fn name(self) -> &'static str {
        match self {
            Kind::Static => "static",
            Kind::Lazy => "lazy",
            Kind::Once => "once",
            Kind::Cell => "cell",
            Kind::Atomic => "atomic",
            Kind::Lock => "lock",
            Kind::SessionCache => "session-cache",
            Kind::ThreadLocal => "thread-local",
            Kind::StaticMut => "static-mut",
        }
    }

    /// The kind a name in a static's type gives it.
    fn of_type_name(n: &str) -> Kind {
        match n {
            "Mutex" | "RwLock" | "Condvar" | "ReentrantMutex" => Kind::Lock,
            "Cell" | "RefCell" | "UnsafeCell" | "SyncUnsafeCell" => Kind::Cell,
            "OnceLock" | "OnceCell" | "Once" => Kind::Once,
            "LazyLock" | "Lazy" | "LazyCell" | "LeanLazy" | "LeanLazyWith" => Kind::Lazy,
            n if n.starts_with("Atomic") => Kind::Atomic,
            _ => Kind::Static,
        }
    }

    /// A static's kind: `static mut`, else the strongest the names in its type give.
    fn of_static(mutable: bool, ty: TokenStream) -> Kind {
        if mutable {
            return Kind::StaticMut;
        }
        let mut names = Vec::new();
        idents(ty, &mut names);
        names
            .iter()
            .map(|n| Kind::of_type_name(n))
            .max()
            .unwrap_or(Kind::Static)
    }
}

/// A type's text without the spaces tokens print with (`LeanLazy<Name>`).
fn compact(ty: &TokenStream) -> String {
    ty.to_string().replace(' ', "")
}

/// Every identifier of a token stream, at any depth.
fn idents(ts: TokenStream, out: &mut Vec<String>) {
    for t in ts {
        match t {
            TokenTree::Ident(i) => out.push(i.to_string()),
            TokenTree::Group(g) => idents(g.stream(), out),
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------------------------
// What the scan finds

/// A global: its key's fields, and where it is (for messages; not part of the key).
#[derive(Clone, Debug)]
struct Global {
    krate: String,
    path: String,
    name: String,
    kind: Kind,
    /// Its declared type, compact (for messages: who classes an item reads it).
    ty: String,
    file: String,
    line: usize,
}

impl Global {
    fn key(&self) -> Vec<&str> {
        vec![&self.krate, &self.path, &self.name, self.kind.name()]
    }
}

/// An operating-system use: its key's fields, and its line (for messages).
#[derive(Clone, Debug)]
struct OsUse {
    file: String,
    function: String,
    path: String,
    line: usize,
}

impl OsUse {
    fn key(&self) -> Vec<&str> {
        vec![&self.file, &self.function, &self.path]
    }
}

/// A global a file defines: the items enclosing it in the file, its name, kind, type and line.
#[derive(Clone, Debug)]
struct Found {
    scope: Vec<String>,
    name: String,
    kind: Kind,
    ty: String,
    line: usize,
}

/// An operating-system use in a file: the enclosing items, the path used, its line.
#[derive(Clone, Debug)]
struct FoundOs {
    function: String,
    path: String,
    line: usize,
}

/// A `mod name;` declaration: the inline modules it sits in, its name, its `#[path]`, and
/// whether only tests compile it.
#[derive(Clone, Debug)]
struct ModDecl {
    inline: Vec<String>,
    name: String,
    path: Option<String>,
    test: bool,
}

/// What one file holds: its `mod` declarations and `include!`s (the module tree), and the
/// globals and operating-system uses it defines, under the items enclosing them in the file.
#[derive(Default)]
struct FileScan {
    mods: Vec<ModDecl>,
    /// `include!("x.rs")`: the inline modules it sits in, and the file it names.
    includes: Vec<(Vec<String>, String)>,
    globals: Vec<Found>,
    os: Vec<FoundOs>,
    /// Its `impl Drop`s: the items enclosing each, the type and the line.
    drops: Vec<(Vec<String>, String, usize)>,
    /// `#![cfg(test)]`: the whole file is test-only.
    test_only: bool,
}

/// A crate the scan reads.
struct Crate {
    /// Its directory name, the first field of its globals' keys.
    name: String,
    dir: PathBuf,
    /// Whether FR14 routes its operating-system primitives.
    os: bool,
}

/// A `macro_rules!` a crate defines at module level: its module (as its file's name and inline
/// modules give it), whether `#[macro_export]` puts it at the crate root, and the text of its body
/// (tokens cannot cross threads: each scanning thread parses it again).
struct Site {
    module: Vec<String>,
    exported: bool,
    text: String,
}

/// Every crate's module-level `macro_rules!`, by crate directory and name, in file order.
type MacroIndex = HashMap<PathBuf, HashMap<String, Vec<Site>>>;

/// The workspace the scan reads: its crates, their files, and their macros.
struct Workspace {
    root: PathBuf,
    crates: Vec<Crate>,
    /// A crate's identifier in paths (`slean_rt_core`) → its directory.
    by_ident: HashMap<String, PathBuf>,
    macros: MacroIndex,
}

/// The crate directories under the crate roots with a `src/`, sorted.
fn crate_dirs(root: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = crate::util::read_crate_dirs(root)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.path())
                .filter(|p| p.join("src").is_dir())
                .collect()
        })
        .unwrap_or_default();
    out.sort();
    out
}

/// A directory's `.rs` files, at any depth, sorted.
fn rs_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    crate::util::walk(dir, &mut out);
    out.retain(|p| p.extension().is_some_and(|e| e == "rs"));
    out.sort();
    out
}

fn workspace(root: &Path) -> Result<Workspace, String> {
    let crates: Vec<Crate> = crate_dirs(root)
        .into_iter()
        .map(|dir| {
            let name = dir
                .file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_default();
            Crate {
                os: OS_CRATES.contains(&name.as_str()),
                name,
                dir,
            }
        })
        .collect();
    if crates.is_empty() {
        return Err(format!("{}: no crate with a src/", root.display()));
    }
    let by_ident = crates
        .iter()
        .map(|c| (c.name.replace('-', "_"), c.dir.clone()))
        .collect();
    let jobs: Vec<(PathBuf, PathBuf)> = crates
        .iter()
        .flat_map(|c| {
            rs_files(&c.dir.join("src"))
                .into_iter()
                .map(|f| (c.dir.clone(), f))
        })
        .collect();
    let defs: Vec<(PathBuf, Vec<(String, Site)>)> = jobs
        .par_iter()
        .map(|(dir, f)| (dir.clone(), module_macros(&dir.join("src"), f)))
        .collect();
    let mut macros: MacroIndex = HashMap::new();
    for (dir, ds) in defs {
        let m = macros.entry(dir).or_default();
        for (name, site) in ds {
            m.entry(name).or_default().push(site);
        }
    }
    Ok(Workspace {
        root: root.to_path_buf(),
        crates,
        by_ident,
        macros,
    })
}

/// The `macro_rules!` a file defines at module level (in inline modules too), by name.
fn module_macros(src: &Path, f: &Path) -> Vec<(String, Site)> {
    fn collect(items: &[syn::Item], module: &mut Vec<String>, out: &mut Vec<(String, Site)>) {
        for item in items {
            match item {
                syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
                    if let Some(id) = &m.ident {
                        let site = Site {
                            module: module.clone(),
                            exported: m.attrs.iter().any(|a| a.path().is_ident("macro_export")),
                            text: m.mac.tokens.to_string(),
                        };
                        out.push((id.to_string(), site));
                    }
                }
                syn::Item::Mod(md) => {
                    if let Some((_, items)) = &md.content {
                        module.push(md.ident.to_string());
                        collect(items, module, out);
                        module.pop();
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    if let Ok(text) = std::fs::read_to_string(f)
        && text.contains("macro_rules!")
        && let Ok(parsed) = syn::parse_file(&text)
    {
        collect(&parsed.items, &mut module_of_name(src, f), &mut out);
    }
    out
}

/// A `macro_rules!` definition, parsed: its rules, the crate defining it, and the strongest kind
/// of global its transcribers write, if any.
struct Def {
    mac: lean_abi::mbe::Macro,
    krate: PathBuf,
    writes: Option<Kind>,
}

thread_local! {
    /// The workspace macros this thread parsed, by crate directory, name and site.
    static PARSED: RefCell<HashMap<(PathBuf, String, usize), Option<Rc<Def>>>> = Default::default();
}

/// What a macro's path names.
enum Lookup {
    /// One workspace `macro_rules!`.
    Def(Rc<Def>),
    /// Several, which the scan cannot tell apart: the strongest kind any of them writes.
    Ambiguous(Option<Kind>),
    /// None of the workspace's.
    Unknown,
}

impl Workspace {
    fn sites(&self, dir: &Path, name: &str) -> &[Site] {
        self.macros
            .get(dir)
            .and_then(|m| m.get(name))
            .map_or(&[], Vec::as_slice)
    }

    /// Site `i` of crate `dir`'s macro `name`, parsed on this thread once.
    fn site_def(&self, dir: &Path, name: &str, i: usize) -> Option<Rc<Def>> {
        let key = (dir.to_path_buf(), name.to_string(), i);
        if let Some(d) = PARSED.with(|p| p.borrow().get(&key).cloned()) {
            return d;
        }
        let def = self
            .sites(dir, name)
            .get(i)
            .and_then(|s| s.text.parse::<TokenStream>().ok())
            .and_then(|body| parse_def(self, body, dir));
        PARSED.with(|p| p.borrow_mut().insert(key, def.clone()));
        def
    }

    /// Crate `dir`'s macro `name`: the site `prefer` ranks highest (`Some`; the last of equals,
    /// as a later definition shadows), else the one `#[macro_export]`, else the only one.
    fn choose(&self, dir: &Path, name: &str, prefer: impl Fn(&Site) -> Option<usize>) -> Lookup {
        let sites = self.sites(dir, name);
        if sites.is_empty() {
            return Lookup::Unknown;
        }
        let ranked = sites
            .iter()
            .enumerate()
            .filter_map(|(i, s)| prefer(s).map(|r| (r, i)))
            .max();
        let exported: Vec<usize> = (0..sites.len()).filter(|&i| sites[i].exported).collect();
        let pick = match (ranked, exported.as_slice()) {
            (Some((_, i)), _) => Some(i),
            (None, [i]) => Some(*i),
            _ if sites.len() == 1 => Some(0),
            _ => None,
        };
        match pick.and_then(|i| self.site_def(dir, name, i)) {
            Some(d) => Lookup::Def(d),
            None => Lookup::Ambiguous(
                (0..sites.len())
                    .filter_map(|i| self.site_def(dir, name, i).and_then(|d| d.writes))
                    .max(),
            ),
        }
    }

    /// What the macros of crate `krate` named `name` write, the strongest (a transcriber's
    /// invocation of one), but for those named in `seen`, whose answer the caller has or is at: many invoke
    /// themselves, and 14 files have one of the same name.
    fn writes_of(&self, krate: &Path, name: &str, seen: &mut HashSet<String>) -> Option<Kind> {
        if !seen.insert(name.to_string()) {
            return None;
        }
        self.sites(krate, name)
            .iter()
            .filter_map(|s| s.text.parse::<TokenStream>().ok())
            .filter_map(|body| transcriber_writes(self, krate, &body, seen))
            .max()
    }
}

fn parse_def(ws: &Workspace, body: TokenStream, krate: &Path) -> Option<Rc<Def>> {
    let mac = lean_abi::mbe::parse_macro_rules(body.clone()).ok()?;
    Some(Rc::new(Def {
        mac,
        krate: krate.to_path_buf(),
        writes: transcriber_writes(ws, krate, &body, &mut HashSet::new()),
    }))
}

/// The groups of a `macro_rules!` body that are transcribers (each after `=>`).
fn transcribers(body: &TokenStream) -> Vec<TokenStream> {
    let toks: Vec<TokenTree> = body.clone().into_iter().collect();
    let mut out = Vec::new();
    for i in 2..toks.len() {
        if let (TokenTree::Punct(a), TokenTree::Punct(b), TokenTree::Group(g)) =
            (&toks[i - 2], &toks[i - 1], &toks[i])
            && a.as_char() == '='
            && b.as_char() == '>'
        {
            out.push(g.stream());
        }
    }
    out
}

/// The strongest kind of global the transcribers of a `macro_rules!` body write themselves.
fn direct_writes(body: &TokenStream) -> Option<Kind> {
    let mut out = None;
    for t in transcribers(body) {
        template_statics(&t, false, &mut |_, kind, _, _| {
            out = out.max(Some(kind));
        });
    }
    out
}

/// [`direct_writes`], with the static-writing macros of the same crate its transcribers invoke.
fn transcriber_writes(
    ws: &Workspace,
    krate: &Path,
    body: &TokenStream,
    seen: &mut HashSet<String>,
) -> Option<Kind> {
    let mut out = direct_writes(body);
    for t in transcribers(body) {
        for name in invoked_macros(&t) {
            out = out.max(ws.writes_of(krate, &name, seen));
        }
    }
    out
}

/// The names of the macros a token stream invokes (`name!`), at any depth.
fn invoked_macros(ts: &TokenStream) -> Vec<String> {
    let toks: Vec<TokenTree> = ts.clone().into_iter().collect();
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t {
            TokenTree::Ident(id) if bang_group(&toks, i) => out.push(id.to_string()),
            TokenTree::Group(g) => out.extend(invoked_macros(&g.stream())),
            _ => {}
        }
    }
    out
}

/// Whether `toks[i]` (an identifier) starts a macro invocation: `name ! (…)`.
fn bang_group(toks: &[TokenTree], i: usize) -> bool {
    matches!(toks.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
        && matches!(toks.get(i + 2), Some(TokenTree::Group(_)))
}

/// Each `static` a template (a `quote!`'s input, a transcriber) writes: its name as written
/// (`#name`, `$name` or the identifier), kind and span; a `thread_local!` entry's kind is
/// `thread-local`. `'static` is a lifetime, not a static.
fn template_statics(
    ts: &TokenStream,
    thread_local: bool,
    f: &mut dyn FnMut(String, Kind, String, Span),
) {
    let toks: Vec<TokenTree> = ts.clone().into_iter().collect();
    let mut i = 0;
    while i < toks.len() {
        match &toks[i] {
            TokenTree::Ident(id) if id == "static" && !after_apostrophe(&toks, i) => {
                if let Some((name, kind, ty)) = static_at(&toks, i) {
                    let kind = if thread_local {
                        Kind::ThreadLocal
                    } else {
                        kind
                    };
                    f(name, kind, ty, id.span());
                }
            }
            TokenTree::Ident(id) if id == "thread_local" && bang_group(&toks, i) => {
                if let TokenTree::Group(g) = &toks[i + 2] {
                    template_statics(&g.stream(), true, f);
                }
                i += 3;
                continue;
            }
            TokenTree::Group(g) => template_statics(&g.stream(), thread_local, f),
            _ => {}
        }
        i += 1;
    }
}

fn after_apostrophe(toks: &[TokenTree], i: usize) -> bool {
    i > 0 && matches!(&toks[i - 1], TokenTree::Punct(p) if p.as_char() == '\'')
}

/// The static a template declares at `toks[i]` (`static`): `[mut] name: type (= | ;)`.
fn static_at(toks: &[TokenTree], i: usize) -> Option<(String, Kind, String)> {
    let mut j = i + 1;
    let mutable = matches!(toks.get(j), Some(TokenTree::Ident(m)) if m == "mut");
    if mutable {
        j += 1;
    }
    let name = match toks.get(j)? {
        TokenTree::Punct(p) if matches!(p.as_char(), '#' | '$') => match toks.get(j + 1)? {
            TokenTree::Ident(n) => {
                j += 2;
                format!("{}{n}", p.as_char())
            }
            _ => return None,
        },
        TokenTree::Ident(n) => {
            j += 1;
            n.to_string()
        }
        _ => return None,
    };
    if !matches!(toks.get(j), Some(TokenTree::Punct(p)) if p.as_char() == ':') {
        return None;
    }
    let ty: TokenStream = toks[j + 1..]
        .iter()
        .take_while(|t| !matches!(t, TokenTree::Punct(p) if matches!(p.as_char(), '=' | ';')))
        .cloned()
        .collect();
    let text = compact(&ty);
    Some((name, Kind::of_static(mutable, ty), text))
}

// ---------------------------------------------------------------------------------------------
// The scan of one file

/// Whether attributes make an item test-only: `#[test]`, `#[cfg(test)]`, `#[cfg(all(test, …))]`.
fn test_only(attrs: &[syn::Attribute]) -> bool {
    fn needs_test(m: &syn::Meta) -> bool {
        match m {
            syn::Meta::Path(p) => p.is_ident("test"),
            syn::Meta::List(l) if l.path.is_ident("all") => l
                .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
                .is_ok_and(|ms| ms.iter().any(needs_test)),
            _ => false,
        }
    }
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg")
                && a.parse_args::<syn::Meta>().is_ok_and(|m| needs_test(&m)))
    })
}

/// An item's attributes, for the kinds of item that can hold a global.
fn item_attrs(i: &syn::Item) -> &[syn::Attribute] {
    match i {
        syn::Item::Const(x) => &x.attrs,
        syn::Item::Fn(x) => &x.attrs,
        syn::Item::ForeignMod(x) => &x.attrs,
        syn::Item::Impl(x) => &x.attrs,
        syn::Item::Macro(x) => &x.attrs,
        syn::Item::Mod(x) => &x.attrs,
        syn::Item::Static(x) => &x.attrs,
        syn::Item::Trait(x) => &x.attrs,
        syn::Item::Use(x) => &x.attrs,
        _ => &[],
    }
}

/// The `#[link_name = "…"]` of a foreign item.
fn link_name(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|a| match &a.meta {
        syn::Meta::NameValue(nv) if nv.path.is_ident("link_name") => match &nv.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        },
        _ => None,
    })
}

/// Whether a foreign symbol is Lean's ABI or slean's own, not the operating system's.
fn internal_symbol(s: &str) -> bool {
    ["lean_", "l_", "initialize_", "slean_"]
        .iter()
        .any(|p| s.starts_with(p))
}

/// Whether a resolved path is an operating-system primitive FR14 routes.
fn os_path(p: &str) -> bool {
    OS_STREAMS.contains(&p)
        || OS_MODULES
            .iter()
            .any(|m| p.strip_prefix(m).is_some_and(|r| r.starts_with("::")))
}

/// The name an impl's type gives the items in it (`Foo` for `impl<T> Trait for Foo<T>`).
fn type_name(t: &syn::Type) -> String {
    match t {
        syn::Type::Path(p) => p
            .path
            .segments
            .last()
            .map_or_else(String::new, |s| s.ident.to_string()),
        syn::Type::Reference(r) => type_name(&r.elem),
        t => t.to_token_stream().to_string().replace(' ', ""),
    }
}

/// The names a `use` tree brings into scope, each with the path it stands for.
fn use_aliases(tree: &syn::UseTree, prefix: &mut Vec<String>, out: &mut HashMap<String, String>) {
    let full = |prefix: &[String], last: &str| {
        let mut p = prefix.to_vec();
        if last != "self" {
            p.push(last.to_string());
        }
        p.join("::")
    };
    match tree {
        syn::UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            use_aliases(&p.tree, prefix, out);
            prefix.pop();
        }
        syn::UseTree::Name(n) => {
            let name = n.ident.to_string();
            let local = if name == "self" {
                prefix.last().cloned().unwrap_or_default()
            } else {
                name.clone()
            };
            out.insert(local, full(prefix, &name));
        }
        syn::UseTree::Rename(r) => {
            if r.rename != "_" {
                out.insert(r.rename.to_string(), full(prefix, &r.ident.to_string()));
            }
        }
        syn::UseTree::Glob(_) => {}
        syn::UseTree::Group(g) => {
            for t in &g.items {
                use_aliases(t, prefix, out);
            }
        }
    }
}

/// The modules a `use` tree imports with a glob (`use libc::*` → `libc`).
fn use_globs(tree: &syn::UseTree, prefix: &mut Vec<String>, out: &mut Vec<String>) {
    match tree {
        syn::UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            use_globs(&p.tree, prefix, out);
            prefix.pop();
        }
        syn::UseTree::Glob(_) => out.push(prefix.join("::")),
        syn::UseTree::Group(g) => {
            for t in &g.items {
                use_globs(t, prefix, out);
            }
        }
        _ => {}
    }
}

/// The scan of one file (spec 044 FR13, FR14).
struct Scanner<'a> {
    ws: &'a Workspace,
    krate: &'a Crate,
    /// The module of the file's name (macro scoping only: the module tree is computed later).
    module: Vec<String>,
    /// The items enclosing the visit within the file, each with whether it is an inline module.
    scope: Vec<(String, bool)>,
    /// The names the `use` items of each enclosing scope bring in.
    uses: Vec<HashMap<String, String>>,
    /// The `macro_rules!` this file defined so far (in functions too), latest last.
    local: Vec<(String, Rc<Def>)>,
    /// How deep in macro expansions the visit is.
    depth: usize,
    /// The lines of the outermost invocation being expanded: an expansion's tokens written in it
    /// keep their lines, the others (the definition's, which may come from another file) take
    /// its first.
    at: Option<(usize, usize)>,
    /// The crates defining the macros being expanded, innermost last (`$crate`).
    macro_crates: Vec<PathBuf>,
    /// Whether the statics visited are `thread_local!` entries.
    thread_local: bool,
    /// Whether they are `session_cache!` entries (spec 003 FR22).
    session_cache: bool,
    out: FileScan,
}

impl<'a> Scanner<'a> {
    fn new(ws: &'a Workspace, krate: &'a Crate, module: Vec<String>) -> Self {
        Scanner {
            ws,
            krate,
            module,
            scope: Vec::new(),
            uses: Vec::new(),
            local: Vec::new(),
            depth: 0,
            at: None,
            macro_crates: Vec::new(),
            thread_local: false,
            session_cache: false,
            out: FileScan::default(),
        }
    }

    fn line(&self, span: Span) -> usize {
        let l = span.start().line;
        match self.at {
            Some((a, b)) if !(a..=b).contains(&l) => a,
            _ => l,
        }
    }

    fn scope_names(&self) -> Vec<String> {
        self.scope.iter().map(|(n, _)| n.clone()).collect()
    }

    /// The inline modules enclosing the visit, when only modules enclose it.
    fn inline_modules(&self) -> Option<Vec<String>> {
        self.scope
            .iter()
            .all(|(_, m)| *m)
            .then(|| self.scope_names())
    }

    fn global(&mut self, name: String, kind: Kind, ty: String, span: Span) {
        let line = self.line(span);
        self.out.globals.push(Found {
            scope: self.scope_names(),
            name,
            kind,
            ty,
            line,
        });
    }

    fn os_use(&mut self, path: String, span: Span) {
        let function = if self.scope.is_empty() {
            "-".to_string()
        } else {
            self.scope_names().join("::")
        };
        let line = self.line(span);
        self.out.os.push(FoundOs {
            function,
            path,
            line,
        });
    }

    fn within(&mut self, name: String, module: bool, f: impl FnOnce(&mut Self)) {
        self.scope.push((name, module));
        f(self);
        self.scope.pop();
    }

    /// Visits a scope's items or statements with the names its `use` items bring in.
    fn with_uses<'i>(
        &mut self,
        uses: impl Iterator<Item = &'i syn::ItemUse>,
        f: impl FnOnce(&mut Self),
    ) {
        let mut names = HashMap::new();
        for u in uses {
            use_aliases(&u.tree, &mut Vec::new(), &mut names);
        }
        self.uses.push(names);
        f(self);
        self.uses.pop();
    }

    /// A path, its first segment resolved through the `use` items in scope.
    fn resolve(&self, path: &syn::Path) -> String {
        let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some(first) = segs.first() else {
            return String::new();
        };
        if path.leading_colon.is_none()
            && let Some(full) = self.uses.iter().rev().find_map(|u| u.get(first))
        {
            let mut out = full.clone();
            for s in &segs[1..] {
                out.push_str("::");
                out.push_str(s);
            }
            return out;
        }
        segs.join("::")
    }

    /// The module the visit is in: its file's (by name), then the inline modules around it.
    fn here(&self) -> Vec<String> {
        let mut m = self.module.clone();
        m.extend(
            self.scope
                .iter()
                .take_while(|(_, is_mod)| *is_mod)
                .map(|(n, _)| n.clone()),
        );
        m
    }

    /// The workspace `macro_rules!` a path names, as Rust scopes them: for a bare name, one this
    /// file defined before, one a `use` brings in, else the definition of the nearest enclosing
    /// module (textual scope); for `crate::…::name`, `self::name` or `super::name`, the one that
    /// module defines (and re-exports), in this crate or, in an expansion, the macro's (`$crate`);
    /// for `krate::name`, that crate's; else the one `#[macro_export]`, else the only one.
    fn macro_named(&self, path: &syn::Path) -> Lookup {
        let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some(name) = segs.last() else {
            return Lookup::Unknown;
        };
        let here = self.here();
        let in_crates = |target: Option<Vec<String>>| {
            let crates = self.macro_crates.iter().rev().chain([&self.krate.dir]);
            for dir in crates {
                let l = self.ws.choose(dir, name, |s| match &target {
                    Some(t) => (s.module == *t).then_some(0),
                    None => here.starts_with(&s.module).then_some(s.module.len()),
                });
                if !matches!(l, Lookup::Unknown) {
                    return l;
                }
            }
            Lookup::Unknown
        };
        if segs.len() == 1 {
            if let Some((_, d)) = self.local.iter().rev().find(|(n, _)| n == name) {
                return Lookup::Def(d.clone());
            }
            let resolved = self.resolve(path);
            if resolved != *name
                && let Ok(parsed) = syn::parse_str::<syn::Path>(&resolved)
                && parsed.segments.len() > 1
            {
                return self.macro_named(&parsed);
            }
            return in_crates(None);
        }
        let middle = segs[1..segs.len() - 1].to_vec();
        match segs[0].as_str() {
            "crate" => in_crates(Some(middle)),
            "self" => in_crates(Some([here.clone(), middle].concat())),
            "super" => {
                let parent = here[..here.len().saturating_sub(1)].to_vec();
                in_crates(Some([parent, middle].concat()))
            }
            k => match self.ws.by_ident.get(k) {
                Some(dir) => self
                    .ws
                    .choose(dir, name, |s| (s.module == middle).then_some(0)),
                None => Lookup::Unknown,
            },
        }
    }

    /// Statements (or items) a macro wrote, visited as source.
    fn visit_tokens(&mut self, ts: TokenStream) -> bool {
        if let Ok(stmts) = (|s: ParseStream| syn::Block::parse_within(s)).parse2(ts.clone()) {
            for s in &stmts {
                self.visit_stmt(s);
            }
            return true;
        }
        if let Ok(e) = syn::parse2::<syn::Expr>(ts) {
            self.visit_expr(&e);
            return true;
        }
        false
    }

    /// A macro invocation: expanded when it is a workspace `macro_rules!`, read as a template
    /// when it is a `quote!`, its input scanned otherwise (spec 044 FR13); `print!`-like ones are
    /// operating-system uses (FR14).
    fn invocation(&mut self, m: &syn::Macro) {
        let Some(name) = m.path.segments.last().map(|s| s.ident.to_string()) else {
            return;
        };
        let span = m
            .path
            .segments
            .last()
            .map_or_else(Span::call_site, |s| s.ident.span());
        if self.krate.os && PRINT_MACROS.contains(&name.as_str()) {
            self.os_use(format!("{name}!"), span);
        }
        if TEMPLATE_MACROS.contains(&name.as_str()) {
            self.template(m.tokens.clone());
            return;
        }
        // spec 003 FR22: a session cache's entries, kind `session-cache` (not the `thread_local!`
        // its expansion is).
        if name == "session_cache" {
            let sc = std::mem::replace(&mut self.session_cache, true);
            if !self.visit_tokens(m.tokens.clone()) {
                self.global(
                    "session_cache!".into(),
                    Kind::SessionCache,
                    String::new(),
                    span,
                );
            }
            self.session_cache = sc;
            return;
        }
        if name == "thread_local" {
            let tl = std::mem::replace(&mut self.thread_local, true);
            if !self.visit_tokens(m.tokens.clone()) {
                self.global(
                    "thread_local!".into(),
                    Kind::ThreadLocal,
                    String::new(),
                    span,
                );
            }
            self.thread_local = tl;
            return;
        }
        let def = match self.macro_named(&m.path) {
            Lookup::Def(d) => Some(d),
            Lookup::Ambiguous(writes) => {
                if let Some(kind) = writes {
                    self.global(format!("{name}!"), kind, String::new(), span);
                }
                return;
            }
            Lookup::Unknown => None,
        };
        if let Some(def) = def {
            let expanded = (self.depth < MAX_DEPTH)
                .then(|| lean_abi::mbe::expand(&def.mac, &m.tokens))
                .flatten();
            let lines = (self.line(span), m.delimiter.span().join().end().line);
            let read = expanded.is_some_and(|ts| {
                let at = self.at;
                self.at = at.or(Some(lines));
                self.depth += 1;
                self.macro_crates.push(def.krate.clone());
                let read = self.visit_tokens(ts);
                self.macro_crates.pop();
                self.depth -= 1;
                self.at = at;
                read
            });
            if !read && let Some(kind) = def.writes {
                self.global(format!("{name}!"), kind, String::new(), span);
            }
            return;
        }
        if !self.visit_tokens(m.tokens.clone())
            && let Ok(args) =
                Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated.parse2(m.tokens.clone())
        {
            for a in &args {
                self.visit_expr(a);
            }
        }
    }

    /// A code template (a `quote!`'s input): its statics, its `thread_local!` entries, and its
    /// invocations of static-writing `macro_rules!`, each one item named as written.
    fn template(&mut self, ts: TokenStream) {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        let mut i = 0;
        while i < toks.len() {
            match &toks[i] {
                TokenTree::Ident(id) if id == "static" && !after_apostrophe(&toks, i) => {
                    if let Some((name, kind, ty)) = static_at(&toks, i) {
                        self.global(name, kind, ty, id.span());
                    }
                }
                TokenTree::Ident(id) if bang_group(&toks, i) => {
                    let TokenTree::Group(g) = &toks[i + 2] else {
                        unreachable!("bang_group checked it")
                    };
                    if id == "thread_local" {
                        let mut found = Vec::new();
                        template_statics(&g.stream(), true, &mut |n, k, t, s| {
                            found.push((n, k, t, s))
                        });
                        for (n, k, t, s) in found {
                            self.global(n, k, t, s);
                        }
                    } else if let Ok(path) = syn::parse_str::<syn::Path>(&template_path(&toks, i))
                        && let Some(writes) = match self.macro_named(&path) {
                            Lookup::Def(d) => Some(d.writes),
                            Lookup::Ambiguous(w) => Some(w),
                            Lookup::Unknown => None,
                        }
                    {
                        if let Some(kind) = writes {
                            self.global(format!("{id}!"), kind, String::new(), id.span());
                        }
                    } else {
                        self.template(g.stream());
                    }
                    i += 3;
                    continue;
                }
                TokenTree::Group(g) => self.template(g.stream()),
                _ => {}
            }
            i += 1;
        }
    }
}

/// The path of the macro a template invokes at `toks[i]`: the identifiers joined by `::` before
/// it (`::slean_leanobj::module_init` → `slean_leanobj::module_init`).
fn template_path(toks: &[TokenTree], i: usize) -> String {
    let mut segs = vec![toks[i].to_string()];
    let mut j = i;
    while j >= 3 {
        match (&toks[j - 1], &toks[j - 2], &toks[j - 3]) {
            (TokenTree::Punct(a), TokenTree::Punct(b), TokenTree::Ident(id))
                if a.as_char() == ':' && b.as_char() == ':' =>
            {
                segs.insert(0, id.to_string());
                j -= 3;
            }
            _ => break,
        }
    }
    segs.join("::")
}

impl<'ast> Visit<'ast> for Scanner<'_> {
    fn visit_item(&mut self, i: &'ast syn::Item) {
        if test_only(item_attrs(i)) {
            if let syn::Item::Mod(m) = i
                && m.content.is_none()
            {
                self.mod_decl(m, true);
            }
            return;
        }
        visit::visit_item(self, i);
    }

    fn visit_impl_item(&mut self, i: &'ast syn::ImplItem) {
        let attrs: &[syn::Attribute] = match i {
            syn::ImplItem::Const(x) => &x.attrs,
            syn::ImplItem::Fn(x) => &x.attrs,
            syn::ImplItem::Macro(x) => &x.attrs,
            _ => &[],
        };
        if !test_only(attrs) {
            visit::visit_impl_item(self, i);
        }
    }

    fn visit_trait_item(&mut self, i: &'ast syn::TraitItem) {
        let attrs: &[syn::Attribute] = match i {
            syn::TraitItem::Const(x) => &x.attrs,
            syn::TraitItem::Fn(x) => &x.attrs,
            syn::TraitItem::Macro(x) => &x.attrs,
            _ => &[],
        };
        if !test_only(attrs) {
            visit::visit_trait_item(self, i);
        }
    }

    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        match &m.content {
            None => self.mod_decl(m, false),
            Some((_, items)) => {
                self.within(m.ident.to_string(), true, |s| {
                    s.with_uses(
                        items.iter().filter_map(|i| match i {
                            syn::Item::Use(u) => Some(u),
                            _ => None,
                        }),
                        |s| {
                            for i in items {
                                s.visit_item(i);
                            }
                        },
                    )
                });
            }
        }
    }

    fn visit_block(&mut self, b: &'ast syn::Block) {
        self.with_uses(
            b.stmts.iter().filter_map(|s| match s {
                syn::Stmt::Item(syn::Item::Use(u)) => Some(u),
                _ => None,
            }),
            |s| visit::visit_block(s, b),
        );
    }

    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.within(f.sig.ident.to_string(), false, |s| {
            visit::visit_item_fn(s, f)
        });
    }

    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.within(f.sig.ident.to_string(), false, |s| {
            visit::visit_impl_item_fn(s, f)
        });
    }

    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        self.within(f.sig.ident.to_string(), false, |s| {
            visit::visit_trait_item_fn(s, f)
        });
    }

    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        if let Some((of, _)) = &i.trait_
            && of.segments.last().is_some_and(|s| s.ident == "Drop")
        {
            let line = self.line(i.impl_token.span);
            let (scope, name) = (self.scope_names(), type_name(&i.self_ty));
            self.out.drops.push((scope, name, line));
        }
        self.within(type_name(&i.self_ty), false, |s| {
            visit::visit_item_impl(s, i)
        });
    }

    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) {
        self.within(t.ident.to_string(), false, |s| {
            visit::visit_item_trait(s, t)
        });
    }

    fn visit_item_const(&mut self, c: &'ast syn::ItemConst) {
        self.within(c.ident.to_string(), false, |s| {
            visit::visit_item_const(s, c)
        });
    }

    fn visit_item_static(&mut self, st: &'ast syn::ItemStatic) {
        let kind = if self.session_cache {
            Kind::SessionCache
        } else if self.thread_local {
            Kind::ThreadLocal
        } else {
            Kind::of_static(
                matches!(st.mutability, syn::StaticMutability::Mut(_)),
                st.ty.to_token_stream(),
            )
        };
        let ty = compact(&st.ty.to_token_stream());
        self.global(st.ident.to_string(), kind, ty, st.ident.span());
        // A static in an initializer is an ordinary one, in a thread-local's too.
        let tl = std::mem::replace(&mut self.thread_local, false);
        let sc = std::mem::replace(&mut self.session_cache, false);
        self.within(st.ident.to_string(), false, |s| s.visit_expr(&st.expr));
        self.thread_local = tl;
        self.session_cache = sc;
    }

    fn visit_item_foreign_mod(&mut self, m: &'ast syn::ItemForeignMod) {
        let abi = m
            .abi
            .name
            .as_ref()
            .map_or_else(|| "C".to_string(), |n| n.value());
        for fi in &m.items {
            match fi {
                syn::ForeignItem::Fn(f) if !test_only(&f.attrs) => {
                    let sym = link_name(&f.attrs).unwrap_or_else(|| f.sig.ident.to_string());
                    if self.krate.os && !internal_symbol(&sym) {
                        self.os_use(format!("extern \"{abi}\" fn {sym}"), f.sig.ident.span());
                    }
                }
                syn::ForeignItem::Static(st) if !test_only(&st.attrs) => {
                    // A Lean symbol's storage is a static of the workspace, an item where it
                    // is defined (`lean_module_init!`'s slots, a `#[lean_export]` constant's).
                    let sym = link_name(&st.attrs).unwrap_or_else(|| st.ident.to_string());
                    if internal_symbol(&sym) {
                        continue;
                    }
                    let mutable = matches!(st.mutability, syn::StaticMutability::Mut(_));
                    let kind = if mutable {
                        Kind::StaticMut
                    } else {
                        Kind::Static
                    };
                    let ty = compact(&st.ty.to_token_stream());
                    self.global(st.ident.to_string(), kind, ty, st.ident.span());
                    if self.krate.os {
                        self.os_use(format!("extern \"{abi}\" static {sym}"), st.ident.span());
                    }
                }
                syn::ForeignItem::Macro(fm) if !test_only(&fm.attrs) => self.invocation(&fm.mac),
                _ => {}
            }
        }
    }

    fn visit_item_use(&mut self, u: &'ast syn::ItemUse) {
        if !self.krate.os {
            return;
        }
        let mut globs = Vec::new();
        use_globs(&u.tree, &mut Vec::new(), &mut globs);
        for g in globs {
            let first = g.split("::").next().unwrap_or_default();
            let full = match self.uses.iter().rev().find_map(|m| m.get(first)) {
                Some(f) if u.leading_colon.is_none() => format!("{f}{}", &g[first.len()..]),
                _ => g.clone(),
            };
            if OS_MODULES.iter().any(|m| full == *m || os_path(&full)) {
                self.os_use(format!("{full}::*"), u.use_token.span);
            }
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        if self.krate.os
            && let syn::Expr::Path(p) = &*c.func
        {
            let full = self.resolve(&p.path);
            if os_path(&full) {
                let span = p
                    .path
                    .segments
                    .first()
                    .map_or_else(Span::call_site, |s| s.ident.span());
                self.os_use(full, span);
                for a in &c.args {
                    self.visit_expr(a);
                }
                return;
            }
        }
        visit::visit_expr_call(self, c);
    }

    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        if self.krate.os {
            let full = self.resolve(&p.path);
            let value = p
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident.to_string().chars().any(|c| c.is_ascii_lowercase()));
            if os_path(&full) && value {
                let span = p
                    .path
                    .segments
                    .first()
                    .map_or_else(Span::call_site, |s| s.ident.span());
                self.os_use(full, span);
            }
        }
        visit::visit_expr_path(self, p);
    }

    fn visit_item_macro(&mut self, m: &'ast syn::ItemMacro) {
        if m.mac.path.is_ident("macro_rules") {
            if let Some(id) = &m.ident
                && let Some(d) = parse_def(self.ws, m.mac.tokens.clone(), &self.krate.dir)
            {
                self.local.push((id.to_string(), d));
            }
            return;
        }
        if m.mac.path.is_ident("include")
            && let Ok(lit) = syn::parse2::<syn::LitStr>(m.mac.tokens.clone())
        {
            if let Some(inline) = self.inline_modules() {
                self.out.includes.push((inline, lit.value()));
            }
            return;
        }
        self.invocation(&m.mac);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.invocation(m);
    }
}

impl Scanner<'_> {
    fn mod_decl(&mut self, m: &syn::ItemMod, test: bool) {
        let Some(inline) = self.inline_modules() else {
            return;
        };
        let path = m.attrs.iter().find_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => Some(s.value()),
                _ => None,
            },
            _ => None,
        });
        self.out.mods.push(ModDecl {
            inline,
            name: m.ident.to_string().trim_start_matches("r#").to_string(),
            path,
            test,
        });
    }
}

fn scan_file(ws: &Workspace, krate: &Crate, file: &Path) -> Result<FileScan, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut s = Scanner::new(ws, krate, module_of_name(&krate.dir.join("src"), file));
    if test_only(&parsed.attrs) {
        s.out.test_only = true;
        return Ok(s.out);
    }
    s.with_uses(
        parsed.items.iter().filter_map(|i| match i {
            syn::Item::Use(u) => Some(u),
            _ => None,
        }),
        |s| {
            for i in &parsed.items {
                s.visit_item(i);
            }
        },
    );
    Ok(s.out)
}

// ---------------------------------------------------------------------------------------------
// The module tree

/// Each source file's module path from its crate's roots, through the `mod` declarations
/// (`#[path]` too) and `include!`s that reach it (`None`: only a `#[cfg(test)]` module does). A
/// file no declaration reaches takes the path its name gives.
fn module_paths(
    src: &Path,
    files: &[PathBuf],
    scans: &HashMap<PathBuf, FileScan>,
) -> HashMap<PathBuf, Option<Vec<String>>> {
    let known: HashSet<&PathBuf> = files.iter().collect();
    let mut out: HashMap<PathBuf, Option<Vec<String>>> = HashMap::new();
    // (file, module, mod-rs file, reached through a test-only module)
    let mut queue: Vec<(PathBuf, Vec<String>, bool, bool)> = Vec::new();
    let root = |p: PathBuf, m: Vec<String>, q: &mut Vec<_>| {
        if known.contains(&p) {
            q.push((p, m, true, false));
        }
    };
    root(src.join("lib.rs"), vec![], &mut queue);
    root(src.join("main.rs"), vec!["main".into()], &mut queue);
    let bin = src.join("bin");
    for f in files.iter().filter(|f| f.parent() == Some(bin.as_path())) {
        let stem = f
            .file_stem()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string();
        root(f.clone(), vec!["bin".into(), stem], &mut queue);
    }
    for f in files {
        if f.file_name().is_some_and(|n| n == "main.rs")
            && let Some(d) = f.parent()
            && d.parent() == Some(bin.as_path())
        {
            let name = d
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .to_string();
            root(f.clone(), vec!["bin".into(), name], &mut queue);
        }
    }
    // The directories of test-only modules: what lies under them is test-only too.
    let mut test_dirs: Vec<PathBuf> = Vec::new();
    while let Some((file, module, mod_rs, test)) = queue.pop() {
        if out.contains_key(&file) {
            continue;
        }
        out.insert(file.clone(), (!test).then(|| module.clone()));
        let Some(scan) = scans.get(&file) else {
            continue;
        };
        let dir = file.parent().unwrap_or(src).to_path_buf();
        let base = if mod_rs {
            dir.clone()
        } else {
            dir.join(file.file_stem().unwrap_or_default())
        };
        for d in &scan.mods {
            let mut sub = module.clone();
            sub.extend(d.inline.iter().cloned());
            sub.push(d.name.clone());
            let inline_dir = d.inline.iter().fold(base.clone(), |p, m| p.join(m));
            let candidates = match &d.path {
                Some(p) if d.inline.is_empty() => vec![dir.join(p)],
                Some(p) => vec![inline_dir.join(p)],
                None => vec![
                    inline_dir.join(format!("{}.rs", d.name)),
                    inline_dir.join(&d.name).join("mod.rs"),
                ],
            };
            let Some(target) = candidates.into_iter().find(|c| known.contains(c)) else {
                continue;
            };
            let test = test || d.test;
            if test {
                test_dirs.push(if target.ends_with("mod.rs") {
                    target.parent().unwrap_or(src).to_path_buf()
                } else {
                    target.with_extension("")
                });
            }
            let mod_rs = d.path.is_some() || target.ends_with("mod.rs");
            queue.push((target, sub, mod_rs, test));
        }
        for (inline, name) in &scan.includes {
            let mut sub = module.clone();
            sub.extend(inline.iter().cloned());
            queue.push((dir.join(name), sub, mod_rs, test));
        }
    }
    for f in files {
        if out.contains_key(f) {
            continue;
        }
        let test = test_dirs.iter().any(|d| f.starts_with(d));
        out.insert(f.clone(), (!test).then(|| module_of_name(src, f)));
    }
    out
}

/// The module path a file's name gives (`a/b.rs`, `a/b/mod.rs` → `a::b`; `lib.rs` → the root).
fn module_of_name(src: &Path, f: &Path) -> Vec<String> {
    let rel = f
        .strip_prefix(src)
        .unwrap_or(f)
        .to_string_lossy()
        .replace('\\', "/");
    let rel = rel.strip_suffix(".rs").unwrap_or(&rel);
    let rel = rel.strip_suffix("/mod").unwrap_or(rel);
    if rel == "lib" {
        return Vec::new();
    }
    rel.split('/').map(str::to_string).collect()
}

/// An `impl Drop`: its key's fields, and its file and line (for messages).
#[derive(Clone, Debug)]
struct Guard {
    krate: String,
    path: String,
    name: String,
    at: String,
}

/// What the workspace has: every global, operating-system use and `impl Drop`, each key once, sorted.
struct Scan {
    globals: Vec<Global>,
    uses: Vec<OsUse>,
    guards: Vec<Guard>,
}

/// Reads it.
fn scan(root: &Path) -> Result<Scan, String> {
    // Beside a build: a few threads are enough.
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(32));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("global-state: {e}"))?;
    pool.install(|| scan_in(root))
}

fn scan_in(root: &Path) -> Result<Scan, String> {
    let ws = workspace(root)?;
    let jobs: Vec<(usize, PathBuf)> = ws
        .crates
        .iter()
        .enumerate()
        .flat_map(|(i, c)| {
            rs_files(&c.dir.join("src"))
                .into_iter()
                .map(move |f| (i, f))
        })
        .collect();
    let scans: Vec<(usize, PathBuf, FileScan)> = jobs
        .par_iter()
        .map(|(i, f)| Ok((*i, f.clone(), scan_file(&ws, &ws.crates[*i], f)?)))
        .collect::<Result<_, String>>()?;
    let mut by_crate: Vec<HashMap<PathBuf, FileScan>> =
        ws.crates.iter().map(|_| HashMap::new()).collect();
    for (i, f, s) in scans {
        by_crate[i].insert(f, s);
    }
    let mut globals: BTreeMap<Vec<String>, Global> = BTreeMap::new();
    let mut uses: BTreeMap<Vec<String>, OsUse> = BTreeMap::new();
    let mut guards: BTreeMap<[String; 3], String> = BTreeMap::new();
    for (c, scans) in ws.crates.iter().zip(&by_crate) {
        let src = c.dir.join("src");
        let mut files: Vec<PathBuf> = scans.keys().cloned().collect();
        files.sort();
        let modules = module_paths(&src, &files, scans);
        for f in &files {
            let (Some(Some(module)), Some(s)) = (modules.get(f), scans.get(f)) else {
                continue;
            };
            if s.test_only {
                continue;
            }
            let rel = f
                .strip_prefix(&ws.root)
                .unwrap_or(f)
                .to_string_lossy()
                .replace('\\', "/");
            let path_of = |scope: &[String]| {
                let path = [module.as_slice(), scope].concat();
                match path.is_empty() {
                    true => "crate".to_string(),
                    false => path.join("::"),
                }
            };
            for (scope, name, line) in &s.drops {
                let key = [c.name.clone(), path_of(scope), name.clone()];
                guards.entry(key).or_insert(format!("{rel}:{line}"));
            }
            for g in &s.globals {
                let path = path_of(&g.scope);
                let item = Global {
                    krate: c.name.clone(),
                    path,
                    name: g.name.clone(),
                    kind: g.kind,
                    ty: g.ty.clone(),
                    file: rel.clone(),
                    line: g.line,
                };
                let key = item.key().iter().map(|s| s.to_string()).collect();
                globals.entry(key).or_insert(item);
            }
            for u in &s.os {
                let item = OsUse {
                    file: rel.clone(),
                    function: u.function.clone(),
                    path: u.path.clone(),
                    line: u.line,
                };
                let key = item.key().iter().map(|s| s.to_string()).collect();
                uses.entry(key).or_insert(item);
            }
        }
    }
    let guard = |([krate, path, name], at): ([String; 3], String)| Guard {
        krate,
        path,
        name,
        at,
    };
    Ok(Scan {
        globals: globals.into_values().collect(),
        uses: uses.into_values().collect(),
        guards: guards.into_iter().map(guard).collect(),
    })
}

// ---------------------------------------------------------------------------------------------
// The allowlists

/// What an allowlist's lines look like, for its header and its checks.
struct Format {
    file: &'static str,
    /// The names of its key fields.
    fields: &'static [&'static str],
    classes: &'static [&'static str],
    header: &'static str,
}

const GLOBALS: Format = Format {
    file: GLOBALS_TSV,
    fields: &["crate", "path", "name", "kind"],
    classes: GLOBAL_CLASSES,
    header: "# spec 044 FR13: every global of engines/, ports/ and crates/ (`cargo xtask global-state`).
# crate<TAB>path<TAB>name<TAB>kind<TAB>class<TAB>reason (xtask/src/global_state.rs says how items are found and keyed).
# A key field may use `*` (any run of characters) to class a family; an exact line wins over a pattern.
# class: immutable, session-scoped or subprocess-only, with a reason; TODO lines are still to class.
",
};

const OS: Format = Format {
    file: OS_TSV,
    fields: &["file", "function", "path"],
    classes: OS_CLASSES,
    header: "# spec 044 FR14: every operating-system primitive slean-rt-core, slean-rt and slean-init use (`cargo xtask global-state`).
# file<TAB>function<TAB>path<TAB>class<TAB>note (xtask/src/global_state.rs says what a use is).
# class: session (the note starts with the session field the use will read: stdin, stdout, stderr, cwd, env, heartbeats, cancel, interrupt, exit, panic, rng), subprocess-only, or process (no state a session has its own of: the process's memory, threads, signals, clocks and event loop, which every session shares by design; an object the run holds, a handle or a socket; or the pristine phase; the note says which).
# TODO lines are still to class.
",
};

const LEFT: Format = Format {
    file: LEFT_TSV,
    fields: &["crate", "path", "name", "what"],
    classes: LEFT_CLASSES,
    header: "# spec 015 FR90: every guard, and every thread-local that a call changes for its extent (`cargo xtask global-state`).
# crate<TAB>path<TAB>name<TAB>drop|thread-local<TAB>class<TAB>reason (xtask/src/global_state.rs says what the classes are).
",
};

/// One allowlist line that has a key (its class's note is checked when the line is read).
struct Entry {
    /// The line's number in its file.
    n: usize,
    key: Vec<String>,
    class: String,
}

impl Entry {
    fn pattern(&self) -> bool {
        self.key.iter().any(|f| f.contains('*'))
    }
}

/// An allowlist, read: its entries, and the failures of the lines that have no usable key.
struct Table {
    entries: Vec<Entry>,
    failures: Vec<String>,
}

fn read_table(root: &Path, fmt: &Format) -> Result<Table, String> {
    let path = root.join(fmt.file);
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    Ok(parse_table(&text, fmt))
}

fn parse_table(text: &str, fmt: &Format) -> Table {
    let mut t = Table {
        entries: Vec::new(),
        failures: Vec::new(),
    };
    let mut exact: HashMap<Vec<String>, usize> = HashMap::new();
    let n_fields = fmt.fields.len() + 2;
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let at = format!("{}:{n}", fmt.file);
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() != n_fields {
            t.failures.push(format!(
                "malformed: {at}: {} tab-separated fields, not {n_fields} ({}, class, note): {line:?}",
                parts.len(),
                fmt.fields.join(", ")
            ));
            continue;
        }
        let (key, rest) = parts.split_at(fmt.fields.len());
        if let Some(f) = key.iter().position(|f| f.is_empty()) {
            t.failures.push(format!(
                "malformed: {at}: an empty {}: {line:?}",
                fmt.fields[f]
            ));
            continue;
        }
        if fmt.fields.last() == Some(&"kind") {
            let kind = key[key.len() - 1];
            if !kind.contains('*') && !Kind::ALL.iter().any(|k| k.name() == kind) {
                t.failures.push(format!(
                    "malformed: {at}: unknown kind {kind:?} (one of {})",
                    Kind::ALL.map(Kind::name).join(", ")
                ));
                continue;
            }
        }
        let (class, note) = (rest[0].trim(), rest[1].trim());
        if class != "TODO" && !fmt.classes.contains(&class) {
            t.failures.push(format!(
                "unknown class: {at}: {class:?} (one of {})",
                fmt.classes.join(", ")
            ));
        } else if class != "TODO" && note.is_empty() {
            t.failures
                .push(format!("malformed: {at}: class {class} with no reason"));
        } else if class == "thread" && fmt.fields.last() == Some(&"kind") && {
            let kind = key[key.len() - 1];
            kind != Kind::ThreadLocal.name() && kind != "*"
        } {
            t.failures.push(format!(
                "malformed: {at}: class thread is a thread_local! entry's: {line:?}"
            ));
        } else if class == "process"
            && fmt.fields.last() == Some(&"kind")
            && key[key.len() - 1] == Kind::ThreadLocal.name()
        {
            t.failures.push(format!(
                "malformed: {at}: class process is a global's, not a thread_local!'s: {line:?}"
            ));
        } else if class == "session"
            && !SESSION_FIELDS.contains(
                &note
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or_default(),
            )
        {
            t.failures.push(format!(
                "malformed: {at}: a session line's note starts with the field it reads (one of {}): {note:?}",
                SESSION_FIELDS.join(", ")
            ));
        }
        let entry = Entry {
            n,
            key: key.iter().map(|s| s.to_string()).collect(),
            class: class.to_string(),
        };
        if !entry.pattern() {
            if let Some(first) = exact.insert(entry.key.clone(), n) {
                t.failures.push(format!(
                    "duplicate: {at}: the key of line {first} again: {line:?}"
                ));
                continue;
            }
        }
        t.entries.push(entry);
    }
    t
}

/// Whether a pattern field (`*`: any run of characters) matches a value.
fn glob(p: &str, s: &str) -> bool {
    match p.split_once('*') {
        None => p == s,
        Some((head, rest)) => {
            s.starts_with(head) && {
                let tail = &s[head.len()..];
                (0..=tail.len()).any(|i| tail.is_char_boundary(i) && glob(rest, &tail[i..]))
            }
        }
    }
}

/// How a table classes an item.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Hit {
    /// The index of the entry classing it.
    Entry(usize),
    None,
    /// Two patterns class it (their entries' indices).
    Ambiguous(usize, usize),
}

/// How the table classes each key: an exact entry, else the one pattern matching it.
fn classify(table: &Table, keys: &[Vec<&str>]) -> Vec<Hit> {
    let exact: HashMap<&[String], usize> = table
        .entries
        .iter()
        .enumerate()
        .filter(|(_, e)| !e.pattern())
        .map(|(i, e)| (e.key.as_slice(), i))
        .collect();
    let patterns: Vec<(usize, &Entry)> = table
        .entries
        .iter()
        .enumerate()
        .filter(|(_, e)| e.pattern())
        .collect();
    keys.iter()
        .map(|k| {
            let owned: Vec<String> = k.iter().map(|s| s.to_string()).collect();
            if let Some(&i) = exact.get(owned.as_slice()) {
                return Hit::Entry(i);
            }
            let mut hits = patterns
                .iter()
                .filter(|(_, e)| e.key.iter().zip(k).all(|(p, v)| glob(p, v)))
                .map(|(i, _)| *i);
            match (hits.next(), hits.next()) {
                (None, _) => Hit::None,
                (Some(i), None) => Hit::Entry(i),
                (Some(a), Some(b)) => Hit::Ambiguous(a, b),
            }
        })
        .collect()
}

/// The failures of one table over its items, and the count of items per crate and class.
fn judge(
    fmt: &Format,
    table: &Table,
    items: &[(Vec<&str>, String, String)],
) -> (Vec<String>, BTreeMap<String, BTreeMap<String, usize>>) {
    let keys: Vec<Vec<&str>> = items.iter().map(|(k, _, _)| k.clone()).collect();
    let hits = classify(table, &keys);
    let mut failures = table.failures.clone();
    let mut used = vec![false; table.entries.len()];
    let mut counts: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for ((key, group, at), hit) in items.iter().zip(&hits) {
        let class = match *hit {
            Hit::Entry(i) => {
                used[i] = true;
                let e = &table.entries[i];
                if e.class == "TODO" {
                    failures.push(format!(
                        "TODO: {}:{}: {} ({at})",
                        fmt.file,
                        e.n,
                        key.join("\t")
                    ));
                }
                e.class.clone()
            }
            Hit::None => {
                let hint = match key.get(3) {
                    Some(k) if *k == Kind::ThreadLocal.name() => {
                        ": one that keeps Lean objects, or values keyed by them, past the call that made them is a \
                         `slean_rt::session_cache!` entry"
                    }
                    _ => "",
                };
                failures.push(format!("unclassified: {} ({at}){hint}", key.join("\t")));
                "unclassified".to_string()
            }
            Hit::Ambiguous(a, b) => {
                used[a] = true;
                used[b] = true;
                failures.push(format!(
                    "ambiguous: {} ({at}): the patterns of {}:{} and :{} both class it",
                    key.join("\t"),
                    fmt.file,
                    table.entries[a].n,
                    table.entries[b].n
                ));
                "unclassified".to_string()
            }
        };
        *counts
            .entry(group.clone())
            .or_default()
            .entry(class)
            .or_default() += 1;
    }
    for (e, used) in table.entries.iter().zip(used) {
        if !used {
            failures.push(format!(
                "stale: {}:{}: classes nothing: {}",
                fmt.file,
                e.n,
                e.key.join("\t")
            ));
        }
    }
    (failures, counts)
}

/// The items of each gate: key, the group its counts go to (the crate), where it is.
type Items<'a> = Vec<(Vec<&'a str>, String, String)>;

fn global_items<'a>(globals: impl IntoIterator<Item = &'a Global>) -> Items<'a> {
    globals
        .into_iter()
        .map(|g| {
            let at = if g.ty.is_empty() {
                format!("{}:{}", g.file, g.line)
            } else {
                format!("{}:{}: {}", g.file, g.line, g.ty)
            };
            (g.key(), g.krate.clone(), at)
        })
        .collect()
}

fn os_items(uses: &[OsUse]) -> Items<'_> {
    uses.iter()
        .map(|u| {
            let krate = crate::util::strip_crate_root(&u.file)
                .and_then(|r| r.split('/').next())
                .unwrap_or_default()
                .to_string();
            (u.key(), krate, format!("{}:{}", u.file, u.line))
        })
        .collect()
}

/// A gate's verdict: every failure, and a summary of the counts.
pub struct Outcome {
    pub failures: Vec<String>,
    pub summary: String,
}

impl Outcome {
    /// Each failure, with what mends it.
    pub fn verdict(&self) -> Result<(), String> {
        if self.failures.is_empty() {
            return Ok(());
        }
        Err(format!(
            "global-state (spec 044 FR13/FR14, spec 003 FR22): {} failure(s); class an item by a line of \
             {GLOBALS_TSV} or {OS_TSV}, whose head says how, in the commit that adds it, and drop the line of one that is \
             gone:\n  {}",
            self.failures.len(),
            self.failures.join("\n  ")
        ))
    }
}

/// The counts as a table: a row per group (crate), a column per class.
fn render_counts(
    title: &str,
    classes: &[&str],
    counts: &BTreeMap<String, BTreeMap<String, usize>>,
) -> String {
    let mut cols: Vec<&str> = classes.to_vec();
    cols.extend(["TODO", "unclassified"]);
    let mut out = format!("{title}\n  {:<20}", "crate");
    for c in &cols {
        out.push_str(&format!(" {c:>15}"));
    }
    out.push('\n');
    let mut total = vec![0; cols.len()];
    for (group, by) in counts {
        out.push_str(&format!("  {group:<20}"));
        for (i, c) in cols.iter().enumerate() {
            let n = by.get(*c).copied().unwrap_or(0);
            total[i] += n;
            out.push_str(&format!(" {n:>15}"));
        }
        out.push('\n');
    }
    out.push_str(&format!("  {:<20}", "total"));
    for n in total {
        out.push_str(&format!(" {n:>15}"));
    }
    out.push('\n');
    out
}

/// spec 015 FR90's items: the guards of the crates whose code a session can run, and the thread-locals of theirs
/// that the table of globals says are the calls' ([`LEFT_TSV`]).
fn left_items<'a>(found: &'a Scan, globals: &Table) -> Items<'a> {
    let of_sessions = |krate: &str| !NEVER_LEFT.contains(&krate);
    let guards = found.guards.iter().filter(|g| of_sessions(&g.krate));
    let guards = guards.map(|g| {
        let key = vec![&*g.krate, &*g.path, &*g.name, "drop"];
        (key, g.krate.clone(), g.at.clone())
    });
    let own = |g: &&Global| g.kind == Kind::ThreadLocal && of_sessions(&g.krate);
    let locals: Vec<&Global> = found.globals.iter().filter(own).collect();
    let keys: Vec<Vec<&str>> = locals.iter().map(|g| g.key()).collect();
    let of_a_call = |hit: &Hit| match *hit {
        Hit::Entry(i) => globals.entries[i].class == "thread",
        _ => false,
    };
    let hits = classify(globals, &keys);
    let locals = locals.into_iter().zip(&hits).filter(|(_, h)| of_a_call(h));
    let items = locals.map(|(g, _)| (g.key(), g.krate.clone(), format!("{}:{}", g.file, g.line)));
    guards.chain(items).collect()
}

/// spec 015 FR90's gate: what [`judge`] says of [`left_items`], and each thread-local of class `noted` that
/// nothing notes.
fn left_check(root: &Path, found: &Scan, globals: &Table) -> Result<Vec<String>, String> {
    let table = read_table(root, &LEFT)?;
    let items = left_items(found, globals);
    let (failures, _) = judge(&LEFT, &table, &items);
    let of_it = failures.into_iter().map(|f| format!("{LEFT_TSV}: {f}"));
    let mut failures: Vec<String> = of_it.collect();
    let keys: Vec<Vec<&str>> = items.iter().map(|(k, _, _)| k.clone()).collect();
    let called = called_notes(root);
    let mut uncalled: Vec<String> = Vec::new();
    for (hit, (key, _, at)) in classify(&table, &keys).into_iter().zip(&items) {
        let Hit::Entry(i) = hit else { continue };
        if table.entries[i].class != "noted" || key[3] != "thread-local" {
            continue;
        }
        let file = at.rsplit_once(':').map_or(at.as_str(), |(file, _)| file);
        let text = std::fs::read_to_string(root.join(file)).map_err(|e| format!("{file}: {e}"))?;
        if !notes(&text).any(|noted| names(noted, key[2])) {
            let key = key.join("\t");
            failures.push(format!("not noted: {key} ({at}): `slean_base::noted!`"));
            continue;
        }
        // The module's note function must be called: two of them (`meta_tiers`, the simp
        // closures') had their lines and their functions and were in no list, so an error left in
        // a native simp closure would have kept its state. A crate root's is called by its crate's
        // name from anywhere, or as `crate::note` in its own crate -- in its own only, since
        // another crate's `crate::noted!` would otherwise vouch for it; any other's by its whole
        // module path, which a list in another crate prefixes with the crate and one in its own
        // with `crate`. The function is named as its file names it (`note`, `note_actions`), and a
        // call ends it, so a longer name that begins with it doesn't stand in for it.
        let functions = note_functions(&text);
        let everywhere = |path: &str| {
            called
                .values()
                .any(|lines| functions.iter().any(|f| calls(lines, path, f)))
        };
        let is_called = match key[1] {
            "crate" => {
                everywhere(&key[0].replace('-', "_"))
                    || called
                        .get(key[0])
                        .is_some_and(|lines| functions.iter().any(|f| calls(lines, "crate", f)))
            }
            path => everywhere(path),
        };
        if !is_called && !uncalled.iter().any(|u| u == key[1]) {
            uncalled.push(key[1].to_string());
            let (krate, path) = (key[0], key[1]);
            failures.push(format!(
                "note never called: {krate}\t{path} ({at}): a thread-local of its is `noted`, \
                 and no registration list calls `{path}::note`"
            ));
        }
    }
    Ok(failures)
}

/// The lines of each crate's sources that name a `note` by path, by the crate's directory name,
/// comments -- trailing ones too -- left out.
fn called_notes(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for dir in crate_dirs(root) {
        let name = dir
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_default();
        let lines: &mut String = out.entry(name).or_default();
        for f in rs_files(&dir.join("src")) {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            for line in text.lines() {
                let line = line.split("//").next().unwrap_or("").trim();
                if line.contains("::note") {
                    lines.push_str(line);
                    lines.push('\n');
                }
            }
        }
    }
    out
}

/// A file's note functions: what `noted!` writes (`fn note { … }`) and the ones written by hand
/// that take nothing (`fn note_actions() -> PutBack`). A `note` of a call's own takes arguments.
fn note_functions(text: &str) -> Vec<String> {
    text.match_indices("fn note")
        .filter_map(|(at, _)| {
            let rest = &text[at + 3..];
            let end = rest
                .find(|c: char| !c.is_alphanumeric() && c != '_')
                .unwrap_or(rest.len());
            let after = rest[end..].trim_start();
            (after.starts_with('{') || after.starts_with("()")).then(|| rest[..end].to_string())
        })
        .collect()
}

/// Whether `lines` calls `path::function`: the name ends there, at a call or in a list of them.
fn calls(lines: &str, path: &str, function: &str) -> bool {
    let needle = format!("{path}::{function}");
    lines.match_indices(&needle).any(|(at, _)| {
        let after = lines[at + needle.len()..].chars().next();
        after.is_some_and(|c| "(),;]".contains(c))
            && !lines[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_')
    })
}

/// The parts of a file that note its thread-locals: each `noted!`'s input, and the body of each function whose
/// name starts with `note`.
fn notes(text: &str) -> impl Iterator<Item = &str> {
    let starts = ["noted! {", "fn note"].into_iter();
    starts.flat_map(move |start| {
        text.match_indices(start).filter_map(move |(at, _)| {
            let from = at + text[at..].find('{')?;
            let mut depth = 0usize;
            let end = text[from..].char_indices().find_map(|(i, c)| {
                match c {
                    '{' => depth += 1,
                    '}' => depth -= 1,
                    _ => {}
                }
                (depth == 0).then_some(from + i)
            })?;
            Some(&text[from..end])
        })
    })
}

/// Whether `text` has the identifier `name`.
fn names(text: &str, name: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(name)
        .any(|(at, _)| !text[..at].ends_with(part) && !text[at + name.len()..].starts_with(part))
}

/// spec 044 FR13, FR14, spec 003 FR22, spec 015 FR90: the gates over the tree at `root`.
pub fn check(root: &Path) -> Result<Outcome, String> {
    let found = scan(root)?;
    let Scan { globals, uses, .. } = &found;
    let gt = read_table(root, &GLOBALS)?;
    let ot = read_table(root, &OS)?;
    let (mut failures, mut gc) = judge(&GLOBALS, &gt, &global_items(lined(globals)));
    failures.extend(thread_locals(root, globals, &gt)?);
    failures.extend(one_lock_for_all_runs(globals, &gt));
    failures.extend(left_check(root, &found, &gt)?);
    // spec 003 FR22: a session cache lives in the session by construction, with no line.
    for g in globals.iter().filter(|g| g.kind == Kind::SessionCache) {
        *gc.entry(g.krate.clone())
            .or_default()
            .entry("session-scoped".into())
            .or_default() += 1;
    }
    let (of, oc) = judge(&OS, &ot, &os_items(uses));
    failures.extend(of);
    let summary = format!(
        "{}{}",
        render_counts(
            &format!("global-state (spec 044 FR13): {} globals", globals.len()),
            GLOBAL_CLASSES,
            &gc
        ),
        render_counts(
            &format!(
                "os-surface (spec 044 FR14): {} operating-system uses in {}",
                uses.len(),
                OS_CRATES.join(", ")
            ),
            OS_CLASSES,
            &oc
        )
    );
    Ok(Outcome { failures, summary })
}

/// The globals a line classes: all but the session caches (spec 003 FR22), session-scoped by
/// construction.
fn lined(globals: &[Global]) -> impl Iterator<Item = &Global> {
    globals.iter().filter(|g| g.kind != Kind::SessionCache)
}

/// spec 044 FR59: the tables with one lock for all runs in which each keeps what is its own: classed `session-scoped`, under a lock, and not what a run has for itself
/// (`SessionLocal`, slean-record's `PerSession`, slean-ir's `own::Own`), nor a lock of Lean's own (FR6), of which each session has an instance. Nobody else asks for what a run
/// keeps there, and everybody waits for everybody.
fn one_lock_for_all_runs(globals: &[Global], table: &Table) -> Vec<String> {
    let of_a_session = |g: &Global| {
        let own = ["SessionLocal", "PerSession", "Own"];
        own.iter().any(|t| names(&g.ty, t)) || g.path.starts_with("lean_globals::")
    };
    let locks = [Kind::Lock, Kind::Once, Kind::Lazy];
    let these: Vec<&Global> = (globals.iter())
        .filter(|g| locks.contains(&g.kind) && !of_a_session(g))
        .collect();
    let keys: Vec<Vec<&str>> = these.iter().map(|g| g.key()).collect();
    let hits = classify(table, &keys);
    let is_a_runs =
        |hit: &Hit| matches!(hit, Hit::Entry(i) if table.entries[*i].class == "session-scoped");
    (these.iter().zip(&hits))
        .filter(|(_, hit)| is_a_runs(hit))
        .map(|(g, _)| {
            format!(
                "one lock for all runs: {} ({}:{}): what is one run's own lies with it, in a `SessionLocal`, or in \
                 one place for all that its crate keeps of a run (slean-ir's `own::Own`): spec 044 FR59",
                g.key().join("\t"),
                g.file,
                g.line
            )
        })
        .collect()
}

/// spec 003 FR22: what is asked of a `thread_local!` entry beside its class. None is `session-scoped`: a
/// thread's copy of what lives in a session, Lean objects or values keyed by them (their addresses,
/// indices into a session's state), is a `slean_rt::session_cache!` entry (kind `session-cache`, which
/// needs no line), which starts over whenever the thread runs another session's work. And none keeps
/// Lean objects otherwise ([`object_holders_check`]).
fn thread_locals(root: &Path, globals: &[Global], table: &Table) -> Result<Vec<String>, String> {
    let items = global_items(globals.iter().filter(|g| g.kind == Kind::ThreadLocal));
    let keys: Vec<Vec<&str>> = items.iter().map(|(k, _, _)| k.clone()).collect();
    let hits = classify(table, &keys);
    let mut failures = Vec::new();
    for ((key, _, at), hit) in items.iter().zip(&hits) {
        if let Hit::Entry(i) = *hit
            && table.entries[i].class == "session-scoped"
        {
            failures.push(format!(
                "session-scoped thread-local: {}:{}: {} ({at}): declare it with `slean_rt::session_cache!` instead of \
                 `thread_local!`",
                GLOBALS.file,
                table.entries[i].n,
                key.join("\t")
            ));
        }
    }
    failures.extend(object_holders_check(root, globals, table, &hits, &items)?);
    Ok(failures)
}

/// spec 003 FR22, spec 044 FR3: the thread-locals that hold Lean objects past the call that made
/// them, outside `slean_rt::session_cache!`: classed anything but `thread` (the state of the call
/// running on the thread) while their type holds a Lean object, directly or through a struct or
/// enum of their file (arena's `PERSIST: RefCell<Vec<Box<Persist>>>`, classed `immutable`,
/// kept another session's arenas). A thread that runs the next session's work keeps them, unless
/// the session switch releases them ([`SwitchReleases`]). The ones there were when this check
/// came are listed in [`OBJECT_HOLDERS_TSV`], which only shrinks: a new one fails, as does a line
/// that lists none.
fn object_holders_check(
    root: &Path,
    globals: &[Global],
    table: &Table,
    hits: &[Hit],
    items: &Items<'_>,
) -> Result<Vec<String>, String> {
    let listed = read_object_holders(root)?;
    let mut failures = Vec::new();
    let mut found = HashSet::new();
    let mut sources: HashMap<String, HashMap<String, String>> = HashMap::new();
    let tls: Vec<&Global> = globals
        .iter()
        .filter(|g| g.kind == Kind::ThreadLocal)
        .collect();
    let released = released_at_session_switch(root, &tls);
    for ((key, _, at), hit) in items.iter().zip(hits) {
        let Hit::Entry(i) = *hit else { continue };
        let class = table.entries[i].class.as_str();
        if class == "thread" || class == "TODO" || class == "session-scoped" {
            continue;
        }
        let Some(g) = tls.iter().find(|g| g.key() == *key) else {
            continue;
        };
        let locals = sources
            .entry(g.file.clone())
            .or_insert_with(|| local_types(&root.join(&g.file)));
        let Some(through) = lean_holder(&g.ty, locals, &mut HashSet::new()) else {
            continue;
        };
        if released.releases(g) {
            continue;
        }
        let id = format!("{}\t{}\t{}", g.krate, g.path, g.name);
        found.insert(id.clone());
        if !listed.contains(&id) {
            failures.push(format!(
                "Lean objects in a thread-local: {} ({at}) holds `{through}` past the call that \
                 made it (classed `{class}`): a thread running another session's work would keep \
                 this session's objects; declare it with `slean_rt::session_cache!`, or class it \
                 `thread` if the call that sets it clears it (spec 003 FR22, spec 044 FR3)",
                key.join("\t")
            ));
        }
    }
    // A line whose thread-local holds no Lean object past its call any more fails (the list only
    // shrinks); one whose item is no longer a `thread_local!` at all (moved to `session_cache!`,
    // or gone) does not, so that the commit that moves it lands whatever lands first.
    let thread_locals: HashSet<String> = tls
        .iter()
        .map(|g| format!("{}\t{}\t{}", g.krate, g.path, g.name))
        .collect();
    for id in &listed {
        if !found.contains(id) && thread_locals.contains(id) {
            failures.push(format!(
                "stale: {OBJECT_HOLDERS_TSV}: lists a thread-local that no longer holds Lean \
                 objects past its call (or that the session switch releases): {id} (remove the \
                 line: the list only shrinks)"
            ));
        }
    }
    Ok(failures)
}

/// spec 044 FR3: what the session switch releases on a thread that starts running another
/// session's work: slean-lean's `session::reset` (each switch runs it, `reset_thread`) calls
/// release functions; a thread-local one of them reads is released there (`release_open`'s packs),
/// and every `IdMemo` is when it calls `release_thread_memos` (each memo the thread filled). Such
/// a thread-local keeps no session's objects into another's.
struct SwitchReleases {
    /// The thread-locals a release function reads: (file, name).
    read: HashSet<(String, String)>,
    /// Whether the switch releases every `IdMemo` (`release_thread_memos`).
    id_memos: bool,
}

impl SwitchReleases {
    fn releases(&self, g: &Global) -> bool {
        self.read.contains(&(g.file.clone(), g.name.clone()))
            || (self.id_memos && g.ty.contains("IdMemo"))
    }
}

/// The file that holds slean-lean's session switch ([`SwitchReleases`]).
const SESSION_SWITCH_FILE: &str = "ports/slean-lean/src/session.rs";

/// [`SwitchReleases`] as `session::reset`'s calls and the release functions' bodies say.
fn released_at_session_switch(root: &Path, tls: &[&Global]) -> SwitchReleases {
    let mut out = SwitchReleases {
        read: HashSet::new(),
        id_memos: false,
    };
    let Some(calls) = fn_calls(&root.join(SESSION_SWITCH_FILE), "reset") else {
        return out;
    };
    for call in calls {
        let segs: Vec<&str> = call.split("::").collect();
        let Some(f) = segs.last() else { continue };
        if *f == "release_thread_memos" {
            out.id_memos = true;
            continue;
        }
        // `crate::a::b::f`: slean-lean's src/a/b.rs (or src/a/b/mod.rs)
        if segs.first() != Some(&"crate") || segs.len() < 3 {
            continue;
        }
        let dir = segs[1..segs.len() - 1].join("/");
        for file in [
            format!("ports/slean-lean/src/{dir}.rs"),
            format!("ports/slean-lean/src/{dir}/mod.rs"),
        ] {
            let Some(body) = fn_body_text(&root.join(&file), f) else {
                continue;
            };
            for g in tls.iter().filter(|g| g.file == file) {
                let reads = body
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .any(|w| w == g.name);
                if reads {
                    out.read.insert((g.file.clone(), g.name.clone()));
                }
            }
        }
    }
    out
}

/// The paths of the functions that the function `name` of the Rust file at `path` calls (`a::b::f`
/// for `a::b::f(…)`).
fn fn_calls(path: &Path, name: &str) -> Option<Vec<String>> {
    struct Calls(Vec<String>);
    impl<'ast> Visit<'ast> for Calls {
        fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
            if let syn::Expr::Path(p) = &*c.func {
                let path = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                self.0.push(path);
            }
            visit::visit_expr_call(self, c);
        }
    }
    let file = syn::parse_file(&std::fs::read_to_string(path).ok()?).ok()?;
    let f = file.items.iter().find_map(|i| match i {
        syn::Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    })?;
    let mut calls = Calls(Vec::new());
    calls.visit_block(&f.block);
    Some(calls.0)
}

/// The text of the body of the function `name` of the Rust file at `path`, anywhere in it.
fn fn_body_text(path: &Path, name: &str) -> Option<String> {
    struct Find<'n>(&'n str, Option<String>);
    impl<'ast> Visit<'ast> for Find<'_> {
        fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
            if f.sig.ident == self.0 && self.1.is_none() {
                self.1 = Some(f.block.to_token_stream().to_string());
            }
            visit::visit_item_fn(self, f);
        }
    }
    let file = syn::parse_file(&std::fs::read_to_string(path).ok()?).ok()?;
    let mut find = Find(name, None);
    find.visit_file(&file);
    find.1
}

/// spec 003 FR22: the thread-locals that held Lean objects past their call when
/// [`object_holders_check`] came, each to move to `slean_rt::session_cache!` (or to class
/// `thread`); the list only shrinks.
const OBJECT_HOLDERS_TSV: &str = "specs/044-session-isolated-refs/thread-local-objects.tsv";

/// [`OBJECT_HOLDERS_TSV`]'s lines (`crate<TAB>path<TAB>name`, then anything), comments and blank
/// lines aside.
fn read_object_holders(root: &Path) -> Result<HashSet<String>, String> {
    let path = root.join(OBJECT_HOLDERS_TSV);
    let text = std::fs::read_to_string(&path).unwrap_or_default();
    Ok(text
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| l.split('\t').take(3).collect::<Vec<_>>().join("\t"))
        .collect())
}

/// spec 003 FR22: the types whose values are Lean objects (`lean_obj`'s and `lean_types`' object
/// views): what a thread-local holding one keeps of the session that made it.
const LEAN_OBJECT_TYPES: &[&str] = &[
    "Obj",
    "Expr",
    "Name",
    "Level",
    "LArray",
    "LString",
    "LeanEnvironment",
    "Syntax",
    "Exception",
    "MVarId",
    "FVarId",
    "LMVarId",
    "MetavarContext",
    "LocalContext",
    "LocalDecl",
    "ConstantInfo",
    "Persistent",
    "Shared",
    "Closure",
    "MessageData",
];

/// The type through which a value of type `ty` (its text) holds a Lean object: one of
/// [`LEAN_OBJECT_TYPES`] it names, or a struct or enum of `locals` (its file's, by name: the text
/// of their fields) whose fields hold one.
fn lean_holder(
    ty: &str,
    locals: &HashMap<String, String>,
    seen: &mut HashSet<String>,
) -> Option<String> {
    for w in ty
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
    {
        if LEAN_OBJECT_TYPES.contains(&w) {
            return Some(w.to_string());
        }
        if let Some(fields) = locals.get(w)
            && seen.insert(w.to_string())
            && lean_holder(fields, locals, seen).is_some()
        {
            return Some(w.to_string());
        }
    }
    None
}

/// The structs and enums of the Rust file at `path`, anywhere in it, by name: the text of their
/// fields (empty when the file does not parse).
fn local_types(path: &Path) -> HashMap<String, String> {
    struct Types(HashMap<String, String>);
    impl<'ast> Visit<'ast> for Types {
        fn visit_item_struct(&mut self, i: &'ast syn::ItemStruct) {
            self.0
                .insert(i.ident.to_string(), i.fields.to_token_stream().to_string());
            visit::visit_item_struct(self, i);
        }
        fn visit_item_enum(&mut self, i: &'ast syn::ItemEnum) {
            let text = i
                .variants
                .iter()
                .map(|v| v.fields.to_token_stream().to_string())
                .collect::<Vec<_>>()
                .join(" ");
            self.0.insert(i.ident.to_string(), text);
            visit::visit_item_enum(self, i);
        }
    }
    let Ok(src) = std::fs::read_to_string(path) else {
        return HashMap::new();
    };
    let Ok(file) = syn::parse_file(&src) else {
        return HashMap::new();
    };
    let mut t = Types(HashMap::new());
    t.visit_file(&file);
    t.0
}

/// `--write`: appends each item no line classes to its allowlist as a `TODO` line (the file is
/// made, with its header, if missing), keeping every other line. Returns the lines appended.
pub fn write(root: &Path) -> Result<[usize; 3], String> {
    let found = scan(root)?;
    let g = append_todo(root, &GLOBALS, &global_items(lined(&found.globals)))?;
    let o = append_todo(root, &OS, &os_items(&found.uses))?;
    let l = append_todo(
        root,
        &LEFT,
        &left_items(&found, &read_table(root, &GLOBALS)?),
    )?;
    Ok([g, o, l])
}

fn append_todo(root: &Path, fmt: &Format, items: &Items) -> Result<usize, String> {
    let path = root.join(fmt.file);
    let mut text = std::fs::read_to_string(&path).unwrap_or_else(|_| fmt.header.to_string());
    let table = parse_table(&text, fmt);
    let keys: Vec<Vec<&str>> = items.iter().map(|(k, _, _)| k.clone()).collect();
    let new: Vec<String> = keys
        .iter()
        .zip(classify(&table, &keys))
        .filter(|(_, h)| *h == Hit::None)
        .map(|(k, _)| format!("{}\tTODO\t", k.join("\t")))
        .collect();
    if new.is_empty() {
        return Ok(0);
    }
    if !text.is_empty() && !text.ends_with('\n') {
        text.push('\n');
    }
    for l in &new {
        text.push_str(l);
        text.push('\n');
    }
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(new.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A temporary tree: `files` written under it (path, contents).
    fn tree(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("slean-global-state-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (p, text) in files {
            let p = dir.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        dir
    }

    fn set(dir: &Path, file: &str, text: &str) {
        let p = dir.join(file);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }

    const LIB: &str = r#"
use std::sync::atomic::AtomicBool;
static FLAG: AtomicBool = AtomicBool::new(false);
pub mod m {
    pub fn f() -> u32 {
        static CACHE: std::sync::Mutex<u32> = std::sync::Mutex::new(0);
        *CACHE.lock().unwrap()
    }
}
thread_local! {
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}
macro_rules! constants {
    ($($n:ident),*) => { $(pub static $n: u8 = 0;)* };
}
constants!(ONE, TWO);
mod sub;
#[cfg(test)]
mod tests {
    static ONLY_IN_TESTS: u8 = 0;
}
"#;

    /// spec 044 FR13: every global is an item, a static in a function, a `thread_local!` entry,
    /// the statics a `macro_rules!` writes and a module file's included, and the gate fails on
    /// each one no line classes; a test-only static is none. Classing them all passes (positive
    /// control): a family through a pattern, the rest one line each; `--write` appends the
    /// unclassified ones as TODO lines, which still fail.
    #[test]
    fn an_unclassified_static_fails_the_gate() {
        let dir = tree(
            "unclassified",
            &[
                ("engines/a/src/lib.rs", LIB),
                (
                    "engines/a/src/sub.rs",
                    "pub static TABLE: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();",
                ),
            ],
        );
        let o = check(&dir).unwrap();
        let unclassified: Vec<&String> = o
            .failures
            .iter()
            .filter(|f| f.starts_with("unclassified: "))
            .collect();
        for key in [
            "a\tcrate\tFLAG\tatomic",
            "a\tm::f\tCACHE\tlock",
            "a\tcrate\tDEPTH\tthread-local",
            "a\tcrate\tONE\tstatic",
            "a\tcrate\tTWO\tstatic",
            "a\tsub\tTABLE\tonce",
        ] {
            assert!(
                unclassified.iter().any(|f| f.contains(key)),
                "{key} in {unclassified:?}"
            );
        }
        assert_eq!(unclassified.len(), 6, "{unclassified:?}");
        assert!(!o.failures.iter().any(|f| f.contains("ONLY_IN_TESTS")));
        // `--write`: each one a TODO line, which the gate refuses.
        assert_eq!(write(&dir).unwrap(), [6, 0, 0]);
        let o = check(&dir).unwrap();
        assert_eq!(o.failures.len(), 6, "{:?}", o.failures);
        assert!(o.failures.iter().all(|f| f.starts_with("TODO: ")));
        // Classed, one through a family pattern: the gate passes.
        let tsv = dir.join(GLOBALS_TSV);
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tFLAG\tatomic\timmutable\tset from the environment at startup\n\
             a\tm::f\tCACHE\tlock\tprocess\ta count of the process's\n\
             a\tcrate\tDEPTH\tthread-local\tthread\tthe depth of this thread's calls\n\
             a\tcrate\t*\tstatic\timmutable\tconstants\n\
             a\tsub\tTABLE\tonce\timmutable\tcache: same result whatever ran before\n",
        );
        // (a thread's own needs a line there too: spec 015 FR90)
        set(
            &dir,
            LEFT_TSV,
            "a\tcrate\tDEPTH\tthread-local\tthread\ta count\n",
        );
        assert!(tsv.exists());
        let o = check(&dir).unwrap();
        assert!(o.failures.is_empty(), "{:?}", o.failures);
        assert!(
            o.summary
                .contains("global-state (spec 044 FR13): 6 globals")
        );
        // A new static fails again.
        set(
            &dir,
            "engines/a/src/sub.rs",
            "pub static TABLE: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();\n\
             pub static mut COUNTER: u64 = 0;",
        );
        let o = check(&dir).unwrap();
        assert_eq!(
            o.failures,
            vec!["unclassified: a\tsub\tCOUNTER\tstatic-mut (engines/a/src/sub.rs:2: u64)"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR13: what a macro writes is found once for each name, though the macros of many files have
    /// one name and invoke themselves: asked again at each level, 40 files took 2,560,000 of them.
    #[test]
    fn macros_of_one_name_that_invoke_themselves_are_read_once() {
        let file = |n: usize| {
            format!(
                "macro_rules! many {{\n    ($($n:ident)*) => {{ $(many!(@one $n);)* }};\n    \
                 (@one $n:ident) => {{ static $n: u8 = {n}; }};\n}}\nmany! {{ A{n} }}\n"
            )
        };
        let files: Vec<(String, String)> = (0..40)
            .map(|n| (format!("engines/a/src/m{n}.rs"), file(n)))
            .collect();
        let of: Vec<(&str, &str)> = files.iter().map(|(p, t)| (&**p, &**t)).collect();
        let dir = tree("one-name", &of);
        set(&dir, GLOBALS_TSV, "a\tm*\tA*\tstatic\timmutable\tnumbers\n");
        let o = check(&dir).unwrap();
        assert!(o.failures.is_empty(), "{:?}", o.failures);
        assert!(
            o.summary
                .contains("global-state (spec 044 FR13): 40 globals"),
            "{}",
            o.summary
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR90: a guard, and a thread-local that is a call's, need a line in left-frames.tsv; and one that
    /// the line says is noted has to be, by a `noted!` or a function of its file that notes, and
    /// something has to call its module's `note`. A test's guard, and a thread-local of another
    /// class, need none.
    #[test]
    fn a_guard_without_a_line_fails_the_gate() {
        let noted = "crate::noted! {\n    pub fn note { depth: cell(DEPTH) }\n}\n\
                     pub fn register() { slean_base::scoped::note_with(crate::note); }\n";
        let rest = "thread_local! {\n    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };\n    \
                    static OTHER: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };\n}\n\
                    pub mod m {\n    pub fn f() {\n        struct Leave;\n        impl Drop for Leave {\n            \
                    fn drop(&mut self) {}\n        }\n    }\n}\n\
                    #[cfg(test)]\nmod tests {\n    struct InTests;\n    impl Drop for InTests {\n        \
                    fn drop(&mut self) {}\n    }\n}\n";
        let dir = tree(
            "left-frames",
            &[("engines/a/src/lib.rs", &format!("{noted}{rest}"))],
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tDEPTH\tthread-local\tthread\ta depth\n\
             a\tcrate\tOTHER\tthread-local\timmutable\ta cache\n",
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 2, "{f:?}");
        for key in ["a\tm::f\tLeave\tdrop", "a\tcrate\tDEPTH\tthread-local"] {
            let what = format!("{LEFT_TSV}: unclassified: {key} (");
            assert!(f.iter().any(|f| f.starts_with(&what)), "{key} in {f:?}");
        }
        assert_eq!(write(&dir).unwrap(), [0, 0, 2]);
        set(
            &dir,
            LEFT_TSV,
            "a\tm::f\tLeave\tdrop\tapart\tno code of a user's\n\
             a\tcrate\tDEPTH\tthread-local\tnoted\tput back\n",
        );
        assert_eq!(check(&dir).unwrap().failures, Vec::<String>::new());
        // (its `note` in no list: complete, and it notes nothing)
        let uncalled = noted.lines().take(3).collect::<Vec<_>>().join("\n");
        set(&dir, "engines/a/src/lib.rs", &format!("{uncalled}\n{rest}"));
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].starts_with("note never called: a\tcrate ("), "{f:?}");
        set(&dir, "engines/a/src/lib.rs", rest);
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].starts_with("not noted: a\tcrate\tDEPTH\t"), "{f:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR3: a thread-local holding Lean objects that the session switch releases needs
    /// no line: a release function slean-lean's `session::reset` calls reads it, or it is an
    /// `IdMemo` and the switch calls `release_thread_memos` (positive control: with those calls
    /// gone from the switch, both fail).
    #[test]
    fn a_thread_local_the_session_switch_releases_needs_no_line() {
        let pack = "thread_local! {\n    static OPEN: std::cell::RefCell<Vec<lean_obj::Obj>> = \
                    std::cell::RefCell::new(Vec::new());\n    static MEMO: \
                    std::cell::RefCell<IdMemo<Expr>> = std::cell::RefCell::new(IdMemo::new());\n}\n\
                    pub fn release_open() {\n    OPEN.with(|o| o.borrow_mut().clear());\n}\n";
        let session = |calls: &str| format!("fn reset() {{\n{calls}}}\n");
        let switch = session(
            "    crate::env::pack::release_open();\n    \
             slean_rt::containers::id_memo::release_thread_memos();\n",
        );
        let dir = tree(
            "tls-switch",
            &[
                ("ports/slean-lean/src/env/pack.rs", pack),
                ("ports/slean-lean/src/session.rs", &switch),
            ],
        );
        set(
            &dir,
            GLOBALS_TSV,
            "slean-lean\tenv::pack\tOPEN\tthread-local\timmutable\tpacks\n\
             slean-lean\tenv::pack\tMEMO\tthread-local\timmutable\ta memo\n",
        );
        assert_eq!(check(&dir).unwrap().failures, Vec::<String>::new());
        set(&dir, "ports/slean-lean/src/session.rs", &session(""));
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 2, "{f:?}");
        assert!(
            f.iter()
                .all(|m| m.starts_with("Lean objects in a thread-local: slean-lean\tenv::pack\t")),
            "{f:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR22, spec 044 FR3: a thread-local classed anything but `thread` whose type holds
    /// a Lean object, directly or through a struct or enum of its file (PERSIST's
    /// `Box<Persist>`), fails the gate unless thread-local-objects.tsv lists it, and
    /// a line there that lists none fails too (positive controls: a thread-local holding no Lean
    /// object passes, and so does the holder classed `thread`).
    #[test]
    fn a_thread_local_holding_lean_objects_past_its_call_fails_unless_listed() {
        let src = "struct Persist {\n    arena: Vec<u8>,\n    env: Option<Inner>,\n}\n\
                   enum Inner {\n    Held(lean_obj::Obj),\n    Empty,\n}\n\
                   thread_local! {\n    static PERSIST: std::cell::RefCell<Vec<Box<Persist>>> = \
                   std::cell::RefCell::new(Vec::new());\n    static DEPTH: std::cell::Cell<u32> = \
                   const { std::cell::Cell::new(0) };\n}\n";
        let dir = tree("tls-objects", &[("engines/a/src/lib.rs", src)]);
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tPERSIST\tthread-local\timmutable\twarm arenas\n\
             a\tcrate\tDEPTH\tthread-local\timmutable\ta depth\n",
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(
            f[0].starts_with("Lean objects in a thread-local: a\tcrate\tPERSIST\tthread-local "),
            "{f:?}"
        );
        assert!(f[0].contains("holds `Persist`"), "{f:?}");
        // Listed, it passes; a line for a thread-local that holds no Lean object is stale.
        set(
            &dir,
            OBJECT_HOLDERS_TSV,
            "# the list\na\tcrate\tPERSIST\tPersist\timmutable\na\tcrate\tDEPTH\tObj\timmutable\n",
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].starts_with("stale: "), "{f:?}");
        assert!(f[0].contains("a\tcrate\tDEPTH"), "{f:?}");
        // A line for an item that is no longer a `thread_local!` at all (moved to a session cache,
        // or gone) does not fail.
        set(
            &dir,
            OBJECT_HOLDERS_TSV,
            "a\tcrate\tPERSIST\tPersist\timmutable\na\tcrate\tGONE\tObj\timmutable\n",
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tPERSIST\tthread-local\timmutable\twarm arenas\n\
             a\tcrate\tDEPTH\tthread-local\timmutable\ta depth\n",
        );
        assert_eq!(check(&dir).unwrap().failures, Vec::<String>::new());
        // Classed `thread` (the call that sets it clears it), it needs no line, and its line is
        // stale.
        set(
            &dir,
            OBJECT_HOLDERS_TSV,
            "a\tcrate\tPERSIST\tPersist\timmutable\n",
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tPERSIST\tthread-local\tthread\tthe call's arenas\n\
             a\tcrate\tDEPTH\tthread-local\timmutable\ta depth\n",
        );
        set(
            &dir,
            LEFT_TSV,
            "a\tcrate\tPERSIST\tthread-local\tapart\tno code of a user's runs then\n",
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(
            f[0].starts_with("stale: ") && f[0].contains("a\tcrate\tPERSIST"),
            "{f:?}"
        );
        set(&dir, OBJECT_HOLDERS_TSV, "");
        assert_eq!(check(&dir).unwrap().failures, Vec::<String>::new());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR22: the gate fails a `thread_local!` entry no line classes, one classed
    /// `session-scoped` (a session's values are a `session_cache!` entry's), one still to class
    /// and a stale line; a `session_cache!` entry needs no line, and counts as session-scoped
    /// (positive control: the session-scoped entry moved to `session_cache!` passes).
    #[test]
    fn a_session_scoped_thread_local_fails_the_gate() {
        let lib = |kept: &str| {
            format!(
                "thread_local! {{\n    static RAW: std::cell::Cell<u32> = const {{ std::cell::Cell::new(0) }};\n}}\n\
                 {kept} {{\n    static KEPT: std::cell::RefCell<Vec<u8>> = std::cell::RefCell::new(Vec::new());\n}}\n\
                 slean_base::session_cache! {{\n    static FRESH: std::cell::RefCell<Vec<u8>> = std::cell::RefCell::new(Vec::new());\n}}\n"
            )
        };
        let dir = tree(
            "thread-locals",
            &[("engines/a/src/lib.rs", &lib("thread_local!"))],
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 2, "{f:?}");
        assert!(
            f[0].starts_with("unclassified: a\tcrate\tKEPT\tthread-local "),
            "{f:?}"
        );
        assert!(
            f[1].starts_with("unclassified: a\tcrate\tRAW\tthread-local "),
            "{f:?}"
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tRAW\tthread-local\timmutable\ta depth, back to 0 after each call\n\
             a\tcrate\tKEPT\tthread-local\tsession-scoped\ta session's bytes\n\
             a\tcrate\tGONE\tthread-local\tTODO\t\n",
        );
        let f = check(&dir).unwrap().failures;
        assert_eq!(f.len(), 2, "{f:?}");
        assert!(
            f[0].ends_with(":3: classes nothing: a\tcrate\tGONE\tthread-local"),
            "{f:?}"
        );
        assert!(f[1].starts_with("session-scoped thread-local: "), "{f:?}");
        assert!(f[1].contains("a\tcrate\tKEPT\tthread-local"), "{f:?}");
        // One still to class.
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tRAW\tthread-local\timmutable\ta depth, back to 0 after each call\n\
             a\tcrate\tKEPT\tthread-local\tTODO\t\n",
        );
        let o = check(&dir).unwrap();
        assert_eq!(o.failures.len(), 1, "{:?}", o.failures);
        assert!(o.failures[0].starts_with("TODO: "), "{:?}", o.failures);
        // Moved to a session cache, its line removed: it passes, the summary counting the two
        // session caches as session-scoped.
        set(
            &dir,
            "engines/a/src/lib.rs",
            &lib("slean_base::session_cache!"),
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tRAW\tthread-local\timmutable\ta depth, back to 0 after each call\n",
        );
        let o = check(&dir).unwrap();
        assert!(o.failures.is_empty(), "{:?}", o.failures);
        assert!(
            o.summary
                .contains("global-state (spec 044 FR13): 3 globals"),
            "{}",
            o.summary
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR22, spec 044 FR13: class `thread` (a thread's own state) classes a
    /// `thread_local!` entry and nothing else: a static's line with it is malformed (positive
    /// control: the thread-local's line passes).
    #[test]
    fn the_thread_class_is_a_thread_locals_only() {
        let dir = tree(
            "thread-class",
            &[(
                "engines/a/src/lib.rs",
                "static FLAG: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);\n\
                 thread_local! {\n    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };\n}\n",
            )],
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tFLAG\tatomic\tthread\ta flag\n\
             a\tcrate\tDEPTH\tthread-local\tthread\tthe depth of this thread's calls\n",
        );
        let o = check(&dir).unwrap();
        assert!(
            o.failures
                .iter()
                .any(|f| f.contains(":1: class thread is a thread_local! entry's")),
            "{:?}",
            o.failures
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tFLAG\tatomic\timmutable\tset once at startup\n\
             a\tcrate\tDEPTH\tthread-local\tthread\tthe depth of this thread's calls\n",
        );
        set(
            &dir,
            LEFT_TSV,
            "a\tcrate\tDEPTH\tthread-local\tapart\tno code of a user's runs then\n",
        );
        assert!(check(&dir).unwrap().failures.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR13: class `process` (shared by every session by design) classes a global and
    /// not a `thread_local!` entry (positive control: the global's line passes).
    #[test]
    fn the_process_class_is_a_globals_only() {
        let dir = tree(
            "process-class",
            &[(
                "engines/a/src/lib.rs",
                "static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n\
                 thread_local! {\n    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };\n}\n",
            )],
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tDEPTH\tthread-local\tprocess\tthe depth of this thread's calls\n\
             a\tcrate\tNEXT\tatomic\tprocess\ta counter that only needs to be unique\n",
        );
        let o = check(&dir).unwrap();
        assert!(
            o.failures
                .iter()
                .any(|f| f.contains(":1: class process is a global's")),
            "{:?}",
            o.failures
        );
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\tDEPTH\tthread-local\tthread\tthe depth of this thread's calls\n\
             a\tcrate\tNEXT\tatomic\tprocess\ta counter that only needs to be unique\n",
        );
        set(
            &dir,
            LEFT_TSV,
            "a\tcrate\tDEPTH\tthread-local\tapart\tno code of a user's runs then\n",
        );
        assert!(check(&dir).unwrap().failures.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR13: an allowlist line that classes nothing (an exact key or a pattern) fails
    /// as stale, and so do a malformed line, an unknown kind or class, a class without a
    /// reason, a duplicate key and two patterns classing one item; an exact line wins over a
    /// pattern (positive control: the valid lines pass).
    #[test]
    fn a_table_of_all_runs_with_one_lock_fails_the_gate() {
        let dir = tree(
            "one-lock",
            &[(
                "engines/a/src/lib.rs",
                "static BY_RUN: Mutex<HashMap<(u64, u32), u8>> = Mutex::new(HashMap::new());\n\
                 static OWN: SessionLocal<Mutex<Vec<u8>>> = SessionLocal::new();\n\
                 static ALL: Mutex<Vec<u8>> = Mutex::new(Vec::new());\n\
                 fn f() { static R: OnceLock<RwLock<FxMap<u64, u8>>> = OnceLock::new(); }",
            )],
        );
        let line = |key: &str, class: &str| format!("a\t{key}\tlock\t{class}\ta reason\n");
        let lines = [
            line("crate\tBY_RUN", "session-scoped"),
            line("crate\tOWN", "session-scoped"),
            line("crate\tALL", "process"),
            line("f\tR", "session-scoped"),
        ];
        set(&dir, GLOBALS_TSV, &lines.concat());
        let failures = check(&dir).unwrap().failures;
        let begins = |f: &String, key: &str| {
            f.starts_with(&format!("one lock for all runs: a\t{key}\tlock ("))
        };
        let is_one = |key: &str| failures.iter().any(|f| begins(f, key));
        assert!(is_one("crate\tBY_RUN") && is_one("f\tR"), "{failures:?}");
        assert_eq!(failures.len(), 2, "{failures:?}");
    }

    #[test]
    fn a_stale_entry_fails_the_gate() {
        let dir = tree(
            "stale",
            &[(
                "engines/a/src/lib.rs",
                "static X: u8 = 0;\nstatic Y: SessionLocal<RwLock<u8>> = SessionLocal::new();",
            )],
        );
        let lines = [
            "a\tcrate\tX\tstatic\timmutable\ta constant",
            "a\tcrate\tY\tlock\tsession-scoped\ta SessionLocal",
            "a\tcrate\t*\t*\timmutable\tthe crate's statics",
        ];
        set(&dir, GLOBALS_TSV, &(lines.join("\n") + "\n"));
        let o = check(&dir).unwrap();
        // The exact lines win over the pattern, which then classes nothing.
        assert_eq!(
            o.failures,
            vec![format!(
                "stale: {GLOBALS_TSV}:3: classes nothing: a\tcrate\t*\t*"
            )]
        );
        set(&dir, GLOBALS_TSV, &(lines[..2].join("\n") + "\n"));
        assert!(check(&dir).unwrap().failures.is_empty());
        let bad = [
            lines[0],
            lines[1],
            "a\tcrate\tGONE\tstatic\timmutable\tremoved since",
            "a\tgone::*\t*\tstatic\timmutable\ta family that went",
            "a\tcrate\tX\tstatic",
            "a\tcrate\tZ\tweird\timmutable\tx",
            "a\tcrate\tY\tlock\tmaybe\tx",
            "a\tcrate\tY\tlock\timmutable\t",
            "a\tcrate\tX\tstatic\timmutable\tagain",
        ];
        set(&dir, GLOBALS_TSV, &(bad.join("\n") + "\n"));
        let f = check(&dir).unwrap().failures;
        let has = |s: &str| f.iter().any(|x| x.contains(s));
        assert!(has(&format!("stale: {GLOBALS_TSV}:3:")), "{f:?}");
        assert!(has(&format!("stale: {GLOBALS_TSV}:4:")), "{f:?}");
        assert!(has(&format!("malformed: {GLOBALS_TSV}:5:")), "{f:?}");
        assert!(
            has(&format!("malformed: {GLOBALS_TSV}:6: unknown kind")),
            "{f:?}"
        );
        assert!(has(&format!("unknown class: {GLOBALS_TSV}:7:")), "{f:?}");
        assert!(has(&format!(
            "malformed: {GLOBALS_TSV}:8: class immutable with no reason"
        )));
        assert!(has(&format!("duplicate: {GLOBALS_TSV}:9:")), "{f:?}");
        // Two patterns classing one item.
        set(
            &dir,
            GLOBALS_TSV,
            "a\tcrate\t*\tstatic\timmutable\tx\na\t*\tX\t*\timmutable\ty\na\tcrate\tY\tlock\timmutable\tz\n",
        );
        let f = check(&dir).unwrap().failures;
        assert!(
            f.iter()
                .any(|x| x.starts_with("ambiguous: a\tcrate\tX\tstatic")),
            "{f:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR14: each operating-system primitive of a routed crate is a use (a call under
    /// `std::env`, `std::fs`, `std::process` or `libc`, through a `use` too; `std::io::stdout`;
    /// `println!`; a glob `use libc::*`; a non-Lean `extern "C"` declaration), and the gate fails
    /// on each one os-surface.tsv does not route; constants, types and Lean's own externs are
    /// none, nor are other crates' uses. Routing them all passes (positive control); a `session`
    /// line must name the session field it reads.
    #[test]
    fn an_unrouted_os_call_fails_the_gate() {
        let rt = r#"
use std::env;
pub fn cwd() -> std::path::PathBuf { std::env::current_dir().unwrap() }
pub fn home() -> Option<String> { env::var("HOME").ok() }
pub fn hello() { println!("hi"); let _ = std::io::Write::flush(&mut std::io::stdout()); }
pub fn pid() -> i32 { unsafe { libc::getpid() } }
pub fn signal() -> i32 { libc::SIGINT }
pub fn errno() { use libc::*; }
pub struct Stream;
impl Stream { pub fn read(&self) -> Vec<u8> { std::fs::read("x").unwrap() } }
unsafe extern "C" {
    fn lean_inc(o: *mut u8);
    fn getenv(name: *const i8) -> *mut i8;
}
"#;
        let dir = tree(
            "os",
            &[
                ("engines/slean-rt-core/src/lib.rs", rt),
                (
                    "engines/other/src/lib.rs",
                    "pub fn f() { println!(\"x\"); }",
                ),
            ],
        );
        let expected = [
            ("cwd", "std::env::current_dir"),
            ("home", "std::env::var"),
            ("hello", "println!"),
            ("hello", "std::io::stdout"),
            ("pid", "libc::getpid"),
            ("errno", "libc::*"),
            ("Stream::read", "std::fs::read"),
            ("-", "extern \"C\" fn getenv"),
        ];
        let file = "engines/slean-rt-core/src/lib.rs";
        let o = check(&dir).unwrap();
        assert_eq!(o.failures.len(), expected.len(), "{:?}", o.failures);
        for (function, path) in expected {
            let key = format!("unclassified: {file}\t{function}\t{path} (");
            assert!(
                o.failures.iter().any(|f| f.starts_with(&key)),
                "{key} in {:?}",
                o.failures
            );
        }
        let routed: String = expected
            .iter()
            .map(|(function, path)| {
                let class = match *path {
                    "std::env::current_dir" => "session\tcwd: the session's directory",
                    "std::env::var" | "extern \"C\" fn getenv" => "session\tenv",
                    "println!" | "std::io::stdout" => "session\tstdout",
                    "libc::*" => "process\terrno constants only",
                    "std::fs::read" => "session\tcwd: a relative path",
                    _ => "process\tthe process's id, the same for every session",
                };
                format!("{file}\t{function}\t{path}\t{class}\n")
            })
            .collect();
        set(&dir, OS_TSV, &routed);
        let o = check(&dir).unwrap();
        assert!(o.failures.is_empty(), "{:?}", o.failures);
        // A session line names the field it reads.
        set(
            &dir,
            OS_TSV,
            &routed.replace("session\tenv", "session\tthe environment"),
        );
        let f = check(&dir).unwrap().failures;
        assert!(
            f.iter()
                .any(|x| x.contains("a session line's note starts with")),
            "{f:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
