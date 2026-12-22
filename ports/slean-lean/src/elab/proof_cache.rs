//! spec 017 FR48 (DEC-8): a machine-local, content-addressed cache of theorem proof terms, off
//! unless asked for (`dir`: `SLEAN_PROOF_CACHE=1`, or `SLEAN_PROOF_CACHE=<dir>`; not with
//! `--no-proof-cache`): a hit gives the proof an earlier elaboration found, and does nothing else
//! that elaboration did (a tactic may read a file or a variable, or write one); `SLEAN_TUNE=proof-cache-max-gb` bounds it, least recently
//! used entries first; a body elaborated in under `SLEAN_TUNE=proof-cache-min-ms` is not stored;
//! `SLEAN_LOG=proof-cache` writes one line per theorem to standard error,
//! `SLEAN_LOG=proof-cache=<file>` appends it to that file: spec 007).
//!
//! A theorem's body is keyed by its instantiated type closed over the telescope it is elaborated
//! under (section variables, then its binders), the syntax of its whole declaration (positions
//! left out), the elaboration scope (options, namespace, open declarations), the imports (each
//! imported module's file by its size and modification time) and the `lean` binary. Under
//! slean-record (a run that saves or loads a snapshot) an entry holds the command's recorded reads
//! with what each saw, which a hit must see the same (an instance or a `@[simp]` lemma the file
//! added since picks another proof); a run that records no command keys its entries by the file's
//! text before the declaration instead. An entry holds
//! the elaborated proof abstracted over that telescope and what its elaboration added that a
//! hit must replay: the reserved names it realized, its auxiliary theorems and its
//! `extraModUses` entries (in the branch's own state and in the `checked` environment, which
//! keeps writes a backtrack undid in the branch). It is written only once the command's linters have run, if the
//! command logged nothing inside the body and its linters nothing inside the declaration.
//!
//! A hit is kernel-checked against the current type on a scratch kernel environment and used
//! only when accepted; anything else elaborates the body as without the cache, so soundness
//! rests on the kernel alone (the declaration is checked again when it is added). Messages and
//! the `.olean` stay those of an uncached build; the body's info trees do not (a hit records
//! only its `BodyInfo` node), which is why the cache is off in the oracle's parity runs.
//!
//! The language server and the REPL only read the cache ([`set_read_only`]): no entry is written
//! there. In the server, a body served from the cache keeps, in its info node, its elaboration
//! as it would have started ([`deferred_body`]); the first request that needs the info trees of
//! that command runs it ([`force_deferred`]), so goals, hovers and definitions inside it are the
//! uncached body's, while opening a file elaborates no proof the cache holds. The requests that
//! cover a whole file (semantic tokens, inlay hints) run none: they read the bodies requests
//! already elaborated ([`forced_so_far`]). A REPL command whose answer reads its info trees
//! (`allTactics`, `rootGoals`, `infotree`) turns the hits off ([`hits_option`]).

use crate::compiler::lcnf::arena::simp::NameKey;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap, KVMapApi};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi, ExprView, Literal, LiteralApi, LiteralView,
};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_base::sync::OnceLock;
use slean_leanobj::fx::FxHashMap;
use std::path::{Path, PathBuf};

static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 017 FR48 (DEC-8), its interactive half: the language server and the REPL read the cache
/// ([`set_read_only`]): a theorem whose entry the kernel accepts is not elaborated, and no entry
/// is written there (their bodies are elaborated with info trees for the editor, and a stored
/// entry is a batch build's).
static READ_ONLY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// This process reads the cache and writes no entry (the language server's file worker, the
/// REPL).
pub fn set_read_only() {
    READ_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Whether this process only reads the cache ([`set_read_only`]).
pub fn read_only() -> bool {
    READ_ONLY.load(std::sync::atomic::Ordering::Relaxed)
}

/// How many hits this thread had in its session ([`hits`]).
const HITS: crate::session::Field<std::cell::Cell<u64>> =
    crate::session::Field(|s| &s.proof_cache.hits);

thread_local! {
    /// How many [`without_hits`] calls are running on this thread.
    static NO_HITS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The proof-term cache's part of this thread's elaboration session
/// ([`crate::session::ElabSession`]).
#[derive(Default)]
pub struct Session {
    pub hits: std::cell::Cell<u64>,
    pre_split: std::cell::Cell<(u128, u128)>,
}

impl Session {
    pub(crate) fn reset(&self) {
        self.hits.set(0);
        self.pre_split.set((0, 0));
    }
}

/// `f` with no hit on this thread: every body it reaches is elaborated (a deferred body's
/// elaboration for the editor, [`force_deferred`]).
pub fn without_hits<R>(f: impl FnOnce() -> R) -> R {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            NO_HITS.with(|c| c.set(c.get() - 1));
        }
    }
    NO_HITS.with(|c| c.set(c.get() + 1));
    let _restore = Restore;
    f()
}

/// How many bodies this thread served from the cache so far: an elaboration that raised it used
/// an entry.
pub fn hits() -> u64 {
    HITS.with(std::cell::Cell::get)
}

/// `--no-proof-cache` (read by the driver before anything elaborates): the cache off for this
/// process.
pub fn disable() {
    DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The cache directory, when the cache is on (spec 017 DEC-8): only when asked for, with
/// `SLEAN_PROOF_CACHE=1` (`on`, `true`) in `$XDG_CACHE_HOME/slean/proofs` (else
/// `~/.cache/slean/proofs`), or with `SLEAN_PROOF_CACHE=<dir>` there; off all the same with
/// `--no-proof-cache`, inside `lake check`, or with a directory this process cannot write. Off,
/// nothing is stored and nothing is served, an entry a module's pack holds included.
pub fn dir() -> Option<&'static Path> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| {
        if DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
            return None;
        }
        // `lake check`'s sandboxed half (`LAKE_CHECK_EXPORT`, under `bwrap --clearenv`, which
        // drops `SLEAN_PROOF_CACHE`): an audit elaborates every proof, and its `.ilean` files
        // are compared with Lean's.
        if std::env::var_os("LAKE_CHECK_EXPORT").is_some() {
            return None;
        }
        let v = std::env::var_os("SLEAN_PROOF_CACHE")?;
        let d = match v.to_string_lossy().trim() {
            "" | "0" | "off" | "false" => return None,
            "1" | "on" | "true" => default_dir()?,
            _ => PathBuf::from(v),
        };
        writable(&d).then_some(d)
    })
    .as_deref()
}

/// slean-config's cache `proofs` (`$XDG_CACHE_HOME/slean/proofs`, else
/// `$HOME/.cache/slean/proofs`: spec 007 FR1).
fn default_dir() -> Option<PathBuf> {
    slean_base::cache_dir("proofs")
}

/// Whether entries can be written in `d` (created if missing): a read-only home or sandbox
/// turns the cache off rather than failing.
fn writable(d: &Path) -> bool {
    if std::fs::create_dir_all(d).is_err() {
        return false;
    }
    let probe = d.join(format!(".probe.{}", std::process::id()));
    let ok = std::fs::write(&probe, b"").is_ok();
    let _ = std::fs::remove_file(&probe);
    ok
}

crate::static_name! {
    ELAB_ASYNC = "Elab.async";
    ELAB_IN_SERVER = "Elab.inServer";
    DOC_VERSO = "doc.verso";
    // `false` turns the cache's hits off where it is set (a REPL command asking for info trees, a
    // deferred body elaborated again for the editor): an internal option, set by slean only.
    PROOF_CACHE_HITS = "slean.proofCacheHits";
    CMDLINE_SNAPSHOTS = "internal.cmdlineSnapshots";
}

/// Where each theorem's outcome is logged (`SLEAN_LOG=proof-cache`: standard error, or
/// `proof-cache=<file>` appended to, so that a build's outputs stay as they are; Lake folds a
/// module's standard error into its log and trace).
fn log_to() -> Option<&'static slean_base::LogTarget> {
    static TO: OnceLock<Option<slean_base::LogTarget>> = OnceLock::new();
    TO.get_or_init(|| slean_base::log("proof-cache")).as_ref()
}

/// Whether to log each theorem's outcome (`SLEAN_LOG=proof-cache`).
fn log_enabled() -> bool {
    log_to().is_some()
}

/// One line where logging goes (each line one append: processes sharing a log file do not
/// interleave within a line).
fn log_line(line: &str) {
    if let Some(t) = log_to() {
        t.write(&format!("{line}\n"));
    }
}

/// One line about the theorem `decl`, when logging is on.
fn log(what: &str, decl: &Name, us: u128) {
    if log_enabled() {
        log_line(&format!("proof-cache {what} {} {us}us", name_string(decl)));
    }
}

/// The text of a name, for messages.
fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// A set of names, compared as Lean compares them (two names can have one text).
type Names = std::collections::HashSet<NameKey>;

fn name_key(n: &Name) -> NameKey {
    NameKey(n.clone())
}

/// The text of an atom, which [`Shape::Atom`] holds as a name of one component.
fn atom_text(n: &Name) -> LString {
    match n.view() {
        NameView::Str { str, .. } => str.clone(),
        _ => LString::new(""),
    }
}

// -------------------------------------------------------------------------------------------------
// The term encoding: records in post-order (children first), each a tag byte then varints; a
// reference is the index of an earlier record. Shared objects are written once.

const T_NAME_ANON: u8 = 0;
const T_NAME_STR: u8 = 1;
const T_NAME_NUM: u8 = 2;
const T_LVL_ZERO: u8 = 3;
const T_LVL_SUCC: u8 = 4;
const T_LVL_MAX: u8 = 5;
const T_LVL_IMAX: u8 = 6;
const T_LVL_PARAM: u8 = 7;
const T_BVAR: u8 = 10;
const T_SORT: u8 = 11;
const T_CONST: u8 = 12;
const T_APP: u8 = 13;
const T_LAM: u8 = 14;
const T_PI: u8 = 15;
const T_LET: u8 = 16;
const T_LIT_NAT: u8 = 17;
const T_LIT_STR: u8 = 18;
const T_MDATA: u8 = 19;
const T_PROJ: u8 = 20;
/// An object the elaboration shared with a term the environment holds (an entry's [`Source`]):
/// the source, the path to the object in it, and the object's hash.
const T_FOREIGN: u8 = 21;

const MAGIC: &[u8] = b"slean-fr6-v7\n";

/// spec 017 FR48: the imports, which a cached body may have read anything of, once a session:
/// each imported module, in the header's order, by its content where the pack holding it records
/// it (Lake's hashes of its part files, `slean_pack::held::contents`: a pack's merge or compaction
/// rewrites its file and keeps them; a module's own pack first, as an import reads it); a pack that
/// records none, or is no longer where it was read, by its path and content id; each other
/// file by its path, size, modification time and inode as this process read it (the cache is the
/// machine's, DEC-8: a build and the language server read the same files). Named by its file, every
/// entry a full `lake build` of Mathlib stored named its imports' packs before the build merged
/// them into its package pack, and no later build hit one (Dec 21). `None` when what a file was isn't
/// known.
fn imports_fp(env: &lean_types::lean::environment::LeanEnvironment) -> Option<u128> {
    static MEMO: lean_obj::session::SessionLocal<crate::sync::Mutex<Option<u128>>> =
        lean_obj::session::SessionLocal::new();
    if let Some(v) = *MEMO.get().lock().unwrap_or_else(|e| e.into_inner()) {
        return Some(v);
    }
    use crate::elab::import::ReadFrom;
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    #[allow(unused_imports)]
    use lean_types::prelude::*;
    use slean_pack::held::{self, Contents};
    let header = crate::env::environment::header(env);
    let regions = header.regions();
    let read = crate::elab::import::module_files(env);
    // Each file once (a pack's modules each have regions named after it): its contents, else what
    // tells it from others.
    let mut seen = rustc_hash::FxHashSet::default();
    let mut content: rustc_hash::FxHashMap<String, Vec<u8>> = rustc_hash::FxHashMap::default();
    let mut packages = Vec::new();
    let mut files = Vec::new();
    for (r, read) in regions.iter().zip(read) {
        let read = read?;
        let path = r.file_path().to_string().as_str().to_owned();
        if !seen.insert((path.clone(), read)) {
            continue;
        }
        let told = match read {
            ReadFrom::Pack(id) => match held::contents(std::path::Path::new(&path), id) {
                Some(Contents::Module { name, hashes }) => {
                    // (two versions of it, its data and its IR read from one each: both)
                    content.entry(name).or_default().extend(hashes);
                    continue;
                }
                Some(Contents::Package(map)) => {
                    packages.push(map);
                    continue;
                }
                None => id.to_vec(),
            },
            ReadFrom::File(id) => [id.size, id.mtime as u64, id.mtime_ns, id.dev, id.ino]
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .collect(),
        };
        files.push((path, told));
    }
    let mut h = blake3::Hasher::new();
    h.update(b"modules\0");
    for n in header.module_names().iter() {
        let name = crate::env::native_slean::dotted(n)?;
        h.update(name.as_bytes());
        h.update(&[0]);
        let hashes = content
            .get(&name)
            .or_else(|| packages.iter().find_map(|m| m.get(&name)));
        match hashes {
            Some(b) => {
                h.update(&[1]);
                h.update(&(b.len() as u64).to_le_bytes());
                h.update(b);
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(b"files\0");
    for (path, told) in files {
        h.update(path.as_bytes());
        h.update(&[0]);
        h.update(&told);
    }
    let v = u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().ok()?);
    *MEMO.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(v);
    Some(v)
}

/// spec 017 FR48: this `lean` binary, by its size and modification time: its tactics make the
/// proofs it caches.
fn binary_fp() -> u128 {
    static FP: OnceLock<u128> = OnceLock::new();
    *FP.get_or_init(|| {
        let Some(md) = std::env::current_exe()
            .ok()
            .and_then(|p| std::fs::metadata(p).ok())
        else {
            return 0;
        };
        let t = md
            .modified()
            .ok()
            .and_then(|m| m.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos());
        let mut b = md.len().to_le_bytes().to_vec();
        b.extend_from_slice(&t.to_le_bytes());
        u128::from_le_bytes(
            blake3::hash(&b).as_bytes()[..16]
                .try_into()
                .unwrap_or([0; 16]),
        )
    })
}

/// spec 017 FR48: whether an entry may depend on a read of this kind. The scope and the
/// declaration's text are in the key (options, source, positions); a fresh-name base and the
/// type class cache decide no proof (a hit is kernel-checked against the current type); the
/// extensions and the file's constants are validated by their fingerprints
/// ([`slean_record::current_fp`]); anything else (a file, the process environment, a set of
/// constants, an index) keeps the body out of the cache.
fn read_kept(r: &slean_record::Read) -> Option<bool> {
    use slean_record::Read;
    match r {
        Read::Option { .. }
        | Read::Source
        | Read::Position
        | Read::FreshIdBase
        | Read::TcCache { .. } => Some(false),
        Read::Ext { .. } | Read::ExtKey { .. } | Read::Const { .. } => Some(true),
        _ => None,
    }
}

/// The reads an entry depends on ([`read_kept`]), encoded: their count, then each read's key and
/// fingerprint. `Err` with the first read of a kind no entry may depend on.
fn encode_reads(reads: &[(slean_record::Read, slean_record::Fp)]) -> Result<Vec<u8>, String> {
    let kept: Vec<&(slean_record::Read, slean_record::Fp)> = reads
        .iter()
        .filter_map(|x| match read_kept(&x.0) {
            Some(true) => Some(Ok(x)),
            Some(false) => None,
            None => Some(Err(format!("{:?}", x.0))),
        })
        .collect::<Result<_, _>>()?;
    let mut out = Vec::with_capacity(8 + kept.len() * 50);
    out.extend_from_slice(&(kept.len() as u64).to_le_bytes());
    for (r, fp) in kept {
        r.key_bytes(&mut out);
        out.extend_from_slice(&fp.to_le_bytes());
    }
    Ok(out)
}

fn decode_reads(mut b: &[u8]) -> Option<Vec<(slean_record::Read, slean_record::Fp)>> {
    let (n, rest) = b.split_at_checked(8)?;
    let n = u64::from_le_bytes(n.try_into().ok()?);
    b = rest;
    let mut out = Vec::with_capacity(n.min(1 << 20) as usize);
    for _ in 0..n {
        let r = slean_record::Read::from_key_bytes(&mut b)?;
        let (fp, rest) = b.split_at_checked(16)?;
        b = rest;
        out.push((r, u128::from_le_bytes(fp.try_into().ok()?)));
    }
    b.is_empty().then_some(out)
}
const T_TRAILER: u8 = 0xff;

/// What the encoding does not represent: free variables, metavariables, metadata holding
/// syntax.
#[derive(Debug)]
struct Unsupported;

struct Enc {
    out: Vec<u8>,
    ids: FxHashMap<usize, u32>,
    // Every encoded object stays alive until the encoding ends: an address is a key only while
    // its object lives.
    keep: Vec<Obj>,
    next: u32,
    // The objects written as references into an entry's sources (`foreign_map`), by address.
    foreign: FxHashMap<usize, (u32, Vec<u8>)>,
}

impl Enc {
    fn new() -> Enc {
        Enc {
            out: Vec::new(),
            ids: FxHashMap::default(),
            keep: Vec::new(),
            next: 0,
            foreign: FxHashMap::default(),
        }
    }
    fn var(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.out.push((v as u8) | 0x80);
            v >>= 7;
        }
        self.out.push(v as u8);
    }
    fn bytes(&mut self, b: &[u8]) {
        self.var(b.len() as u64);
        self.out.extend_from_slice(b);
    }
    fn seen(&self, o: &Obj) -> Option<u32> {
        self.ids.get(&o.addr()).copied()
    }
    fn done(&mut self, o: &Obj) -> u32 {
        let id = self.next;
        self.next += 1;
        self.ids.insert(o.addr(), id);
        self.keep.push(o.clone());
        id
    }
    fn nat(&mut self, n: &Nat) {
        match n.to_u64() {
            Some(v) => {
                self.var(0);
                self.var(v);
            }
            None => {
                let limbs = n.limbs().unwrap_or(&[]).to_vec();
                self.var(1);
                self.var(limbs.len() as u64);
                for l in limbs {
                    self.var(l);
                }
            }
        }
    }
    fn name(&mut self, n: &Name) -> u32 {
        if let Some(i) = self.seen(n.obj()) {
            return i;
        }
        match n.view() {
            NameView::Str { pre, str } => {
                let p = self.name(pre);
                self.out.push(T_NAME_STR);
                self.var(p as u64);
                self.bytes(str.as_str().as_bytes());
            }
            NameView::Num { pre, i } => {
                let p = self.name(pre);
                self.out.push(T_NAME_NUM);
                self.var(p as u64);
                self.nat(i);
            }
            _ => self.out.push(T_NAME_ANON),
        }
        self.done(n.obj())
    }
    fn level(&mut self, l: &Level) -> Result<u32, Unsupported> {
        if let Some(i) = self.seen(l.obj()) {
            return Ok(i);
        }
        match l.view() {
            LevelView::Zero => self.out.push(T_LVL_ZERO),
            LevelView::Succ { a0 } => {
                let a = self.level(a0)?;
                self.out.push(T_LVL_SUCC);
                self.var(a as u64);
            }
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                let tag = if matches!(l.view(), LevelView::Max { .. }) {
                    T_LVL_MAX
                } else {
                    T_LVL_IMAX
                };
                let (a, b) = (self.level(a0)?, self.level(a1)?);
                self.out.push(tag);
                self.var(a as u64);
                self.var(b as u64);
            }
            LevelView::Param { a0 } => {
                let n = self.name(a0);
                self.out.push(T_LVL_PARAM);
                self.var(n as u64);
            }
            _ => return Err(Unsupported),
        }
        Ok(self.done(l.obj()))
    }
    fn data_value(&mut self, v: &DataValue) -> Result<(), Unsupported> {
        match v.view() {
            DataValueView::OfString { v } => {
                self.var(0);
                self.bytes(v.as_str().as_bytes());
            }
            DataValueView::OfBool { v } => {
                self.var(1);
                self.var(v as u64);
            }
            DataValueView::OfName { v } => {
                let n = self.name(v);
                self.var(2);
                self.var(n as u64);
            }
            DataValueView::OfNat { v } => {
                self.var(3);
                self.nat(v);
            }
            DataValueView::OfInt { v } => match v.to_i64() {
                Some(i) => {
                    self.var(4);
                    self.var(i as u64);
                }
                None => return Err(Unsupported),
            },
            _ => return Err(Unsupported),
        }
        Ok(())
    }
    /// Writes the records of `root` and the objects it holds (iteratively: proof terms nest
    /// deeply).
    fn expr(&mut self, root: &Expr) -> Result<u32, Unsupported> {
        let mut stack: Vec<(Expr, bool)> = vec![(root.clone(), false)];
        while let Some((e, expanded)) = stack.pop() {
            if self.seen(e.obj()).is_some() {
                continue;
            }
            if !expanded && let Some((src, path)) = self.foreign.get(&e.obj().addr()).cloned() {
                self.out.push(T_FOREIGN);
                self.var(src as u64);
                self.bytes(&path);
                self.var(lean_types::expr_data::ExprDataApi::hash(&e));
                self.done(e.obj());
                continue;
            }
            if !expanded {
                stack.push((e.clone(), true));
                let push = |c: &Expr, stack: &mut Vec<(Expr, bool)>| {
                    if self.seen(c.obj()).is_none() {
                        stack.push((c.clone(), false));
                    }
                };
                match e.view() {
                    ExprView::App { r#fn, arg } => {
                        push(arg, &mut stack);
                        push(r#fn, &mut stack);
                    }
                    ExprView::Lam {
                        binder_type, body, ..
                    }
                    | ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        push(body, &mut stack);
                        push(binder_type, &mut stack);
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        push(body, &mut stack);
                        push(value, &mut stack);
                        push(r#type, &mut stack);
                    }
                    ExprView::Mdata { expr, .. } => push(expr, &mut stack),
                    ExprView::Proj { r#struct, .. } => push(r#struct, &mut stack),
                    ExprView::Fvar { .. } | ExprView::Mvar { .. } => return Err(Unsupported),
                    _ => {}
                }
                continue;
            }
            let id = |enc: &Enc, c: &Expr| enc.seen(c.obj()).expect("a child is written first");
            match e.view() {
                ExprView::Bvar { de_bruijn_index } => {
                    self.out.push(T_BVAR);
                    self.nat(de_bruijn_index);
                }
                ExprView::Sort { u } => {
                    let l = self.level(u)?;
                    self.out.push(T_SORT);
                    self.var(l as u64);
                }
                ExprView::Const { decl_name, us } => {
                    let n = self.name(decl_name);
                    let mut ls = Vec::new();
                    for u in us.iter() {
                        ls.push(self.level(u)?);
                    }
                    self.out.push(T_CONST);
                    self.var(n as u64);
                    self.var(ls.len() as u64);
                    for l in ls {
                        self.var(l as u64);
                    }
                }
                ExprView::App { r#fn, arg } => {
                    let (f, a) = (id(self, r#fn), id(self, arg));
                    self.out.push(T_APP);
                    self.var(f as u64);
                    self.var(a as u64);
                }
                ExprView::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                }
                | ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let tag = if matches!(e.view(), ExprView::Lam { .. }) {
                        T_LAM
                    } else {
                        T_PI
                    };
                    let n = self.name(binder_name);
                    let (t, b) = (id(self, binder_type), id(self, body));
                    self.out.push(tag);
                    self.var(n as u64);
                    self.var(t as u64);
                    self.var(b as u64);
                    self.var(binder_info as u8 as u64);
                }
                ExprView::LetE {
                    decl_name,
                    r#type,
                    value,
                    body,
                    nondep,
                } => {
                    let n = self.name(decl_name);
                    let (t, v, b) = (id(self, r#type), id(self, value), id(self, body));
                    self.out.push(T_LET);
                    self.var(n as u64);
                    self.var(t as u64);
                    self.var(v as u64);
                    self.var(b as u64);
                    self.var(nondep as u64);
                }
                ExprView::Lit { a0 } => match a0.view() {
                    LiteralView::NatVal { val } => {
                        self.out.push(T_LIT_NAT);
                        self.nat(val);
                    }
                    LiteralView::StrVal { val } => {
                        self.out.push(T_LIT_STR);
                        self.bytes(val.as_str().as_bytes());
                    }
                    _ => return Err(Unsupported),
                },
                ExprView::Mdata { data_0, expr } => {
                    let entries: Vec<Prod<Name, DataValue>> =
                        data_0.entries().iter().cloned().collect();
                    let mut keys = Vec::new();
                    for kv in &entries {
                        keys.push(self.name(kv.fst()));
                    }
                    let x = id(self, expr);
                    self.out.push(T_MDATA);
                    self.var(x as u64);
                    self.var(entries.len() as u64);
                    for (kv, k) in entries.iter().zip(keys) {
                        self.var(k as u64);
                        self.data_value(kv.snd())?;
                    }
                }
                ExprView::Proj {
                    type_name,
                    idx,
                    r#struct,
                } => {
                    let n = self.name(type_name);
                    let s = id(self, r#struct);
                    self.out.push(T_PROJ);
                    self.var(n as u64);
                    self.nat(idx);
                    self.var(s as u64);
                }
                _ => return Err(Unsupported),
            }
            self.done(e.obj());
        }
        Ok(self.seen(root.obj()).expect("the root is written"))
    }
}

struct Dec<'a> {
    b: &'a [u8],
    at: usize,
    objs: Vec<Obj>,
    // The `T_FOREIGN` records read so far (source, path, hash); each stands as a placeholder.
    foreign: Vec<Foreign>,
}

impl Dec<'_> {
    fn byte(&mut self) -> Option<u8> {
        let v = *self.b.get(self.at)?;
        self.at += 1;
        Some(v)
    }
    fn var(&mut self) -> Option<u64> {
        let mut v = 0u64;
        let mut shift = 0;
        loop {
            let b = self.byte()?;
            v |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                return Some(v);
            }
            shift += 7;
            if shift > 63 {
                return None;
            }
        }
    }
    fn bytes(&mut self) -> Option<&[u8]> {
        let n = self.var()? as usize;
        let s = self.b.get(self.at..self.at + n)?;
        self.at += n;
        Some(s)
    }
    fn string(&mut self) -> Option<LString> {
        let s = std::str::from_utf8(self.bytes()?).ok()?;
        Some(LString::new(s))
    }
    fn nat(&mut self) -> Option<Nat> {
        match self.var()? {
            0 => Some(Nat::from_u64(self.var()?)),
            1 => {
                let n = self.var()? as usize;
                let mut limbs = Vec::with_capacity(n);
                for _ in 0..n {
                    limbs.push(self.var()?);
                }
                Some(Nat::from_limbs(&limbs))
            }
            _ => None,
        }
    }
    fn obj(&mut self) -> Option<Obj> {
        let i = self.var()? as usize;
        self.objs.get(i).cloned()
    }
    fn name(&mut self) -> Option<Name> {
        self.obj().map(Name::from_obj)
    }
    fn level(&mut self) -> Option<Level> {
        self.obj().map(Level::from_obj)
    }
    fn expr(&mut self) -> Option<Expr> {
        self.obj().map(Expr::from_obj)
    }
    fn binder_info(&mut self) -> Option<BinderInfo> {
        Some(match self.var()? {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => return None,
        })
    }
    fn record(&mut self) -> Option<Obj> {
        Some(match self.byte()? {
            T_NAME_ANON => Name::anonymous().into_obj(),
            T_NAME_STR => {
                let p = self.name()?;
                Name::str(p, self.string()?).into_obj()
            }
            T_NAME_NUM => {
                let p = self.name()?;
                Name::num(p, self.nat()?).into_obj()
            }
            T_LVL_ZERO => Level::zero().into_obj(),
            T_LVL_SUCC => Level::succ(self.level()?).into_obj(),
            T_LVL_MAX => {
                let a = self.level()?;
                Level::max(a, self.level()?).into_obj()
            }
            T_LVL_IMAX => {
                let a = self.level()?;
                Level::imax(a, self.level()?).into_obj()
            }
            T_LVL_PARAM => Level::param(self.name()?).into_obj(),
            T_BVAR => Expr::bvar(self.nat()?).into_obj(),
            T_SORT => Expr::sort(self.level()?).into_obj(),
            T_CONST => {
                let n = self.name()?;
                let k = self.var()? as usize;
                let mut us = Vec::with_capacity(k);
                for _ in 0..k {
                    us.push(self.level()?);
                }
                Expr::r#const(n, List::from_vec(us)).into_obj()
            }
            T_APP => {
                let f = self.expr()?;
                Expr::app(f, self.expr()?).into_obj()
            }
            t @ (T_LAM | T_PI) => {
                let n = self.name()?;
                let ty = self.expr()?;
                let b = self.expr()?;
                let bi = self.binder_info()?;
                if t == T_LAM {
                    Expr::lam(n, ty, b, bi).into_obj()
                } else {
                    Expr::forall_e(n, ty, b, bi).into_obj()
                }
            }
            T_LET => {
                let n = self.name()?;
                let ty = self.expr()?;
                let v = self.expr()?;
                let b = self.expr()?;
                let nondep = self.var()? != 0;
                Expr::let_e(n, ty, v, b, nondep).into_obj()
            }
            T_LIT_NAT => Expr::lit(Literal::nat_val(self.nat()?)).into_obj(),
            T_LIT_STR => Expr::lit(Literal::str_val(self.string()?)).into_obj(),
            T_MDATA => {
                let x = self.expr()?;
                let k = self.var()? as usize;
                let mut entries = Vec::with_capacity(k);
                for _ in 0..k {
                    let key = self.name()?;
                    let v = match self.var()? {
                        0 => DataValue::of_string(self.string()?),
                        1 => DataValue::of_bool(self.var()? != 0),
                        2 => DataValue::of_name(self.name()?),
                        3 => DataValue::of_nat(self.nat()?),
                        4 => DataValue::of_int(lean_obj::Int::from_i64(self.var()? as i64)),
                        _ => return None,
                    };
                    entries.push(Prod::new(key, v));
                }
                Expr::mdata(KVMap::mk(List::from_vec(entries)), x).into_obj()
            }
            T_PROJ => {
                let n = self.name()?;
                let i = self.nat()?;
                Expr::proj(n, i, self.expr()?).into_obj()
            }
            T_FOREIGN => {
                let source = u32::try_from(self.var()?).ok()?;
                let path = self.bytes()?.to_vec();
                let hash = self.var()?;
                let k = self.foreign.len();
                self.foreign.push(Foreign { source, path, hash });
                placeholder(k).into_obj()
            }
            _ => return None,
        })
    }
}

/// A `T_FOREIGN` record: the object at `path` in the entry's source `source`, whose hash is
/// `hash`.
struct Foreign {
    source: u32,
    path: Vec<u8>,
    hash: u64,
}

/// The metavariable standing for the `k`-th foreign object of a decoded entry until its source is
/// at hand ([`Probe::hit`]): stored bodies hold no metavariable.
fn placeholder(k: usize) -> Expr {
    use lean_types::lean::expr::MVarIdApi as _;
    Expr::mvar(lean_types::lean::expr::MVarId::mk(Name::num(
        Name::str(Name::anonymous(), LString::new("_sleanForeign")),
        Nat::from_u64(k as u64),
    )))
}

/// The index of a placeholder (`placeholder`).
fn placeholder_index(e: &Expr) -> Option<usize> {
    use lean_types::lean::expr::MVarIdApi as _;
    let ExprView::Mvar { mvar_id } = e.view() else {
        return None;
    };
    let NameView::Num { pre, i } = mvar_id.name().view() else {
        return None;
    };
    let NameView::Str { str, .. } = pre.view() else {
        return None;
    };
    if str.as_str() != "_sleanForeign" {
        return None;
    }
    usize::try_from(i.to_u64()?).ok()
}

// -------------------------------------------------------------------------------------------------
// Foreign objects (spec 017 DEC-8). The elaboration of a proof shares objects with terms the
// environment holds: the theorem's own type (a hypothesis's type the proof restates), a constant
// it unfolds (its value) or rewrites with (its type, an equation lemma's right side). A module's
// file writes a shared object once, so a cached proof decoded into fresh objects wrote some
// subterms twice: the same constants and values, other bytes (cedar's `Int64`: 464 more). An
// entry therefore names each object the stored proof shared with such a term by where it lies,
// and a hit takes that object from the term the current elaboration holds.

/// A term an entry's foreign objects lie in.
#[derive(Clone)]
enum Source {
    /// The header's type (`Probe::header_ty`).
    Header,
    /// A constant's type.
    Type(Name),
    /// A definition's value.
    Value(Name),
}

/// The children of `e` with the step leading to each (`foreign_map`'s paths).
fn children_of(e: &Expr) -> Vec<(u8, Expr)> {
    match e.view() {
        ExprView::App { r#fn, arg } => vec![(0, r#fn.clone()), (1, arg.clone())],
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => vec![(2, binder_type.clone()), (3, body.clone())],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => vec![(4, r#type.clone()), (5, value.clone()), (6, body.clone())],
        ExprView::Mdata { expr, .. } => vec![(7, expr.clone())],
        ExprView::Proj { r#struct, .. } => vec![(8, r#struct.clone())],
        _ => Vec::new(),
    }
}

/// The object at `path` in `root`.
fn at_path(root: &Expr, path: &[u8]) -> Option<Expr> {
    let mut e = root.clone();
    for step in path {
        let next = children_of(&e)
            .into_iter()
            .find(|(s, _)| s == step)
            .map(|(_, c)| c)?;
        e = next;
    }
    Some(e)
}

/// The objects of `roots` that `terms` hold, by address, with the first root holding each and its
/// path there (breadth first: the shortest): any object of the header's type without a free
/// variable (the first root: an auxiliary theorem's type restates the theorem's statement with
/// its very objects, bound variables included), and the closed ones (no loose bound variable) of
/// the others. A path is made only for an object `terms` hold (each node keeps its parent).
fn foreign_map(roots: &[Expr], terms: &[&Expr]) -> FxHashMap<usize, (u32, Vec<u8>)> {
    use lean_types::expr_data::ExprDataApi as _;
    // The objects the entry holds.
    let mut wanted: FxHashMap<usize, ()> = FxHashMap::default();
    let mut keep: Vec<Expr> = Vec::new();
    let mut stack: Vec<Expr> = terms.iter().map(|t| (*t).clone()).collect();
    while let Some(e) = stack.pop() {
        if wanted.insert(e.obj().addr(), ()).is_some() {
            continue;
        }
        for (_, c) in children_of(&e) {
            stack.push(c);
        }
        keep.push(e);
    }
    let mut map: FxHashMap<usize, (u32, Vec<u8>)> = FxHashMap::default();
    let mut visited: FxHashMap<usize, ()> = FxHashMap::default();
    // Each queued node: its parent's index in `nodes` (`u32::MAX` for a root) and the step to it.
    let mut nodes: Vec<(u32, u8)> = Vec::new();
    for (i, r) in roots.iter().enumerate() {
        let mut queue = std::collections::VecDeque::new();
        nodes.push((u32::MAX, 0));
        queue.push_back((r.clone(), (nodes.len() - 1) as u32));
        while let Some((e, at)) = queue.pop_front() {
            if visited.insert(e.obj().addr(), ()).is_some() {
                continue;
            }
            let admissible = if i == 0 {
                !e.has_fvar()
            } else {
                e.loose_bvar_range() == 0
            };
            if admissible && wanted.contains_key(&e.obj().addr()) {
                let mut path = Vec::new();
                let mut k = at;
                while nodes[k as usize].0 != u32::MAX {
                    path.push(nodes[k as usize].1);
                    k = nodes[k as usize].0;
                }
                path.reverse();
                map.insert(e.obj().addr(), (i as u32, path));
            }
            for (step, c) in children_of(&e) {
                nodes.push((at, step));
                queue.push_back((c, (nodes.len() - 1) as u32));
            }
        }
    }
    drop(keep);
    map
}

/// The terms a proof stored now may share objects with: the header's type `header_ty`, then the
/// type of each constant it or `terms` name (a definition's value too: a proof that
/// unfolds a definition its statement names holds its value's objects without naming it) that
/// the environment holds on this branch, but for the entry's own auxiliary theorems (`own`).
fn entry_sources(
    env: &lean_types::lean::environment::LeanEnvironment,
    header_ty: &Expr,
    terms: &[&Expr],
    own: &Names,
) -> (Vec<Source>, Vec<Expr>) {
    let mut sources = vec![Source::Header];
    let mut roots = vec![header_ty.clone()];
    let mut names = Vec::new();
    let mut seen = Names::default();
    constants_of(header_ty, &mut names, &mut seen);
    for t in terms {
        constants_of(t, &mut names, &mut seen);
    }
    for n in names {
        if own.contains(&name_key(&n)) {
            continue;
        }
        if let Some((ty, val)) = source_terms(env, &n) {
            sources.push(Source::Type(n.clone()));
            roots.push(ty);
            if let Some(v) = val {
                sources.push(Source::Value(n));
                roots.push(v);
            }
        }
    }
    (sources, roots)
}

/// The type of the constant `n` on this branch, and its value when it is a definition (without
/// waiting: a theorem of this file gives its statement).
fn source_terms(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<(Expr, Option<Expr>)> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, DefinitionValApi as _,
    };
    use lean_types::lean::environment::{
        AsyncConstApi as _, AsyncConstantInfoApi as _, ConstantKind,
    };
    let ac = crate::env::environment::find_async_const_q(env.clone(), n.clone(), true);
    if let Some(ac) = ac.get() {
        let info = ac.const_info();
        if matches!(info.kind(), ConstantKind::Thm | ConstantKind::Axiom) {
            return Some((info.sig().get().r#type().clone(), None));
        }
    }
    let info = crate::env::environment::find_q(env.clone(), n.clone(), true);
    let info = info.get()?;
    let val = match info.view() {
        ConstantInfoView::DefnInfo { val } => Some(val.value().clone()),
        _ => None,
    };
    Some((crate::data::vocab::declaration::ci_type(info), val))
}

/// The objects an entry's foreign records name, from the current environment and the probe's
/// closed type; `None` when a source is missing or its object differs (another hash).
fn resolve_foreign(
    core: &mut lean_types::monad::CoreM<'_>,
    entry: &Entry,
    header_ty: &Expr,
    uncaught: &mut Option<Exception>,
) -> Option<Vec<Expr>> {
    use crate::core::rt::CoreOps as _;
    use lean_types::expr_data::ExprDataApi as _;
    let mut roots: Vec<Option<Expr>> = vec![None; entry.sources.len()];
    let mut out = Vec::with_capacity(entry.foreign.len());
    for f in &entry.foreign {
        let i = f.source as usize;
        if roots.get(i)?.is_none() {
            let root = match entry.sources.get(i)? {
                Source::Header => header_ty.clone(),
                Source::Type(n) | Source::Value(n) => {
                    // A reserved name not on this branch is brought into scope, as the
                    // missing-constants check does.
                    if !crate::env::environment::contains(core.env(), n.clone(), true)
                        && crate::env::resolve_name::is_reserved_name(core.env(), n.clone())
                    {
                        // A failure leaves the source missing, below.
                        or_miss(core, uncaught, |core| {
                            crate::meta::reserved_name_action::execute_reserved_name_action(
                                core,
                                n.clone(),
                            )
                        });
                        if uncaught.is_some() {
                            return None;
                        }
                    }
                    let (ty, val) = source_terms(&core.env(), n)?;
                    match entry.sources.get(i)? {
                        Source::Value(_) => val?,
                        _ => ty,
                    }
                }
            };
            roots[i] = Some(root);
        }
        let o = at_path(roots[i].as_ref()?, &f.path)?;
        let header = matches!(entry.sources.get(i)?, Source::Header);
        if (!header && o.loose_bvar_range() != 0)
            || lean_types::expr_data::ExprDataApi::hash(&o) != f.hash
        {
            return None;
        }
        out.push(o);
    }
    Some(out)
}

/// `e` with each placeholder replaced by its foreign object (`objs`); the nodes above one are
/// made anew, the rest kept.
fn fill_foreign(e: &Expr, objs: &[Expr]) -> Option<Expr> {
    use lean_types::expr_data::ExprDataApi as _;
    if !e.has_expr_mvar() {
        return Some(e.clone());
    }
    let mut done: FxHashMap<usize, Expr> = FxHashMap::default();
    let mut keep: Vec<Expr> = Vec::new();
    let mut stack: Vec<(Expr, bool)> = vec![(e.clone(), false)];
    while let Some((x, expanded)) = stack.pop() {
        let addr = x.obj().addr();
        if done.contains_key(&addr) {
            continue;
        }
        if !x.has_expr_mvar() {
            keep.push(x.clone());
            done.insert(addr, x);
            continue;
        }
        if let Some(k) = placeholder_index(&x) {
            keep.push(x.clone());
            done.insert(addr, objs.get(k)?.clone());
            continue;
        }
        if !expanded {
            stack.push((x.clone(), true));
            for (_, c) in children_of(&x) {
                stack.push((c, false));
            }
            continue;
        }
        let get = |c: &Expr| done.get(&c.obj().addr()).cloned();
        let y = match x.view() {
            ExprView::App { r#fn, arg } => Expr::app(get(r#fn)?, get(arg)?),
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Expr::lam(
                binder_name.clone(),
                get(binder_type)?,
                get(body)?,
                binder_info,
            ),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Expr::forall_e(
                binder_name.clone(),
                get(binder_type)?,
                get(body)?,
                binder_info,
            ),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => Expr::let_e(
                decl_name.clone(),
                get(r#type)?,
                get(value)?,
                get(body)?,
                nondep,
            ),
            ExprView::Mdata { data_0, expr } => Expr::mdata(data_0.clone(), get(expr)?),
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => Expr::proj(type_name.clone(), idx.clone(), get(r#struct)?),
            _ => return None,
        };
        keep.push(x.clone());
        done.insert(addr, y);
    }
    let out = done.get(&e.obj().addr()).cloned()?;
    (!out.has_expr_mvar()).then_some(out)
}

/// A declaration the proof's elaboration added that the proof names: an auxiliary theorem
/// (`mkAuxTheorem`'s `_proof_i`, `abel`'s `_abel_i`, ...) or a reserved name it realized (an
/// equation lemma).
enum Aux {
    Thm {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
        val: Expr,
        /// What else its elaboration recorded about it ([`ThmSide`]).
        side: u32,
    },
    Realize(Name),
    /// An `extraModUses` entry the elaboration recorded (module, exported, meta).
    ModUse(Name, bool, bool),
}

/// A cache entry: the auxiliary declarations (dependencies first), the proof body, and the
/// body's references (`encode_refs`; empty until the entry is written).
struct Entry {
    aux: Vec<Aux>,
    body: Expr,
    refs: Vec<u8>,
    /// The `extraModUses` entries the elaboration added to the `checked` environment (oldest
    /// first): what the module's `.olean` takes. It keeps a write a later backtrack undid in the
    /// branch's own state, so it can hold more than the `Aux::ModUse` list (the branch's own).
    checked_uses: Vec<(Name, bool, bool)>,
    /// The terms the foreign records point into (`entry_sources`).
    sources: Vec<Source>,
    /// The foreign records of a decoded entry, in placeholder order.
    foreign: Vec<Foreign>,
    /// spec 017 FR48: what the elaboration depended on ([`read_kept`]), with the fingerprint
    /// each read saw: a hit needs each to see the same now.
    reads: Vec<(slean_record::Read, slean_record::Fp)>,
}

/// `entry`'s encoding: the records, then the trailer naming the auxiliary declarations' parts,
/// the body and the sources. An object `foreign` holds (by address) is written as a reference
/// into the source and path it names.
fn encode_entry(
    entry: &Entry,
    foreign: FxHashMap<usize, (u32, Vec<u8>)>,
) -> Result<Vec<u8>, Unsupported> {
    let mut enc = Enc::new();
    enc.foreign = foreign;
    let mut parts: Vec<(u8, Vec<u32>)> = Vec::new();
    for a in &entry.aux {
        match a {
            Aux::Thm {
                name,
                lparams,
                ty,
                val,
                side,
            } => {
                let mut ids = vec![enc.name(name)];
                ids.push(lparams.len() as u32);
                for l in lparams {
                    ids.push(enc.name(l));
                }
                ids.push(enc.expr(ty)?);
                ids.push(enc.expr(val)?);
                ids.push(*side);
                parts.push((0, ids));
            }
            Aux::Realize(n) => parts.push((1, vec![enc.name(n)])),
            Aux::ModUse(n, exported, meta) => parts.push((
                2,
                vec![enc.name(n), (*exported as u32) | ((*meta as u32) << 1)],
            )),
        }
    }
    let body = enc.expr(&entry.body)?;
    let sources: Vec<(u64, u32)> = entry
        .sources
        .iter()
        .map(|s| match s {
            Source::Header => (0, 0),
            Source::Type(n) => (1, enc.name(n)),
            Source::Value(n) => (2, enc.name(n)),
        })
        .collect();
    enc.out.push(T_TRAILER);
    enc.var(parts.len() as u64);
    for (kind, ids) in parts {
        enc.var(kind as u64);
        enc.var(ids.len() as u64);
        for i in ids {
            enc.var(i as u64);
        }
    }
    enc.var(body as u64);
    enc.var(sources.len() as u64);
    for (kind, n) in sources {
        enc.var(kind);
        enc.var(n as u64);
    }
    Ok(enc.out)
}

/// The entry `bytes` encodes.
fn decode_entry(bytes: &[u8]) -> Option<Entry> {
    let mut d = Dec {
        b: bytes,
        at: 0,
        objs: Vec::new(),
        foreign: Vec::new(),
    };
    while *bytes.get(d.at)? != T_TRAILER {
        let o = d.record()?;
        d.objs.push(o);
    }
    d.at += 1;
    let n = d.var()? as usize;
    let mut aux = Vec::with_capacity(n);
    for _ in 0..n {
        let kind = d.var()?;
        let k = d.var()? as usize;
        let mut ids = Vec::with_capacity(k);
        for _ in 0..k {
            ids.push(d.var()? as usize);
        }
        let get = |i: usize| d.objs.get(*ids.get(i)?).cloned();
        match kind {
            0 => {
                let name = Name::from_obj(get(0)?);
                let nl = *ids.get(1)?;
                let mut lparams = Vec::with_capacity(nl);
                for j in 0..nl {
                    lparams.push(Name::from_obj(get(2 + j)?));
                }
                let ty = Expr::from_obj(get(2 + nl)?);
                let val = Expr::from_obj(get(3 + nl)?);
                let side = u32::try_from(*ids.get(4 + nl)?).ok()?;
                aux.push(Aux::Thm {
                    name,
                    lparams,
                    ty,
                    val,
                    side,
                });
            }
            1 => aux.push(Aux::Realize(Name::from_obj(get(0)?))),
            2 => {
                let flags = *ids.get(1)?;
                aux.push(Aux::ModUse(
                    Name::from_obj(get(0)?),
                    flags & 1 != 0,
                    flags & 2 != 0,
                ));
            }
            _ => return None,
        }
    }
    let bi = d.var()? as usize;
    let body = Expr::from_obj(d.objs.get(bi)?.clone());
    let ns = d.var()? as usize;
    let mut sources = Vec::with_capacity(ns);
    for _ in 0..ns {
        let kind = d.var()?;
        let n = d.var()? as usize;
        sources.push(match kind {
            0 => Source::Header,
            1 => Source::Type(Name::from_obj(d.objs.get(n)?.clone())),
            2 => Source::Value(Name::from_obj(d.objs.get(n)?.clone())),
            _ => return None,
        });
    }
    if d.foreign.iter().any(|f| f.source as usize >= sources.len()) {
        return None;
    }
    Some(Entry {
        aux,
        body,
        refs: Vec::new(),
        checked_uses: Vec::new(),
        sources,
        foreign: d.foreign,
        reads: Vec::new(),
    })
}

// -------------------------------------------------------------------------------------------------
// Keys and the store.

/// A cache key: blake3 of the theorem's closed type and of its proof's syntax.
#[derive(Clone, Copy)]
struct Key([u8; 32]);

impl Key {
    fn hex(&self) -> String {
        self.0.iter().map(|b| format!("{b:02x}")).collect()
    }
    fn path(&self, dir: &Path) -> PathBuf {
        let h = self.hex();
        dir.join(&h[..2]).join(&h[2..])
    }
}

fn hash_name(h: &mut blake3::Hasher, n: &Name) {
    match n.view() {
        NameView::Str { pre, str } => {
            hash_name(h, pre);
            h.update(&[1]);
            h.update(&(str.as_str().len() as u64).to_le_bytes());
            h.update(str.as_str().as_bytes());
        }
        NameView::Num { pre, i } => {
            hash_name(h, pre);
            h.update(&[2]);
            h.update(i.to_string().as_bytes());
            h.update(&[0]);
        }
        _ => {
            h.update(&[0]);
        }
    }
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// The proof's syntax: kinds, atoms and identifiers (with their macro scopes and pre-resolved
/// names), not positions.
fn hash_syntax(h: &mut blake3::Hasher, root: &Syntax) {
    let mut stack = vec![root.clone()];
    while let Some(s) = stack.pop() {
        match s.view() {
            SyntaxView::Node { kind, args, .. } => {
                h.update(&[1]);
                hash_name(h, kind);
                h.update(&(args.len() as u64).to_le_bytes());
                let children: Vec<Syntax> = args.iter().cloned().collect();
                for a in children.into_iter().rev() {
                    stack.push(a);
                }
            }
            SyntaxView::Atom { val, .. } => {
                h.update(&[2]);
                hash_str(h, val.as_str());
            }
            SyntaxView::Ident {
                val, preresolved, ..
            } => {
                h.update(&[3]);
                hash_name(h, val);
                for p in preresolved.iter() {
                    use lean_types::init::prelude::PreresolvedView;
                    match p.view() {
                        PreresolvedView::Namespace { ns } => {
                            h.update(&[4]);
                            hash_name(h, ns);
                        }
                        PreresolvedView::Decl { n, fields } => {
                            h.update(&[5]);
                            hash_name(h, n);
                            for f in fields.iter() {
                                hash_str(h, f.as_str());
                            }
                        }
                        _ => {}
                    }
                }
                h.update(&[6]);
            }
            _ => {
                h.update(&[0]);
            }
        }
    }
}

/// The key of a proof `stx` of the closed theorem type `ty` (`None` when the type holds what the
/// encoding does not represent).
fn key(ty: &Expr, stx: &Syntax, scope: &[u8]) -> Option<Key> {
    let mut h = blake3::Hasher::new();
    h.update(MAGIC);
    // (spec 017 FR73: what a slean with another number elaborated is no answer)
    h.update(slean_base::made::number());
    h.update(&structural_digest(ty)?);
    hash_syntax(&mut h, stx);
    h.update(&(scope.len() as u64).to_le_bytes());
    h.update(scope);
    Some(Key(*h.finalize().as_bytes()))
}

/// A digest of `e`'s structure, not of its sharing: each node's digest covers its constructor,
/// its data and its children's digests. The entry encoding writes a shared object once, so its
/// bytes follow how the elaboration shared subterms, which an unrelated edit changes (a numeral
/// an earlier definition introduced, reused in a later statement): a key from them missed after
/// such an edit. `None` for what keys do not represent (free variables, metavariables, syntax in
/// metadata).
fn structural_digest(e: &Expr) -> Option<[u8; 32]> {
    let mut memo: FxHashMap<usize, [u8; 32]> = FxHashMap::default();
    let mut levels: FxHashMap<usize, [u8; 32]> = FxHashMap::default();
    // The visited objects stay alive while their addresses are keys.
    let mut keep: Vec<Expr> = Vec::new();
    let mut stack: Vec<(Expr, bool)> = vec![(e.clone(), false)];
    while let Some((x, expanded)) = stack.pop() {
        let addr = x.obj().addr();
        if memo.contains_key(&addr) {
            continue;
        }
        if !expanded {
            stack.push((x.clone(), true));
            for (_, c) in children_of(&x) {
                if !memo.contains_key(&c.obj().addr()) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let mut h = blake3::Hasher::new();
        match x.view() {
            ExprView::Bvar { de_bruijn_index } => {
                h.update(&[T_BVAR]);
                hash_nat(&mut h, de_bruijn_index);
            }
            ExprView::Sort { u } => {
                h.update(&[T_SORT]);
                h.update(&level_digest(u, &mut levels)?);
            }
            ExprView::Const { decl_name, us } => {
                h.update(&[T_CONST]);
                hash_name(&mut h, decl_name);
                h.update(&(us.iter().count() as u64).to_le_bytes());
                for u in us.iter() {
                    h.update(&level_digest(u, &mut levels)?);
                }
            }
            ExprView::App { .. } => {
                h.update(&[T_APP]);
            }
            ExprView::Lam {
                binder_name,
                binder_info,
                ..
            }
            | ExprView::ForallE {
                binder_name,
                binder_info,
                ..
            } => {
                h.update(&[if matches!(x.view(), ExprView::Lam { .. }) {
                    T_LAM
                } else {
                    T_PI
                }]);
                hash_name(&mut h, binder_name);
                h.update(&[binder_info as u8]);
            }
            ExprView::LetE {
                decl_name, nondep, ..
            } => {
                h.update(&[T_LET]);
                hash_name(&mut h, decl_name);
                h.update(&[nondep as u8]);
            }
            ExprView::Lit { a0 } => match a0.view() {
                LiteralView::NatVal { val } => {
                    h.update(&[T_LIT_NAT]);
                    hash_nat(&mut h, val);
                }
                LiteralView::StrVal { val } => {
                    h.update(&[T_LIT_STR]);
                    hash_str(&mut h, val.as_str());
                }
                _ => return None,
            },
            ExprView::Mdata { data_0, .. } => {
                h.update(&[T_MDATA]);
                let entries: Vec<Prod<Name, DataValue>> =
                    data_0.entries().iter().cloned().collect();
                h.update(&(entries.len() as u64).to_le_bytes());
                for kv in &entries {
                    hash_name(&mut h, kv.fst());
                    match kv.snd().view() {
                        DataValueView::OfString { v } => {
                            h.update(&[0]);
                            hash_str(&mut h, v.as_str());
                        }
                        DataValueView::OfBool { v } => {
                            h.update(&[1, v as u8]);
                        }
                        DataValueView::OfName { v } => {
                            h.update(&[2]);
                            hash_name(&mut h, v);
                        }
                        DataValueView::OfNat { v } => {
                            h.update(&[3]);
                            hash_nat(&mut h, v);
                        }
                        DataValueView::OfInt { v } => {
                            h.update(&[4]);
                            hash_str(&mut h, &v.to_string());
                        }
                        _ => return None,
                    }
                }
            }
            ExprView::Proj { type_name, idx, .. } => {
                h.update(&[T_PROJ]);
                hash_name(&mut h, type_name);
                hash_nat(&mut h, idx);
            }
            _ => return None,
        }
        for (step, c) in children_of(&x) {
            h.update(&[step]);
            h.update(memo.get(&c.obj().addr())?);
        }
        memo.insert(addr, *h.finalize().as_bytes());
        keep.push(x);
    }
    memo.get(&e.obj().addr()).copied()
}

/// [`structural_digest`] of a level.
fn level_digest(l: &Level, memo: &mut FxHashMap<usize, [u8; 32]>) -> Option<[u8; 32]> {
    if let Some(d) = memo.get(&l.obj().addr()) {
        return Some(*d);
    }
    let mut h = blake3::Hasher::new();
    match l.view() {
        LevelView::Zero => {
            h.update(&[T_LVL_ZERO]);
        }
        LevelView::Succ { a0 } => {
            h.update(&[T_LVL_SUCC]);
            h.update(&level_digest(a0, memo)?);
        }
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            h.update(&[if matches!(l.view(), LevelView::Max { .. }) {
                T_LVL_MAX
            } else {
                T_LVL_IMAX
            }]);
            h.update(&level_digest(a0, memo)?);
            h.update(&level_digest(a1, memo)?);
        }
        LevelView::Param { a0 } => {
            h.update(&[T_LVL_PARAM]);
            hash_name(&mut h, a0);
        }
        _ => return None,
    }
    let d = *h.finalize().as_bytes();
    // A level object outlives this call (the expression holding it is kept by the caller).
    memo.insert(l.obj().addr(), d);
    Some(d)
}

/// A natural number into a digest (its decimal digits, length first).
fn hash_nat(h: &mut blake3::Hasher, n: &Nat) {
    match n.to_u64() {
        Some(v) => {
            h.update(&[0]);
            h.update(&v.to_le_bytes());
        }
        None => {
            h.update(&[1]);
            hash_str(h, &n.to_string());
        }
    }
}

/// The cache entry under `key` (its body abstracted over the theorem's telescope).
fn lookup(dir: &Path, key: &Key) -> Option<Entry> {
    if let Some(e) = std::fs::read(key.path(dir))
        .ok()
        .and_then(|bytes| entry_of_file(&bytes, key))
    {
        mark_used(&key.path(dir));
        return Some(e);
    }
    // The second tier: the entries an imported module's `.slean` ships (olean/db's
    // `VALUES_PROOF_CACHE`), copied into the first on use.
    let bytes = crate::env::native_slean::proof_entry(&key.0)?;
    let e = entry_of_file(&bytes, key)?;
    if let Some(enc) = bytes.get(MAGIC.len() + 32..) {
        write_entry(&key.path(dir), key, enc);
    }
    Some(e)
}

/// The entry an entry file's bytes hold: `MAGIC`, the checksum ([`checksum`]), the encoding. A
/// damaged entry, or one stored under another key (a file moved or copied), is none: its
/// checksum does not match.
fn entry_of_file(bytes: &[u8], key: &Key) -> Option<Entry> {
    let rest = bytes.strip_prefix(MAGIC)?;
    let (sum, enc) = rest.split_at_checked(32)?;
    if checksum(key, enc) != sum {
        return None;
    }
    let mut d = Dec {
        b: enc,
        at: 0,
        objs: Vec::new(),
        foreign: Vec::new(),
    };
    let n = usize::try_from(d.var()?).ok()?;
    let main = enc.get(d.at..)?.get(..n)?;
    d.at += n;
    let r = usize::try_from(d.var()?).ok()?;
    let refs = enc.get(d.at..)?.get(..r)?;
    d.at += r;
    let u = usize::try_from(d.var()?).ok()?;
    let uses = enc.get(d.at..)?.get(..u)?;
    d.at += u;
    let reads = enc.get(d.at..)?;
    let mut e = decode_entry(main)?;
    e.refs = refs.to_vec();
    e.checked_uses = decode_uses(uses)?;
    e.reads = decode_reads(reads)?;
    Some(e)
}

/// What an entry file holds after its checksum: the entry's encoding, its references', its
/// `checked` module uses' (each after its length) and its reads' (spec 017 FR48).
fn entry_payload(entry: &[u8], refs: &[u8], uses: &[u8], reads: &[u8]) -> Vec<u8> {
    let mut enc = Enc::new();
    enc.var(entry.len() as u64);
    enc.out.extend_from_slice(entry);
    enc.var(refs.len() as u64);
    enc.out.extend_from_slice(refs);
    enc.var(uses.len() as u64);
    enc.out.extend_from_slice(uses);
    enc.out.extend_from_slice(reads);
    enc.out
}

/// `extraModUses` entries (module, exported, meta) as records and a trailer.
fn encode_uses(uses: &[(Name, bool, bool)]) -> Vec<u8> {
    let mut enc = Enc::new();
    let ids: Vec<(u32, u64)> = uses
        .iter()
        .map(|(n, e, m)| (enc.name(n), (*e as u64) | ((*m as u64) << 1)))
        .collect();
    enc.out.push(T_TRAILER);
    enc.var(ids.len() as u64);
    for (i, f) in ids {
        enc.var(i as u64);
        enc.var(f);
    }
    enc.out
}

fn decode_uses(bytes: &[u8]) -> Option<Vec<(Name, bool, bool)>> {
    let mut d = Dec {
        b: bytes,
        at: 0,
        objs: Vec::new(),
        foreign: Vec::new(),
    };
    while *bytes.get(d.at)? != T_TRAILER {
        let o = d.record()?;
        d.objs.push(o);
    }
    d.at += 1;
    let n = d.var()? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let i = d.var()? as usize;
        let f = d.var()?;
        out.push((
            Name::from_obj(d.objs.get(i)?.clone()),
            f & 1 != 0,
            f & 2 != 0,
        ));
    }
    (d.at == bytes.len()).then_some(out)
}

/// An entry's checksum: the blake3 hash of its key and its encoding `enc`, so that an entry
/// serves only the key it was stored under (a well-formed entry of another theorem under this
/// key is another proof of a statement the kernel may accept: a `True` proved twice).
fn checksum(key: &Key, enc: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&key.0);
    h.update(enc);
    *h.finalize().as_bytes()
}

/// An entry file's bytes: `MAGIC`, the checksum, the encoding `enc` (`entry_payload`).
fn file_bytes(key: &Key, enc: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(MAGIC.len() + 32 + enc.len());
    data.extend_from_slice(MAGIC);
    data.extend_from_slice(&checksum(key, enc));
    data.extend_from_slice(enc);
    data
}

/// Writes an encoded entry at `path`, `key`'s; a failure leaves the cache as it was (the write
/// goes to a temporary file renamed into place).
fn write_entry(path: &Path, key: &Key, enc: &[u8]) -> bool {
    let Some(parent) = path.parent() else {
        return false;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return false;
    }
    // (hidden: [`collect`] takes no such file for an entry)
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = slean_base::replace::beside(&parent.join(format!(".{name}")));
    let bytes = file_bytes(key, enc);
    let ok = std::fs::write(&tmp, &bytes).is_ok() && std::fs::rename(&tmp, path).is_ok();
    if ok {
        note_written(bytes.len() as u64);
    }
    ok
}

// -------------------------------------------------------------------------------------------------
// The local directory's bound (spec 017 DEC-8): least recently used entries go first.

/// The most bytes of entries the local directory keeps: `SLEAN_TUNE=proof-cache-max-gb` gibibytes
/// (a decimal; default 8; 0 sets no bound).
fn max_bytes() -> u64 {
    static MAX: OnceLock<u64> = OnceLock::new();
    *MAX.get_or_init(|| {
        slean_base::tune::<f64>("proof-cache-max-gb")
            .filter(|g| g.is_finite() && *g >= 0.0)
            .map_or_else(
                || slean_base::lru::budget("proofs"),
                |g| (g * (1u64 << 30) as f64) as u64,
            )
    })
}

/// How long a hit leaves its entry's last-use time alone, and how often (machine-wide) a process
/// that writes an entry collects the directory.
const USE_GRAIN: std::time::Duration = std::time::Duration::from_secs(3600);

/// Bytes this process wrote since it last collected the directory.
static WRITTEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// Whether this process looked at the directory's collection marker yet.
static MARKER_SEEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// One collection at a time in this process.
static COLLECTING: crate::sync::Mutex<()> = crate::sync::Mutex::new(());

/// After an entry of `len` bytes was written: once this process wrote a tenth of the bound since
/// it last collected, it collects the directory (in the writing thread); the first time it
/// writes, it collects in the background when no process did for an hour (`<dir>/.gc`). The
/// directory thus exceeds the bound by at most a tenth of it per writing process.
fn note_written(len: u64) {
    use std::sync::atomic::Ordering::Relaxed;
    let max = max_bytes();
    let Some(dir) = dir().filter(|_| max > 0) else {
        return;
    };
    let written = WRITTEN.fetch_add(len, Relaxed) + len;
    let marker = dir.join(".gc");
    if written >= (max / 10).max(1) {
        if let Ok(_one) = COLLECTING.try_lock() {
            WRITTEN.store(0, Relaxed);
            let _ = std::fs::write(&marker, b"");
            collect(dir, max);
        }
    } else if !MARKER_SEEN.swap(true, Relaxed) {
        let due = std::fs::metadata(&marker)
            .and_then(|m| m.modified())
            .map_or(true, |t| t.elapsed().is_ok_and(|e| e > USE_GRAIN));
        if due {
            let _ = std::fs::write(&marker, b"");
            std::thread::spawn(move || {
                if let Ok(_one) = COLLECTING.try_lock() {
                    collect(dir, max);
                }
            });
        }
    }
}

/// Removes, while the entries of `dir` hold more than `max` bytes, the least recently used ones
/// (by modification time: a write, or a hit at most [`USE_GRAIN`] after its last), until they hold
/// nine tenths of it; also the temporary files of interrupted writes older than [`USE_GRAIN`]. An
/// entry being read keeps working (its file is open); the next to ask for it elaborates again.
/// `slean gc` (spec 007 FR9): the proof-term cache kept under its bound now, where it is or where
/// `SLEAN_PROOF_CACHE=1` would have it.
pub fn gc() {
    let max = max_bytes();
    if max > 0
        && let Some(d) = dir().map(Path::to_path_buf).or_else(default_dir)
    {
        collect(&d, max);
    }
}

fn collect(dir: &Path, max: u64) {
    let stale = |m: &std::fs::Metadata| {
        m.modified()
            .ok()
            .and_then(|t| t.elapsed().ok())
            .is_some_and(|e| e > USE_GRAIN)
    };
    let mut entries: Vec<(std::time::SystemTime, u64, PathBuf)> = Vec::new();
    let Ok(subs) = std::fs::read_dir(dir) else {
        return;
    };
    for sub in subs.flatten() {
        let name = sub.file_name();
        let name = name.to_string_lossy();
        if name.starts_with('.') {
            if name.starts_with(".probe.") && sub.metadata().is_ok_and(|m| stale(&m)) {
                let _ = std::fs::remove_file(sub.path());
            }
            continue;
        }
        if name.len() != 2 || !sub.file_type().is_ok_and(|t| t.is_dir()) {
            continue;
        }
        let Ok(files) = std::fs::read_dir(sub.path()) else {
            continue;
        };
        for f in files.flatten() {
            let Ok(m) = f.metadata() else {
                continue;
            };
            if f.file_name().to_string_lossy().starts_with('.') {
                if stale(&m) {
                    let _ = std::fs::remove_file(f.path());
                }
                continue;
            }
            let used = m.modified().unwrap_or(std::time::UNIX_EPOCH);
            entries.push((used, m.len(), f.path()));
        }
    }
    let mut total: u64 = entries.iter().map(|e| e.1).sum();
    if total <= max {
        return;
    }
    entries.sort_by_key(|e| e.0);
    for (_, len, path) in entries {
        if total <= max / 10 * 9 {
            break;
        }
        if std::fs::remove_file(&path).is_ok() {
            total -= len;
        }
    }
}

/// Marks the entry at `path` used (its modification time), unless it was marked within
/// [`USE_GRAIN`].
fn mark_used(path: &Path) {
    let now = std::time::SystemTime::now();
    let recent = std::fs::metadata(path)
        .and_then(|m| m.modified())
        .is_ok_and(|t| now.duration_since(t).is_ok_and(|d| d <= USE_GRAIN));
    if !recent {
        if let Ok(f) = std::fs::File::options().write(true).open(path) {
            let _ = f.set_modified(now);
        }
    }
}

/// The telescope as one array (section variables first).
fn telescope(vars: &LArray<Expr>, xs: &LArray<Expr>) -> LArray<Expr> {
    let mut all = LArray::new();
    for v in vars.iter().chain(xs.iter()) {
        all = all.push(v.clone());
    }
    all
}

// -------------------------------------------------------------------------------------------------
// The elaborator's side.

use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
};
use lean_types::monad::TermM;
use std::time::Instant;

/// A theorem body about to be elaborated, with its cache key.
pub struct Probe {
    /// The header's type (`DefViewElabHeaderData.type`, over the theorem's parameters): the
    /// object the theorem's type is made from, the source its foreign objects lie in first.
    header_ty: Expr,
    key: Key,
    fvars: LArray<Expr>,
    closed_ty: Expr,
    decl: Name,
    lparams: List<Name>,
    // The environment before the body is elaborated: what its elaboration adds is what is not
    // here.
    env_before: lean_types::lean::environment::LeanEnvironment,
    // The body: no message may fall inside it for an entry to be written.
    stx: Syntax,
    // The declaration: its linters' messages are dropped on a hit, and must be none for an
    // entry to be written.
    decl_stx: Syntax,
    // Where the body's free variables come from, and the body's key in the command: what the
    // body's references are recorded and pushed again with.
    origin: Option<Origin>,
    body_key: Option<StxKey>,
    /// spec 017 FR48: the command is recorded: the entry holds its reads.
    recorded: bool,
    /// The key a run that records nothing gives the body (by the text before the declaration),
    /// which a recording language server reads too.
    text_key: Option<Key>,
}

/// The last kernel pre-check's scratch-environment and check times (microseconds), for the log's
/// `hit-cost` line.
const PRE_SPLIT: crate::session::Field<std::cell::Cell<(u128, u128)>> =
    crate::session::Field(|s| &s.proof_cache.pre_split);

/// The shortest elaboration (in microseconds) an entry is stored for:
/// `SLEAN_TUNE=proof-cache-min-ms` milliseconds (a decimal; default 5; 0 stores every body). A hit costs a lookup and the kernel's
/// check of the term (median 1.5 to 3 ms on cedar and TauCeti): a body elaborated faster than
/// that was cheaper to elaborate again.
fn min_elab_us() -> u128 {
    static MIN: OnceLock<u128> = OnceLock::new();
    *MIN.get_or_init(|| {
        slean_base::tune::<f64>("proof-cache-min-ms")
            .filter(|ms| ms.is_finite() && *ms >= 0.0)
            .map_or(5_000, |ms| (ms * 1000.0) as u128)
    })
}

/// What `store` compares against: the messages and lifted `let rec`s before the elaboration.
pub struct Marks {
    messages: usize,
    let_recs: usize,
    start: Instant,
}

fn message_count(m: &mut TermM<'_>) -> usize {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::core_m::StateApi as _;
    let core = m.inner_mut().inner_mut();
    let _ = core.env();
    core.with_state(|s| crate::data::vocab::message::to_array(s.messages()).len())
}

fn let_rec_count(m: &mut TermM<'_>) -> usize {
    use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
    m.with_state(|s| s.let_recs_to_lift().iter().count())
}

/// The probe of a theorem `decl` (universe parameters `lparams`) whose body `stx` is elaborated
/// against `ty` under the section variables `vars` and its binders `xs`; `None` when the cache
/// is off or the type holds what the key does not represent. An interrupt or a runtime exception
/// is thrown (spec 003 FR11).
pub fn probe(
    m: &mut TermM<'_>,
    decl: &Name,
    lparams: &List<Name>,
    vars: &LArray<Expr>,
    xs: &LArray<Expr>,
    header_ty: &Expr,
    ty: &Expr,
    stx: &Syntax,
    decl_stx: &Syntax,
) -> Result<Option<Probe>, Exception> {
    let mut uncaught = None;
    let p = probe_or_miss(
        m,
        decl,
        lparams,
        vars,
        xs,
        header_ty,
        ty,
        stx,
        decl_stx,
        &mut uncaught,
    );
    uncaught.map_or(Ok(p), Err)
}

/// A computation's value, or `None` (a miss) when it throws; an interrupt or a runtime
/// exception (heartbeats, recursion depth) also goes to `uncaught`, which the caller throws
/// rather than elaborate the body (spec 003 FR11).
fn or_miss<M: ?Sized, T>(
    m: &mut M,
    uncaught: &mut Option<Exception>,
    x: impl FnOnce(&mut M) -> Result<T, Exception>,
) -> Option<T> {
    match lean_obj::except::try_catch(m, |m| x(m).map(Some), |_, _| Ok(None)) {
        Ok(v) => v,
        Err(ex) => {
            *uncaught = Some(ex);
            None
        }
    }
}

/// [`probe`]'s body, `uncaught` what it throws.
/// Whether a body may be served from the cache here, given whether this process only reads the
/// cache ([`read_only`]), whether the command line's batch elaboration of a module is running
/// ([`is_batch`](crate::elab::info_tree::batch::is_batch)) and whether code that reads info trees
/// as it runs holds a [`FullInfoGuard`](crate::elab::info_tree::batch::FullInfoGuard). A hit's body
/// has no tactic info trees, so:
/// - no hit under a `FullInfoGuard` (`#eval`, `#info_trees`, `try?`, a docstring's highlighting):
///   subverso's tests run a frontend in an `#eval` over a theorem the cache held, and found no
///   proof states;
/// - a process that writes entries serves them only in a batch elaboration: a frontend a program
///   runs itself (subverso's `extract-mod` elaborates a module through the frontend API, then
///   highlights it from its info trees) reads the info trees afterwards;
/// - the language server and the REPL only read the cache, through bodies they elaborate again
///   when info trees are asked for ([`deferred_body`]).
fn hits_allowed(read_only: bool, batch: bool, full_info: bool) -> bool {
    !full_info && (read_only || batch)
}

fn probe_or_miss(
    m: &mut TermM<'_>,
    decl: &Name,
    lparams: &List<Name>,
    vars: &LArray<Expr>,
    xs: &LArray<Expr>,
    header_ty: &Expr,
    ty: &Expr,
    stx: &Syntax,
    decl_stx: &Syntax,
    uncaught: &mut Option<Exception>,
) -> Option<Probe> {
    use lean_types::expr_data::ExprDataApi as _;
    dir()?;
    // Under slean-record (spec 031 FR88) a hit records what decides it, as the elaboration it
    // replaces would: the statement and scope are read before the probe; every constant the cached
    // proof names is read by the missing-constants check (`Environment.contains` records a
    // definition's body and a theorem's interface); a constant the kernel's check reaches through
    // another one was read by that one's command, which follows it (a command naming a definition
    // records its body), so an edit to it is not answered fast (FR18); and the replays write
    // through the environment.
    // Without `Elab.async` the linters do not see the messages of the body's snapshots, which
    // decide whether an entry is written.
    {
        use crate::core::rt::CoreOps as _;
        let opts = m.inner_mut().inner_mut().options().clone();
        if NO_HITS.with(std::cell::Cell::get) > 0
            || !hits_allowed(
                read_only(),
                crate::elab::info_tree::batch::is_batch(),
                crate::elab::info_tree::batch::in_full_info(),
            )
            || !crate::data::data::options::get_bool(&opts, PROOF_CACHE_HITS.get(), true)
        {
            return None;
        }
        // A process that only reads the cache needs no linter messages to decide on a write.
        if !read_only() && !crate::data::data::options::get_bool(&opts, ELAB_ASYNC.get(), false) {
            return None;
        }
        // In the language server a hit's missing info trees would show (hovers, references),
        // unless it only reads the cache: then the body is elaborated again when a request needs
        // its info trees ([`deferred_body`]).
        if !read_only() && crate::data::data::options::get_bool(&opts, ELAB_IN_SERVER.get(), false)
        {
            return None;
        }
        // Under `doc.verso` a docstring's elaborated terms are written to the module (Verso
        // `ElabInline`/`ElabBlock` payloads, `versoDocStringExt`) with their free variables,
        // named by the name generators in the state the elaboration so far left them: a hit
        // makes other names than the body would (and realizes at another time), so every later
        // docstring would name its variables otherwise. Such files elaborate every proof.
        if crate::data::data::options::get_bool(&opts, DOC_VERSO.get(), false) {
            log("skip-verso", decl, 0);
            return None;
        }
    }
    // spec 017 FR48: an entry holds what its elaboration read (the command's recording, spec 031
    // FR88), which a hit must see the same; a run that records no command (no snapshot saved or
    // loaded) keys its entries by the file's text before the declaration instead.
    let recorded = slean_record::active();
    // The imports, which a cached body may have read anything of.
    let imports = {
        use crate::core::rt::CoreOps as _;
        let env = m.inner_mut().inner_mut().env();
        let Some(v) = imports_fp(&env) else {
            log("skip-no-imports", decl, 0);
            return None;
        };
        v
    };
    let fvars = telescope(vars, xs);
    let closed_ty = or_miss(m.inner_mut(), uncaught, |m| {
        crate::meta::binding::mk_forall_fvars(
            m,
            &fvars,
            ty.clone(),
            false,
            true,
            false,
            BinderInfo::Default,
        )
    })?;
    let closed_ty = {
        use crate::meta::basic::MetaOps as _;
        m.inner_mut().instantiate_mvars(closed_ty)
    };
    if closed_ty.has_fvar() || closed_ty.has_expr_mvar() || closed_ty.has_level_mvar() {
        if log_enabled() {
            let what = if closed_ty.has_fvar() {
                "skip-type-fvar"
            } else if closed_ty.has_expr_mvar() {
                "skip-type-mvar"
            } else {
                "skip-type-level-mvar"
            };
            log(what, decl, 0);
        }
        return None;
    }
    // The elaboration's scope: options, namespace and open declarations.
    let scope = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let cold = m.inner().inner().ctx().to_cold();
        scope_bytes(cold.options(), cold.curr_namespace(), cold.open_decls())?
    };
    // The declaration's source text, layout included: a hit's references are placed by their
    // offsets in the body.
    let scope = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use lean_types::lean::data::position::FileMapApi as _;
        let cold = m.inner().inner().ctx().to_cold();
        let (_, s, e) = stx_key(decl_stx)?;
        let src = cold.file_map().source().as_str().as_bytes();
        let text = src.get(usize::try_from(s).ok()?..usize::try_from(e).ok()?)?;
        let mut scope = scope;
        scope.extend_from_slice(&(text.len() as u64).to_le_bytes());
        scope.extend_from_slice(text);
        scope.extend_from_slice(&imports.to_le_bytes());
        scope.extend_from_slice(&binary_fp().to_le_bytes());
        let mut by_text = scope.clone();
        by_text.push(0);
        let before = src.get(..usize::try_from(s).ok()?)?;
        by_text.extend_from_slice(blake3::hash(before).as_bytes());
        let mut by_reads = scope;
        by_reads.push(1);
        (by_reads, by_text)
    };
    // The whole declaration (its header, attributes and doc comment with the body): the
    // command's linters see all of it.
    let (by_reads, by_text) = scope;
    // spec 017 FR48, spec 031 FR99: the language server records its commands from a file's opening,
    // but the entries it reads are written by builds, which record nothing and key theirs by the
    // text before the declaration: it takes such an entry too, its hit then depending on that text.
    let text_key = if recorded && read_only() {
        key(&closed_ty, decl_stx, &by_text)
    } else {
        None
    };
    let key = key(
        &closed_ty,
        decl_stx,
        if recorded { &by_reads } else { &by_text },
    )?;
    let env_before = {
        use crate::core::rt::CoreOps as _;
        m.inner_mut().inner_mut().env()
    };
    let origin = origin(m, &fvars);
    Some(Probe {
        header_ty: header_ty.clone(),
        key,
        fvars,
        closed_ty,
        decl: decl.clone(),
        lparams: lparams.clone(),
        env_before,
        stx: stx.clone(),
        decl_stx: decl_stx.clone(),
        origin,
        body_key: stx_key(stx),
        recorded,
        text_key,
    })
}

impl Probe {
    /// The cached proof over the telescope, when there is one and the kernel accepts it against
    /// the current type (spec 017 FR48); `None` sends the caller to elaborate the body. An
    /// interrupt or a runtime exception is thrown (spec 003 FR11).
    pub fn hit(
        &self,
        m: &mut TermM<'_>,
    ) -> Result<Option<(Expr, PersistentArray<InfoTree>)>, Exception> {
        let mut uncaught = None;
        let h = self.hit_or_miss(m, &mut uncaught);
        uncaught.map_or(Ok(h), Err)
    }

    /// [`Probe::hit`]'s body, `uncaught` what it throws.
    fn hit_or_miss(
        &self,
        m: &mut TermM<'_>,
        uncaught: &mut Option<Exception>,
    ) -> Option<(Expr, PersistentArray<InfoTree>)> {
        use crate::core::rt::CoreOps as _;
        use lean_types::expr_data::ExprDataApi as _;
        let start = Instant::now();
        let dir = dir()?;
        let (mut entry, by_text) = match lookup(dir, &self.key) {
            Some(e) => (e, false),
            None => match self.text_key.as_ref().and_then(|k| lookup(dir, k)) {
                Some(e) => (e, true),
                None => {
                    log("miss", &self.decl, start.elapsed().as_micros());
                    return None;
                }
            },
        };
        let t_lookup = start.elapsed().as_micros();
        // spec 017 FR48: everything the stored elaboration read must read the same now (an
        // instance or a `@[simp]` lemma the file added since, say), else its proof is not the
        // one an uncached build makes.
        if let Some((r, _)) = entry
            .reads
            .iter()
            .find(|(r, fp)| slean_record::current_fp(r) != Some(*fp))
        {
            if log_enabled() {
                log(
                    &format!(
                        "miss-read({})",
                        slean_record::hint_of(r).unwrap_or_else(|| format!("{r:?}"))
                    ),
                    &self.decl,
                    start.elapsed().as_micros(),
                );
            }
            return None;
        }
        // The hit depends on them as the elaboration did (spec 031 FR88); one keyed by the text
        // before the declaration depends on that text, which no recording compares (an edit
        // anywhere else declines the language server's fast path for this command).
        for &(r, fp) in &entry.reads {
            slean_record::record(r, fp);
        }
        if by_text {
            slean_record::record(slean_record::Read::Source, 0);
        }
        if entry.body.loose_bvar_range() as usize > self.fvars.len() {
            log("reject-shape", &self.decl, start.elapsed().as_micros());
            return None;
        }
        // The body's references, on its current syntax: the children of its info node.
        let Some(children) = self
            .origin
            .as_ref()
            .and_then(|o| replay_refs(m, &entry.refs, &self.stx, o))
        else {
            log("miss-refs", &self.decl, start.elapsed().as_micros());
            return None;
        };
        let mod_uses_at_start = mod_uses(&{
            use crate::core::rt::CoreOps as _;
            m.inner_mut().inner_mut().env()
        })
        .iter()
        .count();
        // The reserved names the elaboration realized (equation lemmas): realized as it did. Only
        // the current branch is asked first (`contains`' default): asking about realizations
        // (`skipRealize := false`) waits for every earlier branch's, which serialized the hits of
        // a file; `realizeConst` makes its own existence check, waiting at most for that one.
        for a in &entry.aux {
            if let Aux::Realize(n) = a {
                let core = m.inner_mut().inner_mut();
                if !crate::env::environment::contains(core.env(), n.clone(), true) {
                    if log_enabled() {
                        log(
                            &format!("realize({})", name_string(n)),
                            &self.decl,
                            start.elapsed().as_micros(),
                        );
                    }
                    let realized = or_miss(core, uncaught, |core| {
                        crate::meta::reserved_name_action::execute_reserved_name_action(
                            core,
                            n.clone(),
                        )
                    });
                    if realized.is_none() {
                        log("miss-realize", &self.decl, start.elapsed().as_micros());
                        return None;
                    }
                }
            }
        }
        // The objects the stored elaboration shared with the environment's terms (the theorem's
        // type, a definition it unfolded, an equation lemma), taken from them again: a module
        // writes a shared object once.
        if !entry.foreign.is_empty() {
            let header = {
                use crate::meta::basic::MetaOps as _;
                m.inner_mut().instantiate_mvars(self.header_ty.clone())
            };
            let filled = resolve_foreign(m.inner_mut().inner_mut(), &entry, &header, uncaught)
                .and_then(|objs| {
                    let body = fill_foreign(&entry.body, &objs)?;
                    let mut aux = Vec::with_capacity(entry.aux.len());
                    for a in &entry.aux {
                        aux.push(match a {
                            Aux::Thm {
                                name,
                                lparams,
                                ty,
                                val,
                                side,
                            } => Aux::Thm {
                                name: name.clone(),
                                lparams: lparams.clone(),
                                ty: fill_foreign(ty, &objs)?,
                                val: fill_foreign(val, &objs)?,
                                side: *side,
                            },
                            Aux::Realize(n) => Aux::Realize(n.clone()),
                            Aux::ModUse(n, e, mt) => Aux::ModUse(n.clone(), *e, *mt),
                        });
                    }
                    Some((body, aux))
                });
            let Some((body, aux)) = filled else {
                log("miss-foreign", &self.decl, start.elapsed().as_micros());
                return None;
            };
            entry.body = body;
            entry.aux = aux;
        }
        let val = slean_leanobj::instantiate::instantiate_rev(&entry.body, &self.fvars);
        // A proof naming a constant deprecated since it was stored: elaborating it warns.
        {
            use crate::core::rt::CoreOps as _;
            let env = m.inner_mut().inner_mut().env();
            let mut names = Vec::new();
            let mut seen = Names::default();
            constants_of(&val, &mut names, &mut seen);
            if let Some(n) = names
                .iter()
                .find(|n| crate::elab::linter::deprecated::is_deprecated(&env, n))
            {
                log(
                    &format!("miss-deprecated({})", name_string(n)),
                    &self.decl,
                    start.elapsed().as_micros(),
                );
                return None;
            }
        }
        // Every constant the proof and its auxiliary theorems name (their types and values), and
        // the structure and constructors of each projection, must be on this branch (a reserved
        // name brought into scope as name resolution does, through its action), or be one of the
        // entry's auxiliary theorems (else: elaborate); checked before the kernel's check, which
        // then finds them without waiting, and before anything is added. Under slean-record these
        // reads are what the kernel's check depends on (spec 031 FR88): `Environment.contains`
        // records a definition's body and a theorem's interface; the auxiliary theorems' terms
        // come from the stored elaboration, so no command of this file read what they name.
        {
            let own: Names = entry
                .aux
                .iter()
                .filter_map(|a| match a {
                    Aux::Thm { name, .. } => Some(name_key(name)),
                    _ => None,
                })
                .collect();
            let mut terms: Vec<&Expr> = vec![&val];
            for a in &entry.aux {
                if let Aux::Thm { ty, val, .. } = a {
                    terms.push(ty);
                    terms.push(val);
                }
            }
            let names = named_constants(m.inner_mut().inner_mut(), &terms);
            let missing = missing_constants(m.inner_mut().inner_mut(), &names, &own, uncaught)?;
            if !missing.is_empty() {
                log(
                    &format!("miss-aux({})", missing.join(",")),
                    &self.decl,
                    start.elapsed().as_micros(),
                );
                return None;
            }
            // A theorem whose type is not a proposition (only `addDecl` makes one; elaboration
            // refuses it) is not proof-irrelevant: the kernel may unfold it, so its proof is
            // read too.
            if slean_record::active() {
                for n in &names {
                    if own.contains(&name_key(n)) {
                        continue;
                    }
                    let core = m.inner_mut().inner_mut();
                    let ty = slean_record::unrecorded(|| {
                        use lean_types::OptionApi as _;
                        crate::env::environment::find_q(core.env(), n.clone(), true)
                            .get()
                            .filter(|ci| {
                                matches!(
                                    ci.view(),
                                    lean_types::lean::declaration::ConstantInfoView::ThmInfo { .. }
                                )
                            })
                            .map(crate::data::vocab::declaration::ci_type)
                    });
                    if let Some(ty) = ty {
                        if !matches!(
                            slean_record::unrecorded(|| crate::meta::infer_type::is_prop(
                                m.inner_mut(),
                                &ty
                            )),
                            Ok(true)
                        ) {
                            let core = m.inner_mut().inner_mut();
                            let _ = crate::env::environment::find_q(core.env(), n.clone(), true);
                        }
                    }
                }
            }
        }
        let t_before_pre = start.elapsed().as_micros();
        // spec 017 FR48: a hit is kernel-checked before it replaces the elaboration, so that a
        // rejected entry falls back to elaborating.
        if let Err(why) = self.kernel_precheck(m, &val, &entry.aux) {
            log(&why, &self.decl, start.elapsed().as_micros());
            return None;
        }
        let t_after_pre = start.elapsed().as_micros();
        // The auxiliary theorems, added as `mkAuxTheorem` adds them (the precheck checked their
        // values; `addDecl` checks them again, in a task under `Elab.async`), with what their
        // elaboration recorded about them (`mkAuxLemma`'s tags and cache entry).
        for a in &entry.aux {
            if let Aux::Thm {
                name,
                lparams,
                ty,
                val,
                side,
            } = a
            {
                let core = m.inner_mut().inner_mut();
                if !crate::env::environment::contains(core.env(), name.clone(), true) {
                    let d = Declaration::thm_decl(TheoremVal::mk(
                        ConstantVal::mk(name.clone(), List::from_vec(lparams.clone()), ty.clone()),
                        val.clone(),
                        List::from_vec(vec![name.clone()]),
                    ));
                    if or_miss(core, uncaught, |core| {
                        crate::env::add_decl::add_decl(core, d, false)
                    })
                    .is_none()
                    {
                        log("miss-aux-add", &self.decl, start.elapsed().as_micros());
                        return None;
                    }
                    replay_thm_side(core, name, lparams, ty, *side);
                }
            }
        }
        // The module uses its elaboration recorded, in order and with their repeats, into each
        // view: `checked` (what the `.olean` takes) and the branch's own (what later `contains`
        // checks see); but for those the replays above already recorded in both (counted once
        // each).
        {
            use crate::core::rt::CoreOps as _;
            use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi as _};
            let core = m.inner_mut().inner_mut();
            let now: Vec<Obj> = mod_uses(&core.env()).iter().cloned().collect();
            let replayed: Vec<(NameKey, bool, bool)> = now
                .iter()
                .take(now.len().saturating_sub(mod_uses_at_start))
                .map(|o| {
                    let u = ExtraModUse::from_obj(o.clone());
                    (name_key(u.module()), u.is_exported(), u.is_meta())
                })
                .collect();
            let local: Vec<(Name, bool, bool)> = entry
                .aux
                .iter()
                .filter_map(|a| match a {
                    Aux::ModUse(n, e, m) => Some((n.clone(), *e, *m)),
                    _ => None,
                })
                .collect();
            for (uses, view) in [
                (&entry.checked_uses, ModUseView::Checked),
                (&local, ModUseView::Local),
            ] {
                let mut done = replayed.clone();
                for (module, exported, meta) in uses {
                    let k = (name_key(module), *exported, *meta);
                    if let Some(i) = done.iter().position(|d| *d == k) {
                        done.swap_remove(i);
                        continue;
                    }
                    add_mod_use_in(core, module, *exported, *meta, view);
                }
            }
        }
        if !register(m, &self.stx, &self.decl_stx, PendingKind::Hit) {
            log("miss-range", &self.decl, start.elapsed().as_micros());
            return None;
        }
        log("hit", &self.decl, start.elapsed().as_micros());
        HITS.with(|c| c.set(c.get() + 1));
        if log_enabled() {
            // Where the hit's time went (microseconds): the entry's lookup, the replays and checks
            // before the kernel's, the kernel's scratch environment and check, what was added after.
            let (scratch, kernel) = PRE_SPLIT.with(|c| c.take());
            let total = start.elapsed().as_micros();
            log(
                &format!(
                    "hit-cost(lookup={t_lookup},replays={},scratch={scratch},kernel={kernel},adds={})",
                    t_before_pre - t_lookup,
                    total.saturating_sub(t_after_pre),
                ),
                &self.decl,
                total,
            );
        }
        Some((val, children))
    }

    /// The kernel's verdict on the cached proof `val` against the theorem's type, on a scratch
    /// kernel environment: the elaboration environment's base (imports and the declarations
    /// added synchronously) plus what the proof needs from this file, read from the
    /// elaboration's view without waiting on other declarations' checks (theorems as axioms of
    /// their statements, definitions with their values), after the entry's auxiliary theorems,
    /// each checked with its value (one the environment already declares is taken from it). The
    /// theorem's own `addDecl` checks it again against the real environment.
    fn kernel_precheck(&self, m: &mut TermM<'_>, val: &Expr, aux: &[Aux]) -> Result<(), String> {
        use crate::core::rt::CoreOps as _;
        use lean_types::init::prelude::ExceptView;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let closed_val = crate::meta::binding::mk_lambda_fvars(
            m.inner_mut(),
            &self.fvars,
            val.clone(),
            false,
            true,
            false,
            false,
            BinderInfo::Default,
        )
        .map_err(|_| "reject-binders".to_string())?;
        let closed_val = {
            use crate::meta::basic::MetaOps as _;
            m.inner_mut().instantiate_mvars(closed_val)
        };
        let aux_name = Name::str(self.decl.clone(), LString::new("_sleanProofCache"));
        // The universe parameters it declares: the header's, then any other the type or the proof
        // names. A section variable's auto-bound universe (`variable {cmp : α → α → Ordering}`:
        // `u_1`) is not among the header's names; the theorem gets it when added
        // (`sortDeclLevelParams` over the parameters its type and value use).
        let lparams = {
            use lean_types::init::prelude::InhabitedApi as _;
            use lean_types::lean::util::collect_level_params::StateApi as _;
            let empty = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
                .get()
                .default()
                .clone();
            let used = crate::data::util::collect_level_params::collect_level_params(
                crate::data::util::collect_level_params::collect_level_params(
                    empty,
                    self.closed_ty.clone(),
                ),
                closed_val.clone(),
            );
            let mut all: Vec<Name> = self.lparams.iter().cloned().collect();
            for p in used.params().iter() {
                if !all.contains(p) {
                    all.push(p.clone());
                }
            }
            List::from_vec(all)
        };
        let decl = Declaration::thm_decl(TheoremVal::mk(
            ConstantVal::mk(aux_name.clone(), lparams, self.closed_ty.clone()),
            closed_val.clone(),
            List::from_vec(vec![aux_name]),
        ));
        let core = m.inner_mut().inner_mut();
        let env = core.env();
        let opts = core.options();
        let max_hb = crate::data::data::options::get_nat(
            opts,
            &Name::str(Name::anonymous(), LString::new("maxHeartbeats")),
            200000,
        )
        .to_u64()
        .map_or(usize::MAX, |n| (n as usize).saturating_mul(1000));
        let max_rec = crate::data::data::options::get_nat(
            opts,
            &Name::str(Name::anonymous(), LString::new("maxRecDepth")),
            512,
        )
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
        let tk = core.ctx().to_cold().cancel_tk_q().clone();
        let add_decl = lean_types::externs::lean::environment::environment_add_decl_core_; // the kernel's entry (`lean_add_decl`), slean-kernel's
        // The entry's auxiliary theorems are checked here too, values and all: the replay adds
        // them with `addDecl`, whose check of a theorem runs in a task under `Elab.async`, so a
        // value that no longer checks (a definition it unfolds was edited since the entry was
        // stored) would be accepted and fail later, with no elaboration to fall back on.
        let mut t_aux = 0u128;
        let mut check_aux =
            |kenv: lean_types::lean::environment::KernelEnvironment,
             d: &Declaration|
             -> Result<lean_types::lean::environment::KernelEnvironment, String> {
                let t = Instant::now();
                let r = add_decl(kenv, max_hb, max_rec, d, &tk);
                t_aux += t.elapsed().as_micros();
                match r.view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => {
                        Err(format!("reject-kernel-aux({})", exception_summary(a0)))
                    }
                }
            };
        let t0 = Instant::now();
        let kenv = scratch_kernel_env(&env, &[&self.closed_ty, &closed_val], aux, &mut check_aux);
        let t_scratch = t0.elapsed().as_micros().saturating_sub(t_aux);
        let kenv = kenv?;
        let t1 = Instant::now();
        let r = add_decl(kenv, max_hb, max_rec, &decl, &tk);
        let t_kernel = t1.elapsed().as_micros() + t_aux;
        PRE_SPLIT.with(|c| c.set((t_scratch, t_kernel)));
        match r.view() {
            ExceptView::Ok { .. } => Ok(()),
            ExceptView::Error { a0 } => Err(format!("reject-kernel({})", exception_summary(a0))),
        }
    }

    /// The marks `store` compares against, taken before elaborating the body.
    pub fn marks(&self, m: &mut TermM<'_>) -> Marks {
        Marks {
            messages: message_count(m),
            let_recs: let_rec_count(m),
            start: Instant::now(),
        }
    }

    /// Stores the elaborated `val` when its elaboration logged nothing, lifted no `let rec`, and
    /// left no metavariable, `sorry` or free variable outside the telescope.
    pub fn store(&self, m: &mut TermM<'_>, val: &Expr, marks: Marks, realized: &[Name]) {
        use lean_types::expr_data::ExprDataApi as _;
        if read_only() {
            return;
        }
        let us = marks.start.elapsed().as_micros();
        // A body elaborated faster than a hit would serve it is not worth an entry.
        if us < min_elab_us() {
            log("skip-cheap", &self.decl, us);
            return;
        }
        if message_count(m) != marks.messages {
            log("skip-messages", &self.decl, us);
            return;
        }
        if let_rec_count(m) != marks.let_recs {
            log("skip-letrec", &self.decl, us);
            return;
        }
        if val.has_expr_mvar() || val.has_level_mvar() || crate::data::util::sorry::has_sorry(val) {
            log("skip-mvar-sorry", &self.decl, us);
            return;
        }
        let body = slean_leanobj::abstract_::abstract_(val, &self.fvars);
        if body.has_fvar() {
            log("skip-fvar", &self.decl, us);
            return;
        }
        // A proof naming a deprecated constant: a hit would be refused (`hit`'s deprecation
        // check), so its entry would be elaborated and written again by every build.
        {
            use crate::core::rt::CoreOps as _;
            let env = m.inner_mut().inner_mut().env();
            let mut names = Vec::new();
            let mut seen = Names::default();
            constants_of(val, &mut names, &mut seen);
            if names
                .iter()
                .any(|n| crate::elab::linter::deprecated::is_deprecated(&env, n))
            {
                log("skip-deprecated", &self.decl, us);
                return;
            }
        }
        // spec 017 FR48: what the elaboration read (the command's recording so far; none for a
        // run that records no command, whose key holds the text before the declaration).
        let reads = match if self.recorded {
            slean_record::frame_dependencies().ok_or_else(|| "no recording".to_string())
        } else {
            Ok(Vec::new())
        }
        .and_then(|r| encode_reads(&r))
        {
            Ok(r) => r,
            Err(why) => {
                if log_enabled() {
                    log(&format!("skip-reads({why})"), &self.decl, us);
                }
                return;
            }
        };
        let env_after = {
            use crate::core::rt::CoreOps as _;
            m.inner_mut().inner_mut().env()
        };
        if log_enabled() {
            let changed = changed_extensions(&self.env_before, &env_after);
            if !changed.is_empty() {
                log(
                    &format!("ext-changed({})", changed.join(",")),
                    &self.decl,
                    us,
                );
            }
        }
        let added = match added_theorems(&self.env_before, &env_after) {
            Ok(aux) => aux,
            Err(why) => {
                log(why, &self.decl, us);
                return;
            }
        };
        // What the elaboration realized (equation and congruence lemmas, in order), then the
        // theorems it added (auxiliary lemmas, in order), then the module uses it recorded.
        let mut aux: Vec<Aux> = Vec::new();
        let mut seen = Names::default();
        for n in realized {
            if !seen.insert(name_key(n)) {
                continue;
            }
            if !crate::env::resolve_name::is_reserved_name(env_after.clone(), n.clone()) {
                log("skip-realize-unreserved", &self.decl, us);
                return;
            }
            if is_matcher_realization(&env_after, n) {
                log("skip-realize-matcher", &self.decl, us);
                return;
            }
            aux.push(Aux::Realize(n.clone()));
        }
        aux.extend(added);
        let uses = new_mod_uses(&self.env_before, &env_after);
        if log_enabled() && !uses.is_empty() {
            log(&format!("mod-uses({})", uses.len()), &self.decl, us);
        }
        aux.extend(uses);
        if log_enabled() {
            let realized: Vec<String> = aux
                .iter()
                .filter_map(|a| match a {
                    Aux::Realize(n) => Some(name_string(n)),
                    _ => None,
                })
                .collect();
            if !realized.is_empty() {
                log(
                    &format!("aux-realize({})", realized.join(",")),
                    &self.decl,
                    us,
                );
            }
        }
        let Some(dir) = dir() else {
            return;
        };
        let (Some(origin), Some(body_key)) = (self.origin.clone(), self.body_key.clone()) else {
            log("skip-ilean-origin", &self.decl, us);
            return;
        };
        // The terms the proof may share objects with, and those objects (spec 017 DEC-8: a hit
        // shares them again). `roots` keeps them alive while the map's addresses are used.
        let mut terms: Vec<&Expr> = vec![&body];
        for a in &aux {
            if let Aux::Thm { ty, val, .. } = a {
                terms.push(ty);
                terms.push(val);
            }
        }
        let (sources, roots) = {
            use crate::core::rt::CoreOps as _;
            let own: Names = aux
                .iter()
                .filter_map(|a| match a {
                    Aux::Thm { name, .. } => Some(name_key(name)),
                    _ => None,
                })
                .collect();
            // The header's type with its metavariables instantiated: the objects the theorem's type
            // is made of (`instantiateMVars` gives the instantiation each assigned metavariable
            // holds, which the elaboration's terms share).
            let header = {
                use crate::meta::basic::MetaOps as _;
                m.inner_mut().instantiate_mvars(self.header_ty.clone())
            };
            // What the entry records, never what the elaboration read (spec 031 FR88).
            let env = m.inner_mut().inner_mut().env();
            slean_record::unrecorded(|| entry_sources(&env, &header, &terms, &own))
        };
        let foreign = foreign_map(&roots, &terms);
        let encoded = encode_entry(
            &Entry {
                aux,
                body,
                refs: Vec::new(),
                checked_uses: Vec::new(),
                sources,
                foreign: Vec::new(),
                reads: Vec::new(),
            },
            foreign,
        );
        drop(roots);
        let Ok(enc) = encoded else {
            log("skip-encode", &self.decl, us);
            return;
        };
        // Written once the command's linters have run (`after_linters`), unless it printed.
        slean_base::printed::note(self.key.0);
        let path = self.key.path(dir);
        if register(
            m,
            &self.stx,
            &self.decl_stx,
            PendingKind::Store {
                key: self.key.0,
                path,
                data: enc,
                reads,
                decl: name_string(&self.decl),
                origin,
                body_key,
                envs: lean_obj::Shared::new(Prod::new(self.env_before.clone(), env_after.clone())),
            },
        ) {
            log("pend", &self.decl, us);
        } else {
            log("skip-range", &self.decl, us);
        }
    }
}

/// The names of the environment extensions whose state differs between `before` and `after`
/// (`after` extends `before`): the private states, then the server ones.
fn changed_extensions(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Vec<String> {
    use lean_types::lean::environment::{
        EnvExtension, EnvExtensionApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        VisibilityMapApi as _,
    };
    let exts: LArray<EnvExtension<Obj>> =
        lean_obj::monad::LeanRef::<LArray<EnvExtension<Obj>>>::new(
            crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .map(|r| r.get())
        .unwrap_or_else(LArray::new);
    let name_of = |i: usize| {
        exts.iter()
            .find(|e| e.idx().to_u64() == Some(i as u64))
            .map(|e| name_string(&lean_types::lean::environment::EnvExtensionApi::name(e).clone()))
            .unwrap_or_else(|| format!("#{i}"))
    };
    let mut out = Vec::new();
    let pairs = [
        (
            before.base().private().extensions(),
            after.base().private().extensions(),
            "",
        ),
        (
            before.server_base_exts(),
            after.server_base_exts(),
            "server:",
        ),
    ];
    for (b, a, tag) in pairs {
        for i in 0..a.len() {
            if b.get(i).map(|o| o.addr()) != a.get(i).map(|o| o.addr()) {
                out.push(format!("{tag}{}", name_of(i)));
            }
        }
    }
    out
}

/// The constants `e` names that the current branch does not hold, but for those in `own`; at
/// most five. A reserved name not on the branch is brought into scope by its action first
/// (`realizeConst`'s own check: it waits at most for that one realization).
/// The constants `terms` name, with the structure and constructors of each projection they hold
/// (the kernel reads them to check `Expr.proj`).
fn named_constants(core: &mut lean_types::monad::CoreM<'_>, terms: &[&Expr]) -> Vec<Name> {
    use crate::core::rt::CoreOps as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    let mut names = Vec::new();
    let mut seen = Names::default();
    let mut structs = Vec::new();
    for t in terms {
        constants_of(t, &mut names, &mut seen);
        proj_structs_of(t, &mut structs);
    }
    for s in structs {
        if seen.insert(name_key(&s)) {
            names.push(s.clone());
        }
        let ctors: Vec<Name> = match crate::env::environment::find_q(core.env(), s, true).get() {
            Some(ci) => match ci.view() {
                ConstantInfoView::InductInfo { val } => val.ctors().iter().cloned().collect(),
                _ => Vec::new(),
            },
            None => Vec::new(),
        };
        for c in ctors {
            if seen.insert(name_key(&c)) {
                names.push(c);
            }
        }
    }
    names
}

/// The structure names of the projections `e` holds (each once).
fn proj_structs_of(e: &Expr, out: &mut Vec<Name>) {
    let mut stack = vec![e.clone()];
    let mut visited: FxHashMap<usize, ()> = FxHashMap::default();
    let mut keep: Vec<Expr> = Vec::new();
    while let Some(e) = stack.pop() {
        if visited.insert(e.obj().addr(), ()).is_some() {
            continue;
        }
        keep.push(e.clone());
        if let ExprView::Proj { type_name, .. } = e.view() {
            if !out.contains(type_name) {
                out.push(type_name.clone());
            }
        }
        for (_, c) in children_of(&e) {
            stack.push(c);
        }
    }
}

/// The constants of `names` the environment lacks (`None` when an interrupt or a runtime
/// exception went to `uncaught`).
fn missing_constants(
    core: &mut lean_types::monad::CoreM<'_>,
    names: &[Name],
    own: &Names,
    uncaught: &mut Option<Exception>,
) -> Option<Vec<String>> {
    use crate::core::rt::CoreOps as _;
    let mut missing = Vec::new();
    for n in names {
        if crate::env::environment::contains(core.env(), n.clone(), true) {
            continue;
        }
        let s = name_string(n);
        if own.contains(&name_key(n)) {
            continue;
        }
        if crate::env::resolve_name::is_reserved_name(core.env(), n.clone()) {
            let realized = or_miss(core, uncaught, |core| {
                crate::meta::reserved_name_action::execute_reserved_name_action(core, n.clone())
            });
            if uncaught.is_some() {
                return None;
            }
            if realized.is_some() && crate::env::environment::contains(core.env(), n.clone(), true)
            {
                continue;
            }
        }
        missing.push(s);
        if missing.len() == 5 {
            break;
        }
    }
    Some(missing)
}

/// A kernel exception's kind, and the constant of an unknown-constant error (for the log).
fn exception_summary(e: &lean_types::lean::environment::Exception) -> String {
    use lean_types::lean::environment::ExceptionView as V;
    match e.view() {
        V::UnknownConstant { name, .. } => format!("unknownConstant {}", name_string(name)),
        V::AlreadyDeclared { name, .. } => format!("alreadyDeclared {}", name_string(name)),
        V::DeclTypeMismatch { .. } => "declTypeMismatch".into(),
        V::DeclHasMVars { .. } => "declHasMVars".into(),
        V::DeclHasFVars { .. } => "declHasFVars".into(),
        V::FunExpected { .. } => "funExpected".into(),
        V::TypeExpected { .. } => "typeExpected".into(),
        V::LetTypeMismatch { .. } => "letTypeMismatch".into(),
        V::ExprTypeMismatch { .. } => "exprTypeMismatch".into(),
        V::AppTypeMismatch { .. } => "appTypeMismatch".into(),
        V::Other { msg } => format!("other: {}", msg.as_str()),
        V::DeterministicTimeout => "deterministicTimeout".into(),
        V::Interrupted => "interrupted".into(),
        _ => "other".into(),
    }
}

/// The constants `e` names, each once, in the order met.
fn constants_of(e: &Expr, out: &mut Vec<Name>, seen: &mut Names) {
    let mut stack = vec![e.clone()];
    let mut visited: FxHashMap<usize, ()> = FxHashMap::default();
    let mut keep: Vec<Expr> = Vec::new();
    while let Some(e) = stack.pop() {
        if visited.insert(e.obj().addr(), ()).is_some() {
            continue;
        }
        keep.push(e.clone());
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                if seen.insert(name_key(decl_name)) {
                    out.push(decl_name.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(r#fn.clone());
                stack.push(arg.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(r#type.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
    }
}

/// The theorems the elaboration added (in `after`, added on this branch after `before`'s last
/// constant), oldest first: auxiliary lemmas (`mkAuxTheorem`'s `_proof_i`, simp's `_simp_i_j`,
/// abel's `_abel_i`). Realized reserved names are left to the recorded realizations, which
/// make them again; any other kind of added declaration (an auxiliary definition, a matcher)
/// is not stored.
fn added_theorems(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Result<Vec<Aux>, &'static str> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, TheoremValApi as _,
    };
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let _ = (before, after);
    let mut added: Vec<(u64, Name)> = {
        use lean_obj::Value as _;
        use slean_rt::containers::phash_map::PersistentHashMapExt as _;
        let base = before.const_gen().to_u64().unwrap_or(u64::MAX);
        let map =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::cast_ref(
                after.const_added_gens(),
            );
        map.foldl(Vec::new(), |mut acc, k, v| {
            let g = v.to_u64().unwrap_or(u64::MAX);
            if g > base {
                acc.push((g, k.clone()));
            }
            acc
        })
    };
    added.sort_by_key(|(g, _)| *g);
    let mut out = Vec::new();
    for (_, n) in added {
        if crate::env::resolve_name::is_reserved_name(after.clone(), n.clone()) {
            continue;
        }
        let info = crate::env::environment::find_q(after.clone(), n.clone(), true);
        let Some(info) = info.get() else {
            return Err("skip-aux-unknown");
        };
        match info.view() {
            ConstantInfoView::ThmInfo { val } => {
                let cv = val.to_constant_val();
                out.push(Aux::Thm {
                    name: n.clone(),
                    lparams: cv.level_params().iter().cloned().collect(),
                    ty: cv.r#type().clone(),
                    val: val.value().clone(),
                    side: thm_side(before, after, &n),
                });
            }
            _ => return Err("skip-aux-kind"),
        }
    }
    Ok(out)
}

/// The scratch kernel environment of [`Probe::kernel_precheck`]: `env`'s base plus the
/// constants the `roots` need (transitively, each after what it needs) that the base lacks, after
/// the entry's auxiliary theorems, each added by `check` (the kernel's check, its value included).
/// An auxiliary theorem `env` already declares is not the entry's to add (the replay keeps the
/// declaration there): the proof is checked against that declaration.
fn scratch_kernel_env(
    env: &lean_types::lean::environment::LeanEnvironment,
    roots: &[&Expr],
    aux: &[Aux],
    check: &mut dyn FnMut(
        lean_types::lean::environment::KernelEnvironment,
        &Declaration,
    ) -> Result<lean_types::lean::environment::KernelEnvironment, String>,
) -> Result<lean_types::lean::environment::KernelEnvironment, String> {
    use lean_types::lean::environment::{LeanEnvironmentApi as _, VisibilityMapApi as _};
    let mut s = Scratch {
        env,
        kenv: env.base().private().clone(),
        seen: Names::default(),
    };
    for a in aux {
        if let Aux::Thm {
            name,
            lparams,
            ty,
            val,
            ..
        } = a
        {
            // The same test as the replay's, which adds the theorem only when it is missing.
            if crate::env::environment::contains(env.clone(), name.clone(), true) {
                s.need(name)?;
                continue;
            }
            s.seen.insert(name_key(name));
            s.need_expr(ty)?;
            s.need_expr(val)?;
            if !s.has(name) {
                let d = Declaration::thm_decl(TheoremVal::mk(
                    ConstantVal::mk(name.clone(), List::from_vec(lparams.clone()), ty.clone()),
                    val.clone(),
                    List::from_vec(vec![name.clone()]),
                ));
                s.kenv = check(s.kenv.clone(), &d)?;
            }
        }
    }
    for r in roots {
        s.need_expr(r)?;
    }
    Ok(s.kenv)
}

fn axiom_of(cv: ConstantVal) -> Declaration {
    use lean_types::lean::declaration::{AxiomVal, AxiomValApi as _};
    Declaration::axiom_decl(AxiomVal::mk(cv, false))
}

/// A kernel environment being filled from an elaboration environment's view.
struct Scratch<'a> {
    env: &'a lean_types::lean::environment::LeanEnvironment,
    kenv: lean_types::lean::environment::KernelEnvironment,
    // Names added or being added (a mutual block, a definition naming itself through another).
    seen: Names,
}

impl Scratch<'_> {
    fn has(&self, n: &Name) -> bool {
        use lean_types::lean::environment::KernelEnvironmentApi as _;
        use slean_rt::containers::const_map::ConstMapExt as _;
        self.kenv.constants_unrecorded().contains(n)
    }

    fn add(&mut self, d: &Declaration) -> Result<(), String> {
        use lean_types::init::prelude::ExceptView;
        let add = lean_types::externs::lean::environment::environment_add_decl_without_checking_; // the kernel's entry (`lean_add_decl_without_checking`)
        let r = add(self.kenv.clone(), d);
        match r.view() {
            ExceptView::Ok { a0 } => {
                self.kenv = a0.clone();
                Ok(())
            }
            ExceptView::Error { a0 } => Err(format!("reject-scratch({})", exception_summary(a0))),
        }
    }

    fn need_expr(&mut self, e: &Expr) -> Result<(), String> {
        let mut names = Vec::new();
        let mut local = Names::default();
        constants_of(e, &mut names, &mut local);
        for n in names {
            self.need(&n)?;
        }
        Ok(())
    }

    /// `n` in the kernel environment, after everything its type (and value, for a definition)
    /// names.
    fn need(&mut self, n: &Name) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::declaration::{
            AxiomValApi as _, ConstantInfoView, ConstantValApi as _, ConstructorValApi as _,
            DefinitionValApi as _, InductiveValApi as _, OpaqueValApi as _, RecursorValApi as _,
        };
        use lean_types::lean::environment::{
            AsyncConstApi as _, AsyncConstantInfoApi as _, ConstantKind,
        };
        if self.has(n) || !self.seen.insert(name_key(n)) {
            return Ok(());
        }
        // A theorem or axiom of this file: its statement, without waiting for its proof.
        let ac = crate::env::environment::find_async_const_q(self.env.clone(), n.clone(), true);
        if let Some(ac) = ac.get() {
            let info = ac.const_info();
            if matches!(info.kind(), ConstantKind::Thm | ConstantKind::Axiom) {
                let sig = info.sig().get().clone();
                self.need_expr(sig.r#type())?;
                return self.add(&axiom_of(sig));
            }
        }
        let info = crate::env::environment::find_q(self.env.clone(), n.clone(), false);
        let Some(info) = info.get() else {
            return Err(format!("reject-scratch-unknown({})", name_string(n)));
        };
        match info.view() {
            ConstantInfoView::DefnInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.need_expr(val.value())?;
                self.add(&Declaration::defn_decl(val.clone()))
            }
            ConstantInfoView::OpaqueInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.need_expr(val.value())?;
                self.add(&Declaration::opaque_decl(val.clone()))
            }
            ConstantInfoView::ThmInfo { val } => {
                let cv = val.to_constant_val().clone();
                self.need_expr(cv.r#type())?;
                self.add(&axiom_of(cv))
            }
            ConstantInfoView::AxiomInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.add(&Declaration::axiom_decl(val.clone()))
            }
            // An inductive type of this file, or its constructor or recursor: its whole mutual
            // block, from which the kernel makes the recursors again.
            ConstantInfoView::InductInfo { val } => self.need_inductive(val.all()),
            ConstantInfoView::CtorInfo { val } => {
                let ind =
                    crate::env::environment::find_q(self.env.clone(), val.induct().clone(), false);
                match ind.get().map(|i| i.view()) {
                    Some(ConstantInfoView::InductInfo { val }) => self.need_inductive(val.all()),
                    _ => Err(format!("reject-scratch-kind({})", name_string(n))),
                }
            }
            ConstantInfoView::RecInfo { val } => self.need_inductive(val.all()),
            _ => Err(format!("reject-scratch-kind({})", name_string(n))),
        }
    }

    /// The mutual block `all` (its types, constructors and recursors), after what they name.
    fn need_inductive(&mut self, all: &List<Name>) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::declaration::{
            ConstantInfoView, ConstantValApi as _, Constructor, ConstructorApi as _,
            ConstructorValApi as _, InductiveType, InductiveTypeApi as _, InductiveValApi as _,
        };
        if all.iter().next().is_some_and(|t| self.has(t)) {
            return Ok(());
        }
        let mut types = Vec::new();
        let mut needed = Vec::new();
        let mut header: Option<(List<Name>, Nat, bool)> = None;
        for t in all.iter() {
            self.seen.insert(name_key(t));
            let info = crate::env::environment::find_q(self.env.clone(), t.clone(), false);
            let Some(info) = info.get() else {
                return Err(format!("reject-scratch-unknown({})", name_string(t)));
            };
            let ConstantInfoView::InductInfo { val } = info.view() else {
                return Err(format!("reject-scratch-kind({})", name_string(t)));
            };
            let cv = val.to_constant_val();
            if header.is_none() {
                header = Some((
                    cv.level_params().clone(),
                    val.num_params().clone(),
                    val.is_unsafe(),
                ));
            }
            needed.push(cv.r#type().clone());
            let mut ctors = Vec::new();
            for c in val.ctors().iter() {
                self.seen.insert(name_key(c));
                let ci = crate::env::environment::find_q(self.env.clone(), c.clone(), false);
                let Some(ci) = ci.get() else {
                    return Err(format!("reject-scratch-unknown({})", name_string(c)));
                };
                let ConstantInfoView::CtorInfo { val: cval } = ci.view() else {
                    return Err(format!("reject-scratch-kind({})", name_string(c)));
                };
                let cty = cval.to_constant_val().r#type().clone();
                needed.push(cty.clone());
                ctors.push(Constructor::mk(c.clone(), cty));
            }
            types.push(InductiveType::mk(
                t.clone(),
                cv.r#type().clone(),
                List::from_vec(ctors),
            ));
            // The recursor too: the kernel makes it, under this name.
            self.seen
                .insert(name_key(&Name::str(t.clone(), LString::new("rec"))));
        }
        for e in &needed {
            self.need_expr(e)?;
        }
        let Some((lparams, nparams, is_unsafe)) = header else {
            return Err("reject-scratch-empty-inductive".to_string());
        };
        self.add(&Declaration::induct_decl(
            lparams,
            nparams,
            List::from_vec(types),
            is_unsafe,
        ))
    }
}

/// Whether `n` is a matcher's splitter or equation in `env` (`isMatchEqName?`,
/// `isMatchCongrEqName?`): the split tactic realizes those itself, and a replay through the
/// reserved-name action does not reproduce it (the splitter is a compiled definition), so a body
/// that realized one is not stored.
fn is_matcher_realization(env: &lean_types::lean::environment::LeanEnvironment, n: &Name) -> bool {
    use crate::meta_match::match_::match_eqs::private_entries as entries;
    use lean_types::OptionApi as _;
    entries::is_match_eq_name_q(env.clone(), n.clone())
        .get()
        .is_some()
        || entries::is_match_congr_eq_name_q(env.clone(), n.clone())
            .get()
            .is_some()
}

// -------------------------------------------------------------------------------------------------
// The body's references (`.ilean`): what `Lean.Server.findModuleRefs` reads from the body's info
// trees (identifier, field and option references with original positions, and the free
// variables' aliases), recorded with an entry and pushed again under the body's info node on a
// hit, so that a cached body's module writes the `.ilean` an uncached one does.

/// A name as plain data, held across threads.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Comp {
    Str(String),
    Num(u64),
}

fn comps(n: &Name) -> Vec<Comp> {
    let mut out = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Str { pre, str } => {
                out.push(Comp::Str(str.as_str().to_string()));
                pre.clone()
            }
            NameView::Num { pre, i } => {
                out.push(Comp::Num(i.to_u64().unwrap_or(u64::MAX)));
                pre.clone()
            }
            _ => break,
        };
        cur = next;
    }
    out.reverse();
    out
}

fn of_comps(cs: &[Comp]) -> Name {
    cs.iter().fold(Name::anonymous(), |pre, c| match c {
        Comp::Str(s) => Name::str(pre, LString::new(s)),
        Comp::Num(i) => Name::num(pre, Nat::from_u64(*i)),
    })
}

/// Where the body's free variables come from: the name generator at the probe (the body
/// elaborates in its own task, whose generator is a child of the command's: the names it makes
/// are the same under another prefix when the elaboration is) and the telescope's free
/// variables.
#[derive(Clone)]
struct Origin {
    prefix: Vec<Comp>,
    idx: u64,
    telescope: Vec<Vec<Comp>>,
}

fn origin(m: &mut TermM<'_>, fvars: &LArray<Expr>) -> Option<Origin> {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::expr::FVarIdApi as _;
    let ngen = m.inner_mut().inner_mut().with_state(|s| s.ngen().clone());
    let mut telescope = Vec::with_capacity(fvars.len());
    for x in fvars.iter() {
        match x.view() {
            ExprView::Fvar { fvar_id } => telescope.push(comps(fvar_id.name())),
            _ => return None,
        }
    }
    Some(Origin {
        prefix: comps(ngen.name_prefix()),
        idx: ngen.idx().to_u64()?,
        telescope,
    })
}

impl Origin {
    /// The index under this origin's prefix of a free variable the body's elaboration made.
    fn fresh_index(&self, id: &[Comp]) -> Option<u64> {
        let n = self.prefix.len();
        if id.len() <= n || id[..n] != self.prefix[..] {
            return None;
        }
        match id[n] {
            Comp::Num(k) if k >= self.idx => Some(k),
            _ => None,
        }
    }
    /// Whether `id` is one of the telescope's free variables or one the body's elaboration made.
    fn covers(&self, id: &[Comp]) -> bool {
        self.telescope.iter().any(|t| t == id) || self.fresh_index(id).is_some()
    }
    /// The free variable `id`, named under `from`, as this origin names it.
    fn rename(&self, from: &Origin, id: &[Comp]) -> Option<Vec<Comp>> {
        if let Some(i) = from.telescope.iter().position(|t| t == id) {
            return self.telescope.get(i).cloned();
        }
        let k = from.fresh_index(id)?;
        let mut out = self.prefix.clone();
        out.push(Comp::Num(k - from.idx + self.idx));
        out.extend_from_slice(&id[from.prefix.len() + 1..]);
        Some(out)
    }
}

/// What identifies a syntax node within a body: its kind (an atom's or identifier's text) and
/// its range.
type StxKey = (String, u64, u64);

fn stx_key(stx: &Syntax) -> Option<StxKey> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let r = crate::data::vocab::syntax::get_range_q(stx, false);
    let r = r.get()?;
    let tag = match stx.view() {
        SyntaxView::Node { kind, .. } => format!("node:{}", name_string(kind)),
        SyntaxView::Atom { val, .. } => format!("atom:{}", val.as_str()),
        SyntaxView::Ident { val, .. } => format!("ident:{}", name_string(val)),
        _ => return None,
    };
    Some((
        tag,
        r.start().byte_idx().to_u64()?,
        r.stop().byte_idx().to_u64()?,
    ))
}

/// Syntax of `shape` with original positions `pos..end` (empty leading and trailing whitespace):
/// what `.ilean` and the linters read of a reference's syntax.
fn ref_syntax(shape: &Shape, pos: u64, end: u64) -> Syntax {
    use lean_types::init::prelude::{
        PosRaw, PosRawApi as _, SourceInfo, SourceInfoApi as _, SubstringRaw, SubstringRawApi as _,
        SyntaxApi as _,
    };
    let at = |p: u64| PosRaw::mk(Nat::from_u64(p));
    let empty = |p: u64| SubstringRaw::mk(LString::new(""), at(p), at(p));
    let info = SourceInfo::original(empty(pos), at(pos), empty(end), at(end));
    match shape {
        Shape::Ident(n) => Syntax::ident(info, empty(0), n.clone(), List::nil()),
        Shape::Atom(n) => Syntax::atom(info, atom_text(n)),
        Shape::Node(k) => Syntax::node(info, k.clone(), LArray::new()),
    }
}

/// `stx.getHeadInfo matches .original ..`.
fn head_original(stx: &Syntax) -> bool {
    fn head(stx: &Syntax) -> Option<bool> {
        use lean_types::init::prelude::SourceInfoView;
        let info = match stx.view() {
            SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => info,
            SyntaxView::Node { info, args, .. } => {
                if matches!(info.view(), SourceInfoView::None) {
                    return args.iter().find_map(head);
                }
                info
            }
            _ => return None,
        };
        Some(matches!(info.view(), SourceInfoView::Original { .. }))
    }
    head(stx).unwrap_or(false)
}

/// A reference of the body: its info's kind and data, and its syntax node's path in the body.
enum RefInfo {
    /// A `TermInfo` on a constant (`konst`: its name; `.ilean` reads no more) or a free
    /// variable (`fvar`).
    Term {
        elaborator: Name,
        konst: Option<Name>,
        fvar: Option<Vec<Comp>>,
        binder: bool,
        displayable: bool,
    },
    Field {
        proj: Name,
        field: Name,
    },
    Opt {
        option: Name,
        decl: Name,
    },
}

/// The syntax a reference's info sits on, as `.ilean` and the linters read it: an identifier
/// (its name), an atom (its text) or a node (its kind).
enum Shape {
    Ident(Name),
    Atom(Name),
    Node(Name),
}

/// A reference: its info, and its syntax's shape and range as byte offsets from the body's start
/// (the key covers the declaration's text, so the offsets hold on a hit).
struct RefRec {
    info: RefInfo,
    shape: Shape,
    rel: (u64, u64),
}

/// An `FVarAliasInfo` of the body.
struct AliasRec {
    user_name: Name,
    id: Vec<Comp>,
    base: Vec<Comp>,
}

/// The references of the body whose key is `body_key` in the command's info trees, encoded; an
/// error when one cannot be pushed again on a hit.
fn collect_refs(
    m: &mut lean_types::monad::CommandM<'_>,
    body_key: &StxKey,
    origin: &Origin,
) -> Result<Vec<u8>, &'static str> {
    use crate::elab::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::{
        ElabInfoApi as _, FVarAliasInfoApi as _, FieldInfoApi as _, InfoStateApi as _,
        InfoTreeView, InfoView, OptionInfoApi as _, TermInfoApi as _,
    };
    use lean_types::lean::expr::FVarIdApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let trees = m.get_info_state().trees().clone();
    let mut refs: Vec<RefRec> = Vec::new();
    let mut aliases: Vec<AliasRec> = Vec::new();
    let mut err: Option<&'static str> = None;
    // The shape and offsets of a node's syntax when it is an original one inside the body.
    let place = |stx: &Syntax| -> Option<(Shape, (u64, u64))> {
        if !head_original(stx) {
            return None;
        }
        let (_, s, e) = stx_key(stx)?;
        if s < body_key.1 || body_key.2 < e {
            return None;
        }
        let shape = match stx.view() {
            SyntaxView::Ident { val, .. } => Shape::Ident(val.clone()),
            SyntaxView::Atom { val, .. } => Shape::Atom(Name::str(Name::anonymous(), val.clone())),
            SyntaxView::Node { kind, .. } => Shape::Node(kind.clone()),
            _ => return None,
        };
        Some((shape, (s - body_key.1, e - body_key.1)))
    };
    fn walk(t: &InfoTree, f: &mut dyn FnMut(&lean_types::lean::elab::info_tree::types::Info)) {
        match t.view() {
            InfoTreeView::Context { t, .. } => walk(t, f),
            InfoTreeView::Node { i, children } => {
                children.foldl((), |(), c| walk(c, f));
                f(i);
            }
            _ => {}
        }
    }
    let mut visit = |i: &lean_types::lean::elab::info_tree::types::Info| match i.view() {
        InfoView::OfTermInfo { i: ti } => {
            let (konst, fvar) = match ti.expr().view() {
                ExprView::Const { decl_name, .. } => (Some(decl_name.clone()), None),
                ExprView::Fvar { fvar_id } => (None, Some(comps(fvar_id.name()))),
                _ => return,
            };
            let Some((shape, rel)) = place(ti.to_elab_info().stx()) else {
                return;
            };
            if let Some(id) = &fvar {
                if !origin.covers(id) {
                    err.get_or_insert("skip-ilean-fvar");
                    return;
                }
            }
            refs.push(RefRec {
                info: RefInfo::Term {
                    elaborator: ti.to_elab_info().elaborator().clone(),
                    konst,
                    fvar,
                    binder: ti.is_binder(),
                    displayable: ti.is_displayable_term(),
                },
                shape,
                rel,
            });
        }
        InfoView::OfFieldInfo { i: fi } => {
            if let Some((shape, rel)) = place(fi.stx()) {
                refs.push(RefRec {
                    info: RefInfo::Field {
                        proj: fi.proj_name().clone(),
                        field: fi.field_name().clone(),
                    },
                    shape,
                    rel,
                });
            }
        }
        InfoView::OfOptionInfo { i: oi } => {
            if let Some((shape, rel)) = place(oi.stx()) {
                refs.push(RefRec {
                    info: RefInfo::Opt {
                        option: oi.option_name().clone(),
                        decl: oi.decl_name().clone(),
                    },
                    shape,
                    rel,
                });
            }
        }
        InfoView::OfDocElabInfo { i: di } => {
            use lean_types::lean::elab::info_tree::types::DocElabInfoApi as _;
            if place(di.to_elab_info().stx()).is_some() {
                err.get_or_insert("skip-ilean-doc");
            }
        }
        InfoView::OfFVarAliasInfo { i: ai } => {
            let id = comps(ai.id().name());
            // The body's own aliases: those of the free variables its elaboration made.
            if origin.fresh_index(&id).is_some() {
                let base = comps(ai.base_id().name());
                if !origin.covers(&base) {
                    err.get_or_insert("skip-ilean-fvar");
                    return;
                }
                aliases.push(AliasRec {
                    user_name: ai.user_name().clone(),
                    id,
                    base,
                });
            }
        }
        _ => {}
    };
    trees.foldl((), |(), t| walk(t, &mut visit));
    if let Some(e) = err {
        return Err(e);
    }
    encode_refs(origin, &refs, &aliases).map_err(|_| "skip-ilean-encode")
}

const R_ORIGIN: u64 = 0;
const R_REF: u64 = 1;
const R_ALIAS: u64 = 2;

fn encode_refs(
    origin: &Origin,
    refs: &[RefRec],
    aliases: &[AliasRec],
) -> Result<Vec<u8>, Unsupported> {
    let mut enc = Enc::new();
    let mut parts: Vec<(u64, Vec<u64>)> = Vec::new();
    let mut ids = vec![enc.name(&of_comps(&origin.prefix)) as u64, origin.idx];
    ids.push(origin.telescope.len() as u64);
    for t in &origin.telescope {
        ids.push(enc.name(&of_comps(t)) as u64);
    }
    parts.push((R_ORIGIN, ids));
    for r in refs {
        let mut ids: Vec<u64> = Vec::new();
        match &r.info {
            RefInfo::Term {
                elaborator,
                konst,
                fvar,
                binder,
                displayable,
            } => {
                let flags = (*binder as u64) | ((*displayable as u64) << 1);
                let (kind, payload) = match (konst, fvar) {
                    (Some(n), _) => (0, enc.name(n) as u64),
                    (None, Some(id)) => (1, enc.name(&of_comps(id)) as u64),
                    (None, None) => return Err(Unsupported),
                };
                ids.extend([kind, flags, enc.name(elaborator) as u64, payload]);
            }
            RefInfo::Field { proj, field } => {
                ids.extend([2, 0, enc.name(proj) as u64, enc.name(field) as u64]);
            }
            RefInfo::Opt { option, decl } => {
                ids.extend([3, 0, enc.name(option) as u64, enc.name(decl) as u64]);
            }
        }
        let (sk, sn) = match &r.shape {
            Shape::Ident(n) => (0, n),
            Shape::Atom(n) => (1, n),
            Shape::Node(n) => (2, n),
        };
        ids.extend([sk, enc.name(sn) as u64, r.rel.0, r.rel.1]);
        parts.push((R_REF, ids));
    }
    for a in aliases {
        parts.push((
            R_ALIAS,
            vec![
                enc.name(&a.user_name) as u64,
                enc.name(&of_comps(&a.id)) as u64,
                enc.name(&of_comps(&a.base)) as u64,
            ],
        ));
    }
    enc.out.push(T_TRAILER);
    enc.var(parts.len() as u64);
    for (kind, ids) in parts {
        enc.var(kind);
        enc.var(ids.len() as u64);
        for i in ids {
            enc.var(i);
        }
    }
    Ok(enc.out)
}

/// The decoded references: the origin they were recorded under, the references, the aliases.
struct Refs {
    origin: Origin,
    refs: Vec<RefRec>,
    aliases: Vec<AliasRec>,
}

fn decode_refs(bytes: &[u8]) -> Option<Refs> {
    let mut d = Dec {
        b: bytes,
        at: 0,
        objs: Vec::new(),
        foreign: Vec::new(),
    };
    while *bytes.get(d.at)? != T_TRAILER {
        let o = d.record()?;
        d.objs.push(o);
    }
    d.at += 1;
    let n = d.var()? as usize;
    let mut origin: Option<Origin> = None;
    let mut refs = Vec::new();
    let mut aliases = Vec::new();
    for _ in 0..n {
        let kind = d.var()?;
        let k = d.var()? as usize;
        let mut ids = Vec::with_capacity(k);
        for _ in 0..k {
            ids.push(d.var()?);
        }
        let obj = |i: usize| d.objs.get(*ids.get(i)? as usize).cloned();
        let name = |i: usize| obj(i).map(Name::from_obj);
        match kind {
            R_ORIGIN => {
                let nt = *ids.get(2)? as usize;
                let mut telescope = Vec::with_capacity(nt);
                for j in 0..nt {
                    telescope.push(comps(&name(3 + j)?));
                }
                origin = Some(Origin {
                    prefix: comps(&name(0)?),
                    idx: *ids.get(1)?,
                    telescope,
                });
            }
            R_REF => {
                let (rk, flags) = (*ids.first()?, *ids.get(1)?);
                let info = match rk {
                    0 | 1 => RefInfo::Term {
                        elaborator: name(2)?,
                        konst: if rk == 0 { Some(name(3)?) } else { None },
                        fvar: if rk == 1 {
                            Some(comps(&name(3)?))
                        } else {
                            None
                        },
                        binder: flags & 1 != 0,
                        displayable: flags & 2 != 0,
                    },
                    2 => RefInfo::Field {
                        proj: name(2)?,
                        field: name(3)?,
                    },
                    3 => RefInfo::Opt {
                        option: name(2)?,
                        decl: name(3)?,
                    },
                    _ => return None,
                };
                let sn = name(5)?;
                let shape = match *ids.get(4)? {
                    0 => Shape::Ident(sn),
                    1 => Shape::Atom(sn),
                    2 => Shape::Node(sn),
                    _ => return None,
                };
                refs.push(RefRec {
                    info,
                    shape,
                    rel: (*ids.get(6)?, *ids.get(7)?),
                });
            }
            R_ALIAS => aliases.push(AliasRec {
                user_name: name(0)?,
                id: comps(&name(1)?),
                base: comps(&name(2)?),
            }),
            _ => return None,
        }
    }
    Some(Refs {
        origin: origin?,
        refs,
        aliases,
    })
}

/// The info nodes of the references `bytes` records, on the body `stx` and named under
/// `origin`: the children of a hit's body info node.
fn replay_refs(
    m: &mut TermM<'_>,
    bytes: &[u8],
    stx: &Syntax,
    origin: &Origin,
) -> Option<PersistentArray<InfoTree>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi as _, FVarAliasInfo, FVarAliasInfoApi as _, FieldInfo,
        FieldInfoApi as _, Info, InfoApi as _, InfoTreeApi as _, OptionInfo, OptionInfoApi as _,
        TermInfo, TermInfoApi as _,
    };
    use lean_types::lean::expr::{FVarId, FVarIdApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let r = decode_refs(bytes)?;
    let lctx = m.inner().lctx().clone();
    let fvar = |id: &[Comp]| -> Option<FVarId> {
        Some(FVarId::mk(of_comps(&origin.rename(&r.origin, id)?)))
    };
    let leaf = |info: Info| InfoTree::node(info, PersistentArray::<InfoTree>::empty());
    let (_, base, _) = stx_key(stx)?;
    let mut children = PersistentArray::<InfoTree>::empty();
    for rec in &r.refs {
        let node = ref_syntax(&rec.shape, base + rec.rel.0, base + rec.rel.1);
        let info = match &rec.info {
            RefInfo::Term {
                elaborator,
                konst,
                fvar: id,
                binder,
                displayable,
            } => {
                let e = match (konst, id) {
                    (Some(n), _) => Expr::r#const(n.clone(), List::nil()),
                    (None, Some(id)) => Expr::fvar(fvar(id)?),
                    (None, None) => return None,
                };
                Info::of_term_info(TermInfo::mk(
                    ElabInfo::mk(elaborator.clone(), node),
                    lctx.clone(),
                    lean_types::Option::none(),
                    e,
                    *binder,
                    *displayable,
                ))
            }
            RefInfo::Field { proj, field } => Info::of_field_info(FieldInfo::mk(
                proj.clone(),
                field.clone(),
                lctx.clone(),
                Expr::r#const(proj.clone(), List::nil()),
                node,
            )),
            RefInfo::Opt { option, decl } => {
                Info::of_option_info(OptionInfo::mk(node, option.clone(), decl.clone()))
            }
        };
        children = children.push(leaf(info));
    }
    for a in &r.aliases {
        let info = Info::of_f_var_alias_info(FVarAliasInfo::mk(
            a.user_name.clone(),
            fvar(&a.id)?,
            fvar(&a.base)?,
        ));
        children = children.push(leaf(info));
    }
    Some(children)
}

/// Whether the run writes its module's file: each run's own (spec 044 FR3), as each `lean`
/// process's is; in a process of sessions, one run's `-o` decided where another run's entries went.
static WRITES_MODULE: lean_obj::session::SessionLocal<std::sync::atomic::AtomicBool> =
    lean_obj::session::SessionLocal::new();

/// Called by `runFrontend` with whether it writes the module's file (`-o`): only then are the
/// entries the process stores handed to the module's `.slean` (`native_slean::add_proof_entries`,
/// held in memory until the module is written). A process that writes none (`verify-batch`'s
/// warm pool, `lean` without `-o`) would otherwise hold every stored entry until it exits.
pub fn set_writes_module(writes: bool) {
    WRITES_MODULE.with(|w| w.store(writes, std::sync::atomic::Ordering::Relaxed));
}

/// Whether the run writes its module's file ([`set_writes_module`]).
pub fn writes_module() -> bool {
    WRITES_MODULE.with(|w| w.load(std::sync::atomic::Ordering::Relaxed))
}

// -------------------------------------------------------------------------------------------------
// The command's linters over cached bodies.

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct LineCol(u64, u64);

enum PendingKind {
    /// A body served from the cache: its tactics left no info trees, so what the linters log
    /// inside its declaration is theirs to drop.
    Hit,
    /// A stored body's entry, written only if the command logs nothing inside the body and its
    /// linters nothing inside the declaration.
    Store {
        key: [u8; 32],
        path: PathBuf,
        data: Vec<u8>,
        /// spec 017 FR48: the elaboration's reads ([`encode_reads`]).
        reads: Vec<u8>,
        decl: String,
        origin: Origin,
        body_key: StxKey,
        /// The environment before and after the elaboration: their `checked` module uses,
        /// read once the command's tasks finished (`after_linters`), are what the entry replays
        /// into `checked`.
        envs: lean_obj::Shared<
            Prod<
                lean_types::lean::environment::LeanEnvironment,
                lean_types::lean::environment::LeanEnvironment,
            >,
        >,
    },
}

struct Pending {
    file: String,
    // The body's range.
    start: LineCol,
    stop: LineCol,
    // The declaration's range.
    decl_start: LineCol,
    decl_stop: LineCol,
    kind: PendingKind,
}

static PENDING: crate::sync::Mutex<Vec<Pending>> = crate::sync::Mutex::new(Vec::new());

fn line_col(p: &lean_types::lean::data::position::Position) -> LineCol {
    use lean_types::lean::data::position::PositionApi as _;
    LineCol(
        p.line().to_u64().unwrap_or(u64::MAX),
        p.column().to_u64().unwrap_or(u64::MAX),
    )
}

fn stx_range(
    file_map: &lean_types::lean::data::position::FileMap,
    stx: &Syntax,
) -> Option<(LineCol, LineCol)> {
    use lean_types::OptionApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let r = crate::data::vocab::syntax::get_range_q(stx, true);
    let r = r.get()?;
    let s = crate::data::data::position::to_position(file_map.clone(), r.start());
    let e = crate::data::data::position::to_position(file_map.clone(), r.stop());
    Some((line_col(&s), line_col(&e)))
}

fn register(m: &mut TermM<'_>, stx: &Syntax, decl_stx: &Syntax, kind: PendingKind) -> bool {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().inner().ctx().to_cold();
    let Some((start, stop)) = stx_range(cold.file_map(), stx) else {
        return false;
    };
    let Some((decl_start, decl_stop)) = stx_range(cold.file_map(), decl_stx) else {
        return false;
    };
    let file = cold.file_name().as_str().to_string();
    PENDING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(Pending {
            file,
            start,
            stop,
            decl_start,
            decl_stop,
            kind,
        });
    true
}

/// The number of unreported messages before a command's linters run (what `after_linters`
/// counts from).
pub fn linters_mark(m: &mut lean_types::monad::CommandM<'_>) -> usize {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    if dir().is_none() {
        return 0;
    }
    m.with_state(|s| {
        crate::data::data::persistent_array::to_array(&PersistentArray::<Obj>::from_obj(
            s.messages().unreported().clone().into_obj(),
        ))
        .len()
    })
}

/// After the linters of the command `stx` ran (spec 017 FR48): the messages they logged from
/// `mark` on inside a declaration whose body was served from the cache are dropped (its body
/// left no info trees for them to read, e.g. the unused-variables linter with
/// `analyzeTactics`), and a stored body's entry is written only if the command logged nothing
/// inside the body and its linters nothing inside the declaration (the key covers the whole
/// declaration, so a hit's uncached run would log nothing there either).
pub fn after_linters(m: &mut lean_types::monad::CommandM<'_>, stx: &Syntax, mark: usize) {
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::message::{BaseMessageApi as _, MessageLogApi as _};
    if dir().is_none() {
        return;
    }
    let mine: Vec<Pending> = {
        let mut pending = PENDING.lock().unwrap_or_else(|e| e.into_inner());
        if pending.is_empty() {
            return;
        }
        let ctx = m.ctx();
        let file = ctx.file_name().as_str().to_string();
        let Some((cs, ce)) = stx_range(ctx.file_map(), stx) else {
            return;
        };
        let (mine, rest): (Vec<Pending>, Vec<Pending>) = std::mem::take(&mut *pending)
            .into_iter()
            .partition(|p| p.file == file && cs <= p.decl_start && p.decl_stop <= ce);
        *pending = rest;
        mine
    };
    if mine.is_empty() {
        return;
    }
    let log = m.with_state(|s| s.messages().clone());
    let unreported = crate::data::data::persistent_array::to_array(
        &PersistentArray::<Obj>::from_obj(log.unreported().clone().into_obj()),
    );
    let at = |msg: &Obj| {
        let msg = lean_types::lean::message::BaseMessage::<lean_types::lean::message::MessageData>::from_obj(msg.clone());
        line_col(msg.pos())
    };
    let in_body = |msg: &Obj, p: &Pending| (p.start..=p.stop).contains(&at(msg));
    let in_decl = |msg: &Obj, p: &Pending| (p.decl_start..=p.decl_stop).contains(&at(msg));
    let mut dropped = false;
    let mut kept = crate::data::data::persistent_array::empty();
    for (i, msg) in unreported.iter().enumerate() {
        if i >= mark
            && mine
                .iter()
                .any(|p| matches!(p.kind, PendingKind::Hit) && in_decl(msg, p))
        {
            dropped = true;
            continue;
        }
        kept = crate::data::data::persistent_array::push(kept, msg.clone());
    }
    // Every message of the command (its elaboration's, reported before the linters ran, and
    // the linters'): a stored body with one inside it is not written.
    let all = crate::data::data::persistent_array::to_array(&PersistentArray::<Obj>::from_obj(
        crate::data::vocab::message::reported_plus_unreported(log.clone()).into_obj(),
    ));
    let mut written: Vec<([u8; 32], Vec<u8>)> = Vec::new();
    for p in &mine {
        if let PendingKind::Store {
            key,
            path,
            data,
            reads,
            decl,
            origin,
            body_key,
            envs,
        } = &p.kind
        {
            let unstored = |why: &str| {
                if log_enabled() {
                    log_line(&format!("proof-cache {why} {decl} 0us"));
                }
            };
            if all.iter().any(|msg| in_body(msg, p)) {
                unstored("unstored-messages");
                continue;
            }
            if unreported.iter().skip(mark).any(|msg| in_decl(msg, p)) {
                unstored("unstored-linter");
                continue;
            }
            if slean_base::printed::printed(key) {
                unstored("unstored-printed");
                continue;
            }
            // The body's references, from the command's complete info trees.
            let refs = match collect_refs(m, body_key, origin) {
                Ok(refs) => refs,
                Err(why) => {
                    unstored(why);
                    continue;
                }
            };
            // The module uses the elaboration added to `checked` (its tasks have finished).
            let (before, after) = (envs.get().fst(), envs.get().snd());
            let Some(uses) = new_mod_uses_in(before, after, ModUseView::Checked) else {
                unstored("unstored-moduses");
                continue;
            };
            let enc = entry_payload(data, &refs, &encode_uses(&uses), reads);
            write_entry(path, &Key(*key), &enc);
            unstored("stored");
            // The second tier: the module's `.slean` ships the entry (written with it), when
            // this process writes one.
            if writes_module() {
                written.push((*key, file_bytes(&Key(*key), &enc)));
            }
        }
    }
    if !written.is_empty() {
        crate::env::native_slean::add_proof_entries(written);
    }
    if dropped {
        let log = log.with_unreported(PersistentArray::from_obj(kept.into_obj()));
        m.state().update(|s| s.with_messages(log));
    }
}

/// The options by content: their entries in key order, each name with its value (a digest of the
/// tree map would follow its shape, which depends on the order the entries were set in), without
/// `internal.cmdlineSnapshots`. That one is on in a command-line run and off in the language
/// server's, and decides only what snapshots keep (Lean's `Language.Lean`), not what elaboration
/// makes: with it, a server's runs would miss every entry a command-line build stored, and the
/// reverse.
fn options_digest(opts: &lean_types::lean::data::options::Options) -> Option<[u8; 32]> {
    use lean_types::lean::data::options::OptionsApi as _;
    let mut h = blake3::Hasher::new();
    h.update(&[opts.has_trace() as u8]);
    // An in-order walk of `Std.DTreeMap.Internal.Impl`: `inner size k v l r` (a constructor with
    // five fields), `leaf` (a scalar).
    let mut stack: Vec<(Obj, bool)> = vec![(opts.map().clone(), false)];
    while let Some((node, visit)) = stack.pop() {
        if node.is_scalar() {
            continue;
        }
        let c = node.ctor()?;
        let [_, k, v, l, r] = c.fields() else {
            return None;
        };
        if !visit {
            stack.push((r.clone(), false));
            stack.push((node.clone(), true));
            stack.push((l.clone(), false));
            continue;
        }
        let k = Name::from_obj(k.clone());
        // What decides how a body is elaborated, not the term it gives: the command line's
        // snapshots, asynchronous elaboration, the language server (so that the server and the REPL
        // read the entries a build wrote), and the hits' own switch.
        if [
            CMDLINE_SNAPSHOTS.get(),
            ELAB_ASYNC.get(),
            ELAB_IN_SERVER.get(),
            PROOF_CACHE_HITS.get(),
        ]
        .contains(&&k)
        {
            continue;
        }
        hash_name(&mut h, &k);
        match DataValue::from_obj(v.clone()).view() {
            DataValueView::OfString { v } => {
                h.update(&[0]);
                hash_str(&mut h, v.as_str());
            }
            DataValueView::OfBool { v } => {
                h.update(&[1, v as u8]);
            }
            DataValueView::OfName { v } => {
                h.update(&[2]);
                hash_name(&mut h, v);
            }
            DataValueView::OfNat { v } => {
                h.update(&[3]);
                hash_nat(&mut h, v);
            }
            DataValueView::OfInt { v } => {
                h.update(&[4]);
                hash_str(&mut h, &v.to_string());
            }
            DataValueView::OfSyntax { v } => {
                h.update(&[5]);
                hash_syntax(&mut h, v);
            }
            _ => return None,
        }
    }
    Some(*h.finalize().as_bytes())
}

/// The bytes of the elaboration scope that the key covers: the options, the current namespace
/// and the open declarations.
fn scope_bytes(
    opts: &lean_types::lean::data::options::Options,
    ns: &Name,
    open: &List<lean_types::lean::data::open_decl::OpenDecl>,
) -> Option<Vec<u8>> {
    use lean_types::lean::data::open_decl::OpenDeclView;
    let mut enc = Enc::new();
    enc.out.extend_from_slice(&options_digest(opts)?);
    enc.name(ns);
    for d in open.iter() {
        match d.view() {
            OpenDeclView::Simple { ns, except } => {
                enc.out.push(1);
                enc.name(ns);
                for e in except.iter() {
                    enc.name(e);
                }
            }
            OpenDeclView::Explicit { id, decl_name } => {
                enc.out.push(2);
                enc.name(id);
                enc.name(decl_name);
            }
        }
    }
    Some(enc.out)
}

/// Which state of an extension to read: the branch's own (`local`) or the `checked`
/// environment's (`sync`; the `.olean` is written from it).
#[derive(Clone, Copy)]
enum ModUseView {
    Local,
    Checked,
}

/// The `extraModUses` entries of `env`'s own module in `view`, newest first.
fn mod_uses_in(
    env: &lean_types::lean::environment::LeanEnvironment,
    view: ModUseView,
) -> List<Obj> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let ext = crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES // the extension object
        .get()
        .clone();
    let mode = match view {
        ModUseView::Local => AsyncMode::local(),
        ModUseView::Checked => AsyncMode::sync(),
    };
    crate::env::env_extension::simple_get_entries(
        lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        &ext,
        env.clone(),
        &mode,
    )
}

/// The `extraModUses` entries of `env`'s own module (the branch's own state), newest first.
fn mod_uses(env: &lean_types::lean::environment::LeanEnvironment) -> List<Obj> {
    mod_uses_in(env, ModUseView::Local)
}

/// The `extraModUses` entries `after` has that `before` lacks in `view`, oldest first; none
/// when `after`'s do not extend `before`'s.
fn new_mod_uses_in(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
    view: ModUseView,
) -> Option<Vec<(Name, bool, bool)>> {
    use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi as _};
    let b: Vec<Obj> = mod_uses_in(before, view).iter().cloned().collect();
    let a: Vec<Obj> = mod_uses_in(after, view).iter().cloned().collect();
    let n = a.len().checked_sub(b.len())?;
    // Newest first: `after`'s oldest entries are `before`'s.
    if a.get(n..)?
        .iter()
        .zip(b.iter())
        .any(|(x, y)| x.addr() != y.addr())
    {
        return None;
    }
    let mut out: Vec<(Name, bool, bool)> = a[..n]
        .iter()
        .map(|o| {
            let u = ExtraModUse::from_obj(o.clone());
            (u.module().clone(), u.is_exported(), u.is_meta())
        })
        .collect();
    out.reverse();
    Some(out)
}

/// The `extraModUses` entries `after` has that `before` lacks (the branch's own state), oldest
/// first.
fn new_mod_uses(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Vec<Aux> {
    new_mod_uses_in(before, after, ModUseView::Local)
        .unwrap_or_default()
        .into_iter()
        .map(|(n, e, m)| Aux::ModUse(n, e, m))
        .collect()
}

fn mod_uses_ext() -> lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> {
    lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
        crate::lean_globals::lean::extra_mod_uses::EXTRA_MOD_USES // the extension object
            .get()
            .clone(),
    )
}

/// Adds the `extraModUses` entry (`recordExtraModUseCore`'s write, with the recorded visibility).
fn add_mod_use(core: &mut lean_types::monad::CoreM<'_>, module: &Name, exported: bool, meta: bool) {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi as _};
    let pext = mod_uses_ext();
    let mode = pext.to_env_extension().async_mode().clone();
    let env = crate::env::environment::add_entry(
        pext,
        core.env(),
        ExtraModUse::mk(module.clone(), exported, meta).into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    );
    core.modify_env(|_| env);
}

/// [`add_mod_use`] in one view only: the other is left as it was (`checked` keeps writes a
/// backtrack undid in the branch's own state; the branch's own then lacks them).
fn add_mod_use_in(
    core: &mut lean_types::monad::CoreM<'_>,
    module: &Name,
    exported: bool,
    meta: bool,
    view: ModUseView,
) {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::environment::{LeanEnvironmentApi as _, VisibilityMapApi as _};
    let env0 = core.env();
    add_mod_use(core, module, exported, meta);
    let env1 = core.env();
    let env = match view {
        // The branch's own state (and its generations) as before the write.
        ModUseView::Checked => {
            let private0 = env0.base().private().clone();
            env1.update_base(|b| b.update_private(|_| private0))
        }
        ModUseView::Local => env1.with_checked(env0.checked().clone()),
    };
    core.modify_env(|_| env);
}

/// What an auxiliary theorem's elaboration recorded about it besides its declaration: bits of
/// [`thm_side`].
const SIDE_DEFEQ: u32 = 1;
const SIDE_BACKWARD_DEFEQ: u32 = 2;
/// `mkAuxLemma` cached it (`auxLemmasExt`), under a key whose `isPrivate` and `defeq` are the
/// next two bits.
const SIDE_AUX_LEMMA: u32 = 4;
const SIDE_AUX_LEMMA_PRIVATE: u32 = 8;
const SIDE_AUX_LEMMA_DEFEQ: u32 = 16;

/// The extension `Lean.Meta.auxLemmasExt` (slean-tactic-meta's, found by name in the registry;
/// none before Lean v4.36, whose extensions have no name, where the cache stores nothing).
fn aux_lemmas_ext() -> Option<lean_types::lean::environment::EnvExtension<Obj>> {
    use lean_types::lean::environment::EnvExtension;
    let exts = || -> Option<LArray<EnvExtension<Obj>>> {
        lean_obj::monad::LeanRef::<LArray<EnvExtension<Obj>>>::new(
            crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .map(|r| r.get())
    };
    static AT: OnceLock<Option<usize>> = OnceLock::new();
    let at = (*AT.get_or_init(|| {
        exts()?.iter().position(|e| {
            name_string(&lean_types::lean::environment::EnvExtensionApi::name(e).clone())
                == "Lean.Meta.auxLemmasExt"
        })
    }))?;
    exts()?.get(at).cloned()
}

fn aux_lemmas(env: &lean_types::lean::environment::LeanEnvironment) -> Option<Obj> {
    use lean_types::lean::environment::EnvExtensionApi as _;
    let ext = aux_lemmas_ext()?;
    let mode = ext.async_mode().clone();
    Some(crate::env::environment::get_state_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        &ext,
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    ))
}

/// What the elaboration that made `before` into `after` recorded about the auxiliary theorem
/// `n` (bits `SIDE_*`).
fn thm_side(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> u32 {
    use lean_types::lean::meta::tactic::aux_lemma::{
        AuxLemmaKey, AuxLemmaKeyApi as _, AuxLemmas, AuxLemmasApi as _,
    };
    let _ = before;
    let mut side = 0;
    let defeq = crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR
        .get()
        .clone();
    let backward = crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR
        .get()
        .clone();
    if crate::env::attributes::has_tag(&defeq, after.clone(), n.clone()) {
        side |= SIDE_DEFEQ;
    }
    if crate::env::attributes::has_tag(&backward, after.clone(), n.clone()) {
        side |= SIDE_BACKWARD_DEFEQ;
    }
    if let Some(s) = aux_lemmas(after) {
        use lean_obj::Value as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let s = AuxLemmas::from_obj(s);
        let lemmas = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            AuxLemmaKey,
            Prod<Name, List<Name>>,
        >::cast_ref(s.lemmas());
        let key = lemmas.foldl(None, |acc: Option<(bool, bool)>, k, v| {
            acc.or_else(|| (v.fst() == n).then(|| (k.is_private(), k.defeq())))
        });
        if let Some((private, d)) = key {
            side |= SIDE_AUX_LEMMA;
            if private {
                side |= SIDE_AUX_LEMMA_PRIVATE;
            }
            if d {
                side |= SIDE_AUX_LEMMA_DEFEQ;
            }
        }
    }
    side
}

/// Replays what [`thm_side`] recorded about the auxiliary theorem `name` (`mkAuxLemma`'s
/// `defeqAttr.setTag`, `inferDefEqAttr`'s tags, and its `auxLemmasExt` entry).
fn replay_thm_side(
    core: &mut lean_types::monad::CoreM<'_>,
    name: &Name,
    lparams: &[Name],
    ty: &Expr,
    side: u32,
) {
    use crate::core::rt::CoreOps as _;
    use lean_obj::Value as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::meta::tactic::aux_lemma::{
        AuxLemmaKey, AuxLemmaKeyApi as _, AuxLemmas, AuxLemmasApi as _,
    };
    for (bit, attr) in [
        (
            SIDE_DEFEQ,
            crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR
                .get()
                .clone(),
        ),
        (
            SIDE_BACKWARD_DEFEQ,
            crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR
                .get()
                .clone(),
        ),
    ] {
        if side & bit != 0 {
            let env = crate::env::attributes::tag_attribute_set_tag_entry(&attr, core.env(), name);
            core.modify_env(|_| env);
        }
    }
    if side & SIDE_AUX_LEMMA != 0 {
        let Some(ext) = aux_lemmas_ext() else {
            return;
        };
        let captured = lean_obj::Shared::new(
            Prod::<AuxLemmaKey, Prod<Name, List<Name>>>::new(
                AuxLemmaKey::mk(
                    ty.clone(),
                    side & SIDE_AUX_LEMMA_PRIVATE != 0,
                    side & SIDE_AUX_LEMMA_DEFEQ != 0,
                ),
                Prod::new(name.clone(), List::from_vec(lparams.to_vec())),
            )
            .into_obj(),
        );
        let f = lean_obj::closure::Closure::from_fn(1, move |mut args| {
            use slean_rt::containers::PersistentHashMapExt as _;
            let s = AuxLemmas::from_obj(args.pop().expect("one argument"));
            let p = Prod::<AuxLemmaKey, Prod<Name, List<Name>>>::from_obj(captured.get().clone());
            let lemmas = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                AuxLemmaKey,
                Prod<Name, List<Name>>,
            >::from_obj(s.lemmas().clone())
            .insert(p.fst().clone(), p.snd().clone());
            AuxLemmas::mk(lemmas.into_obj()).into_obj()
        });
        let mode = ext.async_mode().clone();
        let env = crate::env::environment::env_ext_modify_state(
            ext,
            core.env(),
            f.into_obj(),
            &mode,
            Name::anonymous(),
            true,
            lean_types::lean::environment::WriteLog::missing(),
        );
        core.modify_env(|_| env);
    }
}

/// The option that turns hits off where it is set to `false` ([`PROOF_CACHE_HITS`]): a REPL
/// command asking for info trees sets it, and a deferred body's elaboration.
pub fn hits_option() -> Name {
    PROOF_CACHE_HITS.get().clone()
}

/// spec 017 FR48, in the language server: a theorem whose body was served from the cache, with the
/// elaboration that gives its info trees, run the first time a request needs them
/// ([`force_deferred`]). It lives in the info tree's `CustomInfo` node that holds the hit's own
/// trees, so it goes with the snapshot that holds it.
pub struct DeferredBody {
    /// The elaboration, from the states it would have started from: the body's info tree, as the
    /// uncached body gives it (`None` when it gave none).
    run: Box<DeferredRun>,
    /// The forced tree (`None`: the hit's trees stay).
    forced: OnceLock<Option<lean_obj::Shared<InfoTree>>>,
}

/// A deferred body's elaboration.
pub type DeferredRun = dyn Fn() -> Option<lean_obj::Shared<InfoTree>> + Send + Sync;

impl lean_obj::external::ExternalValue for DeferredBody {
    // A compacted info tree keeps the hit's own trees.
    fn compact_as(&self) -> Option<Obj> {
        Some(Obj::boxed(0))
    }
}

fn deferred_class() -> lean_obj::external::ExternalClass<DeferredBody> {
    static CLASS: crate::sync::LazyLock<lean_obj::external::ExternalClass<DeferredBody>> =
        crate::sync::LazyLock::new(lean_obj::external::ExternalClass::of);
    *CLASS
}

crate::static_name! {
    DEFERRED_BODY_TYPE = "Slean.ProofCache.DeferredBody";
}

/// The `CustomInfo` value (a `Dynamic`: its type name and the value) of a deferred body whose
/// elaboration is `run`.
pub fn deferred_body(run: Box<DeferredRun>) -> Obj {
    ANY_DEFERRED.store(true, std::sync::atomic::Ordering::Relaxed);
    let ext = deferred_class().wrap(DeferredBody {
        run,
        forced: OnceLock::new(),
    });
    Prod::new(DEFERRED_BODY_TYPE.get().clone().into_obj(), ext).into_obj()
}

/// The deferred body of an info node, if it is one.
fn deferred_of(info: &lean_types::lean::elab::info_tree::types::Info) -> Option<&DeferredBody> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi as _, InfoView};
    let InfoView::OfCustomInfo { i } = info.view() else {
        return None;
    };
    let value = Prod::<Name, Obj>::cast_ref(i.value());
    if !lean_types::externs::init::prelude::name_beq(value.fst(), DEFERRED_BODY_TYPE.get()) {
        return None;
    }
    deferred_class().get(value.snd())
}

/// Whether this process made a deferred body ([`deferred_body`]): until it does, no info tree
/// holds one, and [`force_deferred`] has nothing to walk.
static ANY_DEFERRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `t` with each deferred body's node replaced by the tree its elaboration gives, which it runs
/// now if no request ran it before (spec 017 FR48: a request inside a body served from the cache
/// sees the info trees the uncached body has); `t` itself when it holds none.
pub fn force_deferred(t: &InfoTree) -> InfoTree {
    if !ANY_DEFERRED.load(std::sync::atomic::Ordering::Relaxed) {
        return t.clone();
    }
    force_tree(t, true).unwrap_or_else(|| t.clone())
}

/// `t` with the deferred bodies that a request already elaborated replaced by their trees, the
/// others left as served ([`force_deferred`] without running any): what the requests that cover
/// a whole file read.
pub fn forced_so_far(t: &InfoTree) -> InfoTree {
    if !ANY_DEFERRED.load(std::sync::atomic::Ordering::Relaxed) {
        return t.clone();
    }
    force_tree(t, false).unwrap_or_else(|| t.clone())
}

fn force_tree(t: &InfoTree, run: bool) -> Option<InfoTree> {
    use lean_types::lean::elab::info_tree::types::{InfoTreeApi as _, InfoTreeView};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    match t.view() {
        InfoTreeView::Context { i, t: inner } => {
            force_tree(inner, run).map(|inner| InfoTree::context(i.clone(), inner))
        }
        InfoTreeView::Node { i, children } => {
            if let Some(d) = deferred_of(i) {
                let forced = if run {
                    Some(d.forced.get_or_init(|| (d.run)()))
                } else {
                    d.forced.get()
                };
                if let Some(Some(full)) = forced {
                    return Some(full.get().clone());
                }
            }
            let mut changed = false;
            let kids: Vec<InfoTree> = children.foldl(Vec::new(), |mut v, c| {
                v.push(match force_tree(c, run) {
                    Some(n) => {
                        changed = true;
                        n
                    }
                    None => c.clone(),
                });
                v
            });
            changed.then(|| {
                InfoTree::node(
                    i.clone(),
                    kids.into_iter()
                        .fold(PersistentArray::<InfoTree>::empty(), |a, k| a.push(k)),
                )
            })
        }
        InfoTreeView::Hole { .. } => None,
    }
}
