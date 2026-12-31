//! spec 017 FR48: what slean's elaborator asks of the cache of proofs, which `slean-reuse` has (`proofs`) and names once a process ([`is_kept_by`]). Where there's none, or it isn't asked for
//! (`SLEAN_PROOF_CACHE`), each proof is elaborated. Here are the switches of a process and of a thread, and a body that was served from the cache in the language server: its elaboration is kept, and
//! gives the info trees to the first request that needs them ([`force_deferred`]).

use lean_obj::{LArray, Obj};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, TermM};
use lean_types::{List, Prod, ProdApi as _};
use slean_base::sync::OnceLock;

/// The body of a theorem that's to be elaborated, for the cache.
pub trait Body {
    /// Its proof over the telescope, if the cache has one that the kernel takes for the type as it is now, and what its info trees say; else whoever asks elaborates it. An interrupt or a runtime
    /// exception is thrown (spec 003 FR11).
    fn hit(
        &self,
        m: &mut TermM<'_>,
    ) -> Result<Option<(Expr, PersistentArray<InfoTree>)>, Exception>;
    /// What [`Body::store`] compares with, before the body is elaborated.
    fn marks(&self, m: &mut TermM<'_>) -> Marks;
    /// It was elaborated and came to `val`, and `realized` was worked out on the way: the cache may keep that.
    fn store(&self, m: &mut TermM<'_>, val: &Expr, marks: Marks, realized: &[Name]);
}

/// A theorem whose body the elaborator has come to.
pub struct Theorem<'a> {
    pub name: &'a Name,
    /// Its universe parameters.
    pub levels: &'a List<Name>,
    /// The section's variables, and its own.
    pub vars: &'a LArray<Expr>,
    pub xs: &'a LArray<Expr>,
    /// Its type over them (`DefViewElabHeaderData.type`), and what's to be proved.
    pub header: &'a Expr,
    pub ty: &'a Expr,
    /// The body, and all of the declaration.
    pub body: &'a Syntax,
    pub stx: &'a Syntax,
}

/// Who has the cache: its functions, each for the one here of that name.
pub struct Keeper {
    pub is_on: fn() -> bool,
    pub probe: fn(&mut TermM<'_>, Theorem<'_>) -> Result<Option<Box<dyn Body>>, Exception>,
    pub linters_mark: fn(&mut CommandM<'_>) -> usize,
    pub after_linters: fn(&mut CommandM<'_>, &Syntax, usize),
}

static KEEPER: OnceLock<Keeper> = OnceLock::new();

/// `it` has the cache from here on, once a process.
pub fn is_kept_by(it: Keeper) {
    let _ = KEEPER.set(it);
}

/// Whether this process has the cache, and may read it.
pub fn is_on() -> bool {
    KEEPER.get().is_some_and(|it| (it.is_on)())
}

/// The body of `theorem`, for the cache; `None` where that's off, or has nothing to do with such a type. An interrupt or a runtime exception is thrown (spec 003 FR11).
pub(crate) fn probe(
    m: &mut TermM<'_>,
    theorem: Theorem<'_>,
) -> Result<Option<Box<dyn Body>>, Exception> {
    KEEPER.get().map_or(Ok(None), |it| (it.probe)(m, theorem))
}

/// How many messages there are before a command's linters run, for [`after_linters`].
pub(crate) fn linters_mark(m: &mut CommandM<'_>) -> usize {
    KEEPER.get().map_or(0, |it| (it.linters_mark)(m))
}

/// The linters of the command `stx` have run, whose messages begin at `mark`: those of them go that are about a body served from the cache, and what's kept of the others is written if they said nothing.
pub(crate) fn after_linters(m: &mut CommandM<'_>, stx: &Syntax, mark: usize) {
    if let Some(it) = KEEPER.get() {
        (it.after_linters)(m, stx, mark);
    }
}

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

thread_local! {
    /// How many hits this thread had ([`hits`]).
    static HITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// How many [`without_hits`] calls are running on this thread.
    static NO_HITS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { no_hits: cell(NO_HITS) }
}

/// The proof-term cache's part of this thread's elaboration session
/// ([`crate::session::ElabSession`]).
#[derive(Default)]
pub struct Session {
    pub pre_split: std::cell::Cell<(u128, u128)>,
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

/// This thread was given one more.
pub fn is_served() {
    HITS.set(HITS.get() + 1);
}

/// Whether a [`without_hits`] runs on this thread.
pub fn has_no_hits() -> bool {
    NO_HITS.get() > 0
}

/// `--no-proof-cache` (read by the shell before anything elaborates): the cache off for this
/// process.
pub fn disable() {
    DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Whether it is ([`disable`]).
pub fn is_disabled() -> bool {
    DISABLED.load(std::sync::atomic::Ordering::Relaxed)
}

/// What `store` compares against: the messages and lifted `let rec`s before the elaboration.
pub struct Marks {
    pub messages: usize,
    pub let_recs: usize,
    pub start: std::time::Instant,
}

/// Whether the run writes its module's file: each run's own (spec 044 FR3), as each `lean`
/// process's is; in a process of sessions, one run's `-o` decided where another run's entries went.
static WRITES_MODULE: lean_obj::session::SessionLocal<std::sync::atomic::AtomicBool> =
    lean_obj::session::SessionLocal::new();

/// Called by `runFrontend` with whether it writes the module's file (`-o`): only then are the
/// entries the process stores handed to the module's `.slean` (`native_slean::add_proof_entries`,
/// held in memory until the module is written). A process that writes none (`slean check`'s
/// warm pool, `lean` without `-o`) would otherwise hold every stored entry until it exits.
pub fn set_writes_module(writes: bool) {
    WRITES_MODULE.with(|w| w.store(writes, std::sync::atomic::Ordering::Relaxed));
}

/// Whether the run writes its module's file ([`set_writes_module`]).
pub fn writes_module() -> bool {
    WRITES_MODULE.with(|w| w.load(std::sync::atomic::Ordering::Relaxed))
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

names! {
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
    if value.fst() != DEFERRED_BODY_TYPE.get() {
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
