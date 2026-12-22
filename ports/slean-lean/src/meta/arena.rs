//! The native Meta engines' questions (spec 027 FR20, FR21, FR22): Meta's `whnf`, `whnfCore`,
//! `isDefEq`, `check`, `kabstract` and `MVarId.rewrite` answered by `slean-meta-arena` (type class
//! resolution: [`synth_shadow`]). Each call's terms, the declarations of their free variables and
//! the metavariables they read are decoded into a checker's overlay over the fast kernel's store
//! for the environment (`slean_kernel_lean::nbe_bridge::with_persistent_meta_checker`, falling
//! back to Meta's environment for this file's constants the kernel has not received yet), the
//! engine answers under [`MetaCtx`] (Meta's configuration, transparency, matchers, auxiliary
//! recursors), and its answer and effects are written back into Meta's state. The Obj engines the
//! questions first shadowed are deleted (Stage 5, spec 006 FR11). Under
//! `SLEAN_DEBUG=defeq-native-stats` the counts go to standard error every 10 seconds and when the
//! process exits.

use crate::core::rt::CoreOps as _;
use crate::core::rt::views::*;
use crate::elab::arena_elab::{ArenaErr, ArenaInfo, TermScope};
use crate::meta::basic::{MetaM, MetaOps};
use lean_obj::{Obj, Value};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalDeclView;
use slean_kernel::error::LocalDecl;
use slean_leanobj::fx::{FxHashMap, FxHashSet};
use slean_meta_arena::ctx::{FOREIGN_FVAR, ReduceCtx};
use slean_rt::containers::PersistentHashMapExt as _;
use slean_term::Terms as _;
use slean_term::{
    BinderInfo as TBinderInfo, DataValue, ExprId, ExprView as TExprView, FVarId, KVMap, LevelId,
    LevelView as TLevelView, Local, NameId, NameView as TNameView, TermsMut,
};
use std::cell::{Cell, RefCell};

crate::static_name! {
    N_SUNFOLD_MATCH = "sunfoldMatch";
    N_SUNFOLD_MATCH_ALT = "sunfoldMatchAlt";
    N_INACCESSIBLE = "_inaccessible";
    N_PAT_WITH_REF = "_patWithRef";
    N_SLEAN_KV = "_sleanKV";
    N_SMART_UNFOLDING = "smartUnfolding";
    N_REDUCIBLE_CLASS_FIELD = "backward.whnf.reducibleClassField";
    N_ACC_REC = "Acc.rec";
    N_WF_REC = "WellFounded.rec";
    N_EXPONENT_THRESHOLD = "exponentiation.threshold";
}

/// What a foreign free variable's declaration says of its unfolding ([`MetaCtx::zeta_delta_fvar`]).
#[derive(Clone, Copy, Debug)]
enum ZetaFVar {
    /// A `let` (not a `have`): it unfolds with `zetaDelta`, and always when it is an
    /// implementation detail or in `zetaDeltaSet`.
    Let(bool),
    /// Another declaration: it never unfolds.
    Not,
    /// No declaration known: it follows `zetaDelta`.
    Unknown,
}

/// Which call a shadow redoes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Whnf = 0,
    WhnfCore = 1,
    DefEq = 2,
    DefEqMVars = 3,
    Infer = 4,
    Level = 5,
    IsProp = 6,
    IsProof = 7,
    IsType = 8,
    IsTypeFormer = 9,
    TypeFormerTypeLevel = 10,
    UnfoldDefinition = 11,
    ReduceRecMatcher = 12,
    ReduceMatcher = 13,
    ReduceProj = 14,
    UnfoldProjInst = 15,
    CheckedAssign = 16,
}

impl Class {
    /// Meta's `inferType` and what is asked of it (`getLevel`, `isProp`, `isProof`, `isType`,
    /// `isTypeFormer`): Meta's inference cache followed (spec 027 FR41).
    fn infer_family(self) -> bool {
        matches!(
            self,
            Class::Infer
                | Class::Level
                | Class::IsProp
                | Class::IsProof
                | Class::IsType
                | Class::IsTypeFormer
                | Class::TypeFormerTypeLevel
        )
    }
}

/// An argument of a native question on a term ([`Want::NativeTerm`]).
#[derive(Clone, Copy)]
enum NativeArg<'a> {
    None,
    /// `unfoldDefinition?`'s `ignoreTransparency`.
    Flag(bool),
    /// `checkedAssign`'s value (the question's term is the metavariable).
    Value(&'a Expr),
}

/// What a native question asks.
enum Want<'a> {
    /// The native engine answers `isDefEq input other` for Meta ([`is_def_eq_native`]).
    Native(&'a Expr),
    /// The native engine runs `MVarId.rewrite`'s core for Meta ([`rewrite`]): the rule's proof
    /// `input` rewriting `other` (right to left when the flag is set).
    Rewrite(&'a Expr, &'a slean_meta_arena::rewrite::RewriteConfig, bool),
    /// The native engine runs `Meta.check input .all` for Meta ([`check`]); `other` is `input`.
    Check(&'a Expr),
    /// The native engine runs `Meta.whnf` or `Meta.whnfCore` (selected by `Class`) for Meta;
    /// `other` is `input`.
    NativeTerm(&'a Expr, NativeArg<'a>),
    /// The native engine runs `kabstract input other occs` for Meta ([`kabstract`]).
    KAbstract(&'a Expr, &'a slean_meta_arena::rewrite::Occs),
}

/// Whether every question drops the engine's kept caches and overlay
/// (`SLEAN_DEBUG=drop-native-caches`), as after a thaw of the store by another thread: the test
/// of spec 027 FR43.
fn drop_native_caches() -> bool {
    static ON: crate::sync::OnceLock<bool> = crate::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("drop-native-caches"))
}

/// Whether promoted questions are counted and reported (`SLEAN_DEBUG=defeq-native-stats`).
fn native_stats_on() -> bool {
    static ON: crate::sync::OnceLock<bool> = crate::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("defeq-native-stats"))
}

/// A promoted question's native outcome.
enum Promotion {
    /// The answer, and for `true` what it writes into Meta's state.
    Answer(bool, Option<WriteBack>),
    /// Meta's `isDefEqStuck` exception.
    Stuck,
    /// The Obj engine answers instead: a decline, or effects the write-back cannot express.
    Fallback(String),
    /// A native rewrite ([`Want::Rewrite`]): what it writes into Meta's state, and its result.
    Rewritten(Box<(WriteBack, Rewritten)>),
    /// A native term reduction ([`Want::NativeTerm`]): optional write-back and reduced term
    /// (`None` when the term was unchanged so the caller returns its input `Expr` with zero alloc).
    Term(Box<(Option<WriteBack>, Option<Expr>, u8)>),
    /// A native `kabstract` ([`Want::KAbstract`]): what it writes into Meta's state, and the
    /// abstracted term.
    Abstracted(Box<(WriteBack, Expr)>),
    /// An inference that failed where Meta's `inferType` throws.
    InferFailed(Box<InferFailed>),
    /// A native predicate's answer (`false`, `true`, or `LBool.undef` as 2) and what it writes
    /// into Meta's state.
    Truth(u8, Option<WriteBack>),
}

/// What Meta's `inferType` throws where a native one declined (spec 027 FR41), as Lean's terms
/// ([`slean_meta_arena::InferFailure`]).
enum InferThrow {
    FunctionExpected(Expr),
    IncorrectLevels(Expr),
    InvalidProjection(Expr, Expr),
    TypeExpected(Expr),
    LooseBVar(Expr),
    UnknownConstant(Name),
    UnknownFVar(Expr),
    UnknownMVar(Expr),
    InvalidMotive(&'static str, Expr),
}

/// What Meta throws where a question stops at a constant, of the names `N`.
#[derive(Clone, Copy)]
pub(crate) enum Thrown<N> {
    /// `throwUnknownConstant`: the environment's view lacks it.
    UnknownConstant(N),
    /// `realizeValue`'s: an imported one, in an environment without the imports' realization
    /// context.
    NoImportRealizations,
}

impl Thrown<Name> {
    pub(crate) fn throw<T>(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<T> {
        match self {
            Thrown::UnknownConstant(n) => crate::core::rt::monad_env::throw_unknown_constant(m, n),
            Thrown::NoImportRealizations => {
                let e = crate::env::environment::no_import_realizations();
                Err(crate::meta::realize::io_error_exception(m, e))
            }
        }
    }
}

/// What the question on `chk` stopped at, taken, its constant by Lean's name.
fn take_thrown(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<Thrown<Name>> {
    Some(match chk.ctx.thrown.take()? {
        Thrown::UnknownConstant(c) => Thrown::UnknownConstant(chk.ctx.name_obj(&chk.st, c)),
        Thrown::NoImportRealizations => Thrown::NoImportRealizations,
    })
}

/// What Meta's `inferType` throws, and the local context it throws in: the question's, and the
/// engine's binders the message mentions.
type InferFailed = (InferThrow, lean_types::lean::local_context::LocalContext);

/// Meta's `inferType` error for `t` (Lean v4.36.0 `src/Lean/Meta/InferType.lean`:
/// `throwFunctionExpected`, `throwIncorrectNumberOfLevels`, `inferProjType`'s, `throwTypeExpected`,
/// `inferTypeImp.infer`'s bound variable, `getConstInfo`'s unknown constant).
fn throw_infer<T>(m: &mut MetaM<'_>, t: InferThrow) -> crate::meta::imports::MetaResult<T> {
    use crate::core::rt::message::indent_expr;
    let msg = match t {
        InferThrow::FunctionExpected(f) => crate::m!("function expected", indent_expr(&f)),
        InferThrow::IncorrectLevels(c) => crate::m!("incorrect number of universe levels ", c),
        InferThrow::InvalidProjection(p, st) => crate::m!(
            "invalid projection",
            indent_expr(&p),
            "\nfrom type",
            indent_expr(&st)
        ),
        InferThrow::TypeExpected(ty) => crate::m!("type expected", indent_expr(&ty)),
        InferThrow::InvalidMotive(op, x) => {
            crate::m!("AppBuilder for `", op, "`, invalid motive", indent_expr(&x))
        }
        InferThrow::LooseBVar(b) => crate::m!("unexpected bound variable ", b),
        InferThrow::UnknownConstant(n) => {
            return crate::core::rt::monad_env::throw_unknown_constant(m, n);
        }
        InferThrow::UnknownFVar(x) => match x.view() {
            ExprView::Fvar { fvar_id } => {
                return crate::meta::imports::fvar_id_throw_unknown(m, fvar_id.clone());
            }
            _ => unreachable!("a free variable"),
        },
        InferThrow::UnknownMVar(x) => match x.view() {
            ExprView::Mvar { mvar_id } => {
                crate::m!("unknown metavariable '?", mvar_id.name().clone(), "'")
            }
            _ => unreachable!("a metavariable"),
        },
    };
    crate::meta::imports::throw_error_meta(m, msg)
}

/// An engine error that is not `isDefEqStuck`: where an inference failed, Meta's `inferType`
/// exception, whatever the question; else the engine's own decline (no Lean exception).
fn engine_error(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &slean_kernel::KernelError,
) -> Promotion {
    infer_throw(chk, e).map_or_else(
        || Promotion::Fallback(e.msg.clone()),
        |t| Promotion::InferFailed(Box::new(t)),
    )
}

/// Meta's `inferType` throws where the engine's failed ([`Promotion::InferFailed`]), past the names
/// its telescopes took and with the entries its cache got.
fn infer_failed<T>(
    m: &mut MetaM<'_>,
    reads: u8,
    eff: Option<NativeEffects>,
    (t, lctx): InferFailed,
) -> crate::meta::imports::MetaResult<T> {
    settle(m, reads, eff)?;
    advance_ngen(m, NATIVE_NGEN.with(|c| c.get()));
    m.with_lctx(lctx, |m| throw_infer(m, t))
}

/// What a question leaves in Meta's state however it ends (an answer, an exception it throws):
/// its search dependencies, the entries its tiers kept for Lean's and Meta's caches, its effects.
fn settle(
    m: &mut MetaM<'_>,
    reads: u8,
    eff: Option<NativeEffects>,
) -> crate::meta::imports::MetaResult<()> {
    synth_shadow::record_search_deps(m.inner_mut(), reads)?;
    synth_shadow::LeanTiers::flush_kept(m)?;
    meta_tiers::MetaTiers::flush_kept(m);
    flush_native_effects(m, eff)
}

/// The inference failure a question declined at, as Lean's terms: the engine's last recorded one
/// when the question's decline is its own.
fn infer_throw(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &slean_kernel::KernelError,
) -> Option<InferFailed> {
    use slean_meta_arena::{ArenaCtx as _, InferFailure as F};
    let (f, why) = chk.ctx.mctx().infer_failure?;
    if e.msg != why {
        return None;
    }
    let mut memo = FxHashMap::default();
    let mut lctx = chk.ctx.dec.lctx.clone();
    let mut enc = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, x| {
        declare_binders(chk, x, &mut lctx)?;
        encode(chk, x, &mut memo)
    };
    let t = match f {
        F::FunctionExpected(x) => InferThrow::FunctionExpected(enc(chk, x)?),
        F::IncorrectLevels(x) => InferThrow::IncorrectLevels(enc(chk, x)?),
        F::InvalidProjection(p, st) => {
            let p = enc(chk, p)?;
            InferThrow::InvalidProjection(p, enc(chk, st)?)
        }
        F::TypeExpected(x) => InferThrow::TypeExpected(enc(chk, x)?),
        F::LooseBVar(x) => InferThrow::LooseBVar(enc(chk, x)?),
        F::UnknownConstant(n) => InferThrow::UnknownConstant(chk.ctx.name_obj(&chk.st, n)),
        F::UnknownFVar(x) => InferThrow::UnknownFVar(enc(chk, x)?),
        F::UnknownMVar(x) => InferThrow::UnknownMVar(enc(chk, x)?),
        F::InvalidMotive(op, x) => InferThrow::InvalidMotive(op, enc(chk, x)?),
    };
    Some((t, lctx))
}

/// Declares in `lctx` the binders the engine opened that `e` mentions, so that [`encode`] names
/// them and an exception shows them by their names, as Meta's telescopes' variables.
fn declare_binders(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    lctx: &mut lean_types::lean::local_context::LocalContext,
) -> Option<()> {
    use crate::elab::arena_elab::binders::{local_context, local_let_context};
    let (mut own, mut seen) = (std::collections::BTreeSet::new(), FxHashSet::default());
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            TExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR == 0 && own.insert(i) => {
                let d = chk.lctx.get(i as usize)?;
                stack.push(d.ty);
                stack.extend(d.value);
            }
            TExprView::App(a, b) | TExprView::Lam(_, a, b, _) | TExprView::Pi(_, a, b, _) => {
                stack.extend([a, b]);
            }
            TExprView::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            TExprView::MData(_, b) | TExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    for i in own {
        if chk.ctx.native_locals.borrow().contains_key(&i) {
            continue;
        }
        let d = &chk.lctx[i as usize];
        let prefix = Name::str(Name::anonymous(), lean_obj::LString::new("_slean"));
        let n = Name::num(prefix, lean_obj::Nat::from_u64(i as u64));
        let id = lean_types::lean::expr::FVarId::mk(n);
        let obj = id.clone().into_obj();
        chk.ctx.native_locals.borrow_mut().insert(i, obj);
        let mut memo = FxHashMap::default();
        let ty = encode(chk, d.ty, &mut memo)?;
        let user = chk.ctx.name_obj(&chk.st, d.name);
        *lctx = match d.value {
            Some(v) => {
                let v = encode(chk, v, &mut memo)?;
                local_let_context(lctx, id, user, ty, v, false)
            }
            None => local_context(lctx, id, user, ty, d.bi),
        };
    }
    Some(())
}

/// A native rewrite's result as Lean's terms ([`rewrite`]).
pub struct Rewritten {
    /// The rewrite, or why Meta throws.
    pub result: RewriteOutcome,
    /// The rule's telescope's metavariables.
    pub mvars: Vec<Expr>,
    /// Their binders' infos.
    pub binder_infos: Vec<lean_types::lean::expr::BinderInfo>,
    /// Their binders' names (the metavariables' user names).
    pub binder_names: Vec<Name>,
}

/// A native rewrite's outcome as Lean's terms
/// ([`slean_meta_arena::rewrite::Outcome`]).
pub enum RewriteOutcome {
    /// `eNew` and `eqProof`, and whether the rule's right-hand side has binder name hints to
    /// resolve in `eNew`.
    Done(Expr, Expr, bool),
    /// No instance of the pattern (the pattern, the target).
    NoInstance(Expr, Expr),
    /// Not an equality (the rule, its type).
    NotEq(Expr, Expr),
    /// A metavariable pattern (the pattern, the equality).
    PatternMVar(Expr, Expr),
    /// A motive that is not type correct.
    MotiveNotTypeCorrect(Expr),
    /// A dependent motive (the motive, the target, the pattern).
    MotiveDependent(Expr, Expr, Expr),
}

/// What a native `true` writes into Meta's state: the metavariables the engine made (at the
/// question's local context: type, kind, scope arguments), its universe metavariables, its
/// assignments in order, and its name generator's index.
/// How a metavariable created by the native engine gets its Lean `LocalContext` in `apply_write_back`.
/// Cached `canUnfold` verdict for a constant under `(transparency, is_exporting, at_matcher)`.
/// Keeping `Hidden` distinct from `No` guarantees repeated `isDefEq` questions in the same
/// `GlueSession` (such as `mkUnfoldAxiomsNote` re-running with diagnostics on) still record
/// every unexposed definition in `unfold_axioms`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnfoldCached {
    Yes,
    No,
    Hidden,
}

enum LctxPlan {
    /// Identical to the question's `m.lctx()` and `m.local_instances()`.
    Base,
    /// Subset of `m.lctx()`: erase each listed `FVarId` and filter `m.local_instances()` to remain.
    Subset(Vec<lean_types::lean::expr::FVarId>),
    /// Subset of another decoded metavariable's `LocalContext` (e.g. a pre-generalization goal
    /// whose `lctx` holds free variables already reverted from `m.lctx()`).
    SubsetOf(
        lean_types::lean::local_context::LocalContext,
        Vec<lean_types::lean::expr::FVarId>,
    ),
    /// `m.lctx()` with binders of a native elaboration declared after it (`fun x => …`), the
    /// local instances `m.local_instances()` (a binder whose type is a class declines).
    Under(lean_types::lean::local_context::LocalContext),
}

struct WriteBack {
    mvars: Vec<(
        lean_types::lean::expr::MVarId,
        Expr,
        lean_types::lean::metavar_context::MetavarKind,
        u32,
        LctxPlan,
    )>,
    lmvars: Vec<lean_types::lean::level::LevelMVarId>,
    assigned: Vec<(lean_types::lean::expr::MVarId, Expr)>,
    delayed_assigns: Vec<(
        lean_types::lean::expr::MVarId,
        Vec<Expr>,
        lean_types::lean::expr::MVarId,
    )>,
    lassigned: Vec<(
        lean_types::lean::level::LevelMVarId,
        lean_types::lean::level::Level,
    )>,
    /// The metavariables the engine marked instance-typed (`markAsInstanceTyped`).
    instance_typed: Vec<lean_types::lean::expr::MVarId>,
    /// Postponed universe level constraints (`Meta.State.postponed`), each with the sides of the
    /// `isDefEq` the engine met it in (`None`: the question's own).
    postponed: Vec<(
        lean_types::lean::level::Level,
        lean_types::lean::level::Level,
        Option<(Expr, Expr)>,
    )>,
    ngen: u64,
}

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// The counts of every thread, reported every 10 seconds and when the process exits.
static STATS: crate::sync::Mutex<[Stats; 17]> = crate::sync::Mutex::new([
    Stats::new("whnf"),
    Stats::new("whnfCore"),
    Stats::new("isDefEq"),
    Stats::new("isDefEq(mvars)"),
    Stats::new("inferType"),
    Stats::new("getLevel"),
    Stats::new("isProp"),
    Stats::new("isProof"),
    Stats::new("isType"),
    Stats::new("isTypeFormer"),
    Stats::new("typeFormerTypeLevel"),
    Stats::new("unfoldDefinition?"),
    Stats::new("reduceRecMatcher?"),
    Stats::new("reduceMatcher?"),
    Stats::new("reduceProj?"),
    Stats::new("unfoldProjInst?"),
    Stats::new("checkedAssign"),
]);

fn with_stats<T>(f: impl FnOnce(&mut [Stats; 17]) -> T) -> T {
    static HOOKED: crate::sync::Once = crate::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let all = STATS.lock().unwrap_or_else(|e| e.into_inner());
            all.iter().for_each(report);
        })
    });
    f(&mut STATS.lock().unwrap_or_else(|e| e.into_inner()))
}

struct Stats {
    class: &'static str,
    /// Questions asked, and those whose input the arena could not decode.
    questions: u64,
    skipped: u64,
    /// Nanoseconds of the engine on the questions, and of decoding them.
    native_ns: u64,
    decode_ns: u64,
    /// Questions run on the arena kept from an earlier one ([`Persist`]).
    kept: u64,
    /// Questions continuing the previous one's session ([`GlueSession`]).
    sessions_kept: u64,
    /// Promoted questions: answered natively, Meta's stuck exception, the Obj engine answering.
    promoted: [u64; 3],
    /// Why promoted questions fell back to the Obj engine.
    fallbacks: Option<FxHashMap<String, u64>>,
    /// Questions whose configuration key (`Config.toKey`) the engine computes differently.
    key_mismatch: u64,
    /// Nanoseconds entering the arena (until a question starts) and leaving it.
    enter_ns: u64,
    exit_ns: u64,
    last: Option<std::time::Instant>,
}

impl Stats {
    const fn new(class: &'static str) -> Stats {
        Stats {
            class,
            questions: 0,
            skipped: 0,
            native_ns: 0,
            decode_ns: 0,
            kept: 0,
            sessions_kept: 0,
            promoted: [0; 3],
            fallbacks: None,
            key_mismatch: 0,
            enter_ns: 0,
            exit_ns: 0,
            last: None,
        }
    }
}

fn report(s: &Stats) {
    if s.questions == 0 {
        return;
    }
    eprintln!(
        "{}-shadow arena: kept for {} of {} questions, session for {}, configuration key differs on {}, input not decoded on {} (entering {:.1} ms, leaving {:.1} ms)",
        s.class,
        s.kept,
        s.questions,
        s.sessions_kept,
        s.key_mismatch,
        s.skipped,
        s.enter_ns as f64 / 1e6,
        s.exit_ns as f64 / 1e6
    );
    if s.promoted.iter().any(|&n| n > 0) {
        let mut why: Vec<(&String, &u64)> = s.fallbacks.iter().flat_map(|m| m.iter()).collect();
        why.sort_by(|a, b| b.1.cmp(a.1));
        why.truncate(12);
        eprintln!(
            "{}-native: answered {}, stuck {}, Obj engine {} (native {:.1} ms, setup {:.1} ms); falling back: {:?}",
            s.class,
            s.promoted[0],
            s.promoted[1],
            s.promoted[2],
            s.native_ns as f64 / 1e6,
            s.decode_ns as f64 / 1e6,
            why
        );
    }
    {
        let t: Vec<u64> = SETUP_NS
            .iter()
            .map(|x| x.load(std::sync::atomic::Ordering::Relaxed))
            .collect();
        eprintln!(
            "{}-shadow setup (this thread, all classes) ms: begin {:.1}, inputs {:.1}, collect {:.1}, hints {:.1}, contexts {:.1}, lend+rest {:.1}, start {:.1}",
            s.class,
            t[0] as f64 / 1e6,
            t[1] as f64 / 1e6,
            t[2] as f64 / 1e6,
            t[3] as f64 / 1e6,
            t[4] as f64 / 1e6,
            t[5] as f64 / 1e6,
            t[6] as f64 / 1e6
        );
    }
}

/// How many of the native engines' steps run between two interruption checks
/// ([`MetaCtx::interrupted`]): one atomic read per 4,096 steps.
const INTERRUPT_CHECK_STEPS: u32 = 4096;

/// The Meta context the checker reduces under: the free variables of the shadowed term (foreign
/// to the checker, [`FOREIGN_FVAR`]) with their declarations, and Meta's `zeta` switches.
struct MetaCtx<'a> {
    /// The question's single decoder (owned by [`Persist`], borrowed exclusively for the duration
    /// of this checker call): single source of truth for `fvar_objs`, `fvar_decls`, `kv_objs`,
    /// `kv_slots`, `collected_fvars`, and `delayed` — eliminating `std::mem::take` lending dances
    /// and making `_sleanKV` / `fvar_objs` desynchronization impossible by construction.
    pub(super) dec: &'a mut Dec,
    /// The heartbeat count past which the question declines ([`ArenaCtx::check_heartbeats`]): the
    /// elaboration's `initHeartbeats + maxHeartbeats` (`None`: no limit).
    heartbeat_limit: Option<u64>,
    /// The elaboration's cancellation token (`Core.Context.cancelTk?`), read with the session's
    /// cancel ([`MetaCtx::interrupted`]).
    cancel_tk: Option<lean_types::init::system::cancel_token::CancelToken>,
    /// The steps since the last interruption check ([`INTERRUPT_CHECK_STEPS`]).
    steps_unchecked: std::cell::Cell<u32>,
    /// Synthetic alternative variables opened by `reduce_matcher` (indexed by `MATCHER_ALT_FVAR | i`,
    /// kept disjoint from `dec.fvar_decls` so lazy `FVar`/`MVar` decoding can extend `dec` freely).
    matcher_fvars: Vec<LocalDecl>,
    zeta: bool,
    zeta_delta: bool,
    /// What decides delta: Meta's transparency over the environment's reducibility statuses
    /// (`canUnfoldDefault`, or `canUnfoldAtMatcher`).
    env: lean_types::lean::environment::LeanEnvironment,
    /// `env`, where the question's loader finds a constant ([`MetaCtx::constants`]).
    lookup: std::rc::Rc<RefCell<lean_types::lean::environment::LeanEnvironment>>,
    transparency: crate::meta::basic::TransparencyMode,
    /// How a projection's structure is reduced (Meta's `proj`).
    proj: ProjMode,
    /// The native metavariable context: the unassigned metavariables decoded and what the
    /// shadow assigned them (slean-meta-arena), each one's Lean `MVarId` and local context: the
    /// thread's warm slot's, borrowed, so that a context moves no kilobytes (spec 027 FR39).
    arena: &'a mut slean_meta_arena::MCtx,
    mvar_ids: Vec<(ExprId, lean_types::lean::expr::MVarId)>,
    /// Non-base `LocalContext`s of decoded metavariables (`(lctx_codes, LocalContext)`), so
    /// `write_back` can reconstruct auxiliary metavariables created in a decoded metavariable's
    /// context (e.g. after `generalizing` reverted free variables from `m.lctx()`).
    mvar_lctxs: Vec<(
        std::rc::Rc<[u32]>,
        lean_types::lean::local_context::LocalContext,
    )>,
    /// Meta's configuration and option flags as the native engine reads them.
    acfg: slean_meta_arena::Config,
    aflags: slean_meta_arena::Flags,
    /// The head constants unification hints start with, and whether one starts otherwise;
    /// Meta's `unificationHints` setting.
    /// The unification hints' tree (Lean's), and its root decoded on the first candidates'
    /// search ([`HintTree`]).
    hints: Option<lean_types::lean::meta::discr_tree::types::DiscrTree<Name>>,
    hint_tree: Option<HintTree>,
    /// Meta's `beta` and `iota`.
    beta: bool,
    iota: bool,
    /// Meta's `etaStruct` by constructor index: 0 `all`, 1 `notClasses`, 2 `none`.
    eta_struct: u8,
    /// The `smartUnfolding` option, and the local context smart unfolding bodies are decoded
    /// under (they are closed).
    smart_unfolding: bool,
    lctx: lean_types::lean::local_context::LocalContext,
    /// `backward.whnf.reducibleClassField`: at `reducible`, a class field unfolded goes on
    /// through its instance's projection (`unfoldDefault`).
    reducible_class_field: bool,
    /// The checker's constant names as Lean's.
    names: RefCell<FxHashMap<NameId, Name>>,
    /// Whether a constant unfolds (`canUnfold`) by transparency and matcher reduction, for the
    /// session.
    unfold: RefCell<FxHashMap<(u8, bool, NameId), UnfoldCached>>,
    /// Whether the question continues the previous one's session ([`GlueSession`]).
    session_kept: bool,
    /// What reduction asks of a constant's environment entries, for the session
    /// ([`const_facts`]).
    facts: RefCell<FxHashMap<NameId, std::rc::Rc<ConstFacts>>>,
    /// What was read of imported constants, kept with the arena ([`ImportedMemo`]).
    imported: RefCell<ImportedMemo>,
    /// Meta's `zetaDeltaSet`.
    zeta_delta_set:
        lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>,
    /// Whether a variable of Meta's local context reduces to its value
    /// ([`slean_meta_arena::ctx::ReduceCtx::zeta_delta_fvar`]), and whether that value has
    /// metavariables, by number.
    zeta_fvars: RefCell<FxHashMap<u32, (ZetaFVar, bool)>>,
    /// A `let` variable whose value has metavariables was unfolded: no reduction fact is cached
    /// for the rest of the question ([`slean_meta_arena::ctx::ReduceCtx::caches_reliable`]).
    mvar_lets: Cell<bool>,
    /// `exponentiation.threshold` ([`slean_meta_arena::ArenaCtx::exponent_threshold`]).
    exponent_threshold: u64,
    /// Where dot notation resolves methods (`findMethod?`: the options and open declarations),
    /// for native elaboration ([`run_arena_elab`]).
    lval_scope: Option<(
        lean_types::lean::data::options::Options,
        lean_types::List<lean_types::lean::data::open_decl::OpenDecl>,
        TermScope,
    )>,
    /// The `FVarId` of each binder a native elaboration opened (`fun x => …`), by the checker's
    /// own variable number: how [`encode`] writes those variables.
    native_locals: std::cell::RefCell<FxHashMap<u32, Obj>>,
    /// The local context of each binder a native elaboration opened, with the local-context codes
    /// of the metavariables made under it ([`write_back`]'s [`LctxPlan::Under`]).
    native_scopes:
        std::cell::RefCell<Vec<(Vec<u32>, lean_types::lean::local_context::LocalContext)>>,
    /// Meta's options (their identity keys [`KeptCaches`]).
    options: Obj,
    /// `_sunfold` bodies at universe levels, decoded ([`MetaCtx`]'s `delta`).
    sunfold_values: RefCell<FxHashMap<(NameId, slean_term::LevelsId), ExprId>>,
    /// Lean's names by object (kept alive: the address is the key), as the checker's names.
    name_ids: RefCell<FxHashMap<usize, (Obj, NameId)>>,
    /// The reads a resolution's cache entry records, noted as the engine makes them (spec 023 FR38).
    recorded_reads: std::cell::Cell<u8>,
    /// This file's constants the session loaded, with the objects they were decoded from
    /// ([`continue_session`]).
    session_locals: RefCell<FxHashMap<NameId, Obj>>,
    /// The simp theorems' discrimination trees the session decoded nodes of, by object (kept
    /// alive: the address is the key).
    simp_trees: RefCell<FxHashMap<usize, (Obj, simp_native::TreeMemo)>>,
    /// Whether a constant is a class (`isClass`), for the session.
    classes: RefCell<FxHashMap<NameId, bool>>,
    /// Matchers' types and values at universe levels (`(c, us, unfold_dite)`, [`reduce_matcher`]).
    matchers: RefCell<FxHashMap<(NameId, slean_term::LevelsId, bool), (ExprId, ExprId)>>,
    /// The caches of the other reduction settings the engine switched away from, by
    /// [`slean_meta_arena::Config::reduction_key`] (the checker's reduction facts and
    /// `unfold`), swapped back in when it returns to one.
    cache_sets: Vec<(u32, Box<slean_meta_arena::Caches>)>,
    /// Emptied cache sets of earlier questions, for the settings this one meets
    /// ([`recycle_caches`]).
    spare_caches: Vec<Box<slean_meta_arena::Caches>>,
    /// LOCAL ONLY: type class resolution's question (synth_shadow).
    synth: Option<Box<synth_shadow::SynthState>>,
    /// The local instances of binders the engine opens outside a type class resolution (a
    /// `simp` call's `forallTelescope`): a resolution started there takes its own from its
    /// context (`SynthHost::local_instances` returns this list there).
    outside_local_insts: Vec<(NameId, ExprId)>,
    /// What a question other than a resolution keeps to run `synthPending` natively
    /// ([`synth_shadow::synth_pending_outside`]).
    pub(crate) synth_seed: Option<Box<synth_shadow::SynthSeed>>,
    /// A native `simp` call's Lean side ([`simp_native::SimpSeed`]).
    pub(crate) simp: Option<Box<simp_native::SimpSeed>>,
    /// The next `unfoldDefinition?` ignores the transparency (`unfoldDefinitionAny?`).
    pub(crate) ignore_transparency: bool,
    /// Meta's own caches as the question found them, and what it leaves there
    /// ([`meta_tiers::MetaTiers`]).
    pub(crate) meta_tiers: Option<Box<meta_tiers::MetaTiers>>,
    /// Definitions whose body is hidden from this module (`recordUnfoldAxiom`).
    pub(crate) unfold_axioms: RefCell<Vec<NameId>>,
    /// Chronological `trace.Meta.{isDefEq,isLevelDefEq,synthInstance}*` buffer when tracing is on
    /// for a standalone native `is_def_eq` call (spec 023 FR79). `None` when tracing is off.
    pub(crate) defeq_trace: Option<Vec<slean_meta_arena::trace::ArenaTraceEvent>>,
    /// Whether `trace.Meta.synthInstance*` is also active during a traced `is_def_eq` call.
    pub(crate) synth_tracing: bool,
    /// Whether `diagnostics` is enabled for this question.
    pub(crate) diag_on: bool,
    /// Instances recorded by nested `synthPending` when `diag_on` is true.
    pub(crate) diag_instances: RefCell<Vec<NameId>>,
    /// Whether `Meta.Context.trackZetaDelta` is enabled for this question.
    track_zeta_delta: bool,
    /// `Meta.Context.cacheInferType` for this question.
    cache_infer_type: bool,
    /// Custom `canUnfold?` Lean closure (`withCanUnfoldPred` / `withCbvOpaqueGuard`), when set.
    custom_can_unfold: Option<CustomCanUnfold>,
    /// What Meta throws where the question stopped at a constant (`getUnfoldableConst?` of one the
    /// environment does not have, `getFunInfo` of one it cannot realize for), after the question.
    thrown: Option<Thrown<NameId>>,
    /// Runtime stop condition (`maxRecDepth` / `maxHeartbeats` / `interrupted`) hit during native `isDefEq`.
    defeq_stop: Cell<Option<slean_meta_arena::DefEqStop>>,
    /// Exponents that exceeded `exponentiation.threshold` during native `reduce_nat` / `eval_nat`,
    /// flushed through `check_exponent` to emit Lean's warning.
    exponent_warnings: RefCell<Vec<Vec<u64>>>,
    /// Maximum recursion depth for native `isDefEq` (`Core.Context.maxRecDepth`).
    max_rec_depth: u32,
    /// Remaining recursion budget for `whnf` unfolding chains (`maxRecDepth - currRecDepth`, or
    /// `u32::MAX` when `maxRecDepth == 0`), matching `whnfImp`'s per-unfold `withIncRecDepth`.
    whnf_rec_budget: u32,
    /// Decoded instance-tree memo paired with the active [`Persist`] arena overlay.
    pub(super) synth_memo: Option<synth_shadow::SynthMemo>,
}

struct CustomCanUnfold {
    pred: lean_obj::closure::Closure,
    base_cfg: lean_types::lean::meta::basic::Config,
    core_ctx: lean_types::lean::core_m::Context,
    core_ref: lean_obj::monad::LeanRef<lean_types::lean::core_m::State>,
    error: RefCell<Option<lean_types::lean::exception::Exception>>,
}

/// Lean's `TransparencyMode` as the native engine's.
fn to_arena_transparency(
    t: crate::meta::basic::TransparencyMode,
) -> slean_meta_arena::Transparency {
    use crate::meta::basic::TransparencyMode as T;
    use slean_meta_arena::Transparency as A;
    match t {
        T::All => A::All,
        T::Default => A::Default,
        T::Reducible => A::Reducible,
        T::Instances => A::Instances,
        T::None => A::None,
        T::Implicit => A::Implicit,
    }
}

fn of_arena_transparency(
    t: slean_meta_arena::Transparency,
) -> crate::meta::basic::TransparencyMode {
    use crate::meta::basic::TransparencyMode as T;
    use slean_meta_arena::Transparency as A;
    match t {
        A::All => T::All,
        A::Default => T::Default,
        A::Reducible => T::Reducible,
        A::Instances => T::Instances,
        A::None => T::None,
        A::Implicit => T::Implicit,
    }
}

impl MetaCtx<'_> {
    /// Finds the constants the kernel environment lacks (this file's, not checked yet), for the
    /// question's loader, in Meta's environment.
    pub(super) fn constants(&self) -> impl Fn(&Obj) -> Option<Obj> + use<> {
        let env = self.lookup.clone();
        move |n| {
            let n = <Name as Value>::cast_ref(n);
            crate::env::environment::find_meta(&env.borrow(), n, false).map(|c| c.into_obj())
        }
    }

    /// Goes on under the engine's configuration `c`.
    fn set_config(&mut self, c: slean_meta_arena::Config) {
        self.acfg = c;
        self.transparency = of_arena_transparency(c.transparency);
        self.zeta = c.zeta;
        self.zeta_delta = c.zeta_delta;
        self.beta = c.beta;
        self.iota = c.iota;
        self.eta_struct = c.eta_struct;
        self.proj = match c.proj {
            slean_meta_arena::ProjMode::No => ProjMode::No,
            slean_meta_arena::ProjMode::Yes => ProjMode::WhnfCore,
            slean_meta_arena::ProjMode::YesWithDelta => ProjMode::Whnf,
            slean_meta_arena::ProjMode::YesWithDeltaI => ProjMode::AtMostInstances,
        };
    }
}

impl slean_meta_arena::ArenaCtx for MetaCtx<'_> {
    fn mctx(&self) -> &slean_meta_arena::MCtx {
        self.arena
    }

    fn mctx_mut(&mut self) -> &mut slean_meta_arena::MCtx {
        self.arena
    }

    fn local_instances<'c>(
        chk: &'c mut slean_meta_arena::Checker<'_, Self>,
    ) -> &'c mut Vec<(NameId, ExprId)> {
        // Outside a resolution (a telescope a `simp` or `isDefEq` call opens), the binders'
        // instances are kept aside: a resolution or foreign callback started under them takes its
        // local instances from here.
        if let Some(s) = chk.ctx.synth.as_mut() {
            &mut s.local_insts
        } else {
            &mut chk.ctx.outside_local_insts
        }
    }

    fn config(&self) -> slean_meta_arena::Config {
        let mut c = self.acfg;
        c.transparency = to_arena_transparency(self.transparency);
        c.zeta = self.zeta;
        c.zeta_delta = self.zeta_delta;
        c.beta = self.beta;
        c.iota = self.iota;
        c.eta_struct = self.eta_struct;
        c.proj = match self.proj {
            ProjMode::No => slean_meta_arena::ProjMode::No,
            ProjMode::WhnfCore => slean_meta_arena::ProjMode::Yes,
            ProjMode::Whnf => slean_meta_arena::ProjMode::YesWithDelta,
            ProjMode::AtMostInstances => slean_meta_arena::ProjMode::YesWithDeltaI,
        };
        c
    }

    fn realize_fun_info(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
        key: (ExprId, u32),
        full: bool,
        k: impl FnOnce(
            &mut slean_meta_arena::Checker<'_, Self>,
        ) -> slean_kernel::R<slean_meta_arena::funinfo::FunInfo>,
    ) -> slean_kernel::R<std::rc::Rc<slean_meta_arena::funinfo::FunInfo>> {
        let name = chk.ctx.name_obj(&chk.st, c);
        let env = &chk.ctx.env;
        let Some(rc) = crate::env::environment::realization_ctx(env, &name) else {
            chk.ctx.thrown = Some(Thrown::NoImportRealizations);
            return slean_meta_arena::decline(
                "getFunInfo: the imports have no realization context",
            );
        };
        if let Some((o, info)) = chk.ctx.imported.borrow().fun_infos.get(&key)
            && o.ptr_eq(rc.as_obj())
            && (info.full || !full)
        {
            return Ok(info.clone());
        }
        let info = std::rc::Rc::new(in_realization(chk, &rc, c.is_local(), k)?);
        let kept = (rc.into_obj(), info.clone());
        chk.ctx.imported.borrow_mut().fun_infos.insert(key, kept);
        Ok(info)
    }

    fn with_config<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        cfg: slean_meta_arena::Config,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> T,
    ) -> T {
        let old = <MetaCtx as slean_meta_arena::ArenaCtx>::config(&chk.ctx);
        if old == cfg {
            return f(chk);
        }
        let ko = cache_key(&chk.ctx);
        chk.ctx.set_config(cfg);
        let kc = cache_key(&chk.ctx);
        switch_caches(chk, ko, kc);
        let r = f(chk);
        chk.ctx.set_config(old);
        switch_caches(chk, kc, ko);
        r
    }

    fn flags(&self) -> slean_meta_arena::Flags {
        self.aflags
    }

    fn is_reducible(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, c);
        let st = crate::env::reducibility_attrs::get_reducibility_status_core(&chk.ctx.env, &n);
        st as u8 == 0
    }

    fn projection_info(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<slean_meta_arena::ProjInfo> {
        let f = const_facts(chk, c);
        f.projection(chk)
    }

    fn is_class(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        if let Some(&b) = chk.ctx.classes.borrow().get(&c) {
            return b;
        }
        let n = chk.ctx.name_obj(&chk.st, c);
        let b = crate::env::class::is_class(chk.ctx.env.clone(), &n);
        chk.ctx.classes.borrow_mut().insert(c, b);
        b
    }

    fn synth_pending(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: ExprId,
    ) -> slean_kernel::R<bool> {
        if chk.ctx.synth.is_some() {
            slean_meta_arena::synth::synth_pending(chk, m)
        } else if chk.ctx.synth_seed.is_some() {
            synth_shadow::synth_pending_outside(chk, m, true)
        } else {
            slean_meta_arena::default_synth_pending(chk, m)
        }
    }

    fn synth_inst_mvar(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: ExprId,
    ) -> slean_kernel::R<bool> {
        if chk.ctx.synth.is_some() {
            slean_meta_arena::synth::synth_inst_mvar(chk, m)
        } else if chk.ctx.synth_seed.is_some() {
            synth_shadow::synth_pending_outside(chk, m, false)
        } else {
            slean_meta_arena::default_synth_pending(chk, m)
        }
    }

    fn synth_inst_value(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: ExprId,
    ) -> slean_kernel::R<slean_meta_arena::InstSynth> {
        if chk.ctx.synth.is_some() {
            slean_meta_arena::synth::synth_inst_value(chk, m)
        } else {
            slean_meta_arena::default_synth_inst_value(chk, m)
        }
    }

    fn out_param_positions(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Vec<u32>> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let pos = crate::env::class::get_out_param_positions_q(chk.ctx.env.clone(), &n);
        pos.get().map(|a| {
            a.iter()
                .map(|k| k.to_u64().unwrap_or(u64::MAX) as u32)
                .collect()
        })
    }

    fn is_matcher(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, c);
        crate::meta::imports::may_be_matcher_name(&n)
            && crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n).is_some()
    }

    fn matcher_discrs(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<(u32, u32)> {
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n)?;
        let p = i.num_params().to_u64()? as u32;
        let d = i.num_discrs().to_u64()? as u32;
        Some((p + 1, d))
    }

    fn matcher_arity(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> Option<u32> {
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n)?;
        let p = i.num_params().to_u64()?;
        let d = i.num_discrs().to_u64()?;
        let a = i.alt_infos().len() as u64;
        u32::try_from(p + 1 + d + a).ok()
    }

    fn unfold_proj_inst(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        if chk.st.expr(e).kind() != slean_term::ExprKind::App {
            return Ok(None);
        }
        let f = chk.st.app_head(e);
        let TExprView::Const(c, _) = chk.st.expr_view(f) else {
            return Ok(None);
        };
        unfold_proj_inst(chk, e, c)
    }

    fn nat_heads(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
    ) -> Option<slean_meta_arena::NatHeads> {
        chk.ctx.imported.borrow().nat_heads.clone()
    }

    fn lookup_nat_head(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Option<&'static str>> {
        chk.ctx
            .imported
            .borrow()
            .nat_heads
            .as_ref()
            .map(|h| h.get(c))
    }

    fn set_nat_heads(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        heads: slean_meta_arena::NatHeads,
    ) {
        chk.ctx.imported.borrow_mut().nat_heads = Some(heads);
    }

    fn struct_direct_fields(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        struct_name: NameId,
    ) -> Option<(NameId, Vec<NameId>)> {
        let exporting = chk.ctx.env.is_exporting();
        if let Some(cached) = chk
            .ctx
            .imported
            .borrow()
            .struct_fields
            .get(&(struct_name, exporting))
        {
            return cached.clone();
        }
        let s_obj = chk.ctx.name_obj(&chk.st, struct_name);
        let imported = crate::env::environment::is_imported_const(&chk.ctx.env, &s_obj);
        let res = (|| {
            use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
            use lean_types::lean::structure::{StructureFieldInfoApi as _, StructureInfoApi as _};
            let info =
                crate::env::structure::get_structure_info_q(chk.ctx.env.clone(), s_obj.clone())
                    .get()
                    .cloned()?;
            if !info.parent_info().is_empty() {
                return None;
            }
            if info
                .field_info()
                .iter()
                .any(|fi| fi.subobject_q().get().is_some())
            {
                return None;
            }
            let ci = crate::env::environment::find(&chk.ctx.env, &s_obj, false)?;
            let ConstantInfoView::InductInfo { val } = ci.view() else {
                return None;
            };
            let mut ctors = val.ctors().iter();
            let ctor_obj = ctors.next()?.clone();
            if ctors.next().is_some() {
                return None;
            }
            if crate::core::private_name::is_private_name(&ctor_obj) {
                return None;
            }
            let ctor_id = chk.ctx.name_id(&mut chk.st, &ctor_obj);
            let field_ids: Vec<NameId> = info
                .field_names()
                .iter()
                .map(|fnm| chk.ctx.name_id(&mut chk.st, fnm))
                .collect();
            Some((ctor_id, field_ids))
        })();
        if imported {
            chk.ctx
                .imported
                .borrow_mut()
                .struct_fields
                .insert((struct_name, exporting), res.clone());
        }
        res
    }

    fn check_unfoldable(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> slean_kernel::R<bool> {
        // spec 027 FR20: `getUnfoldableConst?` (`isDeltaCandidate?`) throws Lean's `Unknown
        // constant` for a constant the environment's current view lacks.
        match with_const_facts(chk, c, |f, env| f.vis(env)) {
            ConstVis::Absent => unknown_constant(chk, c).map(|()| false),
            ConstVis::Defn | ConstVis::Thm => Ok(true),
            ConstVis::Axiom | ConstVis::Other => Ok(false),
        }
    }

    fn static_name(chk: &mut slean_meta_arena::Checker<'_, Self>, dotted: &'static str) -> NameId {
        // A `'static` literal keeps its address for the process's life: the same literal, the
        // same name (two copies of one text are two entries for the same name).
        let key = (dotted.as_ptr() as usize, dotted.len());
        if let Some(&n) = chk.ctx.imported.borrow().names.get(&key) {
            return n;
        }
        let n = chk.st.mk_name_from_dotted(dotted);
        chk.ctx.imported.borrow_mut().names.insert(key, n);
        n
    }

    fn elab_names(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
    ) -> slean_meta_arena::elab::ElabNames {
        if let Some(n) = chk.ctx.imported.borrow().elab_names {
            return n;
        }
        let n = slean_meta_arena::elab::ElabNames::intern(&mut chk.st);
        chk.ctx.imported.borrow_mut().elab_names = Some(n);
        n
    }

    fn follows_lean_caches(&self) -> bool {
        self.meta_tiers.as_ref().is_some_and(|t| t.infer_follow)
    }

    fn follows_lean_fun_info(&self) -> bool {
        self.meta_tiers.is_some()
    }

    fn cache_infer_type(&self) -> bool {
        self.cache_infer_type
    }

    fn lean_infer_cached(chk: &mut slean_meta_arena::Checker<'_, Self>, e: ExprId) -> bool {
        meta_tiers::lean_infer_cached(chk, e)
    }

    fn lean_infer_insert(chk: &mut slean_meta_arena::Checker<'_, Self>, e: ExprId, ty: ExprId) {
        meta_tiers::lean_infer_insert(chk, e, ty)
    }

    fn custom_can_unfold(&self) -> bool {
        self.custom_can_unfold.is_some() && !self.acfg.can_unfold_at_matcher
    }

    fn realizes_values(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, c);
        crate::env::environment::are_realizations_enabled_for_const(&chk.ctx.env, &n)
    }

    fn lean_fun_info_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
        n: usize,
    ) -> bool {
        meta_tiers::lean_fun_info_cached(chk, f, n)
    }

    fn lean_fun_info_insert(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
        n: usize,
        info: &slean_meta_arena::funinfo::FunInfo,
    ) {
        meta_tiers::lean_fun_info_insert(chk, f, n, info)
    }

    fn charge_heartbeats(&self, n: u64) {
        slean_leanobj::abi::add_heartbeats(n);
    }

    fn check_heartbeats(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_kernel::R<()> {
        // One per step, not per term the step made: what the overlay already holds from earlier
        // questions on the thread (which the scheduling decides) would decide the count.
        lean_obj::charge(1);
        if chk.ctx.past_heartbeat_limit() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxHeartbeats));
            return slean_meta_arena::decline("isDefEq: maxHeartbeats");
        }
        if chk.ctx.interrupted() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::Interrupted));
            return slean_meta_arena::decline("isDefEq: interrupted");
        }
        Ok(())
    }

    fn record_defeq_stop(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        stop: slean_meta_arena::DefEqStop,
    ) {
        if chk.ctx.defeq_stop.get().is_none() {
            chk.ctx.defeq_stop.set(Some(stop));
        }
    }

    fn max_rec_depth(chk: &slean_meta_arena::Checker<'_, Self>) -> u32 {
        chk.ctx.max_rec_depth
    }

    fn note_recorded_read(&self, read: slean_meta_arena::RecordedRead) {
        self.recorded_reads
            .set(self.recorded_reads.get() | read as u8);
    }

    fn recorded_reads(&self) -> u8 {
        self.recorded_reads.get()
    }

    fn set_recorded_reads(&self, reads: u8) {
        self.recorded_reads.set(reads);
    }

    fn unification_hint_candidates(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        t: ExprId,
    ) -> slean_kernel::R<Vec<NameId>> {
        let mut tree = match chk.ctx.hint_tree.take() {
            Some(t) => t,
            None => {
                let Some(d) = chk.ctx.hints.clone() else {
                    return Ok(Vec::new());
                };
                HintTree::new(chk, &d)
            }
        };
        let r = slean_meta_arena::discr::get_match(chk, &mut tree, t);
        chk.ctx.hint_tree = Some(tree);
        r
    }

    fn exponent_threshold(chk: &mut slean_meta_arena::Checker<'_, Self>) -> u64 {
        chk.ctx
            .note_recorded_read(slean_meta_arena::RecordedRead::ExponentiationThreshold);
        chk.ctx.exponent_threshold
    }

    fn warn_exponent(chk: &mut slean_meta_arena::Checker<'_, Self>, exp_limbs: &[u64]) {
        let mut ws = chk.ctx.exponent_warnings.borrow_mut();
        if !ws.iter().any(|prev| prev.as_slice() == exp_limbs) {
            ws.push(exp_limbs.to_vec());
        }
    }

    fn is_pattern_annotation(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: slean_term::MDataId,
    ) -> bool {
        // `patternAnnotation?`: `inaccessible?` (the whole map `_inaccessible := true`) or
        // `patternWithRef?` (a `_patWithRef` entry, whatever else the map holds).
        let inacc = Self::static_name(chk, "_inaccessible");
        let pat = Self::static_name(chk, "_patWithRef");
        let kv = chk.st.mdata(m);
        (kv.0.len() == 1 && kv.0[0] == (inacc, DataValue::Bool(true)))
            || kv.0.iter().any(|(k, _)| *k == pat)
    }

    fn env_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        synth_shadow::env_mark(chk)
    }

    fn env_rollback(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: usize) {
        synth_shadow::env_rollback(chk, mark)
    }

    fn is_nondep_let(chk: &mut slean_meta_arena::Checker<'_, Self>, x: ExprId) -> bool {
        let TExprView::FVar(FVarId(k)) = chk.st.expr_view(x) else {
            return false;
        };
        if k & FOREIGN_FVAR == 0 {
            return false;
        }
        let Some(o) = chk.ctx.dec.fvar_objs.get((k & !FOREIGN_FVAR) as usize) else {
            return false;
        };
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
        chk.ctx
            .lctx
            .fvar_id_to_decl()
            .find(id)
            .is_some_and(|d| matches!(d.view(), LocalDeclView::Ldecl { nondep: true, .. }))
    }

    fn let_decls_between(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        a: ExprId,
        b: ExprId,
    ) -> bool {
        let decls = lctx_decls(&chk.ctx.lctx);
        let n = decls.len();
        let open_native: Vec<u32> = chk
            .ctx
            .arena
            .open_locals()
            .iter()
            .filter_map(|&c| {
                (c & slean_meta_arena::LOCAL_FVAR != 0).then_some(c & !slean_meta_arena::LOCAL_FVAR)
            })
            .collect();
        let unified_idx = |e: ExprId| -> Option<usize> {
            match chk.st.expr_view(e) {
                TExprView::FVar(FVarId(k)) if k & FOREIGN_FVAR != 0 => {
                    let o = chk.ctx.dec.fvar_objs.get((k & !FOREIGN_FVAR) as usize)?;
                    let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
                    lctx_index_in(&decls, id)
                }
                TExprView::FVar(FVarId(i)) => {
                    if let Some(p) = open_native.iter().position(|&id| id == i) {
                        Some(n + p)
                    } else if (i as usize) < chk.lctx.len() {
                        Some(n + open_native.len() + i as usize)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let (Some(lo), Some(hi)) = (unified_idx(a), unified_idx(b)) else {
            return false;
        };
        if lo + 1 >= hi {
            return false;
        }
        let foreign_hi = hi.min(n);
        if lo + 1 < foreign_hi
            && decls[(lo + 1)..foreign_hi].iter().any(|d| {
                d.as_ref()
                    .is_some_and(|d| matches!(d.view(), LocalDeclView::Ldecl { .. }))
            })
        {
            return true;
        }
        if hi > n {
            let nat_lo = (lo + 1).saturating_sub(n);
            let nat_hi = (hi - n).min(open_native.len());
            if nat_lo < nat_hi
                && open_native[nat_lo..nat_hi]
                    .iter()
                    .any(|&id| chk.lctx.get(id as usize).is_some_and(|d| d.value.is_some()))
            {
                return true;
            }
        }
        false
    }

    fn lctx_slice_between(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        a: ExprId,
        b: ExprId,
    ) -> Option<Vec<ExprId>> {
        let decls = lctx_decls(&chk.ctx.lctx);
        let n = decls.len();
        let open_native: Vec<u32> = chk
            .ctx
            .arena
            .open_locals()
            .iter()
            .filter_map(|&c| {
                (c & slean_meta_arena::LOCAL_FVAR != 0).then_some(c & !slean_meta_arena::LOCAL_FVAR)
            })
            .collect();
        let unified_idx = |e: ExprId| -> Option<usize> {
            match chk.st.expr_view(e) {
                TExprView::FVar(FVarId(k)) if k & FOREIGN_FVAR != 0 => {
                    let o = chk.ctx.dec.fvar_objs.get((k & !FOREIGN_FVAR) as usize)?;
                    let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
                    lctx_index_in(&decls, id)
                }
                TExprView::FVar(FVarId(i)) => {
                    if let Some(p) = open_native.iter().position(|&id| id == i) {
                        Some(n + p)
                    } else if (i as usize) < chk.lctx.len() {
                        Some(n + open_native.len() + i as usize)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let lo = unified_idx(a)?;
        let hi = unified_idx(b)?;
        if lo > hi {
            return None;
        }
        let mut out = Vec::with_capacity(hi - lo + 1);
        if lo < n {
            let foreign_hi = hi.min(n - 1);
            for d in decls[lo..=foreign_hi].iter().flatten() {
                let fid = match d.view() {
                    LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                        fvar_id
                    }
                    LocalDeclView::_Phantom(..) => continue,
                };
                if let Some(pos) = chk.ctx.dec.fvar(&mut chk.st, fid.as_obj()) {
                    out.push(chk.st.mk_fvar(FVarId(FOREIGN_FVAR | pos)));
                }
            }
        }
        if hi >= n {
            let nat_lo = lo.saturating_sub(n);
            let open_len = open_native.len();
            if hi - n < open_len {
                for &id in &open_native[nat_lo..=(hi - n)] {
                    out.push(chk.st.mk_fvar(FVarId(id)));
                }
            } else {
                for &id in &open_native[nat_lo.min(open_len)..] {
                    out.push(chk.st.mk_fvar(FVarId(id)));
                }
                let raw_lo = nat_lo.saturating_sub(open_len);
                let raw_hi = (hi - n) - open_len;
                for id in raw_lo..=raw_hi {
                    out.push(chk.st.mk_fvar(FVarId(id as u32)));
                }
            }
        }
        Some(out)
    }

    fn structure_field_projection(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        induct: NameId,
        i: u32,
    ) -> Option<NameId> {
        // `mkProjFn`: `getStructureInfo?` (an inductive with one constructor need not be a
        // structure: `getStructureFields` would panic), then `getProjFn? i`.
        let n = chk.ctx.name_obj(&chk.st, induct);
        let info = crate::env::structure::get_structure_info_q(chk.ctx.env.clone(), n)
            .get()
            .cloned()?;
        let pf = crate::env::structure::get_proj_fn_q(&info, &lean_obj::Nat::small(i as usize))
            .get()
            .cloned()?;
        Some(chk.ctx.name_id(&mut chk.st, &pf))
    }

    fn resolve_dot_ident(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        type_name: NameId,
        field: NameId,
    ) -> Option<NameId> {
        let (opts, open_decls, _) = chk.ctx.lval_scope.clone()?;
        let t_obj = chk.ctx.name_obj(&chk.st, type_name);
        if crate::core::private_name::is_private_name(&t_obj) {
            return None;
        }
        let f_obj = chk.ctx.name_obj(&chk.st, field);
        let full_name = slean_init::core_data::init::prelude::name_append(t_obj, f_obj);
        let candidates = crate::env::resolve_name::resolve_global_name(
            chk.ctx.env.clone(),
            &opts,
            <Name as lean_types::init::prelude::NameApi>::anonymous(),
            open_decls,
            full_name,
        );
        let mut single: Option<Name> = None;
        for p in candidates.iter() {
            if p.snd().iter().next().is_some() {
                continue;
            }
            if single.is_some() {
                return None;
            }
            single = Some(p.fst().clone());
        }
        let c = single?;
        crate::env::environment::find(&chk.ctx.env, &c, false)?;
        Some(chk.ctx.name_id(&mut chk.st, &c))
    }

    fn other_pending_mvars(&self) -> bool {
        let scope = self.lval_scope.as_ref();
        scope.is_some_and(|(_, _, scope)| scope.pending_mvars)
    }

    fn lval_target(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        s: Option<NameId>,
        key: slean_meta_arena::elab_lval::LValKey,
    ) -> slean_meta_arena::elab_lval::LValLookup {
        use crate::elab::arena_elab::lval::{ObjKey, ObjLookup, ObjTarget};
        use slean_meta_arena::elab_lval::{LValKey, LValLookup, LValTarget};
        let Some((opts, open_decls, scope)) = chk.ctx.lval_scope.clone() else {
            return LValLookup::Decline;
        };
        let s = s.map(|s| chk.ctx.name_obj(&chk.st, s));
        let key = match key {
            LValKey::Field(f) => ObjKey::Field(chk.ctx.name_obj(&chk.st, f)),
            LValKey::Idx(i) => ObjKey::Idx(i),
        };
        let env = chk.ctx.env.clone();
        match crate::elab::arena_elab::lval::lval_target(
            &env,
            &opts,
            &open_decls,
            &scope.aux_full_names,
            s.as_ref(),
            &key,
        ) {
            ObjLookup::Found(ObjTarget::ProjFn {
                path,
                proj_fn,
                num_params,
            }) => LValLookup::Found(LValTarget::ProjFn {
                path: path
                    .iter()
                    .map(|n| chk.ctx.name_id(&mut chk.st, n))
                    .collect(),
                proj_fn: chk.ctx.name_id(&mut chk.st, &proj_fn),
                num_params,
            }),
            ObjLookup::Found(ObjTarget::Method { name, base }) => {
                LValLookup::Found(LValTarget::Method {
                    name: chk.ctx.name_id(&mut chk.st, &name),
                    base: chk.ctx.name_id(&mut chk.st, &base),
                })
            }
            ObjLookup::NotFound => LValLookup::NotFound,
            ObjLookup::Decline => LValLookup::Decline,
        }
    }

    fn aux_parent_projection_info(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<(u32, bool)> {
        use lean_types::lean::proj_fns::AuxParentProjectionInfoApi as _;
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::core::proj_fns::get_aux_parent_projection_info_q(chk.ctx.env.clone(), n)
            .get()
            .cloned()?;
        Some((
            i.num_params()
                .to_u64()
                .unwrap_or(u64::MAX)
                .min(u32::MAX as u64) as u32,
            i.from_class(),
        ))
    }

    fn decode_mvar(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId) -> bool {
        chk.ctx.decode_mvar_self(&mut chk.st, m)
    }

    fn decode_level_mvar(chk: &mut slean_meta_arena::Checker<'_, Self>, l: LevelId) -> bool {
        chk.ctx.decode_level_mvar_self(&mut chk.st, l)
    }

    fn theorem_signature(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<(Vec<NameId>, ExprId)> {
        use {crate::env::environment::find_const_val_with, lean_types::lean::declaration::*};
        let f = Some(const_facts(chk, c)).filter(|f| !f.imported)?;
        let (ps, ty) = find_const_val_with(&chk.ctx.env, &f.name, false, |v| {
            v.map(|v| (v.level_params().clone(), v.r#type().clone()))
        })?;
        let ty = chk.ctx.dec.expr(&mut chk.st, ty.as_obj())?;
        let ps = ps.iter().map(|n| chk.ctx.dec.name(&mut chk.st, n.as_obj()));
        Some((ps.collect(), ty))
    }

    fn default_instances(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        class: NameId,
    ) -> Vec<NameId> {
        use lean_types::ProdApi as _;
        let class = chk.ctx.name_obj(&chk.st, class);
        crate::elab::synthetic_m_vars::typed::get_default_instances_in(&chk.ctx.env, &class)
            .iter()
            .map(|p| chk.ctx.dec.name(&mut chk.st, p.fst().as_obj()))
            .collect()
    }

    fn defeq_tracing(chk: &slean_meta_arena::Checker<'_, Self>) -> bool {
        chk.ctx.defeq_trace.is_some() || chk.ctx.synth.as_ref().is_some_and(|s| s.defeq_tracing)
    }

    fn defeq_trace_push(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::trace::DefEqTraceEvent,
    ) {
        if let Some(dt) = chk.ctx.defeq_trace.as_mut() {
            dt.push(slean_meta_arena::trace::ArenaTraceEvent::DefEq(ev));
        } else if let Some(s) = chk.ctx.synth.as_mut() {
            s.trace
                .push(slean_meta_arena::trace::ArenaTraceEvent::DefEq(ev));
        }
    }

    fn level_trace_push(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::level::LevelTraceEvent,
    ) {
        if let Some(dt) = chk.ctx.defeq_trace.as_mut() {
            dt.push(slean_meta_arena::trace::ArenaTraceEvent::Level(ev));
        } else if let Some(s) = chk.ctx.synth.as_mut() {
            s.trace
                .push(slean_meta_arena::trace::ArenaTraceEvent::Level(ev));
        }
    }
}

/// The unification hints' tree, its root decoded once (per question), its nodes on request: the
/// candidates `getMatch` finds ([`slean_meta_arena::discr::get_match`]).
struct HintTree {
    root: Vec<(slean_meta_arena::discr::Key, Obj)>,
    root_by_key: FxHashMap<slean_meta_arena::discr::Key, usize>,
}

/// A key of the hints' tree. A hint's pattern is closed: a free variable's key never matches.
fn decode_hint_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    k: &lean_types::lean::meta::discr_tree::types::Key,
) -> slean_meta_arena::discr::Key {
    use lean_types::lean::meta::discr_tree::types::KeyView;
    use slean_meta_arena::discr::{Key, LitKey};
    match k.view() {
        KeyView::Const { a0, a1 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Const(n, a1.to_u64().unwrap_or(u64::MAX) as u32)
        }
        KeyView::Fvar { a1, .. } => {
            let x = chk.st.mk_fvar(FVarId(1 << 29));
            Key::FVar(x, a1.to_u64().unwrap_or(u64::MAX) as u32)
        }
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => {
                let v = match val.to_u64() {
                    Some(v) => slean_term::BigUint::from(v),
                    None => slean_term::BigUint::parse_bytes(val.to_string().as_bytes(), 10)
                        .unwrap_or_default(),
                };
                Key::Lit(LitKey::Nat(v))
            }
            lean_types::lean::expr::LiteralView::StrVal { val } => {
                Key::Lit(LitKey::Str(chk.st.intern_str(val.as_str())))
            }
        },
        KeyView::Star => Key::Star,
        KeyView::Other => Key::Other,
        KeyView::Arrow => Key::Arrow,
        KeyView::Proj { a0, a1, a2 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Proj(
                n,
                a1.to_u64().unwrap_or(u64::MAX) as u32,
                a2.to_u64().unwrap_or(u64::MAX) as u32,
            )
        }
    }
}

impl HintTree {
    fn new(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        d: &lean_types::lean::meta::discr_tree::types::DiscrTree<Name>,
    ) -> HintTree {
        use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let mut entries: Vec<(lean_types::lean::meta::discr_tree::types::Key, Obj)> = Vec::new();
        d.root()
            .foldl((), |(), k, c| entries.push((k.clone(), c.as_obj().clone())));
        let mut root = Vec::with_capacity(entries.len());
        let mut root_by_key = FxHashMap::default();
        for (k, c) in entries {
            let k = decode_hint_key(chk, &k);
            root_by_key.entry(k.clone()).or_insert(root.len());
            root.push((k, c));
        }
        HintTree { root, root_by_key }
    }
}

impl slean_meta_arena::discr::TrieSource<MetaCtx<'_>> for HintTree {
    type Node = Obj;
    type Value = NameId;

    fn root_find(
        &mut self,
        _chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        k: &slean_meta_arena::discr::Key,
    ) -> Option<Obj> {
        self.root_by_key.get(k).map(|&i| self.root[i].1.clone())
    }

    fn root_all(
        &mut self,
        _chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ) -> Vec<(slean_meta_arena::discr::Key, Obj)> {
        self.root.clone()
    }

    fn view(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        n: &Obj,
    ) -> std::rc::Rc<slean_meta_arena::discr::TrieView<Obj, NameId>> {
        use lean_types::compat::{CompatTrieView, discr_trie_force, discr_trie_view};
        use slean_meta_arena::discr::TrieView;
        type T = lean_types::lean::meta::discr_tree::types::Trie<Name>;
        let t = discr_trie_force(<T as Value>::cast_ref(n));
        std::rc::Rc::new(match discr_trie_view(&t) {
            CompatTrieView::Chain { key, child } => {
                TrieView::Chain(decode_hint_key(chk, key), child.as_obj().clone())
            }
            CompatTrieView::Node { vs, children } => {
                let vs = vs.iter().map(|v| chk.ctx.name_id(&mut chk.st, v)).collect();
                let cs = children
                    .iter()
                    .map(|kc| (decode_hint_key(chk, kc.fst()), kc.snd().as_obj().clone()))
                    .collect();
                TrieView::Node(vs, cs)
            }
        })
    }
}

/// The index of `id`'s declaration in a flattened `lctx_decls` slice.
fn lctx_index_in(
    decls: &[Option<lean_types::lean::local_context::LocalDecl>],
    id: &lean_types::lean::expr::FVarId,
) -> Option<usize> {
    decls.iter().position(|d| {
        d.as_ref().is_some_and(|d| match d.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                fvar_id == id
            }
            LocalDeclView::_Phantom(..) => false,
        })
    })
}

/// The declarations of `lctx` in order (`None` for erased ones), walked directly over the
/// `PersistentArray` tree in a single O(n) pass.
fn lctx_decls(
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Vec<Option<lean_types::lean::local_context::LocalDecl>> {
    use lean_types::lean::data::persistent_array::{
        PersistentArrayApi as _, PersistentArrayNode, PersistentArrayNodeView,
    };
    fn walk_node(
        node: &PersistentArrayNode<lean_types::Option<lean_types::lean::local_context::LocalDecl>>,
        out: &mut Vec<Option<lean_types::lean::local_context::LocalDecl>>,
    ) {
        match node.view() {
            PersistentArrayNodeView::Node { cs } => {
                for c in cs.iter() {
                    walk_node(c, out);
                }
            }
            PersistentArrayNodeView::Leaf { vs } => {
                for v in vs.iter() {
                    out.push(v.get().cloned());
                }
            }
            PersistentArrayNodeView::_Phantom(..) => unreachable!(),
        }
    }
    let ds = lctx.decls();
    let mut out = Vec::with_capacity(ds.size().to_u64().unwrap_or(0) as usize);
    walk_node(ds.root(), &mut out);
    for v in ds.tail().iter() {
        out.push(v.get().cloned());
    }
    out
}

/// Meta's `ProjReductionKind`: `no`, `yes` (`whnfCore`), `yesWithDelta` (`whnf`),
/// `yesWithDeltaI` (`whnfAtMostI`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ProjMode {
    No,
    WhnfCore,
    Whnf,
    AtMostInstances,
}

impl MetaCtx<'_> {
    /// Decodes a single expression metavariable `m` on demand from `self.dec.mctx` into
    /// `self.arena` without eagerly traversing its type or assignment (nested mvars/fvars stay
    /// lazy too).
    pub(super) fn decode_mvar_self(&mut self, st: &mut Local<'_>, m: ExprId) -> bool {
        if self.arena.decl(m).is_some() {
            return true;
        }
        let TExprView::MVar(n) = st.expr_view(m) else {
            return false;
        };
        let dec = &mut *self.dec;
        let mut ok = false;
        if let (Some(mctx), Some(id)) = (dec.mctx.clone(), dec.mvar_ids.get(&n).cloned()) {
            use lean_types::lean::metavar_context::{MetavarContextApi as _, MetavarDeclApi as _};
            if !dec.d_assign_empty.1
                && let Some(da) = crate::meta::meta_basic::mctx_delayed_assignment(&mctx, &id)
            {
                use lean_types::lean::expr::ExprView;
                use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
                let mut fvars = Vec::with_capacity(da.fvars().len());
                let mut fvars_ok = true;
                for fv in da.fvars().iter() {
                    let ExprView::Fvar { fvar_id } = fv.view() else {
                        fvars_ok = false;
                        break;
                    };
                    let k = dec.fvar_ordinal(st, fvar_id.as_obj());
                    fvars.push(st.mk_fvar(FVarId(FOREIGN_FVAR | k)));
                }
                if fvars_ok {
                    let pid = da.mvar_id_pending().clone();
                    let pn = dec.name(st, pid.as_obj());
                    dec.mvar_ids.entry(pn).or_insert(pid);
                    let pending = st.mk_mvar(pn);
                    dec.delayed.insert(m);
                    self.arena
                        .add_delayed(m, slean_meta_arena::DelayedAssign { fvars, pending });
                }
            }
            if let Some(d) = crate::meta::meta_basic::mctx_find_decl(&mctx, &id) {
                let d_addr = d.as_obj().addr();
                let decoded = if let Some(&(_, ty, un, kind, depth, nsa)) =
                    dec.decoded_mvar_decls.get(&d_addr)
                {
                    Some((ty, un, kind, depth, nsa))
                } else {
                    if !d.lctx().as_obj().ptr_eq(dec.lctx.as_obj()) {
                        let _ = dec.lctx_list(st, d.lctx());
                    }
                    dec.expr(st, d.r#type().as_obj()).map(|ty| {
                        let un = dec.name(st, d.user_name().as_obj());
                        let kind = d.kind() as u8;
                        let depth = d.depth().to_u64().unwrap_or(0) as u32;
                        let nsa = d.num_scope_args().to_u64().unwrap_or(0) as u32;
                        if dec.decoded_mvar_decls.len() >= 4096 {
                            dec.decoded_mvar_decls.clear();
                        }
                        dec.decoded_mvar_decls
                            .insert(d_addr, (d.as_obj().clone(), ty, un, kind, depth, nsa));
                        (ty, un, kind, depth, nsa)
                    })
                };
                if let Some((ty, user_name, kind, depth, num_scope_args)) = decoded {
                    let (mlctx, mscope) = dec.lctx_scope(st, d.lctx());
                    if *mlctx != *self.arena.base_lctx
                        && !self.mvar_lctxs.iter().any(|(c, _)| **c == *mlctx)
                    {
                        self.mvar_lctxs.push((mlctx.clone(), d.lctx().clone()));
                    }
                    let instance_typed =
                        !dec.inst_typed_empty.1 && mctx.instance_typed_m_vars().contains(&id);
                    let base_val = if !dec.e_assign_empty.1 {
                        crate::meta::meta_basic::mctx_expr_assignment(&mctx, &id)
                            .and_then(|v| dec.expr(st, v.as_obj()))
                    } else {
                        None
                    };
                    self.arena.add_decl(
                        slean_meta_arena::MVarDecl {
                            term: m,
                            ty,
                            lctx: mlctx,
                            scope: mscope,
                            kind: match kind {
                                0 => slean_meta_arena::MVarKind::Natural,
                                1 => slean_meta_arena::MVarKind::Synthetic,
                                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                            },
                            depth,
                            num_scope_args,
                            instance_typed,
                        },
                        base_val,
                    );
                    self.mvar_ids.push((m, id));
                    if let Some(s) = self.synth.as_mut() {
                        s.user_names.insert(m, user_name);
                    }
                    ok = true;
                }
            }
        }
        dec.sync_fvar_decls_len();
        ok
    }

    /// Decodes a single universe metavariable `l` on demand from `self.dec.mctx` into `self.arena`.
    pub(super) fn decode_level_mvar_self(&mut self, st: &mut Local<'_>, l: LevelId) -> bool {
        if self.arena.has_level_decl(l) {
            return true;
        }
        let TLevelView::MVar(n) = st.level_view(l) else {
            return false;
        };
        let dec = &mut *self.dec;
        let mut ok = false;
        if let (Some(mctx), Some(id)) = (dec.mctx.clone(), dec.lmvar_ids.get(&n).cloned()) {
            use lean_types::lean::metavar_context::MetavarContextApi as _;
            use slean_rt::containers::PersistentHashMapExt as _;
            let decls = mctx.l_decls().as_obj();
            if !dec.ldepths.0.as_ref().is_some_and(|o| o.ptr_eq(decls)) {
                dec.ldepths.0 = Some(decls.clone());
                dec.ldepths.1.clear();
            }
            let depth = match dec.ldepths.1.get(&n) {
                Some(&d) => d,
                None => {
                    let d = crate::data::vocab::metavar_context::find_level_depth_q(&mctx, &id)
                        .get()
                        .map_or(0, |d| d.to_u64().unwrap_or(0) as u32);
                    dec.ldepths.1.insert(n, d);
                    d
                }
            };
            let base_val = if dec.l_assign_empty.1 {
                None
            } else {
                let values = mctx.l_assignment().as_obj();
                if !dec.lvalues.0.as_ref().is_some_and(|o| o.ptr_eq(values)) {
                    dec.lvalues.0 = Some(values.clone());
                    dec.lvalues.1.clear();
                }
                match dec.lvalues.1.get(&n) {
                    Some(&v) => v,
                    None => {
                        let v = mctx.l_assignment().find(&id).cloned().map(|v| {
                            dec.roots.push(v.as_obj().clone());
                            dec.level(st, &v)
                        });
                        dec.lvalues.1.insert(n, v);
                        v
                    }
                }
            };
            self.arena
                .add_level_decl(slean_meta_arena::LMVarDecl { level: l, depth }, base_val);
            ok = true;
        }
        ok
    }

    /// spec 044 FR9: whether the elaboration is interrupted (`checkSystem`'s `checkInterrupted`):
    /// its cancellation token set, or its session canceled (a served run whose client is gone),
    /// read once every [`INTERRUPT_CHECK_STEPS`] steps. Lean's `whnf` and `isDefEq` check at each
    /// of their steps; the native engines checked none, and a long reduction ran on past a cancel
    /// (an edit's in the language server, a killed client's in the session server).
    pub(crate) fn interrupted(&self) -> bool {
        let n = self.steps_unchecked.get() + 1;
        if n < INTERRUPT_CHECK_STEPS {
            self.steps_unchecked.set(n);
            return false;
        }
        self.steps_unchecked.set(0);
        slean_rt::session::interrupted()
            || self
                .cancel_tk
                .as_ref()
                .is_some_and(slean_init::system::init::system::cancel_token::is_set)
    }

    /// Whether the elaboration's heartbeats are past its `maxHeartbeats`
    /// ([`MetaCtx::heartbeat_limit`]).
    pub(crate) fn past_heartbeat_limit(&self) -> bool {
        self.heartbeat_limit
            .is_some_and(|l| slean_leanobj::abi::heartbeats() > l)
    }

    /// The index (`LocalDecl.index`) of free variable `k`'s declaration in the question's local
    /// context.
    pub(crate) fn fvar_index(&self, k: usize) -> Option<u64> {
        let fv = self.dec.fvar_objs.get(k)?;
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv);
        let d = self.lctx.fvar_id_to_decl().find(id)?;
        match d.view() {
            LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                index.to_u64()
            }
        }
    }

    /// Runs `f` at transparency `t` (and `canUnfold` predicate `at_matcher`), the caches the
    /// answers of [`ReduceCtx::unfold_ok`] fed cleared before and after.
    fn with_transparency<T>(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        t: crate::meta::basic::TransparencyMode,
        at_matcher: bool,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> T,
    ) -> T {
        let saved = (chk.ctx.transparency, chk.ctx.acfg.can_unfold_at_matcher);
        if saved == (t, at_matcher) {
            return f(chk);
        }
        let ko = cache_key(&chk.ctx);
        chk.ctx.transparency = t;
        chk.ctx.acfg.can_unfold_at_matcher = at_matcher;
        let kc = cache_key(&chk.ctx);
        switch_caches(chk, ko, kc);
        let r = f(chk);
        chk.ctx.transparency = saved.0;
        chk.ctx.acfg.can_unfold_at_matcher = saved.1;
        switch_caches(chk, kc, ko);
        r
    }

    /// The checker's name for Lean's `n`.
    fn name_id(&self, st: &mut Local<'_>, n: &Name) -> NameId {
        let key = n.as_obj().addr();
        if let Some(&(_, id)) = self.name_ids.borrow().get(&key) {
            return id;
        }
        let id = match n.view() {
            NameView::Anonymous => NameId::ANONYMOUS,
            NameView::Str { pre, str: s } => {
                let p = self.name_id(st, pre);
                slean_kernel_lean::nbe_bridge::intern_name_str(st, p, s.as_str())
            }
            NameView::Num { pre, i } => {
                let p = self.name_id(st, pre);
                st.intern_name(TNameView::Num(p, i.to_u64().unwrap_or(u64::MAX)))
            }
        };
        self.name_ids
            .borrow_mut()
            .insert(key, (n.as_obj().clone(), id));
        id
    }

    fn name_obj(&self, st: &Local<'_>, n: NameId) -> Name {
        if let Some(x) = self.names.borrow().get(&n) {
            return x.clone();
        }
        let x = match st.name_view(n) {
            TNameView::Anonymous => Name::anonymous(),
            TNameView::Str(NameId::ANONYMOUS, s) => {
                slean_kernel_lean::nbe_bridge::decode_root_str(st.str(s))
            }
            TNameView::Str(p, s) => {
                let p = self.name_obj(st, p);
                Name::str(p, lean_obj::LString::new(st.str(s)))
            }
            TNameView::Num(p, k) => {
                let p = self.name_obj(st, p);
                Name::num(p, lean_obj::Nat::from_u64(k))
            }
        };
        self.names.borrow_mut().insert(n, x.clone());
        x
    }
}

impl ReduceCtx for MetaCtx<'_> {
    const FOREIGN_FVARS: bool = true;
    const KERNEL_RECURSORS: bool = false;
    const MVARS: bool = true;

    /// The room below the caller on Lean's thread (spec 027 FR20): 1 GiB stacks
    /// (`slean_rt::init::thread_stack_size`), less what the elaboration holds above.
    fn stack_room() -> Option<usize> {
        let low = slean_rt::init::current_thread_stack_low()?;
        let marker = 0u8;
        let sp = std::hint::black_box(&marker) as *const u8 as usize;
        Some(sp.saturating_sub(low))
    }
    const META_LEVELS: bool = true;

    /// Metavariables Meta had assigned were decoded as their values: a value here is one the
    /// shadow assigned.
    fn mvar_value(&mut self, st: &mut Local<'_>, m: ExprId) -> Option<ExprId> {
        if self.arena.decl(m).is_none() {
            self.decode_mvar_self(st, m);
        }
        self.arena.value(m)
    }

    fn mvar_type(&mut self, st: &mut Local<'_>, m: ExprId) -> Option<ExprId> {
        if self.arena.decl(m).is_none() {
            self.decode_mvar_self(st, m);
        }
        self.arena.decl(m).map(|d| d.ty)
    }

    fn whnf_delayed_assigned(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
        e: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        slean_meta_arena::whnf_delayed_assigned(chk, f, e)
    }

    fn stuck_mvar(&mut self, _m: ExprId) -> slean_kernel::R<()> {
        Ok(())
    }

    fn zeta_delta_fvar(&self, fv: FVarId) -> bool {
        // `whnfEasyCases`: a `let` variable (not a `have`) of Meta's local context reduces when it
        // is an implementation detail, with `zetaDelta`, or when `zetaDeltaSet` has it. The
        // checker's own variables follow `zetaDelta`.
        if fv.0 & FOREIGN_FVAR == 0 {
            return self.zeta_delta;
        }
        let k = fv.0 & !FOREIGN_FVAR;
        // What the variable's declaration decides, whatever the configuration (which changes
        // within a question, `withInferTypeConfig` among others): `Some(always)` for a `let`
        // (`always` when an implementation detail or in `zetaDeltaSet`), `None` for another
        // declaration; an unknown variable follows `zetaDelta`.
        let known = self.zeta_fvars.borrow().get(&k).copied();
        let (zeta, mvars) = match known {
            Some(x) => x,
            None => {
                let x = match self.dec.fvar_objs.get(k as usize) {
                    Some(o) => {
                        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
                        match self.lctx.fvar_id_to_decl().find(id) {
                            Some(d) => match d.view() {
                                LocalDeclView::Ldecl {
                                    nondep: false,
                                    value,
                                    ..
                                } => (
                                    ZetaFVar::Let(
                                        crate::data::vocab::local_context::is_implementation_detail(
                                            d,
                                        ) || crate::meta::imports::fvar_id_set_contains(
                                            &self.zeta_delta_set,
                                            id,
                                        ),
                                    ),
                                    value.has_expr_mvar(),
                                ),
                                _ => (ZetaFVar::Not, false),
                            },
                            None => (ZetaFVar::Unknown, true),
                        }
                    }
                    None => (ZetaFVar::Unknown, true),
                };
                self.zeta_fvars.borrow_mut().insert(k, x);
                x
            }
        };
        let b = match zeta {
            ZetaFVar::Let(always) => always || self.zeta_delta,
            ZetaFVar::Not => false,
            ZetaFVar::Unknown => self.zeta_delta,
        };
        // Its value's metavariables may be assigned later in the question: what it reduces to
        // is cached no more ([`slean_meta_arena::ctx::ReduceCtx::caches_reliable`]).
        if b && mvars {
            self.mvar_lets.set(true);
        }
        b
    }

    fn tracks_zeta_delta(&self) -> bool {
        self.track_zeta_delta
    }

    fn caches_reliable(&self) -> bool {
        !self.mvar_lets.get()
    }

    fn name_counter(&self) -> Option<(u64, u64, bool)> {
        Some(self.arena.name_counter())
    }

    fn replay_names(&mut self, n: u32) {
        self.arena.replay_names(n);
    }

    fn replays_every_hit(&self) -> bool {
        !self.meta_tiers.as_ref().is_some_and(|t| t.infer_follow)
    }

    fn reduction_generation(&self) -> Option<[u64; 3]> {
        Some(self.arena.reduction_generation())
    }

    fn heartbeats(&self) -> u64 {
        slean_leanobj::abi::heartbeats()
    }

    fn replay_heartbeats(&self, n: u64) {
        slean_leanobj::abi::add_heartbeats(n);
    }

    fn lean_cached_names(&mut self, n: u32) {
        // Without Meta's caches followed, a hit takes the names again: a computation around it
        // counts them ([`ReduceCtx::replays_every_hit`]).
        if self.meta_tiers.as_ref().is_some_and(|t| t.infer_follow) {
            self.arena.lean_cached_names(n);
        }
    }

    fn lean_whnf_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<ExprId> {
        meta_tiers::lean_whnf_cached(chk, e)
    }

    fn lean_whnf_insert(chk: &mut slean_meta_arena::Checker<'_, Self>, e: ExprId, r: ExprId) {
        meta_tiers::lean_whnf_insert(chk, e, r)
    }

    fn foreign_local_decl(&mut self, st: &mut Local<'_>, fv: FVarId) -> Option<LocalDecl> {
        let k = fv.0 & !FOREIGN_FVAR;
        if k >= PLACEHOLDER_FVAR {
            return self.imported.borrow().placeholder_decl;
        }
        if k >= MATCHER_ALT_FVAR {
            return self
                .matcher_fvars
                .get((k - MATCHER_ALT_FVAR) as usize)
                .copied();
        }
        if self.dec.collected_fvars.contains(k) {
            return self.dec.fvar_decls.get(k as usize).copied().flatten();
        }
        // On-demand decode & collection of `k` (and only `k`'s transitive closure): avoids
        // eagerly decoding every `FVar`'s dependent type in `Dec::collect` before `isDefEq`.
        let dec = &mut *self.dec;
        let prev_lazy = dec.lazy_fvars;
        dec.lazy_fvars = true;
        dec.collect_limit = None;
        let _ = dec.collect_one_fvar(st, k);
        dec.lazy_fvars = prev_lazy;

        for i in std::mem::take(&mut dec.mvars) {
            if self.arena.decl(i.term).is_none() {
                let (mlctx, mscope) = dec.lctx_scope(st, &i.lctx);
                if *mlctx != *self.arena.base_lctx
                    && !self.mvar_lctxs.iter().any(|(c, _)| **c == *mlctx)
                {
                    self.mvar_lctxs.push((mlctx.clone(), i.lctx));
                }
                let base_val = dec.eassigned.remove(&i.term);
                self.arena.add_decl(
                    slean_meta_arena::MVarDecl {
                        term: i.term,
                        ty: i.ty,
                        lctx: mlctx,
                        scope: mscope,
                        kind: match i.kind {
                            0 => slean_meta_arena::MVarKind::Natural,
                            1 => slean_meta_arena::MVarKind::Synthetic,
                            _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                        },
                        depth: i.depth,
                        num_scope_args: i.num_scope_args,
                        instance_typed: i.instance_typed,
                    },
                    base_val,
                );
                self.mvar_ids.push((i.term, i.id));
            }
        }
        for i in std::mem::take(&mut dec.lmvars) {
            if !self.arena.has_level_decl(i.level) {
                let base_val = dec.lassigned.remove(&i.level);
                self.arena.add_level_decl(
                    slean_meta_arena::LMVarDecl {
                        level: i.level,
                        depth: i.depth,
                    },
                    base_val,
                );
            }
        }
        for (m, da) in std::mem::take(&mut dec.delayed_assigns) {
            self.arena.add_delayed(m, da);
        }

        dec.sync_fvar_decls_len();
        if !dec.collected_fvars.contains(k) {
            return None;
        }
        dec.fvar_decls.get(k as usize).copied().flatten()
    }

    fn foreign_is_let(&mut self, _st: &mut Local<'_>, fv: FVarId) -> bool {
        let k = fv.0 & !FOREIGN_FVAR;
        if k >= PLACEHOLDER_FVAR {
            return self
                .imported
                .borrow()
                .placeholder_decl
                .is_some_and(|d| d.value.is_some());
        }
        if k >= MATCHER_ALT_FVAR {
            return self
                .matcher_fvars
                .get((k - MATCHER_ALT_FVAR) as usize)
                .is_some_and(|d| d.value.is_some());
        }
        if self.dec.collected_fvars.contains(k) {
            return self
                .dec
                .fvar_decls
                .get(k as usize)
                .copied()
                .flatten()
                .is_some_and(|d| d.value.is_some());
        }
        if let Some(cached) = self.dec.collected_fvars.is_let_cached(k) {
            return cached;
        }
        let Some(fv_obj) = self.dec.fvar_objs.get(k as usize) else {
            return false;
        };
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv_obj);
        let is_let = match self.lctx.fvar_id_to_decl().find(id) {
            Some(d) => matches!(d.view(), LocalDeclView::Ldecl { .. }),
            None => {
                if let Some(Some(d)) = self.dec.fvar_decls.get(k as usize) {
                    d.value.is_some()
                } else {
                    self.dec.outside_decls.get(&k).is_some_and(|vs| {
                        vs.iter().any(|o| {
                            matches!(
                                <lean_types::lean::local_context::LocalDecl as Value>::cast_ref(o)
                                    .view(),
                                LocalDeclView::Ldecl { .. }
                            )
                        })
                    })
                }
            }
        };
        self.dec.collected_fvars.set_is_let(k, is_let);
        is_let
    }

    fn unfold_ok(&self, st: &Local<'_>, c: &slean_term::decl::ConstantInfo) -> bool {
        // `getUnfoldableConst?` (Lean/Meta/GetUnfoldableConst.lean): a theorem never unfolds.
        if matches!(c, slean_term::decl::ConstantInfo::Thm(_)) {
            return false;
        }
        let n = c.name();
        let key = (
            (self.transparency as u8) | ((self.env.is_exporting() as u8) << 4),
            self.acfg.can_unfold_at_matcher,
            n,
        );
        // At a matcher (`whnfMatcher` at the reducible transparencies), `canUnfoldAtMatcher`
        // decides: `withCanUnfoldAtMatcherPred` drops a custom predicate
        // (`customCanUnfoldPredicate? := none`), which `fun_prop`'s `withCanUnfoldPred` sets.
        let custom = if self.acfg.can_unfold_at_matcher {
            None
        } else {
            self.custom_can_unfold.as_ref()
        };
        if custom.is_none()
            && let Some(&cached) = self.unfold.borrow().get(&key)
        {
            let b = cached == UnfoldCached::Yes;
            synth_shadow::log_unfold(self.transparency, self.acfg.can_unfold_at_matcher, n, b);
            return b;
        }
        let name = self.name_obj(st, n);
        let hidden =
            crate::env::environment::find_async_either_with(&self.env, &name, false, |c| {
                !c.is_some_and(|c| {
                    matches!(
                        c.kind(),
                        lean_types::lean::environment::ConstantKind::Defn
                            | lean_types::lean::environment::ConstantKind::Thm
                    )
                })
            });
        let cached = if hidden {
            UnfoldCached::Hidden
        } else if let Some(cu) = custom {
            use lean_types::lean::meta::basic::ConfigApi as _;
            let cfg = cu
                .base_cfg
                .clone()
                .with_transparency(self.transparency)
                .with_can_unfold_predicate_config(false);
            let ok = match crate::env::environment::find_meta(&self.env, &name, false) {
                Some(info) => lean_obj::monad::Layer::with_state_ref(
                    &cu.core_ctx,
                    &cu.core_ref,
                    lean_obj::monad::Io::new(),
                    |core| match cu.pred.call(core, vec![cfg.into_obj(), info.into_obj()]) {
                        Ok(r) => r.unbox() == Some(1),
                        Err(e) => {
                            let mut err = cu.error.borrow_mut();
                            if err.is_none() {
                                *err = Some(lean_types::lean::exception::Exception::from_obj(e));
                            }
                            false
                        }
                    },
                ),
                None => false,
            };
            if ok {
                UnfoldCached::Yes
            } else {
                UnfoldCached::No
            }
        } else if crate::meta::get_unfoldable_const::can_unfold_name_env(
            &self.env,
            self.transparency,
            self.acfg.can_unfold_at_matcher,
            &name,
        ) {
            UnfoldCached::Yes
        } else {
            UnfoldCached::No
        };
        let b = cached == UnfoldCached::Yes;
        if custom.is_none() {
            self.unfold.borrow_mut().insert(key, cached);
        }
        synth_shadow::log_unfold(self.transparency, self.acfg.can_unfold_at_matcher, n, b);
        b
    }

    /// Meta's `whnfCore` reductions the kernel does not know: a matcher's application
    /// (`reduceMatcher?`), and an auxiliary recursor's or `noConfusion`'s unfolded
    /// (`isAuxDef`, `deltaBetaDefinition`).
    fn reduce_app(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        let f = chk.st.app_head(e);
        let TExprView::Const(c, _) = chk.st.expr_view(f) else {
            return Ok(None);
        };
        let facts = const_facts(chk, c);
        let args = |chk: &slean_meta_arena::Checker<'_, Self>| {
            slean_meta_arena::app_spine_small(&chk.st, e).1
        };
        if let Some(info) = facts.matcher(&chk.ctx.env) {
            let args = args(chk);
            return reduce_matcher(chk, f, &args, info);
        }
        if facts.aux_recursor(&chk.ctx.env) {
            return Ok(unfold_head_beta(chk, e));
        }
        let Some(info) = chk.find_or_load_const(c) else {
            return Ok(None);
        };
        match &*info {
            slean_term::decl::ConstantInfo::Rec(rv) => {
                let rv = rv.clone();
                let args = args(chk);
                let r = reduce_rec(chk, c, e, &rv, &args)?;
                if r.is_some()
                    && let Some(u) = chk.unfolds.as_mut()
                {
                    *u.entry(c).or_insert(0) += 1;
                }
                Ok(r)
            }
            slean_term::decl::ConstantInfo::Quot(q) => {
                let kind = q.kind;
                let args = args(chk);
                let r = reduce_quot_rec(chk, kind, &args)?;
                if r.is_some()
                    && let Some(u) = chk.unfolds.as_mut()
                {
                    *u.entry(c).or_insert(0) += 1;
                }
                Ok(r)
            }
            _ => Ok(None),
        }
    }

    /// Meta's `unfoldDefinition?` where it is not the kernel's delta: smart unfolding (the
    /// `_sunfold` body, kept only when `smartUnfoldingReduce?` reduces its marked matches and the
    /// structural recursion's argument reduces to a constructor; a constant alone with a
    /// `_sunfold` body does not unfold), a matcher, which delta never unfolds (`whnfCore` reduces
    /// it), and `unfoldProjInstWhenInstances?` for a head the transparency does not unfold.
    fn delta(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<slean_meta_arena::ctx::Delta> {
        use slean_meta_arena::ctx::Delta;
        let f = chk.st.app_head(e);
        let TExprView::Const(c, ls) = chk.st.expr_view(f) else {
            return Ok(Delta::Kernel);
        };
        let has_args = f != e;
        // `matchConstAux (ignoreTransparency := true)`: consume before any early exit so a failed
        // unfolding never leaves `ignore_transparency` set for the next `delta` call.
        let ignore = std::mem::take(&mut chk.ctx.ignore_transparency);
        // `getUnfoldableConst?` (an application's head; `unfoldDefinition?` looks a bare constant
        // up with `getUnfoldableConstNoEx?`, which does not throw) checks `env.findAsync?` under
        // the current `is_exporting` view FIRST: a constant that view lacks (one no import has, or
        // while exporting this module's own private decl or a non-private decl from a private
        // `import`, even though `kenv` = `base.private` holds it) throws `throwUnknownConstant`;
        // an unexposed `Defn` appears as `Axiom` and records via `recordUnfoldAxiom`.
        match with_const_facts(chk, c, |f, env| f.vis(env)) {
            ConstVis::Absent => {
                if has_args && !ignore {
                    unknown_constant(chk, c)?;
                }
                return Ok(Delta::Stop);
            }
            ConstVis::Axiom => {
                chk.ctx.unfold_axioms.borrow_mut().push(c);
                return Ok(Delta::Stop);
            }
            ConstVis::Thm | ConstVis::Other => {
                return Ok(Delta::Stop);
            }
            ConstVis::Defn => {}
        }
        let Some(info) = chk.find_or_load_const(c) else {
            return Ok(Delta::Kernel);
        };
        if !matches!(
            &*info,
            slean_term::decl::ConstantInfo::Defn(_) | slean_term::decl::ConstantInfo::Thm(_)
        ) {
            return Ok(Delta::Kernel);
        }
        if !ignore && !chk.ctx.unfold_ok(&chk.st, &info) {
            // `unfoldProjInstWhenInstances?`: a class projection at `instances` (or
            // `implicit`) unfolds when its instance reduces to a constructor.
            use crate::meta::basic::TransparencyMode as T;
            if has_args && matches!(chk.ctx.transparency, T::Instances | T::Implicit) {
                return Ok(match unfold_proj_inst(chk, e, c)? {
                    Some(r) => Delta::To(r),
                    None => Delta::Stop,
                });
            }
            return Ok(Delta::Kernel);
        }
        if chk.st.levels(ls).len() != info.cval().level_params.len() {
            return Ok(Delta::Kernel);
        }
        let facts = const_facts(chk, c);
        if !chk.ctx.smart_unfolding {
            return unfold_default(chk, e, &facts, has_args);
        }
        let Some((params, value)) = facts.sunfold(&chk.ctx.env) else {
            // `unfoldDefinition?`: an application of a matcher is left to `whnfCore`; the
            // matcher alone (its `.const` case) unfolds like any definition (`cond.match_1 =?=
            // List.filter.match_1`, two matchers with the same value).
            if has_args && facts.matcher(&chk.ctx.env).is_some() {
                return Ok(Delta::Stop);
            }
            return unfold_default(chk, e, &facts, has_args);
        };
        if !has_args {
            return Ok(Delta::Stop);
        }
        let mut args = Vec::new();
        chk.st.app_spine(e, &mut args);
        // `deltaBetaDefinition fAuxInfo fLvls e.getAppRevArgs (preserveMData := true)`: the
        // `_sunfold` body at these levels, decoded once for the session.
        let exporting = chk.ctx.env.is_exporting();
        let known = if facts.imported {
            chk.ctx
                .imported
                .borrow()
                .sunfold_values
                .get(&(c, ls, exporting))
                .copied()
        } else {
            chk.ctx.sunfold_values.borrow().get(&(c, ls)).copied()
        };
        let v = match known {
            Some(v) => v,
            None => {
                let lvls: Vec<LevelId> = chk.st.levels(ls).to_vec();
                if params.len() != lvls.len() {
                    return Ok(Delta::Stop);
                }
                let lsubst: Vec<(Name, LevelId)> = params.iter().cloned().zip(lvls).collect();
                let Some(v) = chk
                    .ctx
                    .dec
                    .expr_with_lsubst(&mut chk.st, value.as_obj(), lsubst)
                else {
                    return Ok(Delta::Kernel);
                };
                if facts.imported {
                    chk.ctx
                        .imported
                        .borrow_mut()
                        .sunfold_values
                        .insert((c, ls, exporting), v);
                } else {
                    chk.ctx.sunfold_values.borrow_mut().insert((c, ls), v);
                }
                v
            }
        };
        let e1 = beta_with_mdata(chk, v, &args, true);
        let Some(r) = smart_unfolding_reduce(chk, e1)? else {
            return Ok(Delta::Stop);
        };
        // `getStructuralRecArgPos?`: the argument the structural recursion recurses on must
        // reduce to a constructor (`whnfMatcher`, `isConstructorApp`), else no unfolding
        // (lean4#1081: a `match` may reduce while that argument does not).
        let cname = chk.ctx.name_obj(&chk.st, c);
        let Some(pos) = structural_rec_arg_pos(&chk.ctx.env, &cname) else {
            if let Some(u) = chk.unfolds.as_mut() {
                *u.entry(c).or_insert(0) += 1;
            }
            return Ok(Delta::To(r));
        };
        let Some(&rec_arg) = args.get(pos) else {
            return Ok(Delta::Stop);
        };
        use crate::meta::basic::TransparencyMode as T;
        let t = chk.ctx.transparency;
        let at_matcher = chk.ctx.acfg.can_unfold_at_matcher
            || matches!(t, T::Reducible | T::Instances | T::Implicit);
        let w = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(rec_arg))?;
        if is_constructor_app(chk, w)? {
            if let Some(u) = chk.unfolds.as_mut() {
                *u.entry(c).or_insert(0) += 1;
            }
            Ok(Delta::To(r))
        } else {
            Ok(Delta::Stop)
        }
    }

    /// `whnfImp` recurses once per definition it unfolds (`withIncRecDepth` + `checkSystem "whnf"`):
    /// exceeding `maxRecDepth - currRecDepth` records `DefEqStop::MaxRecDepth`, and exceeding
    /// `maxHeartbeats` records `DefEqStop::MaxHeartbeatsWhnf`.
    fn whnf_step(chk: &mut slean_meta_arena::Checker<'_, Self>, steps: u32) -> slean_kernel::R<()> {
        lean_obj::charge(8);
        if chk.ctx.past_heartbeat_limit() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxHeartbeatsWhnf));
            return slean_meta_arena::decline("whnf: maxHeartbeats");
        }
        if steps > chk.ctx.whnf_rec_budget {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxRecDepth));
            return slean_meta_arena::decline("whnf: as deep as Meta's maxRecDepth");
        }
        if chk.ctx.interrupted() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::Interrupted));
            return slean_meta_arena::decline("whnf: interrupted");
        }
        Ok(())
    }

    fn whnf_enter(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        depth: u32,
    ) -> slean_kernel::R<()> {
        lean_obj::charge(8);
        if chk.ctx.past_heartbeat_limit() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxHeartbeatsWhnf));
            return slean_meta_arena::decline("whnf: maxHeartbeats");
        }
        if depth > chk.ctx.whnf_rec_budget {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxRecDepth));
            return slean_meta_arena::decline("whnf: maxRecDepth");
        }
        if chk.ctx.interrupted() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::Interrupted));
            return slean_meta_arena::decline("whnf: interrupted");
        }
        Ok(())
    }

    /// `whnfImp`'s `reduceNat?`, not the kernel's literal reduction (`withNatValue` leaves an
    /// argument with free variables alone: `hasNotBit`'s `Nat.shiftRight 8 [x].ctorIdx`).
    fn reduce_nat(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<Option<ExprId>>> {
        slean_meta_arena::offset::reduce_nat(chk, e).map(Some)
    }

    /// Meta's `proj` setting: `whnfCore` of the structure, or `whnfAtMostI` (`whnf` at
    /// `instances` transparency when the current one is `default`, `all` or `implicit`).
    fn proj_struct(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        x: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        use crate::meta::basic::TransparencyMode as T;
        match chk.ctx.proj {
            ProjMode::Whnf | ProjMode::No => Ok(None),
            ProjMode::WhnfCore => chk.whnf_core(x, false, false).map(Some),
            ProjMode::AtMostInstances => {
                if matches!(chk.ctx.transparency, T::All | T::Default | T::Implicit) {
                    let m = chk.ctx.acfg.can_unfold_at_matcher;
                    MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x)).map(Some)
                } else {
                    Ok(None)
                }
            }
        }
    }

    fn beta(&self) -> bool {
        self.beta
    }

    fn iota(&self) -> bool {
        self.iota
    }

    fn proj(&self) -> bool {
        self.proj != ProjMode::No
    }

    fn zeta(&self) -> bool {
        self.zeta
    }

    fn zeta_have(&self) -> bool {
        self.acfg.zeta_have
    }

    fn zeta_unused(&self) -> bool {
        self.acfg.zeta_unused
    }

    fn zeta_delta(&self) -> bool {
        self.zeta_delta
    }
}

/// `reduceRec` on the checker (Lean/Meta/WHNF.lean): the major premise reduced (`whnf`, at
/// `all` for `Acc.rec` and `WellFounded.rec` at `default`), turned into a constructor
/// application when it can be (`toCtorWhenK`, `toCtorIfLit`, `cleanupNatOffsetMajor`,
/// `toCtorWhenStructure`), then the rule of its constructor.
fn reduce_rec(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    rec_name: NameId,
    e: ExprId,
    rv: &slean_term::decl::RecursorVal,
    args: &[ExprId],
) -> slean_kernel::R<Option<ExprId>> {
    use crate::meta::basic::TransparencyMode as T;
    let major_idx = (rv.num_params + rv.num_motives + rv.num_minors + rv.num_indices) as usize;
    if major_idx >= args.len() {
        return Ok(None);
    }
    let TExprView::Const(_, rls) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    let rname = chk.ctx.name_obj(&chk.st, rec_name);
    let wf = rname == *N_ACC_REC.get() || rname == *N_WF_REC.get();
    let mut major = if wf && chk.ctx.transparency == T::Default {
        let m = chk.ctx.acfg.can_unfold_at_matcher;
        let x = args[major_idx];
        MetaCtx::with_transparency(chk, T::All, m, |chk| chk.whnf(x))?
    } else {
        chk.whnf(args[major_idx])?
    };
    let induct = major_induct(chk, rv);
    if rv.k
        && let Some(induct) = induct
    {
        major = to_ctor_when_k(chk, rv, induct, major)?;
    }
    major = match chk.st.expr_view(major) {
        TExprView::NatSmall(_) | TExprView::NatBig(_) => chk.nat_lit_to_constructor(major),
        TExprView::Str(_) => {
            let c = chk.string_lit_to_constructor(major);
            chk.whnf(c)?
        }
        _ => major,
    };
    major = cleanup_nat_offset_major(chk, major)?;
    if let Some(induct) = induct {
        major = to_ctor_when_structure(chk, induct, major)?;
    }
    let mut margs = Vec::new();
    let mh = chk.st.app_spine(major, &mut margs);
    let TExprView::Const(ctor, _) = chk.st.expr_view(mh) else {
        return Ok(None);
    };
    let Some(rule) = rv.rules.iter().find(|r| r.ctor == ctor) else {
        return Ok(None);
    };
    let lvls: Vec<LevelId> = chk.st.levels(rls).to_vec();
    if lvls.len() != rv.cval.level_params.len() || margs.len() < rule.nfields as usize {
        return Ok(None);
    }
    let rhs = chk.instantiate_level_params(rule.rhs, &rv.cval.level_params, &lvls);
    let pre = (rv.num_params + rv.num_motives + rv.num_minors) as usize;
    let rhs = chk.st.mk_apps(rhs, &args[..pre]);
    let nparams = margs.len() - rule.nfields as usize;
    let rhs = chk.st.mk_apps(rhs, &margs[nparams..]);
    Ok(Some(chk.st.mk_apps(rhs, &args[major_idx + 1..])))
}

/// `recVal.getMajorInduct`: the inductive type of the recursor's major premise.
fn major_induct(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    rv: &slean_term::decl::RecursorVal,
) -> Option<NameId> {
    // `getMajorInduct` (Lean/Declaration.lean): the head of the major premise's type, read off
    // the recursor's type (a nested inductive's auxiliary recursor `T.rec_1` eliminates another
    // type than `T`).
    let major_idx = rv.num_params + rv.num_motives + rv.num_minors + rv.num_indices;
    let mut ty = rv.cval.ty;
    for _ in 0..major_idx {
        let TExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) else {
            return None;
        };
        ty = b;
    }
    let TExprView::Pi(_, dom, _, _) = chk.st.expr_view(ty) else {
        return None;
    };
    match chk.st.expr_view(chk.st.app_head(dom)) {
        TExprView::Const(c, _) => Some(c),
        _ => None,
    }
}

/// `toCtorWhenK`: a major premise of a K-like type becomes its nullary constructor when the
/// type is definitionally the constructor's (at least at `default` transparency).
fn to_ctor_when_k(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    rv: &slean_term::decl::RecursorVal,
    induct: NameId,
    major: ExprId,
) -> slean_kernel::R<ExprId> {
    use crate::meta::basic::TransparencyMode as T;
    let ty = slean_meta_arena::infer::infer_type(chk, major)?;
    let ty = chk.whnf(ty)?;
    let ty = slean_meta_arena::inst(chk, ty);
    let mut targs = Vec::new();
    let th = chk.st.app_spine(ty, &mut targs);
    let TExprView::Const(d, us) = chk.st.expr_view(th) else {
        return Ok(major);
    };
    let np = rv.num_params as usize;
    if d != induct || targs.len() < np {
        return Ok(major);
    }
    // An index with a metavariable: no K (it would be assigned, or answer for one).
    if chk.st.expr(ty).has_expr_mvar()
        && targs[np..].iter().any(|&a| chk.st.expr(a).has_expr_mvar())
    {
        return Ok(major);
    }
    let Some(ctor) = first_ctor(chk, d) else {
        return Ok(major);
    };
    let k = chk.st.mk_const(ctor, us);
    let ctor_app = chk.st.mk_apps(k, &targs[..np]);
    let new_ty = slean_meta_arena::infer::infer_type(chk, ctor_app)?;
    let t = if matches!(chk.ctx.transparency, T::All) {
        T::All
    } else {
        T::Default
    };
    // `withAtLeastTransparency .default <| withNewMCtxDepth <| isDefEq majorType newType`.
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let ok = MetaCtx::with_transparency(chk, t, m, |chk| {
        with_new_mctx_depth(chk, |chk| {
            slean_meta_arena::defeq::is_def_eq(chk, ty, new_ty)
        })
    })?;
    Ok(if ok { ctor_app } else { major })
}

/// `withNewMCtxDepth x` (`allowLevelAssignments := false`): the metavariables of the context
/// read-only while `x` runs, and what `x` assigned forgotten after it.
fn with_new_mctx_depth<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> T,
) -> T {
    use slean_meta_arena::ArenaCtx as _;
    let cp = chk.ctx.mctx().checkpoint();
    let (depth, level_depth) = {
        let m = chk.ctx.mctx_mut();
        let saved = (m.depth, m.level_assign_depth);
        m.depth += 1;
        m.level_assign_depth = m.depth;
        saved
    };
    let r = f(chk);
    let m = chk.ctx.mctx_mut();
    m.depth = depth;
    m.level_assign_depth = level_depth;
    m.rollback(cp);
    r
}

/// The first constructor of the inductive type `d`.
fn first_ctor(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, d: NameId) -> Option<NameId> {
    let info = chk.find_or_load_const(d)?;
    match &*info {
        slean_term::decl::ConstantInfo::Induct(v) => v.ctors.first().copied(),
        _ => None,
    }
}

/// `cleanupNatOffsetMajor`: an offset `a + k` (`isOffset?`) becomes `Nat.succ a` for `k = 1`,
/// `Nat.succ (a + (k - 1))` above, `a` for `k = 0`.
fn cleanup_nat_offset_major(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<ExprId> {
    let Some((a, k)) = is_offset(chk, e)? else {
        return Ok(e);
    };
    let succ = nat_const(chk, "Nat.succ");
    Ok(match k {
        0 => a,
        1 => chk.st.mk_app(succ, a),
        _ => {
            // `mkNatSucc (mkNatAdd e (toExpr (k - 1)))`: `HAdd.hAdd` and `OfNat.ofNat`, as the
            // terms a match then hands on (structuralMutual's `isOdd (n + 1)`).
            let sum = slean_meta_arena::offset::mk_nat_add_lit(chk, a, k - 1);
            chk.st.mk_app(succ, sum)
        }
    })
}

/// The constant named `dotted`, without universe levels.
fn nat_const(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, dotted: &'static str) -> ExprId {
    let n = <MetaCtx as slean_meta_arena::ArenaCtx>::static_name(chk, dotted);
    chk.st.mk_const(n, slean_term::LevelsId::EMPTY)
}

/// The application `e`'s head constant as a dotted name, and its arguments.
fn head_and_args(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<(String, Vec<ExprId>)> {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    let TExprView::Const(c, _) = chk.st.expr_view(f) else {
        return None;
    };
    Some((chk.st.name_to_string(c), args))
}

/// Whether `i` is `instHAdd Nat instAddNat` (`instAdd` alone with `h` off), as Meta's
/// `matchesInstance` finds it structurally or at `instances` transparency.
fn matches_nat_instance(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    i: ExprId,
    h: bool,
) -> slean_kernel::R<bool> {
    use crate::meta::basic::TransparencyMode as T;
    let add = nat_const(chk, "instAddNat");
    let inst = if h {
        let n = <MetaCtx as slean_meta_arena::ArenaCtx>::static_name(chk, "instHAdd");
        let lz = chk.st.intern_levels(&[LevelId::ZERO]);
        let hadd = chk.st.mk_const(n, lz);
        let nat = nat_const(chk, "Nat");
        chk.st.mk_apps(hadd, &[nat, add])
    } else {
        add
    };
    if i == inst {
        return Ok(true);
    }
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.is_def_eq(i, inst))
}

/// `isOffset? e`: `e` as `s + k` with `k` a numeral (`Nat.succ`, `Nat.add`, `Add.add` and
/// `HAdd.hAdd` at `Nat`).
fn is_offset(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<(ExprId, u64)>> {
    let Some((h, args)) = head_and_args(chk, e) else {
        return Ok(None);
    };
    let (a, b) = match (h.as_str(), args.len()) {
        ("Nat.succ", 1) => {
            let (s, k) = get_offset(chk, args[0])?;
            return Ok(Some((s, k + 1)));
        }
        ("Nat.add", 2) => (args[0], args[1]),
        ("Add.add", 4) if matches_nat_instance(chk, args[1], false)? => (args[2], args[3]),
        ("HAdd.hAdd", 6) if matches_nat_instance(chk, args[3], true)? => (args[4], args[5]),
        _ => return Ok(None),
    };
    let Some(v) = eval_nat(chk, b)? else {
        return Ok(None);
    };
    let (s, k) = get_offset(chk, a)?;
    Ok(Some((s, k + v)))
}

/// `getOffset e`: `isOffset? e`, or `(e, 0)`.
fn get_offset(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<(ExprId, u64)> {
    Ok(is_offset(chk, e)?.unwrap_or((e, 0)))
}

/// `evalNat e` for numerals, `Nat.zero`, `OfNat.ofNat Nat n instOfNatNat`, `Nat.succ` and sums.
fn eval_nat(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<u64>> {
    match chk.st.expr_view(e) {
        TExprView::NatSmall(v) => return Ok(Some(v)),
        TExprView::MData(_, x) => return eval_nat(chk, x),
        _ => {}
    }
    let Some((h, args)) = head_and_args(chk, e) else {
        return Ok(None);
    };
    let sum = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
               a: ExprId,
               b: ExprId|
     -> slean_kernel::R<Option<u64>> {
        let (Some(x), Some(y)) = (eval_nat(chk, a)?, eval_nat(chk, b)?) else {
            return Ok(None);
        };
        Ok(x.checked_add(y))
    };
    match (h.as_str(), args.len()) {
        ("Nat.zero", 0) => Ok(Some(0)),
        ("OfNat.ofNat", 3) => {
            let Some((ih, iargs)) = head_and_args(chk, args[2]) else {
                return Ok(None);
            };
            if ih != "instOfNatNat" || iargs.len() != 1 {
                return Ok(None);
            }
            eval_nat(chk, args[1])
        }
        ("Nat.succ", 1) => Ok(eval_nat(chk, args[0])?.and_then(|v| v.checked_add(1))),
        ("Nat.add", 2) => sum(chk, args[0], args[1]),
        ("Add.add", 4) if matches_nat_instance(chk, args[1], false)? => sum(chk, args[2], args[3]),
        ("HAdd.hAdd", 6) if matches_nat_instance(chk, args[3], true)? => sum(chk, args[4], args[5]),
        _ => Ok(None),
    }
}

/// `toCtorWhenStructure inductName major`: a major premise of a non-recursive structure
/// that is no constructor application becomes `C.mk params (proj₁ major) ...`, the fields
/// through the structure's projection functions where it has them (`mkProjFn`), with eta for
/// structures on (`etaStruct`) and not for a proposition.
fn to_ctor_when_structure(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    induct: NameId,
    major: ExprId,
) -> slean_kernel::R<ExprId> {
    let iname = chk.ctx.name_obj(&chk.st, induct);
    let eta = match chk.ctx.eta_struct {
        0 => true,
        1 => !crate::meta::imports::is_class(&chk.ctx.env, &iname),
        _ => false,
    };
    if !eta || !chk.is_non_rec_structure(induct) {
        return Ok(major);
    }
    let mut margs = Vec::new();
    let mh = chk.st.app_spine(major, &mut margs);
    match chk.st.expr_view(mh) {
        TExprView::Const(c, _)
            if matches!(
                chk.find_or_load_const(c).as_deref(),
                Some(slean_term::decl::ConstantInfo::Ctor(_))
            ) =>
        {
            return Ok(major);
        }
        TExprView::NatSmall(_) | TExprView::NatBig(_) | TExprView::Str(_) => return Ok(major),
        _ => {}
    }
    // `instantiateMVars (← whnf majorType)`: the projections get the type's parameters and
    // universe levels with its assigned metavariables replaced (a local's declared type keeps the
    // metavariables assigned after it was declared).
    let ty = slean_meta_arena::infer::infer_type(chk, major)?;
    let ty = chk.whnf(ty)?;
    let ty = slean_meta_arena::inst(chk, ty);
    let mut targs = Vec::new();
    let th = chk.st.app_spine(ty, &mut targs);
    let TExprView::Const(d, us) = chk.st.expr_view(th) else {
        return Ok(major);
    };
    if d != induct {
        return Ok(major);
    }
    let sort = slean_meta_arena::infer::infer_type(chk, ty)?;
    let sort = MetaCtx::with_transparency(
        chk,
        crate::meta::basic::TransparencyMode::Default,
        false,
        |chk| chk.whnf(sort),
    )?;
    if matches!(chk.st.expr_view(sort), TExprView::Sort(l) if l == LevelId::ZERO) {
        return Ok(major);
    }
    let Some(ctor) = first_ctor(chk, d) else {
        return Ok(major);
    };
    let Some(cinfo) = chk.find_or_load_const(ctor) else {
        return Ok(major);
    };
    let slean_term::decl::ConstantInfo::Ctor(cv) = &*cinfo else {
        return Ok(major);
    };
    let (np, nf) = (cv.num_params as usize, cv.num_fields as usize);
    if targs.len() < np {
        return Ok(major);
    }
    let params = targs[..np].to_vec();
    let k = chk.st.mk_const(ctor, us);
    let mut result = chk.st.mk_apps(k, &params);
    let info = crate::env::structure::get_structure_info_q(chk.ctx.env.clone(), iname)
        .get()
        .cloned();
    for i in 0..nf {
        // `mkProjFn`: `StructureInfo.getProjFn? i`, the projection of the `i`-th field in
        // declaration order (`fieldInfo` is sorted by name hash, not by position).
        let proj_fn = info.as_ref().and_then(|s| {
            crate::env::structure::get_proj_fn_q(s, &lean_obj::Nat::small(i))
                .get()
                .cloned()
        });
        let field = match proj_fn {
            Some(pf) => {
                let pid = chk.ctx.name_id(&mut chk.st, &pf);
                let pc = chk.st.mk_const(pid, us);
                let pa = chk.st.mk_apps(pc, &params);
                chk.st.mk_app(pa, major)
            }
            None => chk.st.mk_proj(induct, i as u32, major),
        };
        result = chk.st.mk_app(result, field);
    }
    Ok(result)
}

/// `reduceQuotRec`: `Quot.lift f h (Quot.mk r a)` and `Quot.ind h (Quot.mk r a)` reduce to
/// `f a`, `h a`, the major premise reduced by `whnf`.
fn reduce_quot_rec(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    kind: slean_term::decl::QuotKind,
    args: &[ExprId],
) -> slean_kernel::R<Option<ExprId>> {
    use slean_term::decl::QuotKind as Q;
    let (major_pos, arg_pos) = match kind {
        Q::Lift => (5, 3),
        Q::Ind => (4, 3),
        _ => return Ok(None),
    };
    if major_pos >= args.len() {
        return Ok(None);
    }
    let major = chk.whnf(args[major_pos])?;
    let mut margs = Vec::new();
    let mh = chk.st.app_spine(major, &mut margs);
    let TExprView::Const(mk, _) = chk.st.expr_view(mh) else {
        return Ok(None);
    };
    if margs.len() != 3
        || !matches!(
            chk.find_or_load_const(mk).as_deref(),
            Some(slean_term::decl::ConstantInfo::Quot(q)) if q.kind == Q::Ctor
        )
    {
        return Ok(None);
    }
    let r = chk.st.mk_app(args[arg_pos], margs[2]);
    Ok(Some(chk.st.mk_apps(r, &args[major_pos + 1..])))
}

/// What reduction asks of a constant's environment entries: its matcher information, whether it
/// is an auxiliary recursor (`casesOn`, ...), its smart-unfolding body (`_sunfold`: universe
/// parameters and value), its projection information, and whether it is imported (what was read
/// of an imported constant holds while the imports do: [`ImportedMemo`]).
/// Visibility of a constant in `env.findAsync?` under the active `env.is_exporting()` view
/// (`Lean.Meta.getUnfoldableConst?`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstVis {
    /// Visible as a `Defn`.
    Defn,
    /// Visible as a `Thm` (never unfolds).
    Thm,
    /// Visible as an `Axiom` (real axiom or unexposed `Defn` under `is_exporting` -> `recordUnfoldAxiom`).
    Axiom,
    /// Visible as another kind (`Induct`, `Ctor`, `Rec`, `Quot`, `Opaque`).
    Other,
    /// Absent (`None`) in `env.findAsync?` (e.g. own private decl or private `import` under `is_exporting`).
    Absent,
}

/// What reduction asks of a constant in Meta's environment (at one `env.is_exporting()` visibility):
/// matcher info, auxiliary recursor, `_sunfold` body, projection info, and `findAsync?` visibility.
/// Kept per `(NameId, is_exporting)` in [`ImportedMemo`] for imported constants so `is_exporting`
/// flips never leak private facts into exporting views or vice versa.
pub(crate) struct ConstFacts {
    name: Name,
    imported: bool,
    matcher:
        std::cell::OnceCell<Option<lean_types::lean::meta::r#match::matcher_info::MatcherInfo>>,
    aux_recursor: std::cell::OnceCell<bool>,
    sunfold: std::cell::OnceCell<Option<(Vec<Name>, Expr)>>,
    projection: std::cell::OnceCell<Option<slean_meta_arena::ProjInfo>>,
    vis: std::cell::OnceCell<ConstVis>,
}

impl ConstFacts {
    /// `getMatcherInfo?`
    fn matcher(
        &self,
        env: &lean_types::lean::environment::LeanEnvironment,
    ) -> Option<&lean_types::lean::meta::r#match::matcher_info::MatcherInfo> {
        self.matcher
            .get_or_init(|| {
                if crate::meta::imports::may_be_matcher_name(&self.name) {
                    crate::meta::imports::get_matcher_info_q(env, &self.name)
                } else {
                    None
                }
            })
            .as_ref()
    }

    /// `isAuxRecursor`
    fn aux_recursor(&self, env: &lean_types::lean::environment::LeanEnvironment) -> bool {
        *self
            .aux_recursor
            .get_or_init(|| crate::meta::completion_name::is_aux_recursor(env, &self.name))
    }

    /// `unfoldDefinition?`: `env.find? (skipRealize := true) (mkSmartUnfoldingNameFor c)`; a
    /// `_sunfold` not realized yet leaves `c` to its own value (`fib 50 = 12586269025 := rfl`
    /// unfolds `Nat.brecOn`, whose `below` shares every value, not the exponential `_sunfold`).
    fn sunfold(
        &self,
        env: &lean_types::lean::environment::LeanEnvironment,
    ) -> Option<&(Vec<Name>, Expr)> {
        self.sunfold
            .get_or_init(|| {
                let sname = Name::str(self.name.clone(), lean_obj::LString::new("_sunfold"));
                crate::env::environment::find(env, &sname, true).and_then(|ci| match ci.view() {
                    ConstantInfoView::DefnInfo { val } => {
                        let params: Vec<Name> = val
                            .to_constant_val()
                            .level_params()
                            .iter()
                            .cloned()
                            .collect();
                        Some((params, val.value().clone()))
                    }
                    _ => None,
                })
            })
            .as_ref()
    }

    /// `getProjectionFnInfo?`
    fn projection(
        &self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ) -> Option<slean_meta_arena::ProjInfo> {
        use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
        *self.projection.get_or_init(|| {
            crate::core::proj_fns::get_projection_fn_info_q(chk.ctx.env.clone(), self.name.clone())
                .get()
                .cloned()
                .map(|p| slean_meta_arena::ProjInfo {
                    ctor: chk.ctx.name_id(&mut chk.st, p.ctor_name()),
                    num_params: p.num_params().to_u64().unwrap_or(0) as u32,
                    i: p.i().to_u64().unwrap_or(0) as u32,
                    from_class: p.from_class(),
                })
        })
    }

    /// Constant visibility in `env.findAsync?` under the current `env.is_exporting()` view.
    fn vis(&self, env: &lean_types::lean::environment::LeanEnvironment) -> ConstVis {
        *self.vis.get_or_init(|| {
            use lean_types::lean::environment::ConstantKind as CK;
            crate::env::environment::find_async_either_with(env, &self.name, false, |c| match c {
                None => ConstVis::Absent,
                Some(c) => match c.kind() {
                    CK::Defn => ConstVis::Defn,
                    CK::Thm => ConstVis::Thm,
                    CK::Axiom => ConstVis::Axiom,
                    _ => ConstVis::Other,
                },
            })
        })
    }
}

/// What reduction read of imported constants, kept with the arena across Meta's environments
/// (an imported constant does not change while the imports stay, unlike this file's, whose
/// names a later environment may give to other constants): their [`ConstFacts`], matchers'
/// types and values and `_sunfold` bodies at universe levels (keyed by `env.is_exporting()` so
/// exporting/private scopes never share visibility-dependent answers); and the engine's own names
/// ([`slean_meta_arena::ArenaCtx::static_name`]).
#[derive(Default)]
pub(crate) struct ImportedMemo {
    nat_heads: Option<slean_meta_arena::NatHeads>,
    elab_names: Option<slean_meta_arena::elab::ElabNames>,
    struct_fields: FxHashMap<(NameId, bool), Option<(NameId, Vec<NameId>)>>,
    /// By the literal's address and length (a word's hash, not its text's).
    names: FxHashMap<(usize, usize), NameId>,
    /// Matchers' values with their alternatives in place, by value ([`MatcherBody`]), the
    /// placeholder variables made so far, and their declaration.
    matcher_bodies: FxHashMap<ExprId, std::rc::Rc<MatcherBody>>,
    placeholders: u32,
    placeholder_decl: Option<LocalDecl>,
    facts: FxHashMap<(NameId, bool), std::rc::Rc<ConstFacts>>,
    matchers: FxHashMap<(NameId, slean_term::LevelsId, bool, bool), (ExprId, ExprId)>,
    sunfold_values: FxHashMap<(NameId, slean_term::LevelsId, bool), ExprId>,
    /// Lean's terms for the arena's closed terms ([`encode`]): a matcher's value, a function a
    /// cache key names, encoded once.
    encoded: FxHashMap<ExprId, Expr>,
    /// `getFunInfoNArgs` of constants, this file's too, as `realizeValue` keeps it
    /// ([`slean_meta_arena::ArenaCtx::realize_fun_info`]): by the constant at its levels and the
    /// number of arguments, with the constant's realization context, which no other constant of
    /// its name has.
    fun_infos: FxHashMap<(ExprId, u32), (Obj, std::rc::Rc<slean_meta_arena::funinfo::FunInfo>)>,
    /// What those answers were worked out with ([`in_realization`]), in the imports' environment
    /// and in this file's constants'.
    realizations: [Option<(GlueSession, KeptCaches)>; 2],
}

/// Runs `op` on `c`'s [`ConstFacts`] borrowed in place (zero `Rc::clone`/`Rc::drop`), probing the
/// local-file table first when `c.is_local()`.
#[inline]
fn with_const_facts<R>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
    op: impl FnOnce(&ConstFacts, &lean_types::lean::environment::LeanEnvironment) -> R,
) -> R {
    let exporting = chk.ctx.env.is_exporting();
    if c.is_local() {
        if let Some(f) = chk.ctx.facts.borrow().get(&c) {
            return op(f, &chk.ctx.env);
        }
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return op(f, &chk.ctx.env);
        }
    } else {
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return op(f, &chk.ctx.env);
        }
        if let Some(f) = chk.ctx.facts.borrow().get(&c) {
            return op(f, &chk.ctx.env);
        }
    }
    let f = const_facts(chk, c);
    op(&f, &chk.ctx.env)
}

/// The constant `c`'s [`ConstFacts`], asked of the environment once for the session (for the
/// arena, per `env.is_exporting()` visibility when imported).
fn const_facts(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
) -> std::rc::Rc<ConstFacts> {
    let exporting = chk.ctx.env.is_exporting();
    if c.is_local() {
        if let Some(f) = chk.ctx.facts.borrow().get(&c) {
            return f.clone();
        }
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return f.clone();
        }
    } else {
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return f.clone();
        }
        if let Some(f) = chk.ctx.facts.borrow().get(&c) {
            return f.clone();
        }
    }
    let name = chk.ctx.name_obj(&chk.st, c);
    let imported = crate::env::environment::is_imported_const(&chk.ctx.env, &name);
    let f = std::rc::Rc::new(ConstFacts {
        name,
        imported,
        matcher: Default::default(),
        aux_recursor: Default::default(),
        sunfold: Default::default(),
        projection: Default::default(),
        vis: Default::default(),
    });
    if imported {
        chk.ctx
            .imported
            .borrow_mut()
            .facts
            .insert((c, exporting), f.clone());
    } else {
        chk.ctx.facts.borrow_mut().insert(c, f.clone());
    }
    f
}

/// `unfoldDefault` on the checker: the value applied to the arguments and beta-reduced
/// (`deltaBetaDefinition`), and at `reducible` with `backward.whnf.reducibleClassField` a class
/// field unfolded goes on through its instance's projection, reduced at `instances`
/// (`reduceProj?`), when it reduces.
fn unfold_default(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    facts: &ConstFacts,
    has_args: bool,
) -> slean_kernel::R<slean_meta_arena::ctx::Delta> {
    use crate::meta::basic::TransparencyMode as T;
    use slean_meta_arena::ctx::Delta;
    if !has_args
        || !chk.ctx.reducible_class_field
        || chk.ctx.transparency != T::Reducible
        || !facts.projection(chk).is_some_and(|p| p.from_class)
    {
        // `deltaBetaDefinition`: the value applied to the arguments is beta-reduced (`betaRev`)
        // whatever the configuration's `beta` (`outParam (α → Sort u)` unfolds to `α → Sort u`,
        // where the kernel's delta leaves `(fun α => α) (α → Sort u)` to a `whnfCore` that a
        // `beta := false` stops).
        if has_args && let Some(r) = unfold_head_beta(chk, e) {
            return Ok(Delta::To(r));
        }
        return Ok(Delta::Kernel);
    }
    let Some(e1) = unfold_head_beta(chk, e) else {
        return Ok(Delta::Kernel);
    };
    let mut rargs = Vec::new();
    let f = chk.st.app_spine(e1, &mut rargs);
    let TExprView::Proj(_, i, x) = chk.st.expr_view(f) else {
        return Ok(Delta::To(e1));
    };
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let x = MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x))?;
    let Some(r) = project_core(chk, x, i) else {
        return Ok(Delta::To(e1));
    };
    let r = chk.st.mk_apps(r, &rargs);
    Ok(Delta::To(head_beta(chk, r)))
}

/// `unfoldProjInst? e` on the checker: `e` headed by the class projection `c`, unfolded at
/// `default` transparency, its instance projection reduced at `instances` (`reduceProj?`) and
/// the result applied to the remaining arguments (`headBeta`). `None`: no class projection, or
/// an instance that does not reduce to a constructor.
fn unfold_proj_inst(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    c: NameId,
) -> slean_kernel::R<Option<ExprId>> {
    use crate::meta::basic::TransparencyMode as T;
    let name = chk.ctx.name_obj(&chk.st, c);
    let from_class =
        crate::core::proj_fns::get_projection_fn_info_q(chk.ctx.env.clone(), name.clone())
            .get()
            .is_some_and(|p| p.from_class());
    if !from_class {
        return Ok(None);
    }
    // `withDefault <| unfoldDefinition? e`: `canUnfold` at `default`, a custom predicate's verdict
    // where one is set (`unfold_ok`).
    let Some(info) = chk.find_or_load_const(c) else {
        return Ok(None);
    };
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    if !MetaCtx::with_transparency(chk, T::Default, m, |chk| chk.ctx.unfold_ok(&chk.st, &info)) {
        return Ok(None);
    }
    let Some(e1) = unfold_head_beta(chk, e) else {
        return Ok(None);
    };
    let mut args = Vec::new();
    let f = chk.st.app_spine(e1, &mut args);
    let TExprView::Proj(_, i, x) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let x = MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x))?;
    let Some(r) = project_core(chk, x, i) else {
        return Ok(None);
    };
    let r = chk.st.mk_apps(r, &args);
    Ok(Some(head_beta(chk, r)))
}

/// `projectCore? e i`: the `i`th field of the constructor application `e`.
fn project_core(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    i: u32,
) -> Option<ExprId> {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    let TExprView::Const(k, _) = chk.st.expr_view(f) else {
        return None;
    };
    let info = chk.find_or_load_const(k)?;
    let slean_term::decl::ConstantInfo::Ctor(ctor) = &*info else {
        return None;
    };
    args.get(ctor.num_params as usize + i as usize).copied()
}

/// `f` applied to `args`, the leading `fun`s instantiated (`Expr.betaRev`, peeling `MData` when
/// `!preserve_mdata`).
fn beta_with_mdata(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    args: &[ExprId],
    preserve_mdata: bool,
) -> ExprId {
    let mut v = f;
    let mut i = 0;
    while i < args.len() {
        match chk.st.expr_view(v) {
            TExprView::Lam(_, _, body, _) => {
                v = body;
                i += 1;
            }
            TExprView::MData(_, body) if !preserve_mdata => {
                v = body;
            }
            _ => break,
        }
    }
    if i == 0 {
        return chk.st.mk_apps(v, args);
    }
    let v = chk.instantiate_rev(v, &args[..i]);
    chk.st.mk_apps(v, &args[i..])
}

/// `f` applied to `args`, the leading `fun`s instantiated (`Expr.betaRev`, `preserveMData := false`).
fn beta(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    args: &[ExprId],
) -> ExprId {
    beta_with_mdata(chk, f, args, false)
}

/// `head_beta` of the application [`Checker::unfold_head_definition`] unfolds `e` to
/// (`deltaBetaDefinition`: the value beta-reduced at the arguments, `Expr.betaRev`), without
/// building that application: its spine, which `head_beta` took apart again at once, cost an
/// interned node for each argument at every unfolding.
fn unfold_head_beta(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    let mut args = Vec::new();
    let f = chk.unfold_head_value(e, &mut args)?;
    // the spine of `f` applied to `args`: `f`'s own arguments first
    let mut spine = Vec::new();
    let h = chk.st.app_spine(f, &mut spine);
    if spine.is_empty() && args.is_empty() {
        return Some(f);
    }
    if !matches!(chk.st.expr_view(h), TExprView::Lam(..)) {
        return Some(chk.st.mk_apps(f, &args));
    }
    spine.extend_from_slice(&args);
    Some(beta(chk, h, &spine))
}

/// `e.headBeta`.
fn head_beta(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> ExprId {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    if args.is_empty() || !matches!(chk.st.expr_view(f), TExprView::Lam(..)) {
        return e;
    }
    beta(chk, f, &args)
}

/// `annotation? kind e`: `e`'s body when `e` is metadata holding exactly `kind := true`.
fn annotation(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    kind: &Name,
    e: ExprId,
) -> Option<ExprId> {
    let TExprView::MData(m, b) = chk.st.expr_view(e) else {
        return None;
    };
    let k = chk.ctx.name_id(&mut chk.st, kind);
    let kv = chk.st.mdata(m);
    (kv.0.len() == 1 && kv.0[0] == (k, DataValue::Bool(true))).then_some(b)
}

/// `smartUnfoldingReduce? e` on the checker (Lean/Meta/WHNF.lean): the term rebuilt with each
/// match marked `sunfoldMatch` reduced to its alternative's body (`sunfoldMatchAlt`); `None`
/// when one does not reduce.
fn smart_unfolding_reduce(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    match chk.st.expr_view(e) {
        TExprView::Let(n, t, v, b, nondep) => {
            let Some(v) = smart_unfolding_reduce(chk, v)? else {
                return Ok(None);
            };
            let x = chk.mk_let_or_have_decl(n, t, v, nondep);
            let body = chk.instantiate_body(b, x);
            let Some(r) = smart_unfolding_reduce(chk, body)? else {
                return Ok(None);
            };
            // `mapLetDecl (nondep := nondep)`, `mkLetFVars (usedLetOnly := true)`: a `let` or a
            // `have` as the original, dropped where the body does not use it.
            let r = chk.abstract_fvars(r, &[x]);
            Ok(Some(if chk.has_loose_bvar(r, 0) {
                chk.st.mk_let(n, t, v, r, nondep)
            } else {
                chk.lower_loose_bvars(r, 1, 1)
            }))
        }
        TExprView::Lam(..) => {
            let mut xs = Vec::new();
            let mut cur = e;
            while let TExprView::Lam(n, t, b, bi) = chk.st.expr_view(cur) {
                let x = chk.mk_local_decl(n, t, bi);
                xs.push(x);
                cur = chk.instantiate_body(b, x);
            }
            let Some(r) = smart_unfolding_reduce(chk, cur)? else {
                return Ok(None);
            };
            Ok(Some(chk.mk_lambda(&xs, r)))
        }
        TExprView::App(f, a) => {
            let Some(f) = smart_unfolding_reduce(chk, f)? else {
                return Ok(None);
            };
            let Some(a) = smart_unfolding_reduce(chk, a)? else {
                return Ok(None);
            };
            Ok(Some(chk.st.mk_app(f, a)))
        }
        TExprView::Proj(sn, i, x) => {
            let Some(x) = smart_unfolding_reduce(chk, x)? else {
                return Ok(None);
            };
            Ok(Some(chk.st.mk_proj(sn, i, x)))
        }
        TExprView::MData(m, b) => {
            if let Some(mt) = annotation(chk, N_SUNFOLD_MATCH.get(), e) {
                return smart_unfolding_reduce_match(chk, mt);
            }
            let Some(b) = smart_unfolding_reduce(chk, b)? else {
                return Ok(None);
            };
            Ok(Some(chk.st.mk_mdata(m, b)))
        }
        _ => Ok(Some(e)),
    }
}

/// `smartUnfoldingReduce?.goMatch e`: the match `e` reduced (`reduceMatcher?`), its
/// alternative's marked body, or the reduction gone on with; `None` when it does not reduce.
fn smart_unfolding_reduce_match(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    let TExprView::Const(c, _) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    let name = chk.ctx.name_obj(&chk.st, c);
    let Some(info) = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &name) else {
        return Ok(None);
    };
    let r = match reduce_matcher_core(chk, f, &args, &info, false)? {
        Matched::Reduced(r) => r,
        // `goMatch`'s `.stuck e'`: the pending instance problem it is stuck on resolved
        // (`synthPending`), the match is tried again.
        Matched::Stuck(e2) => {
            let Some(m) = slean_meta_arena::defeq::get_stuck_mvar(chk, e2)? else {
                return Ok(None);
            };
            if !<MetaCtx as slean_meta_arena::ArenaCtx>::synth_pending(chk, m)? {
                return Ok(None);
            }
            return smart_unfolding_reduce_match(chk, e);
        }
        Matched::Not | Matched::Partial => return Ok(None),
    };
    let r = head_beta(chk, r);
    if let Some(alt) = annotation(chk, N_SUNFOLD_MATCH_ALT.get(), r) {
        return Ok(Some(alt));
    }
    smart_unfolding_reduce(chk, r)
}

/// `ReduceMatcherResult`: reduced, stuck (the matcher's value applied, in weak head normal
/// form), or not a full matcher application.
enum Matched {
    Reduced(ExprId),
    Stuck(ExprId),
    Not,
    /// Applied to fewer than its parameters, motive, discriminants and alternatives.
    Partial,
}

/// `reduceMatcher? e` on the checker, `e` the application of the matcher `f` to `args`: the
/// matcher's value applied to its parameters, motive and discriminants, then to one free
/// variable per alternative, is reduced by `whnfMatcher` (`whnf`, with `canUnfoldAtMatcher` at
/// the reducible transparencies); a result headed by an alternative's variable selects it.
/// `None`: a partial application, or stuck. Not mirrored yet: `unfoldNestedDIte` of the
/// matcher's value at the reducible transparencies.
fn reduce_matcher(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    args: &[ExprId],
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
) -> slean_kernel::R<Option<ExprId>> {
    Ok(match reduce_matcher_core(chk, f, args, info, false)? {
        Matched::Reduced(r) => Some(r),
        Matched::Stuck(_) | Matched::Not | Matched::Partial => None,
    })
}

/// [`reduce_matcher`], telling a stuck matcher from one that does not apply. With `faithful`, a
/// stuck matcher's term is Meta's: the alternatives' variables are the telescope's own (named by
/// the generator, outside any local context, as Meta's escape `forallBoundedTelescope`).
fn reduce_matcher_core(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    args: &[ExprId],
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
    faithful: bool,
) -> slean_kernel::R<Matched> {
    use crate::meta::basic::TransparencyMode as T;
    let small = |n: &lean_obj::Nat| n.to_small().unwrap_or(usize::MAX);
    let num_params = small(info.num_params());
    let num_discrs = small(info.num_discrs());
    // `info.numAlts`.
    let num_alts = info.alt_infos().len();
    let prefix = num_params + 1 + num_discrs;
    if args.len() < prefix.saturating_add(num_alts) {
        return Ok(Matched::Partial);
    }
    // The matcher's type and value at its universe levels (closed terms, kept for the session).
    let TExprView::Const(c, us_id) = chk.st.expr_view(f) else {
        return Ok(Matched::Not);
    };
    let t = chk.ctx.transparency;
    let at_matcher = chk.ctx.acfg.can_unfold_at_matcher
        || matches!(t, T::Reducible | T::Instances | T::Implicit);
    let need_dite = matches!(t, T::Reducible | T::Instances | T::Implicit);
    let exporting = chk.ctx.env.is_exporting();
    let imported = with_const_facts(chk, c, |f, _| f.imported);
    let known = if imported {
        chk.ctx
            .imported
            .borrow()
            .matchers
            .get(&(c, us_id, exporting, need_dite))
            .copied()
    } else {
        chk.ctx
            .matchers
            .borrow()
            .get(&(c, us_id, need_dite))
            .copied()
    };
    let (cty, cval) = match known {
        Some(x) => x,
        None => {
            let Some(ci) = chk.find_or_load_const(c) else {
                return Ok(Matched::Not);
            };
            let (ps, ty) = (ci.cval().level_params.clone(), ci.cval().ty);
            let us = chk.st.levels(us_id).to_vec();
            if ps.len() != us.len() {
                return Ok(Matched::Not);
            }
            let Some(value) = chk.constant_value(c) else {
                return Ok(Matched::Not);
            };
            let cty = chk.instantiate_level_params(ty, &ps, &us);
            let mut cval = chk.instantiate_level_params(value, &ps, &us);
            // `reduceMatcher?` (Lean/Meta/WHNF.lean): at `reducible`/`instances`/`implicit`,
            // unfold nested `dite` constants in the matcher's value once (cached per matcher).
            if need_dite {
                cval = unfold_nested_dite(chk, cval);
            }
            let x = (cty, cval);
            if imported {
                chk.ctx
                    .imported
                    .borrow_mut()
                    .matchers
                    .insert((c, us_id, exporting, need_dite), x);
            } else {
                chk.ctx
                    .matchers
                    .borrow_mut()
                    .insert((c, us_id, need_dite), x);
            }
            x
        }
    };
    // `auxApp`: the value applied to the prefix; Meta infers its type and opens its alternatives'
    // telescope, taking the generator's names.
    let aux = chk.st.mk_apps(cval, &args[..prefix]);
    slean_meta_arena::infer::matcher_names(chk, aux, num_alts)?;
    // The value with its alternatives' variables already in place ([`MatcherBody`]): applied
    // to the prefix, only the `casesOn` tree's spine is instantiated.
    if let Some(body) = matcher_body(chk, cval, prefix, num_alts) {
        let app = chk.st.mk_apps(body.lam, &args[..prefix]);
        let r = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(app))?;
        let mut rargs = Vec::new();
        let rf = chk.st.app_spine(r, &mut rargs);
        if let Some(j) = body.alts.iter().position(|&h| h == rf) {
            let res = chk.st.mk_apps(args[prefix + j], &rargs);
            let res = chk.st.mk_apps(res, &args[prefix + num_alts..]);
            return Ok(Matched::Reduced(head_beta(chk, res)));
        }
        if faithful {
            return stuck_with_telescope(chk, aux, num_alts, t, at_matcher);
        }
        return Ok(Matched::Stuck(r));
    }
    // `inferType auxApp` (`inferAppType`): the type's first `prefix` binders instantiated by the
    // prefix at once, and where the type is not a forall (a `let` in the matcher's type, from a
    // `let γ := Σ n, β n` its discriminant's type names) the arguments so far instantiated and
    // the type put in weak head normal form.
    let mut ty = cty;
    let (mut j, mut i) = (0, 0);
    while i < prefix {
        if let TExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) {
            ty = b;
            i += 1;
            continue;
        }
        let pending = chk.instantiate_rev(ty, &args[j..i]);
        let cfg = slean_meta_arena::defeq::infer_type_config(
            <MetaCtx as slean_meta_arena::ArenaCtx>::config(&chk.ctx),
        );
        let w = <MetaCtx as slean_meta_arena::ArenaCtx>::with_config(chk, cfg, |chk| {
            chk.whnf(pending)
        })?;
        if !matches!(chk.st.expr_view(w), TExprView::Pi(..)) {
            return Ok(Matched::Not);
        }
        ty = w;
        j = i;
    }
    let ty = chk.instantiate_rev(ty, &args[j..prefix]);
    // `forallBoundedTelescope auxAppType numAlts`: each alternative's type instantiated by the
    // ones opened before it.
    let mut rest = ty;
    let mut hs: Vec<ExprId> = Vec::with_capacity(num_alts);
    for _ in 0..num_alts {
        let TExprView::Pi(n, dom, body, bi) = chk.st.expr_view(rest) else {
            return Ok(Matched::Not);
        };
        let dom = chk.instantiate_rev(dom, &hs);
        let k = chk.ctx.matcher_fvars.len() as u32;
        chk.ctx.matcher_fvars.push(LocalDecl {
            name: n,
            ty: dom,
            value: None,
            bi,
        });
        hs.push(chk.st.mk_fvar(FVarId(FOREIGN_FVAR | MATCHER_ALT_FVAR | k)));
        rest = body;
    }
    let app = chk.st.mk_apps(aux, &hs);
    let r = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(app))?;
    let mut rargs = Vec::new();
    let rf = chk.st.app_spine(r, &mut rargs);
    for (j, h) in hs.iter().enumerate() {
        if rf == *h {
            let res = chk.st.mk_apps(args[prefix + j], &rargs);
            let res = chk.st.mk_apps(res, &args[prefix + num_alts..]);
            return Ok(Matched::Reduced(head_beta(chk, res)));
        }
    }
    if faithful {
        return stuck_with_telescope(chk, aux, num_alts, t, at_matcher);
    }
    Ok(Matched::Stuck(r))
}

/// `reduceMatcher?`'s `.stuck auxApp` as Meta builds it: `auxApp`'s type opened for the
/// alternatives (`forallBoundedTelescope`, its variables named by the generator) and the
/// application to them reduced (`whnfMatcher`).
fn stuck_with_telescope(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    aux: ExprId,
    num_alts: usize,
    t: crate::meta::basic::TransparencyMode,
    at_matcher: bool,
) -> slean_kernel::R<Matched> {
    let hs = slean_meta_arena::infer::matcher_alternatives(chk, aux, num_alts)?;
    let app = chk.st.mk_apps(aux, &hs);
    let r = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(app))?;
    Ok(Matched::Stuck(r))
}

/// `unfoldNestedDIte e` (Lean/Meta/WHNF.lean): if `e` contains any `dite` application, replace
/// each `dite` constant (pre-order, without recursing into replacements) by its definition value
/// instantiated at its universe levels; otherwise return `e` unchanged.
fn unfold_nested_dite(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> ExprId {
    let dite = <MetaCtx as slean_meta_arena::ArenaCtx>::static_name(chk, "dite");
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    let mut found = false;
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match chk.st.expr_view(cur) {
            TExprView::App(f, a) => {
                if let TExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(cur))
                    && c == dite
                {
                    found = true;
                    break;
                }
                stack.push(f);
                stack.push(a);
            }
            TExprView::Lam(_, d, b, _) | TExprView::Pi(_, d, b, _) => {
                stack.push(d);
                stack.push(b);
            }
            TExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            TExprView::Proj(_, _, x) | TExprView::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    if !found {
        return e;
    }
    let Some(ci) = chk.find_or_load_const(dite) else {
        return e;
    };
    let lps = ci.cval().level_params.clone();
    // Always materialize lazily-loaded constant bodies via `constant_value` (`dv.value` is
    // `ExprId::INVALID` until forced).
    let Some(val) = chk.constant_value(dite) else {
        return e;
    };
    fn go(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        dite: NameId,
        lps: &[NameId],
        val: ExprId,
        e: ExprId,
        memo: &mut FxHashMap<ExprId, ExprId>,
    ) -> ExprId {
        if let Some(&r) = memo.get(&e) {
            return r;
        }
        let r = match chk.st.expr_view(e) {
            TExprView::Const(c, ls) if c == dite => {
                let us = chk.st.levels(ls).to_vec();
                if us.len() == lps.len() {
                    chk.instantiate_level_params(val, lps, &us)
                } else {
                    e
                }
            }
            TExprView::App(f, a) => {
                let f2 = go(chk, dite, lps, val, f, memo);
                let a2 = go(chk, dite, lps, val, a, memo);
                if f2 == f && a2 == a {
                    e
                } else {
                    chk.st.mk_app(f2, a2)
                }
            }
            TExprView::Lam(n, d, b, bi) => {
                let d2 = go(chk, dite, lps, val, d, memo);
                let b2 = go(chk, dite, lps, val, b, memo);
                if d2 == d && b2 == b {
                    e
                } else {
                    chk.st.mk_lam(n, d2, b2, bi)
                }
            }
            TExprView::Pi(n, d, b, bi) => {
                let d2 = go(chk, dite, lps, val, d, memo);
                let b2 = go(chk, dite, lps, val, b, memo);
                if d2 == d && b2 == b {
                    e
                } else {
                    chk.st.mk_pi(n, d2, b2, bi)
                }
            }
            TExprView::Let(n, t, v, b, nondep) => {
                let t2 = go(chk, dite, lps, val, t, memo);
                let v2 = go(chk, dite, lps, val, v, memo);
                let b2 = go(chk, dite, lps, val, b, memo);
                if t2 == t && v2 == v && b2 == b {
                    e
                } else {
                    chk.st.mk_let(n, t2, v2, b2, nondep)
                }
            }
            TExprView::Proj(sn, i, x) => {
                let x2 = go(chk, dite, lps, val, x, memo);
                if x2 == x {
                    e
                } else {
                    chk.st.mk_proj(sn, i, x2)
                }
            }
            TExprView::MData(m, x) => {
                let x2 = go(chk, dite, lps, val, x, memo);
                if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
            }
            _ => e,
        };
        memo.insert(e, r);
        r
    }
    let mut memo = FxHashMap::default();
    go(chk, dite, &lps, val, e, &mut memo)
}

/// `getStructuralRecArgPos? c` (`eqnInfoExt.find? env c`'s `recArgPos`, Lean's
/// `getStructuralRecArgPosImp?`): the extension, which another crate's glue defines, found by
/// its name once per thread.
fn structural_rec_arg_pos(
    env: &lean_types::lean::environment::LeanEnvironment,
    c: &Name,
) -> Option<usize> {
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static EXT: RefCell<Option<Option<Obj>>> = const { RefCell::new(None) };
    }
    let ext = EXT.with_fresh(|x| {
        x.borrow_mut()
            .get_or_insert_with(|| {
                let n = Name::str(
                    Name::str(
                        Name::str(
                            Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
                            lean_obj::LString::new("Elab"),
                        ),
                        lean_obj::LString::new("Structural"),
                    ),
                    lean_obj::LString::new("eqnInfoExt"),
                );
                crate::env::module_data::persistent_env_extension_named(&n)
                    .map(lean_obj::Value::into_obj)
            })
            .clone()
    })?;
    let ext: lean_types::lean::env_extension::MapDeclarationExtension<Obj> =
        lean_obj::Value::from_obj(ext);
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_find_with(
        &ext,
        env,
        c,
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
        |v| {
            v.map(|info| {
                <lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo as Value>::cast_ref(info)
                    .rec_arg_pos()
                    .to_small()
                    .unwrap_or(usize::MAX)
            })
        },
    )
}

/// `isConstructorApp e` (`isConstructorAppCore? (← litToCtor e)`): a constructor applied to its
/// parameters and fields, or a `Nat` literal; a literal `litToCtor` turns into a constructor
/// otherwise (`Int`, `Fin`, bit vectors, ...) is declined.
fn is_constructor_app(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<bool> {
    let mut args = Vec::new();
    let h = chk.st.app_spine(e, &mut args);
    match chk.st.expr_view(h) {
        TExprView::NatSmall(_) | TExprView::NatBig(_) => Ok(args.is_empty()),
        TExprView::Str(_) => slean_meta_arena::decline("isConstructorApp: a string literal"),
        TExprView::Const(c, _) => {
            if let Some(info) = chk.find_or_load_const(c)
                && let slean_term::decl::ConstantInfo::Ctor(cv) = &*info
            {
                return Ok(cv.num_params as usize + cv.num_fields as usize == args.len());
            }
            use slean_meta_arena::ArenaCtx as _;
            for lit in [
                "OfNat.ofNat",
                "Neg.neg",
                "Int.negSucc",
                "BitVec.ofNat",
                "Char.ofNat",
            ] {
                if c == MetaCtx::static_name(chk, lit) {
                    return slean_meta_arena::decline("isConstructorApp: a literal (litToCtor)");
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// A matcher's value (at its universe levels) with its alternatives' variables in place:
/// `fun params motive discrs => body[alts := alts]`, the alternatives being placeholder variables
/// ([`PLACEHOLDER_FVAR`]) that live as long as the overlay. `whnf` of it applied to a prefix
/// instantiates only the subterms that mention the prefix (the `casesOn` tree's spine and
/// motives), not the alternatives' leaves; a result headed by a placeholder selects that
/// alternative. Nothing in `whnf`'s iota path infers an alternative's type: a placeholder's is a
/// constant no environment has, so a use of it declines.
pub(crate) struct MatcherBody {
    lam: ExprId,
    alts: Vec<ExprId>,
}

/// First index of `reduce_matcher` alternative variables (disjoint from `Dec::fvar_objs` and
/// [`PLACEHOLDER_FVAR`]).
const MATCHER_ALT_FVAR: u32 = 1 << 28;

/// The first index of the placeholder variables ([`MatcherBody`]) among the foreign ones: far
/// past any question's own.
const PLACEHOLDER_FVAR: u32 = 1 << 29;

/// [`MatcherBody`] of the matcher value `cval` (memoized by it for the overlay); `None` when the
/// value is not a `fun` of `prefix + num_alts` binders.
fn matcher_body(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    cval: ExprId,
    prefix: usize,
    num_alts: usize,
) -> Option<std::rc::Rc<MatcherBody>> {
    if let Some(b) = chk.ctx.imported.borrow().matcher_bodies.get(&cval) {
        return Some(b.clone());
    }
    let mut binders = Vec::with_capacity(prefix);
    let mut e = cval;
    for i in 0..prefix + num_alts {
        let TExprView::Lam(n, t, b, bi) = chk.st.expr_view(e) else {
            return None;
        };
        if i < prefix {
            binders.push((n, t, bi));
        }
        e = b;
    }
    if chk.ctx.imported.borrow().placeholder_decl.is_none() {
        use slean_meta_arena::ArenaCtx as _;
        let c = MetaCtx::static_name(chk, "_slean.matcherAlternative");
        let ls = chk.st.intern_levels(&[]);
        let ty = chk.st.mk_const(c, ls);
        chk.ctx.imported.borrow_mut().placeholder_decl = Some(LocalDecl {
            name: c,
            ty,
            value: None,
            bi: slean_term::BinderInfo::Default,
        });
    }
    let first = {
        let mut im = chk.ctx.imported.borrow_mut();
        let first = im.placeholders;
        im.placeholders += num_alts as u32;
        first
    };
    let alts: Vec<ExprId> = (0..num_alts as u32)
        .map(|i| {
            chk.st
                .mk_fvar(FVarId(FOREIGN_FVAR | PLACEHOLDER_FVAR | (first + i)))
        })
        .collect();
    let mut lam = chk.instantiate_rev(e, &alts);
    for &(n, t, bi) in binders.iter().rev() {
        lam = chk.st.mk_lam(n, t, lam, bi);
    }
    let body = std::rc::Rc::new(MatcherBody { lam, alts });
    chk.ctx
        .imported
        .borrow_mut()
        .matcher_bodies
        .insert(cval, body.clone());
    Some(body)
}

/// Native `Lean.Meta.whnf` / `Lean.Meta.whnfCore` (Stage 5C): runs `slean-meta-arena`'s
/// `Checker::whnf` / `Checker::whnf_core` on `Persist`'s persistent overlay (with `lazy_fvars`
/// and zero-alloc return when unchanged). A question the engine declines throws Lean's exception
/// its effects hold (`maxRecDepth`, `maxHeartbeats`, an interruption, `Unknown constant`), else an
/// internal error ([`declined`]).
pub fn whnf_native(
    m: &mut MetaM<'_>,
    e: &Expr,
    core: bool,
) -> crate::meta::imports::MetaResult<Expr> {
    native_term(m, if core { Class::WhnfCore } else { Class::Whnf }, e)
}

/// spec 027 FR41: Meta's `inferType` (`inferTypeImp`'s body under its `withIncRecDepth`) answered
/// by the native engine (`slean_meta_arena::infer::infer_type`, Meta's `inferType` under
/// `withInferTypeConfig`, its caches followed as Meta's are): the type, the question's effects
/// written into Meta's state; a question the engine declines throws (FR20's rule).
pub fn infer_type_native(m: &mut MetaM<'_>, e: &Expr) -> crate::meta::imports::MetaResult<Expr> {
    use lean_types::lean::meta::basic::{CacheApi as _, ContextApi as _, StateApi as _};
    let mut x = e;
    while let ExprView::Mdata { expr, .. } = x.view() {
        x = expr;
    }
    // `inferTypeImp.infer`'s cases that ask nothing of the engine, Meta's objects answered:
    // a free variable's or a metavariable's declared type, a constant's type at its levels
    // (`inferConstType`, its instantiation cached by the environment), a sort's and a literal's.
    match x.view() {
        ExprView::Fvar { fvar_id } => {
            return match crate::meta::meta_basic::lctx_find(m.lctx(), fvar_id) {
                Some(d) => {
                    use crate::meta::basic::LocalDeclExt as _;
                    Ok(d.type_().clone())
                }
                None => crate::meta::imports::fvar_id_throw_unknown(m, fvar_id.clone()),
            };
        }
        ExprView::Mvar { mvar_id } => {
            return match crate::meta::imports::metavar_context_find_decl_q(&m.mctx(), mvar_id) {
                Some(d) => Ok(d.r#type().clone()),
                None => throw_infer(m, InferThrow::UnknownMVar(x.clone())),
            };
        }
        ExprView::Sort { u } => return Ok(Expr::sort(Level::succ(u.clone()))),
        ExprView::Lit { a0 } => return Ok(crate::data::vocab::expr::literal_type(a0)),
        ExprView::Bvar { .. } => return throw_infer(m, InferThrow::LooseBVar(x.clone())),
        ExprView::Const { decl_name, us } if us.is_nil() => {
            return crate::meta::infer_type::infer_const_type(m, decl_name, us);
        }
        _ => {}
    }
    // `checkInferTypeCache`, which `inferTypeImp.infer` asks for an application, a constant with
    // levels, a projection, a `∀`, a `fun` or a `let` (under metadata): for a term without
    // metavariables Meta's cache is keyed by it and the configuration `withInferTypeConfig` sets,
    // and a hit is the very type Meta filed.
    let cached = match x.view() {
        ExprView::App { .. }
        | ExprView::Proj { .. }
        | ExprView::ForallE { .. }
        | ExprView::Lam { .. }
        | ExprView::LetE { .. } => true,
        ExprView::Const { us, .. } => !us.is_nil(),
        _ => false,
    };
    let key = if cached && m.context().cache_infer_type() && !x.has_mvar() {
        let k = crate::meta::infer_type::with_infer_type_config(m, |m| {
            Ok(m.context().keyed_config().key())
        })?;
        Some(lean_types::lean::meta::basic::ExprConfigCacheKey::mk(
            x.clone(),
            k,
        ))
    } else {
        None
    };
    if let Some(k) = &key {
        if let Some(t) = m.with_state(|s| s.cache().infer_type().find(k).cloned()) {
            return Ok(t);
        }
    }
    let ty = match x.view() {
        ExprView::Const { decl_name, us } => {
            crate::meta::infer_type::infer_const_type(m, decl_name, us)?
        }
        _ => native_term(m, Class::Infer, e)?,
    };
    if let Some(k) = key
        && !ty.has_mvar()
    {
        let t = ty.clone();
        crate::meta::imports::modify_meta_cache_field(
            m,
            crate::meta::imports::CACHE_INFER_TYPE,
            |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                lean_types::lean::meta::basic::ExprConfigCacheKey,
                Expr,
            >| c.insert(k, t),
        );
    }
    Ok(ty)
}

/// A native question that answers a term (`whnf`, `whnfCore`, `inferType`, `getLevel`'s sort),
/// its effects written back.
fn native_term(
    m: &mut MetaM<'_>,
    class: Class,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Expr> {
    match native_question(m, class, e, NativeArg::None)? {
        Ok((_, t)) => Ok(t),
        Err(_) => declined(m, class, "an answer that is not a term"),
    }
}

/// A native predicate (`isProp`, `isProof`, `isType`, `isTypeFormer`), its effects written back.
fn native_answer(
    m: &mut MetaM<'_>,
    class: Class,
    e: &Expr,
) -> crate::meta::imports::MetaResult<bool> {
    match native_question(m, class, e, NativeArg::None)? {
        Err(b) => Ok(b == 1),
        Ok(_) => declined(m, class, "an answer that is a term"),
    }
}

/// A native question on the term `e` ([`Want::NativeTerm`]): a term, or a predicate's answer.
fn native_question(
    m: &mut MetaM<'_>,
    class: Class,
    e: &Expr,
    arg: NativeArg<'_>,
) -> crate::meta::imports::MetaResult<Result<(u8, Expr), u8>> {
    let prev_eff = NATIVE_EFFECTS.with(|c| c.borrow_mut().take());
    let prev_reads = NATIVE_READS.with(|r| r.replace(0));
    let out = shadow_at(
        m,
        class,
        e,
        Want::NativeTerm(e, arg),
        Some(m.mctx()),
        Some(current_ngen(m)),
    );
    let reads = NATIVE_READS.with(|r| r.replace(prev_reads));
    let eff = NATIVE_EFFECTS.with(|c| {
        let cur = c.borrow_mut().take();
        *c.borrow_mut() = prev_eff;
        cur
    });
    match out {
        Some(Promotion::Term(boxed)) => {
            let (wb, term, tag) = *boxed;
            settle(m, reads, eff)?;
            match wb {
                Some(wb) => apply_write_back(m, None, wb),
                None => advance_ngen(m, NATIVE_NGEN.with(|c| c.get())),
            }
            Ok(Ok((tag, term.unwrap_or_else(|| e.clone()))))
        }
        Some(Promotion::Truth(b, wb)) => {
            settle(m, reads, eff)?;
            match wb {
                Some(wb) => apply_write_back(m, None, wb),
                None => advance_ngen(m, NATIVE_NGEN.with(|c| c.get())),
            }
            Ok(Err(b))
        }
        Some(Promotion::Stuck) => stuck(m, reads, eff),
        Some(Promotion::InferFailed(t)) => infer_failed(m, reads, eff, *t),
        Some(Promotion::Fallback(why)) => {
            flush_native_effects(m, eff)?;
            declined(m, class, &why)
        }
        _ => {
            flush_native_effects(m, eff)?;
            declined(m, class, UNASKED)
        }
    }
}

/// spec 027 FR41: Meta's `getLevel type` answered natively: the universe of `type`'s sort (a
/// metavariable type assigned a fresh `Sort ?u`).
pub fn get_level_native(m: &mut MetaM<'_>, ty: &Expr) -> crate::meta::imports::MetaResult<Level> {
    let s = native_term(m, Class::Level, ty)?;
    match s.view() {
        ExprView::Sort { u } => Ok(u.clone()),
        _ => declined(m, Class::Level, "an answer that is not a sort"),
    }
}

/// spec 027 FR41: Meta's `isProp e` answered natively.
pub fn is_prop_native(m: &mut MetaM<'_>, e: &Expr) -> crate::meta::imports::MetaResult<bool> {
    native_answer(m, Class::IsProp, e)
}

/// spec 027 FR41: Meta's `isProof e` answered natively.
pub fn is_proof_native(m: &mut MetaM<'_>, e: &Expr) -> crate::meta::imports::MetaResult<bool> {
    native_answer(m, Class::IsProof, e)
}

/// spec 027 FR41: Meta's `isType e` answered natively.
pub fn is_type_native(m: &mut MetaM<'_>, e: &Expr) -> crate::meta::imports::MetaResult<bool> {
    native_answer(m, Class::IsType, e)
}

/// spec 027 FR41: Meta's `isTypeFormer e` answered natively.
pub fn is_type_former_native(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<bool> {
    native_answer(m, Class::IsTypeFormer, e)
}

/// spec 027 FR41: Meta's `typeFormerTypeLevel type` answered natively: `u` when `type` is
/// `Sort u` or reduces to `∀ xs, Sort u`.
pub fn type_former_type_level_native(
    m: &mut MetaM<'_>,
    ty: &Expr,
) -> crate::meta::imports::MetaResult<Option<Level>> {
    match native_question(m, Class::TypeFormerTypeLevel, ty, NativeArg::None)? {
        Ok((_, s)) => match s.view() {
            ExprView::Sort { u } => Ok(Some(u.clone())),
            _ => declined(
                m,
                Class::TypeFormerTypeLevel,
                "an answer that is not a sort",
            ),
        },
        Err(_) => Ok(None),
    }
}

/// `reduceRecMatcher? e` (Lean v4.36.0 `src/Lean/Meta/WHNF.lean`) on the checker: a matcher
/// application reduced (`reduceMatcher?`), else one step of a recursor's, `Quot`'s or an
/// auxiliary definition's (`isAuxDef`) reduction at its head.
fn reduce_rec_matcher(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    use slean_meta_arena::ctx::ReduceCtx as _;
    let mut x = e;
    while let TExprView::MData(_, y) = chk.st.expr_view(x) {
        x = y;
    }
    if !matches!(chk.st.expr_view(x), TExprView::App(..)) {
        return Ok(None);
    }
    MetaCtx::reduce_app(chk, x)
}

/// `reduceMatcher? e` on the checker: the reduced alternative (tag 0) or the stuck term (tag 1),
/// else not a matcher (0) or a partial application (1).
fn reduce_matcher_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Result<(u8, ExprId), u8>> {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    let TExprView::Const(c, _) = chk.st.expr_view(f) else {
        return Ok(Err(0));
    };
    let name = chk.ctx.name_obj(&chk.st, c);
    let Some(info) = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &name) else {
        return Ok(Err(0));
    };
    Ok(match reduce_matcher_core(chk, f, &args, &info, true)? {
        Matched::Reduced(r) => Ok((0, r)),
        Matched::Stuck(r) => Ok((1, r)),
        Matched::Not => Err(0),
        Matched::Partial => Err(1),
    })
}

/// `reduceProj? e` on the checker: a projection of a term that reduces (`whnf`) to a constructor
/// application, its field (`projectCore?`).
fn reduce_proj_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    let TExprView::Proj(_, i, x) = chk.st.expr_view(e) else {
        return Ok(None);
    };
    let w = chk.whnf(x)?;
    Ok(project_core(chk, w, i))
}

/// A native question on `e` that answers `some` term or `none` (spec 027 FR42).
fn native_option(
    m: &mut MetaM<'_>,
    class: Class,
    e: &Expr,
    arg: NativeArg<'_>,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    match native_question(m, class, e, arg)? {
        Ok((_, t)) => Ok(Some(t)),
        Err(_) => Ok(None),
    }
}

/// spec 027 FR42: Meta's `unfoldDefinition? (ignoreTransparency := ignore) e` answered natively.
pub fn unfold_definition_native(
    m: &mut MetaM<'_>,
    e: &Expr,
    ignore: bool,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    native_option(m, Class::UnfoldDefinition, e, NativeArg::Flag(ignore))
}

/// spec 027 FR42: Meta's `reduceRecMatcher? e` answered natively.
pub fn reduce_rec_matcher_native(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    native_option(m, Class::ReduceRecMatcher, e, NativeArg::None)
}

/// spec 027 FR42: Meta's `reduceProj? e` answered natively.
pub fn reduce_proj_native(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    native_option(m, Class::ReduceProj, e, NativeArg::None)
}

/// spec 027 FR42: Meta's `unfoldProjInst? e` answered natively.
pub fn unfold_proj_inst_native(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    native_option(m, Class::UnfoldProjInst, e, NativeArg::None)
}

/// spec 027 FR42: Meta's `MVarId.checkedAssign id val` (`checkedAssignImpl`,
/// `@[export lean_checked_assign]`) answered natively: `val`, as `checkAssignment` fixes it,
/// assigned to `id` when the check succeeds.
pub fn checked_assign_native(
    m: &mut MetaM<'_>,
    id: &MVarId,
    val: &Expr,
) -> crate::meta::imports::MetaResult<bool> {
    let x = Expr::mvar(id.clone());
    match native_question(m, Class::CheckedAssign, &x, NativeArg::Value(val))? {
        Err(b) => Ok(b == 1),
        Ok(_) => declined(m, Class::CheckedAssign, "an answer that is a term"),
    }
}

/// [`checked_assign_native`] with its arguments owned, as the compiled entry takes them.
pub fn checked_assign(
    m: &mut MetaM<'_>,
    id: MVarId,
    val: Expr,
) -> crate::meta::imports::MetaResult<bool> {
    checked_assign_native(m, &id, &val)
}

/// spec 027 FR42: Meta's `reduceMatcher? e` answered natively.
pub fn reduce_matcher_native(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<lean_types::lean::meta::whnf::ReduceMatcherResult> {
    use lean_types::lean::meta::whnf::ReduceMatcherResult as R;
    Ok(
        match native_question(m, Class::ReduceMatcher, e, NativeArg::None)? {
            Ok((0, t)) => R::reduced(t),
            Ok((_, t)) => R::stuck(t),
            Err(0) => R::not_matcher(),
            Err(_) => R::partial_app(),
        },
    )
}

/// Why a native question was never asked: its input could not be decoded onto the arena.
const UNASKED: &str = "its input is not a term the arena decodes";

/// spec 027 FR20: what a native `whnf`, `whnfCore` or `isDefEq` question the engine declined
/// throws once its effects threw nothing of Lean's: an internal error. The Obj engines that
/// answered such questions are deleted (Stage 5B and 5C, spec 006 FR11), and answering the input
/// unchanged (`whnf`) or `false` (`isDefEq`) instead answered wrong without a word.
fn declined<T>(m: &mut MetaM<'_>, class: Class, why: &str) -> crate::meta::imports::MetaResult<T> {
    let what = match class {
        Class::Whnf => "whnf",
        Class::WhnfCore => "whnfCore",
        Class::DefEq | Class::DefEqMVars => "isDefEq",
        Class::Infer => "inferType",
        Class::Level => "getLevel",
        Class::IsProp => "isProp",
        Class::IsProof => "isProof",
        Class::IsType => "isType",
        Class::IsTypeFormer => "isTypeFormer",
        Class::TypeFormerTypeLevel => "typeFormerTypeLevel",
        Class::UnfoldDefinition => "unfoldDefinition?",
        Class::ReduceRecMatcher => "reduceRecMatcher?",
        Class::ReduceMatcher => "reduceMatcher?",
        Class::ReduceProj => "reduceProj?",
        Class::UnfoldProjInst => "unfoldProjInst?",
        Class::CheckedAssign => "checkedAssign",
    };
    let msg = crate::core::rt::message::of_text_string(lean_obj::LString::new(&format!(
        "internal error: the native `{what}` declined: {why} (spec 027 FR20)"
    )));
    crate::meta::imports::throw_error_meta(m, msg)
}

/// Native expression definitional equality (`Lean.Meta.isExprDefEq` / `lean_is_expr_def_eq`,
/// spec 027 FR20, spec 006 FR11): the old Obj `ExprDefEq` engine is deleted; every call runs on
/// `slean-meta-arena::defeq` (with O(1) trivial fast paths for `expr_eqv` / `Sort` / `Lit` /
/// `BVar` when not tracing).
pub fn is_def_eq_native(
    m: &mut MetaM<'_>,
    t: Expr,
    s: Expr,
) -> crate::meta::imports::MetaResult<bool> {
    let mvars = t.has_expr_mvar() || t.has_level_mvar() || s.has_expr_mvar() || s.has_level_mvar();
    let class = if mvars {
        Class::DefEqMVars
    } else {
        Class::DefEq
    };
    let (synth_tr, defeq_tr) = synth_shadow::arena_trace_flags(m);
    let arena_tr = synth_tr || defeq_tr;
    if !arena_tr {
        // O(1) trivial fast paths: identical terms (`expr_eqv`), `Sort`, `Lit`, `BVar`.
        if t.as_obj().addr() == s.as_obj().addr() || slean_leanobj::expr_eq::expr_eqv(&t, &s) {
            return Ok(true);
        }
        use lean_types::lean::expr::ExprView;
        match (t.view(), s.view()) {
            (ExprView::Sort { u }, ExprView::Sort { u: v }) => {
                use lean_types::lean::meta::basic::{
                    ContextApi as _, DefEqContext, DefEqContextApi as _,
                };
                if m.context().def_eq_ctx_q().get().is_none() {
                    let def_ctx = DefEqContext::mk(
                        t.clone(),
                        s.clone(),
                        m.lctx().clone(),
                        m.local_instances().clone(),
                    );
                    let ctx = crate::core::rt::core_m::copy_of(m.context())
                        .with_def_eq_ctx_q(lean_types::Option::some(def_ctx));
                    return m.with_meta_ctx(&ctx, |m| {
                        crate::meta::level_def_eq::is_level_def_eq_aux_impl(m, u.clone(), v.clone())
                    });
                }
                return crate::meta::level_def_eq::is_level_def_eq_aux_impl(
                    m,
                    u.clone(),
                    v.clone(),
                );
            }
            (ExprView::Lit { a0 }, ExprView::Lit { a0: b0 }) => {
                return Ok(a0 == b0);
            }
            (ExprView::Bvar { de_bruijn_index: a }, ExprView::Bvar { de_bruijn_index: b }) => {
                return Ok(a == b);
            }
            _ => {}
        }
    }
    let prev_reads = NATIVE_READS.with(|r| r.replace(0));
    let prev_eff = NATIVE_EFFECTS.with(|e| e.borrow_mut().take());
    let p = shadow_at(
        m,
        class,
        &t,
        Want::Native(&s),
        Some(m.mctx()),
        Some(current_ngen(m)),
    );
    let reads = NATIVE_READS.with(|r| r.replace(prev_reads));
    let eff = NATIVE_EFFECTS.with(|e| {
        let cur = e.borrow_mut().take();
        *e.borrow_mut() = prev_eff;
        cur
    });
    match p {
        Some(Promotion::Answer(b, wb)) => {
            settle(m, reads, eff)?;
            match wb {
                Some(wb) => apply_write_back(m, Some((&t, &s)), wb),
                None => advance_ngen(m, NATIVE_NGEN.with(|c| c.get())),
            }
            Ok(b)
        }
        Some(Promotion::Stuck) => stuck(m, reads, eff),
        Some(Promotion::Fallback(why)) => {
            flush_native_effects(m, eff)?;
            declined(m, class, &why)
        }
        Some(Promotion::InferFailed(t)) => infer_failed(m, reads, eff, *t),
        Some(Promotion::Rewritten(_))
        | Some(Promotion::Term(_))
        | Some(Promotion::Abstracted(_))
        | Some(Promotion::Truth(..))
        | None => {
            flush_native_effects(m, eff)?;
            declined(m, class, UNASKED)
        }
    }
}

/// `Meta.check e .all` (spec 023 FR85): the native engine checks `e` in one question, the
/// universe and metavariable assignments it makes written into Meta's state; `f` (Meta's check)
/// runs when the engine declines (a trace option or diagnostics, a term mostly new to the arena,
/// a check it cannot finish) or finds a type error, which Meta then reports.
pub fn check(
    m: &mut MetaM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut MetaM<'_>) -> crate::meta::imports::MetaResult<()>,
) -> crate::meta::imports::MetaResult<()> {
    if DEPTH.with(|d| d.get()) > 0 || obj_only(m) {
        return f(m);
    }
    NATIVE_READS.with(|r| r.set(0));
    let p = shadow_at(
        m,
        Class::DefEqMVars,
        e,
        Want::Check(e),
        Some(m.mctx()),
        Some(current_ngen(m)),
    );
    let reads = NATIVE_READS.with(|r| r.replace(0));
    let Some(Promotion::Answer(true, Some(wb))) = p else {
        return f(m);
    };
    settle(m, reads, None)?;
    apply_write_back(m, None, wb);
    Ok(())
}

/// A native rewrite's write-back ([`write_back`]) and result as Lean's terms.
fn rewritten(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: slean_meta_arena::rewrite::Rewritten,
) -> Result<(WriteBack, Rewritten), &'static str> {
    use slean_meta_arena::rewrite::Outcome as O;
    // What the answer writes: a metavariable the engine made at another local context (under the
    // binders `kabstract`'s `isDefEq`s entered) that none of it names is left out.
    let mut reach = r.mvars.clone();
    match &r.outcome {
        O::Done {
            e_new, eq_proof, ..
        } => reach.extend([*e_new, *eq_proof]),
        O::NoInstance { pattern, target } => reach.extend([*pattern, *target]),
        O::NotEq { heq, ty } => reach.extend([*heq, *ty]),
        O::PatternMVar { lhs, ty } => reach.extend([*lhs, *ty]),
        O::MotiveNotTypeCorrect { motive } => reach.push(*motive),
        O::MotiveDependent { motive, e, lhs } => reach.extend([*motive, *e, *lhs]),
    }
    let wb = write_back(chk, Some(&reach))?;
    let mut memo = FxHashMap::default();
    let r = encode_rewritten(chk, r, &mut memo).ok_or("a term the encoding cannot express")?;
    Ok((wb, r))
}

/// A native rewrite's result as Lean's terms.
fn encode_rewritten(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: slean_meta_arena::rewrite::Rewritten,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Rewritten> {
    use lean_types::lean::expr::BinderInfo as LBI;
    let mut enc = |e: ExprId| encode(chk, e, memo);
    use slean_meta_arena::rewrite::Outcome as O;
    let result = match r.outcome {
        O::Done {
            e_new,
            eq_proof,
            binder_name_hint,
        } => RewriteOutcome::Done(enc(e_new)?, enc(eq_proof)?, binder_name_hint),
        O::NoInstance { pattern, target } => {
            RewriteOutcome::NoInstance(enc(pattern)?, enc(target)?)
        }
        O::NotEq { heq, ty } => RewriteOutcome::NotEq(enc(heq)?, enc(ty)?),
        O::PatternMVar { lhs, ty } => RewriteOutcome::PatternMVar(enc(lhs)?, enc(ty)?),
        O::MotiveNotTypeCorrect { motive } => RewriteOutcome::MotiveNotTypeCorrect(enc(motive)?),
        O::MotiveDependent { motive, e, lhs } => {
            RewriteOutcome::MotiveDependent(enc(motive)?, enc(e)?, enc(lhs)?)
        }
    };
    let mvars = r
        .mvars
        .iter()
        .map(|&m| enc(m))
        .collect::<Option<Vec<_>>>()?;
    let binder_infos = r
        .binder_infos
        .iter()
        .map(|b| match b {
            TBinderInfo::Default => LBI::Default,
            TBinderInfo::Implicit => LBI::Implicit,
            TBinderInfo::StrictImplicit => LBI::StrictImplicit,
            TBinderInfo::InstImplicit => LBI::InstImplicit,
        })
        .collect();
    let binder_names = r
        .binder_names
        .iter()
        .map(|&n| <Name as Value>::from_obj(chk.ctx.name_obj(&chk.st, n).into_obj()))
        .collect();
    Some(Rewritten {
        result,
        mvars,
        binder_infos,
        binder_names,
    })
}

/// The rewrite's configuration for the native engine.
fn rewrite_config(
    config: &lean_types::init::meta::defs::Config,
) -> slean_meta_arena::rewrite::RewriteConfig {
    use lean_types::init::meta::defs::ConfigApi as _;
    slean_meta_arena::rewrite::RewriteConfig {
        transparency: to_arena_transparency(config.transparency()),
        offset_cnstrs: config.offset_cnstrs(),
        occs: arena_occs(config.occs()),
    }
}

/// `Occurrences` for the native engine.
fn arena_occs(occs: &lean_types::init::meta_types::Occurrences) -> slean_meta_arena::rewrite::Occs {
    use lean_types::init::meta_types::OccurrencesView as O;
    use slean_meta_arena::rewrite::Occs;
    // An index past a machine word names no instance (`kabstract` numbers them from 1): it selects
    // and excludes nothing.
    let nats = |v: &lean_types::List<lean_obj::Nat>| -> Vec<u64> {
        v.iter().filter_map(|n| n.to_u64()).collect()
    };
    match occs.view() {
        O::All => Occs::All,
        O::Pos { idxs } => Occs::Pos(nats(idxs)),
        O::Neg { idxs } => Occs::Neg(nats(idxs)),
        _ => unreachable!("Occurrences has three constructors"),
    }
}

/// `kabstract e p occs` (Lean/Meta/KAbstract.lean, spec 027 FR21): the native engine abstracts the
/// instances of `p` in `e` in one question under Meta's configuration, its effects written into
/// Meta's state (the assignments of the `isDefEq`s that matched, their traces, diagnostics and
/// zeta-delta variables). `Err`: why the engine declines the question.
pub fn kabstract(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &Expr,
    occs: &lean_types::init::meta_types::Occurrences,
) -> crate::meta::imports::MetaResult<Result<Expr, String>> {
    let occs = arena_occs(occs);
    let prev_reads = NATIVE_READS.with(|r| r.replace(0));
    let prev_eff = NATIVE_EFFECTS.with(|e| e.borrow_mut().take());
    let pr = shadow_at(
        m,
        Class::DefEqMVars,
        e,
        Want::KAbstract(p, &occs),
        Some(m.mctx()),
        Some(current_ngen(m)),
    );
    let reads = NATIVE_READS.with(|r| r.replace(prev_reads));
    let eff = NATIVE_EFFECTS.with(|e| std::mem::replace(&mut *e.borrow_mut(), prev_eff));
    let r = match pr {
        Some(Promotion::Abstracted(r)) => r,
        Some(Promotion::Stuck) => return stuck(m, reads, eff),
        Some(Promotion::InferFailed(t)) => return infer_failed(m, reads, eff, *t),
        Some(Promotion::Fallback(why)) => {
            flush_native_effects(m, eff)?;
            return Ok(Err(why));
        }
        Some(_) => return Ok(Err("an answer that is not an abstraction".into())),
        None => return Ok(Err("a question the engine could not set up".into())),
    };
    settle(m, reads, eff)?;
    let (wb, r) = *r;
    apply_write_back(m, None, wb);
    Ok(Ok(r))
}

/// spec 027 FR21: a native `kabstract` or rewrite whose `isDefEq` met Meta's `isDefEqStuck`
/// exception (under `isDefEqStuckEx`, a type class resolution's) throws it, as Meta's does: what
/// the question read and cached kept, its effects flushed, the generator past its names.
fn stuck<T>(
    m: &mut MetaM<'_>,
    reads: u8,
    eff: Option<NativeEffects>,
) -> crate::meta::imports::MetaResult<T> {
    settle(m, reads, eff)?;
    advance_ngen(m, NATIVE_NGEN.with(|c| c.get()));
    crate::meta::basic_misc::throw_is_def_eq_stuck()
}

/// `mkFreshExprMVar d kind n`: each of a native rewrite's telescope metavariables named by its
/// binder.
fn name_telescope(m: &mut MetaM<'_>, r: &Rewritten) {
    for (mv, n) in r.mvars.iter().zip(&r.binder_names) {
        if let ExprView::Mvar { mvar_id } = mv.view()
            && !matches!(n.view(), lean_types::init::prelude::NameView::Anonymous)
        {
            let (id, n) = (mvar_id.clone(), n.clone());
            m.modify_mctx(|mctx| {
                crate::data::vocab::metavar_context::set_mvar_user_name(mctx, id, n)
            });
        }
    }
}

/// `MVarId.rewrite`'s core (spec 027 FR21): the native engine rewrites `e` by the rule's proof
/// `heq` in one question, its effects written into Meta's state (the rule's metavariables
/// declared and named as its binders, their assignments, the traces, diagnostics and zeta-delta
/// variables of its `isDefEq`s and searches), a rewrite Meta fails included. `Err`: why the
/// engine declines the question.
pub fn rewrite(
    m: &mut MetaM<'_>,
    heq: &Expr,
    e: &Expr,
    symm: bool,
    config: &lean_types::init::meta::defs::Config,
) -> crate::meta::imports::MetaResult<Result<Rewritten, String>> {
    let cfg = rewrite_config(config);
    let prev_reads = NATIVE_READS.with(|r| r.replace(0));
    let prev_eff = NATIVE_EFFECTS.with(|e| e.borrow_mut().take());
    let p = shadow_at(
        m,
        Class::DefEqMVars,
        heq,
        Want::Rewrite(e, &cfg, symm),
        Some(m.mctx()),
        Some(current_ngen(m)),
    );
    let reads = NATIVE_READS.with(|r| r.replace(prev_reads));
    let mut eff = NATIVE_EFFECTS.with(|e| std::mem::replace(&mut *e.borrow_mut(), prev_eff));
    let r = match p {
        Some(Promotion::Rewritten(r)) => r,
        Some(Promotion::Stuck) => return stuck(m, reads, eff),
        Some(Promotion::InferFailed(t)) => return infer_failed(m, reads, eff, *t),
        Some(Promotion::Fallback(why)) => {
            flush_native_effects(m, eff)?;
            return Ok(Err(why));
        }
        Some(_) => return Ok(Err("an answer that is not a rewrite".into())),
        None => return Ok(Err("a question the engine could not set up".into())),
    };
    synth_shadow::record_search_deps(m.inner_mut(), reads)?;
    synth_shadow::LeanTiers::flush_kept(m)?;
    meta_tiers::MetaTiers::flush_kept(m);
    let (wb, r) = *r;
    // The traces, diagnostics and zeta-delta variables of the rewrite's `isDefEq`s and searches
    // (the telescope's metavariables named as their binders), or the exception that stopped one.
    if let Some(eff) = eff.as_mut() {
        eff.trace_mvar_names = r
            .mvars
            .iter()
            .zip(&r.binder_names)
            .filter_map(|(mv, n)| match mv.view() {
                ExprView::Mvar { mvar_id } => Some((mvar_id.clone(), n.clone())),
                _ => None,
            })
            .collect();
    }
    flush_native_effects(m, eff)?;
    apply_write_back(m, None, wb);
    name_telescope(m, &r);
    Ok(Ok(r))
}

/// `elabRewrite`'s rule elaborated and rewritten with in one native question
/// ([`rewrite_rule`]), as Lean's terms.
pub(crate) struct RuleRewritten {
    /// The rule's proof.
    pub heq: Expr,
    /// The instance metavariables its elaboration left pending.
    pub pending: Vec<Expr>,
    /// The elaboration's `TermInfo` records.
    pub infos: Vec<ArenaInfo>,
    /// The metavariables' error contexts.
    pub errs: Vec<ArenaErr>,
    /// The `_` holes taken as instance arguments
    /// ([`slean_meta_arena::elab::ElabOut::skipped_hole_scopes`]).
    pub skipped_hole_scopes: u32,
    /// The rewrite.
    pub rewritten: Rewritten,
}

/// `elabRewrite`'s rule elaboration and `MVarId.rewrite`'s core in one native question (spec 027
/// FR21, [`slean_meta_arena::rewrite::rewrite_rule`]): the rule `build_term` (over `fvar_objs`)
/// elaborated, its instance arguments synthesized as the elaborator does, the goal's occurs check
/// and the rewrite of `e`, the effects written into Meta's state (the telescope's metavariables
/// named as their binders). `None`: Meta elaborates and rewrites.
#[allow(clippy::too_many_arguments)]
pub(crate) fn rewrite_rule(
    m: &mut MetaM<'_>,
    fvar_objs: &[Expr],
    build_term: impl FnOnce(
        &mut slean_term::Local<'_>,
        &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> slean_term::NameId,
        &[ExprId],
    ) -> slean_meta_arena::elab::ElabTerm,
    record_info: bool,
    goal: &Expr,
    e: &Expr,
    symm: bool,
    config: &lean_types::init::meta::defs::Config,
    scope: TermScope,
) -> crate::meta::imports::MetaResult<Option<RuleRewritten>> {
    let cfg = rewrite_config(config);
    let r = run_arena_term(
        m,
        None,
        fvar_objs,
        &[goal, e],
        scope,
        build_term,
        |chk, term, _, extra| {
            slean_meta_arena::rewrite::rewrite_rule(
                chk,
                term,
                record_info,
                extra[0],
                extra[1],
                symm,
                &cfg,
            )
        },
        |chk, rr| {
            let mut memo = FxHashMap::default();
            let heq = encode(chk, rr.heq, &mut memo)?;
            let pending = rr
                .pending
                .iter()
                .map(|&p| encode(chk, p, &mut memo))
                .collect::<Option<Vec<_>>>()?;
            let infos = encode_infos(chk, rr.infos, &mut memo)?;
            let errs = encode_errs(chk, rr.errs, &mut memo)?;
            let rewritten = encode_rewritten(chk, rr.rewritten, &mut memo)?;
            Some(RuleRewritten {
                heq,
                pending,
                infos,
                errs,
                skipped_hole_scopes: rr.skipped_hole_scopes,
                rewritten,
            })
        },
    )?;
    if let Some(r) = &r {
        name_telescope(m, &r.rewritten);
    }
    Ok(r)
}

/// Fast pre-check before lowering a syntax tree for Stage 4c native-arena elaboration: returns
/// `true` iff this thread is not already inside an arena call, no shadow/trace/diagnostic mode
/// forces the `Obj` path, and no custom `canUnfold?` predicate is installed.
pub(crate) fn arena_elab_ready(m: &MetaM<'_>) -> bool {
    use lean_types::lean::meta::basic::ContextApi as _;
    DEPTH.with(|d| d.get() == 0)
        && !obj_only(m)
        && m.context().custom_can_unfold_predicate_q().get().is_none()
}

/// A native elaboration ([`run_arena_elab`]): its expression, its `TermInfo` records, its
/// metavariables' error contexts, the local context under each binder of the term (in the order
/// the elaborator opened them), and the count of `[inst]` `_` holes that skipped `elabTerm`.
pub(crate) struct ArenaElab {
    pub(crate) expr: Expr,
    pub(crate) infos: Vec<ArenaInfo>,
    pub(crate) errs: Vec<ArenaErr>,
    pub(crate) lctxs: Vec<lean_types::lean::local_context::LocalContext>,
    pub(crate) skipped_hole_scopes: u32,
}

/// Runs Stage 4c native-arena term elaboration (`slean_meta_arena::elab::elab_term`) inside this
/// thread's persistent `Checker<'_, MetaCtx<'_>>` session: decodes `expected_ty` and `fvar_objs` once,
/// lowers `build_term` to an [`slean_meta_arena::elab::ElabTerm`], executes `elab_term` end-to-end
/// on `ExprId`s with full native `isDefEq` + `synth_instance` + `LeanTiers` cache support, encodes
/// the resulting root expression (and optional `TermInfo` records) once, and applies one single
/// `WriteBack` to `MetaM`.
///
/// Returns `Ok(None)` without mutating `MetaM` whenever the arena declines or cannot encode.
#[allow(clippy::type_complexity)]
pub(crate) fn run_arena_elab(
    m: &mut MetaM<'_>,
    expected_ty: Option<&Expr>,
    fvar_objs: &[Expr],
    record_info: bool,
    binders: u32,
    scope: TermScope,
    build_term: impl FnOnce(
        &mut slean_term::Local<'_>,
        &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> slean_term::NameId,
        &[ExprId],
    ) -> slean_meta_arena::elab::ElabTerm,
) -> crate::meta::imports::MetaResult<Option<ArenaElab>> {
    let base_lctx = m.lctx().clone();
    let prefix = current_ngen(m).0;
    run_arena_term(
        m,
        expected_ty,
        fvar_objs,
        &[],
        scope,
        build_term,
        |chk, term, expected_id, _| {
            let out = slean_meta_arena::elab::elab_term(chk, term, expected_id, record_info)?;
            // The binders' types (and `let`/`have` values) as Lean's local context has them: their
            // metavariables in place, assigned since or not.
            let locals_meta: Vec<Option<(ExprId, Option<(ExprId, bool)>)>> = out
                .locals
                .iter()
                .map(|l| Some((chk.local_decl(l.fvar)?.ty, l.value)))
                .collect();
            Ok((out, locals_meta))
        },
        |chk, (elab_out, locals_meta)| {
            // The binders the lowering saw are the ones the elaborator opened, in order.
            if elab_out.locals.len() != binders as usize {
                return None;
            }
            let mut memo = FxHashMap::default();
            let lctxs = binder_contexts(
                chk,
                &base_lctx,
                &prefix,
                &elab_out.locals,
                &locals_meta,
                &mut memo,
            )?;
            let root_expr = encode(chk, elab_out.expr, &mut memo)?;
            let infos = encode_infos(chk, elab_out.infos, &mut memo)?;
            let errs = encode_errs(chk, elab_out.errs, &mut memo)?;
            Some(ArenaElab {
                expr: root_expr,
                infos,
                errs,
                lctxs,
                skipped_hole_scopes: elab_out.skipped_hole_scopes,
            })
        },
    )
}

/// The term's binders ([`slean_meta_arena::elab::ElabOut::locals`]), each a local declaration of
/// its own `FVarId` (the name `mkFreshFVarId` took, `prefix`'s), declared after `base` (or its
/// enclosing binder): the local context of each, the one its infos carry. Registers each
/// binder's `FVarId` for [`encode`] and each local context for [`write_back`].
fn binder_contexts(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    base: &lean_types::lean::local_context::LocalContext,
    prefix: &Name,
    locals: &[slean_meta_arena::elab::ElabLocal],
    locals_meta: &[Option<(ExprId, Option<(ExprId, bool)>)>],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Vec<lean_types::lean::local_context::LocalContext>> {
    let mut lctxs: Vec<lean_types::lean::local_context::LocalContext> =
        Vec::with_capacity(locals.len());
    let mut codes_of: Vec<Vec<u32>> = Vec::with_capacity(locals.len());
    for (l, meta) in locals.iter().zip(locals_meta) {
        let TExprView::FVar(FVarId(i)) = chk.st.expr_view(l.fvar) else {
            return None;
        };
        let decl = chk.own_local_decl(l.fvar)?;
        let (ty_id, val_opt) = (*meta)?;
        let ty = encode(chk, ty_id, memo)?;
        let fvar_id = lean_types::lean::expr::FVarId::mk(Name::num(
            prefix.clone(),
            lean_obj::Nat::from_u64(l.name_idx),
        ));
        chk.ctx
            .native_locals
            .borrow_mut()
            .insert(i, fvar_id.clone().into_obj());
        let parent = lctxs.get(l.parent as usize).unwrap_or(base);
        let user = chk.ctx.name_obj(&chk.st, decl.name);
        let l_ctx = match val_opt {
            Some((v_id, nondep)) => {
                let val = encode(chk, v_id, memo)?;
                crate::elab::arena_elab::binders::local_let_context(
                    parent, fvar_id, user, ty, val, nondep,
                )
            }
            None => {
                crate::elab::arena_elab::binders::local_context(parent, fvar_id, user, ty, decl.bi)
            }
        };
        // The metavariables made under the binder: its local context's codes.
        let mut codes = codes_of.get(l.parent as usize).cloned().unwrap_or_default();
        codes.push(slean_meta_arena::LOCAL_FVAR | i);
        chk.ctx
            .native_scopes
            .borrow_mut()
            .push((codes.clone(), l_ctx.clone()));
        codes_of.push(codes);
        lctxs.push(l_ctx);
    }
    Some(lctxs)
}

/// A native elaboration's `TermInfo` records as Lean's terms ([`ArenaInfo`]).
fn encode_infos(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    infos: Vec<slean_meta_arena::elab::ElabInfoRecord>,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Vec<ArenaInfo>> {
    let mut out = Vec::with_capacity(infos.len());
    for rec in infos {
        let ex = encode(chk, rec.expr, memo)?;
        let et = match rec.expected_ty {
            Some(t) => Some(encode(chk, t, memo)?),
            None => None,
        };
        out.push(ArenaInfo {
            slot: rec.info_idx,
            parent: rec.parent,
            expr: ex,
            expected: et,
            scope: rec.scope,
            binder: rec.binder,
            head: rec.head,
            expansion: rec.expansion,
            transparent: rec.transparent,
        });
    }
    Some(out)
}

/// A native elaboration's metavariables' error contexts as Lean's terms.
fn encode_errs(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    errs: Vec<slean_meta_arena::elab::ElabErrInfo>,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Vec<ArenaErr>> {
    use slean_meta_arena::elab::ElabErrInfo;
    let mut out = Vec::with_capacity(errs.len());
    for err in errs {
        out.push(match err {
            ElabErrInfo::Hole { mvar, slot } => ArenaErr::Hole {
                mvar: encode(chk, mvar, memo)?,
                slot,
            },
            ElabErrInfo::ImplicitArg { mvar, slot, app } => ArenaErr::ImplicitArg {
                mvar: encode(chk, mvar, memo)?,
                slot,
                app: encode(chk, app, memo)?,
            },
            ElabErrInfo::ArgName { mvar, name } => ArenaErr::ArgName {
                mvar: encode(chk, mvar, memo)?,
                name: chk.ctx.name_obj(&chk.st, name),
            },
            ElabErrInfo::PendingInst {
                mvar,
                slot,
                numeral,
            } => ArenaErr::PendingInst {
                mvar: encode(chk, mvar, memo)?,
                slot,
                numeral: match numeral {
                    Some(n) => Some((n.val, encode(chk, n.ty, memo)?)),
                    None => None,
                },
            },
            ElabErrInfo::TypeLevels {
                ty,
                slot,
                scope,
                binder,
                nondep,
            } => ArenaErr::TypeLevels {
                ty: encode(chk, ty, memo)?,
                slot,
                scope,
                binder: binder.map(|n| chk.ctx.name_obj(&chk.st, n)),
                nondep,
            },
        });
    }
    Some(out)
}

/// Runs a question built on a native elaboration in this thread's persistent
/// `Checker<'_, MetaCtx<'_>>` session: decodes `expected_ty`, `fvar_objs` and `extra` once, lowers
/// `build_term` to an [`slean_meta_arena::elab::ElabTerm`], runs `run` on it (with the decoded
/// expected type and `extra`) with full native `isDefEq` + `synth_instance` + `LeanTiers` cache
/// support, has `out` encode its answer, and applies one `WriteBack` to `MetaM`.
///
/// Returns `Ok(None)` without mutating `MetaM` whenever the arena declines or cannot encode.
#[allow(clippy::too_many_arguments)]
fn run_arena_term<U, T>(
    m: &mut MetaM<'_>,
    expected_ty: Option<&Expr>,
    fvar_objs: &[Expr],
    extra: &[&Expr],
    scope: TermScope,
    build_term: impl FnOnce(
        &mut slean_term::Local<'_>,
        &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> slean_term::NameId,
        &[ExprId],
    ) -> slean_meta_arena::elab::ElabTerm,
    run: impl FnOnce(
        &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        &slean_meta_arena::elab::ElabTerm,
        Option<ExprId>,
        &[ExprId],
    ) -> slean_kernel::R<U>,
    out: impl FnOnce(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, U) -> Option<T>,
) -> crate::meta::imports::MetaResult<Option<T>> {
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    if !arena_elab_ready(m) {
        return Ok(None);
    }
    let d = DEPTH.with(|d| {
        let v = d.get();
        d.set(v + 1);
        v
    });
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    let _leave = Leave;
    if d > 0 {
        return Ok(None);
    }

    let kenv = m.inner().with_state(|s| {
        let base = s
            .env()
            .as_obj()
            .ctor()
            .expect("an environment")
            .field(0)
            .clone();
        base.ctor().expect("a visibility map").field(0).clone()
    });
    let kenv = slean_kernel_lean::environment::Environment::from_obj(kenv);
    let lctx = m.lctx().clone();
    let local_insts: Vec<Expr> = m
        .local_instances()
        .iter()
        .map(|li| li.fvar().clone())
        .collect();
    let mctx = m.mctx();
    let ngen = current_ngen(m);

    meta_tiers::MetaTiers::drop_kept();
    let mut too_big = false;
    let mut lean_out: Option<Box<synth_shadow::LeanTiers>> = None;
    let mut meta_out: Option<Box<meta_tiers::MetaTiers>> = None;
    NATIVE_READS.with(|r| r.set(0));

    let res: Option<(T, WriteBack)> = {
        let mut persist = take_persist(&lctx);
        let Persist {
            arena,
            dec,
            session,
            imported,
            spare,
            kept: kept_caches,
            synth_memo,
            meta_locals,
            spare_mctx,
        } = &mut *persist;
        let mut ctx = new_meta_ctx(m, dec, spare_mctx);
        ctx.lval_scope = Some({
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let c = m.inner().ctx().to_cold();
            (c.options().clone(), c.open_decls().clone(), scope)
        });
        // spec 001 DEC-9: promoted runs skip MetaTiers (which only mirrors Obj inferType/funInfo
        // caches to reproduce exact `Core.ngen` increments).
        ctx.meta_tiers = None;
        ctx.synth_seed = Some(Box::new(synth_shadow::SynthSeed {
            mctx: mctx.clone(),
            opts: synth_shadow::synth_options(&m.inner().options()),
            base_local_instances: Some(m.local_instances().clone()),
            lean: Some(synth_shadow::LeanTiers::of(
                m,
                crate::meta::synth_instance::nested_key_template(m),
            )),
            lazy_lean: None,
            nested_telescope: Default::default(),
            id: synth_shadow::SynthSeed::next_id(),
        }));
        let fallback = ctx.constants();
        let _locals_guard = guard_persist_locals(meta_locals);
        let out = slean_kernel_lean::nbe_bridge::with_persistent_meta_checker(
            &kenv,
            &fallback,
            arena,
            ctx,
            |chk, kept| {
                if !kept {
                    chk.ctx.dec.reset(lctx.clone());
                    *session = None;
                    *imported = ImportedMemo::default();
                    *kept_caches = None;
                    *synth_memo = None;
                }
                chk.ctx.synth_memo = synth_memo.take();
                *chk.ctx.imported.borrow_mut() = std::mem::take(imported);
                chk.ctx.spare_caches = std::mem::take(spare);
                take_kept_caches(
                    chk,
                    if kept && chk.ctx.custom_can_unfold.is_none() {
                        kept_caches.take()
                    } else {
                        None
                    },
                );

                let ans = (|| -> Option<(T, WriteBack)> {
                    chk.ctx.dec.begin(lctx.clone(), Some(mctx.clone()));
                    // A type may name a variable the context lost, as in [`shadow_question`].
                    chk.ctx.dec.allow_foreign_fvars = true;
                    chk.ctx.dec.fresh_limit = Some(NATIVE_FRESH_MAX);
                    let expected_id = match expected_ty {
                        Some(et) => Some(chk.ctx.dec.expr(&mut chk.st, et.as_obj())?),
                        None => None,
                    };
                    let mut fvar_ids = Vec::with_capacity(fvar_objs.len());
                    for fv in fvar_objs {
                        fvar_ids.push(chk.ctx.dec.expr(&mut chk.st, fv.as_obj())?);
                    }
                    chk.ctx.dec.fresh_limit = None;
                    let mut extra_ids = Vec::with_capacity(extra.len());
                    for x in extra {
                        extra_ids.push(chk.ctx.dec.expr(&mut chk.st, x.as_obj())?);
                    }

                    let mut roots = Vec::with_capacity(
                        fvar_ids.len()
                            + extra_ids.len()
                            + local_insts.len()
                            + usize::from(expected_id.is_some()),
                    );
                    if let Some(eid) = expected_id {
                        roots.push(eid);
                    }
                    roots.extend_from_slice(&fvar_ids);
                    roots.extend_from_slice(&extra_ids);
                    roots.extend(
                        local_insts
                            .iter()
                            .filter_map(|li| chk.ctx.dec.expr(&mut chk.st, li.as_obj())),
                    );
                    chk.ctx.dec.lazy_fvars = true;
                    chk.ctx.dec.collect(&mut chk.st, &roots)?;
                    chk.ctx.dec.lazy_fvars = false;

                    chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
                    let base_lctx = chk.ctx.dec.lctx_list(&mut chk.st, &lctx);
                    let mut decls = Vec::with_capacity(chk.ctx.dec.mvars.len());
                    let mut ids = Vec::with_capacity(chk.ctx.dec.mvars.len());
                    let mut mvar_lctxs = Vec::new();
                    for i in std::mem::take(&mut chk.ctx.dec.mvars) {
                        let (lctx_i, scope) = chk.ctx.dec.lctx_scope(&mut chk.st, &i.lctx);
                        if *lctx_i != *base_lctx
                            && !mvar_lctxs
                                .iter()
                                .any(|(c, _): &(std::rc::Rc<[u32]>, _)| **c == *lctx_i)
                        {
                            mvar_lctxs.push((lctx_i.clone(), i.lctx));
                        }
                        decls.push(slean_meta_arena::MVarDecl {
                            term: i.term,
                            ty: i.ty,
                            lctx: lctx_i,
                            scope,
                            kind: match i.kind {
                                0 => slean_meta_arena::MVarKind::Natural,
                                1 => slean_meta_arena::MVarKind::Synthetic,
                                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                            },
                            depth: i.depth,
                            num_scope_args: i.num_scope_args,
                            instance_typed: i.instance_typed,
                        });
                        ids.push((i.term, i.id));
                    }
                    chk.ctx.dec.sync_fvar_decls_len();
                    if continue_session(chk, session) {
                        chk.ctx.session_kept = true;
                    }
                    let ldecls = std::mem::take(&mut chk.ctx.dec.lmvars)
                        .into_iter()
                        .map(|i| slean_meta_arena::LMVarDecl {
                            level: i.level,
                            depth: i.depth,
                        })
                        .collect::<Vec<_>>();
                    let (depth, level_assign_depth) = {
                        use lean_types::lean::metavar_context::MetavarContextApi as _;
                        (
                            mctx.depth().to_u64().unwrap_or(0) as u32,
                            mctx.level_assign_depth().to_u64().unwrap_or(0) as u32,
                        )
                    };
                    let base = (
                        std::mem::take(&mut chk.ctx.dec.eassigned),
                        std::mem::take(&mut chk.ctx.dec.lassigned),
                    );
                    let arena_ngen = slean_meta_arena::NameGen {
                        prefix: chk.ctx.dec.name_kept(&mut chk.st, ngen.0.as_obj()),
                        idx: ngen.1,
                    };
                    let mut a = slean_meta_arena::MCtx::new(
                        depth,
                        level_assign_depth,
                        decls,
                        ldecls,
                        base.0,
                        base.1,
                    );
                    a.ngen = arena_ngen;
                    a.base_lctx = base_lctx;
                    // The delayed assignments the collection read (a local hypothesis's type
                    // naming one, say): without them such a metavariable is one nothing assigned,
                    // which no unification can match as Meta does (`expandDelayedAssigned?`).
                    for (m, da) in std::mem::take(&mut chk.ctx.dec.delayed_assigns) {
                        a.add_delayed(m, da);
                    }
                    *chk.ctx.arena = a;
                    chk.ctx.mvar_ids = ids;
                    chk.ctx.mvar_lctxs = mvar_lctxs;

                    // Phase 1: intern the lowered surface term into `chk.st` through `chk.ctx.dec`.
                    let term = {
                        let dec = &mut *chk.ctx.dec;
                        let mut intern_name = |st: &mut slean_term::Local<'_>, n: &Name| {
                            dec.name_kept(st, n.as_obj())
                        };
                        build_term(&mut chk.st, &mut intern_name, &fvar_ids)
                    };

                    // Phase 2: keep one `SynthState` open across the entire `elab_term` call so
                    // every `OfNat` / operator instance reuses `InstTree` + `SYNTH_MEMO` +
                    // `LeanTiers` with zero per-mvar rebuild.
                    let run_res = synth_shadow::with_base_synth(chk, |chk| {
                        run(chk, &term, expected_id, &extra_ids)
                    });
                    // not a Lean exception: the native engine's.
                    let run_out = run_res.ok()?;

                    // Phase 3: encode the answer once and produce `WriteBack`.
                    {
                        use slean_meta_arena::ArenaCtx as _;
                        NATIVE_READS.with(|r| r.set(chk.ctx.recorded_reads()));
                        NATIVE_NGEN.with(|c| c.set(chk.ctx.mctx().ngen.idx));
                    }
                    let answer = out(chk, run_out)?;
                    let wb = write_back(chk, None).ok()?;
                    Some((answer, wb))
                })();

                *session = Some(GlueSession::take(chk));
                lean_out = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.take());
                meta_out = chk.ctx.meta_tiers.take();
                *synth_memo = chk.ctx.synth_memo.take();
                *imported = std::mem::take(&mut *chk.ctx.imported.borrow_mut());
                if chk.ctx.custom_can_unfold.is_none() {
                    *kept_caches = Some(keep_caches(chk));
                }
                *spare = std::mem::take(&mut chk.ctx.spare_caches);
                too_big = chk.st.num_local_exprs() > ARENA_EXPRS_MAX
                    || chk.ctx.dec.roots.len() > ARENA_ROOTS_MAX;
                ans
            },
        );
        drop(_locals_guard);
        if !too_big {
            put_persist(persist);
        }
        out
    };

    let reads = NATIVE_READS.with(|r| r.replace(0));
    if let Some((out, wb)) = res {
        if let Some(l) = lean_out {
            l.keep();
        }
        if let Some(t) = meta_out {
            t.keep();
        }
        settle(m, reads, None)?;
        apply_write_back(m, None, wb);
        Ok(Some(out))
    } else {
        Ok(None)
    }
}

/// The most terms a promoted question's two sides may decode afresh (objects no earlier question
/// on the arena decoded) before Meta answers it instead: on RecursionMatch's questions over its
/// 324-alternative matcher (approxDepth 10 and more) decoding alone cost 1.37 s, Meta's whole
/// answers 1.34 s.
const NATIVE_FRESH_MAX: usize = 4096;

/// The most terms, closure entries and universe levels [`Dec::collect`] may visit for one question
/// before Meta answers it instead ([`Dec::collect_limit`]). Registering is eager: a question
/// that names the last `let` of a long `do` block registers the closure of every `let` before it
/// (lean-bench codegen: 394 of its 15,418 questions visited 16k to 1M entries each, 99% of the
/// collecting, while the native engine then answered each in microseconds). Elsewhere a question
/// visits a few hundred at most (Structures under 512, Grind under 1024).
const COLLECT_MAX: usize = 8192;

thread_local! {
    /// The reads the last promoted answer noted ([`slean_meta_arena::RecordedRead`] bits): Meta
    /// records them as its own reads would, for an enclosing type class search's cache entry.
    static NATIVE_READS: Cell<u8> = const { Cell::new(0) };
    /// Trace, diagnostics, and `trackZetaDelta` side effects recorded by the last promoted
    /// native `is_def_eq` answer (spec 023 FR79).
    static NATIVE_EFFECTS: RefCell<Option<NativeEffects>> = const { RefCell::new(None) };
}

struct NativeEffects {
    trace: Vec<synth_shadow::EncodedArenaTrace>,
    trace_mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)>,
    /// The user names of metavariables the traces name (a rewrite's telescope).
    trace_mvar_names: Vec<(lean_types::lean::expr::MVarId, Name)>,
    trace_lmvars: Vec<lean_types::lean::level::LevelMVarId>,
    diag_unfolds: Vec<(Name, u64)>,
    diag_instances: Vec<Name>,
    unfold_axioms: Vec<Name>,
    zeta_delta_fvars: Vec<lean_types::lean::expr::FVarId>,
    defeq_stop: Option<slean_meta_arena::DefEqStop>,
    exponent_warnings: Vec<Vec<u64>>,
    custom_unfold_err: Option<lean_types::lean::exception::Exception>,
    thrown: Option<Thrown<Name>>,
    /// What Meta's `inferType` throws where a native `simp` run's inference failed.
    infer_throw: Option<InferFailed>,
}

fn flush_native_effects(
    m: &mut MetaM<'_>,
    eff: Option<NativeEffects>,
) -> crate::meta::imports::MetaResult<()> {
    let Some(eff) = eff else {
        return Ok(());
    };
    for limbs in eff.exponent_warnings {
        let nat = lean_obj::Nat::from_limbs(&limbs);
        let _ = crate::env::safe_exponentiation::check_exponent(m.inner_mut(), nat, true)?;
    }
    if let Some(ex) = eff.custom_unfold_err {
        return Err(ex);
    }
    if let Some(t) = eff.thrown {
        return t.throw(m);
    }
    if let Some((t, lctx)) = eff.infer_throw {
        return m.with_lctx(lctx, |m| throw_infer(m, t));
    }
    if let Some(stop) = eff.defeq_stop {
        match stop {
            slean_meta_arena::DefEqStop::MaxRecDepth => {
                return Err(crate::core::rt::core_m::max_rec_depth_error(
                    m.inner().ctx().r#ref().clone(),
                ));
            }
            slean_meta_arena::DefEqStop::MaxHeartbeatsWhnf => {
                crate::core::rt::imports::core_check_system(m.inner_mut(), "whnf")?;
            }
            slean_meta_arena::DefEqStop::MaxHeartbeats
            | slean_meta_arena::DefEqStop::Interrupted => {
                crate::core::rt::imports::core_check_system(
                    m.inner_mut(),
                    "definitional equality",
                )?;
            }
            slean_meta_arena::DefEqStop::NatShiftLeftTooBig => {
                let msg = crate::core::rt::message::of_text_string(lean_obj::LString::new(
                    "Nat.shiftLeft exponent is too big",
                ));
                return crate::meta::imports::throw_error_meta(m, msg);
            }
        }
    }
    if !eff.trace.is_empty() {
        synth_shadow::replay_arena_trace_with_mvars(
            m,
            &eff.trace,
            eff.trace_mvars,
            eff.trace_lmvars,
            &eff.trace_mvar_names,
        )?;
    }
    for (n, count) in eff.diag_unfolds {
        for _ in 0..count {
            crate::meta::basic_state::record_unfold(m, n.clone());
        }
    }
    for n in eff.diag_instances {
        crate::meta::imports::record_instance(m, n)?;
    }
    for n in eff.unfold_axioms {
        crate::meta::basic_state::record_unfold_axiom(m, n);
    }
    for fv in eff.zeta_delta_fvars {
        crate::meta::basic_misc::add_zeta_delta_fvar_id(m, fv);
    }
    Ok(())
}

/// The question's `zetaDeltaFVarIds` ([`slean_meta_arena::Checker::zeta_track`]), taken: the
/// variables of Meta's local context among them.
fn take_zeta_delta_fvars(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Vec<lean_types::lean::expr::FVarId> {
    let Some(z) = chk.zeta_track.take() else {
        return Vec::new();
    };
    let foreign = z.as_slice().iter().filter(|&x| x & FOREIGN_FVAR != 0);
    let objs = &chk.ctx.dec.fvar_objs;
    foreign
        .filter_map(|x| objs.get((x & !FOREIGN_FVAR) as usize))
        .map(|o| <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone())
        .collect()
}

/// Encodes the trace, diagnostics, hidden definitions' axioms, tracked zeta-delta free variables
/// and stop conditions a native question recorded (while `fvar_objs`/`kv_objs` are lent) into
/// [`NATIVE_EFFECTS`], for its caller to flush into Meta's state ([`flush_native_effects`]).
/// spec 027 FR20: a question the engine rejected for a constant Meta's environment does not have
/// (a private declaration met outside its module, or one the exporting view hides): Meta's
/// `getConstInfo` throws Lean's `Unknown constant` there, which the question's effects then throw
/// ([`flush_native_effects`]), as for the constants `getUnfoldableConst?` meets.
pub(super) fn note_unknown_constant(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &slean_kernel::KernelError,
) {
    if let Some(r) = &e.detail
        && let slean_kernel::error::Detail::UnknownConstant(n) = r.detail
        && chk.ctx.thrown.is_none()
    {
        chk.ctx.thrown = Some(Thrown::UnknownConstant(n));
    }
}

/// The unfoldings a question counts by constant, when the diagnostics are on.
type Unfolds = Option<rustc_hash::FxHashMap<NameId, u64>>;

/// Starts a native question: the unfoldings it counts are its own ([`finish_native`]).
fn begin_native(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Unfolds {
    let diag = chk.ctx.diag_on;
    diag.then(|| chk.unfolds.replace(Default::default()))
        .flatten()
}

/// Ends the native question that answered `res`: a constant Meta's environment lacks noted, the
/// unfoldings its caller's again (`prev`), and the options read, the names taken and the effects
/// left for its caller.
fn finish_native<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    res: &slean_kernel::R<T>,
    prev: Unfolds,
) {
    if let Err(e) = res {
        note_unknown_constant(chk, e);
    }
    let diag = chk.ctx.diag_on;
    let unfolds = diag
        .then(|| std::mem::replace(&mut chk.unfolds, prev))
        .flatten();
    use slean_meta_arena::ArenaCtx as _;
    NATIVE_READS.with(|r| r.set(chk.ctx.recorded_reads()));
    NATIVE_NGEN.with(|c| c.set(chk.ctx.mctx().ngen.idx));
    stash_native_effects(chk, unfolds);
}

fn stash_native_effects(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    unfolds_map: Unfolds,
) {
    let defeq_stop = chk.ctx.defeq_stop.take();
    let custom_unfold_err = chk
        .ctx
        .custom_can_unfold
        .as_ref()
        .and_then(|cu| cu.error.borrow_mut().take());
    let has_trace = chk.ctx.defeq_trace.as_ref().is_some_and(|v| !v.is_empty());
    let has_diag = chk.ctx.diag_on
        && (unfolds_map.as_ref().is_some_and(|m| !m.is_empty())
            || !chk.ctx.diag_instances.borrow().is_empty());
    let has_axioms = !chk.ctx.unfold_axioms.borrow().is_empty();
    let zeta_delta_fvars = take_zeta_delta_fvars(chk);
    let has_zd = !zeta_delta_fvars.is_empty();
    let has_exp_warn = !chk.ctx.exponent_warnings.borrow().is_empty();
    let thrown = take_thrown(chk);
    if defeq_stop.is_some()
        || custom_unfold_err.is_some()
        || thrown.is_some()
        || has_trace
        || has_diag
        || has_axioms
        || has_zd
        || has_exp_warn
    {
        let trace_evs = chk.ctx.defeq_trace.take().unwrap_or_default();
        let trace = if trace_evs.is_empty() {
            Vec::new()
        } else {
            synth_shadow::encode_arena_trace(chk, &trace_evs)
        };
        let trace_mvars = if trace.is_empty() {
            Vec::new()
        } else {
            synth_shadow::encode_trace_mvars(chk)
        };
        let trace_lmvars = if trace.is_empty() {
            Vec::new()
        } else {
            chk.ctx
                .arena
                .all_lmvars()
                .iter()
                .filter_map(|d| match chk.st.level_view(d.level) {
                    TLevelView::MVar(n) => Some(lean_types::lean::level::LevelMVarId::mk(
                        chk.ctx.name_obj(&chk.st, n),
                    )),
                    _ => None,
                })
                .collect()
        };
        let diag_unfolds = unfolds_map
            .map(|map| {
                map.into_iter()
                    .map(|(n, c)| (chk.ctx.name_obj(&chk.st, n), c))
                    .collect()
            })
            .unwrap_or_default();
        let diag_instances = chk
            .ctx
            .diag_instances
            .borrow_mut()
            .drain(..)
            .map(|n| chk.ctx.name_obj(&chk.st, n))
            .collect();
        let unfold_axioms = chk
            .ctx
            .unfold_axioms
            .borrow_mut()
            .drain(..)
            .map(|n| chk.ctx.name_obj(&chk.st, n))
            .collect();
        let exponent_warnings = std::mem::take(&mut *chk.ctx.exponent_warnings.borrow_mut());
        NATIVE_EFFECTS.with(|e| {
            *e.borrow_mut() = Some(NativeEffects {
                trace,
                trace_mvars,
                trace_mvar_names: Vec::new(),
                trace_lmvars,
                diag_unfolds,
                diag_instances,
                unfold_axioms,
                zeta_delta_fvars,
                defeq_stop,
                exponent_warnings,
                custom_unfold_err,
                thrown,
                infer_throw: None,
            });
        });
    }
}

/// Whether Meta's elaborator must answer ([`arena_elab_ready`]): a trace option or diagnostics are
/// on (`Options.hasTrace`), or `trackZetaDelta`; the native elaborator records none of what Meta's
/// would write there.
fn obj_only(m: &MetaM<'_>) -> bool {
    use lean_types::lean::meta::basic::ContextApi as _;
    m.inner().options().has_trace()
        || m.inner().is_diagnostics_enabled()
        // `trackZetaDelta`: a `let` variable unfolded is recorded in Meta's state.
        || m.context().track_zeta_delta()
}

/// A native `true`'s effects in Meta's state: the engine's metavariables declared (at the
/// question's local context and local instances), its universe metavariables declared, its
/// assignments made, Meta's name generator moved past the engine's names.
fn apply_write_back(m: &mut MetaM<'_>, def_eq_pair: Option<(&Expr, &Expr)>, wb: WriteBack) {
    use crate::meta::basic::MetaOps as _;
    let lctx = m.lctx().clone();
    let insts = m.local_instances().clone();
    for (id, ty, kind, nsa, lctx_plan) in wb.mvars {
        let (mlctx, minst) = match lctx_plan {
            LctxPlan::Base => (lctx.clone(), insts.clone()),
            LctxPlan::Under(l) => (l, insts.clone()),
            LctxPlan::Subset(erased) => {
                use lean_types::lean::expr::ExprView;
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                let mut ml = lctx.clone();
                for fv in &erased {
                    ml = crate::data::vocab::local_context::erase(ml, fv);
                }
                let kept: Vec<_> = insts
                    .iter()
                    .filter(|li| match li.fvar().view() {
                        ExprView::Fvar { fvar_id } => {
                            crate::data::vocab::local_context::contains(&ml, fvar_id)
                        }
                        _ => true,
                    })
                    .cloned()
                    .collect();
                (ml, lean_obj::LArray::from_vec(kept))
            }
            LctxPlan::SubsetOf(src_lctx, erased) => {
                use lean_types::lean::expr::ExprView;
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                let mut ml = src_lctx;
                for fv in &erased {
                    ml = crate::data::vocab::local_context::erase(ml, fv);
                }
                let kept: Vec<_> = insts
                    .iter()
                    .filter(|li| match li.fvar().view() {
                        ExprView::Fvar { fvar_id } => {
                            crate::data::vocab::local_context::contains(&ml, fvar_id)
                        }
                        _ => true,
                    })
                    .cloned()
                    .collect();
                (ml, lean_obj::LArray::from_vec(kept))
            }
        };
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::add_expr_mvar_decl(
                mctx,
                id,
                Name::anonymous(),
                mlctx,
                minst,
                ty,
                kind,
                lean_obj::Nat::small(nsa as usize),
            )
        });
    }
    for id in wb.lmvars {
        // Once: a call into Lean's code may have declared it already (`level_exports_of`).
        m.modify_mctx(|mctx| {
            use lean_types::lean::metavar_context::MetavarContextApi as _;
            use slean_rt::containers::PersistentHashMapExt as _;
            if mctx.l_decls().find(&id).is_some() {
                mctx
            } else {
                crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id)
            }
        });
    }
    for id in wb.instance_typed {
        // `MVarId.markAsInstanceTyped`
        m.modify_mctx(|mctx| {
            lean_types::lean::metavar_context::MetavarContext::from_obj(
                crate::data::vocab::metavar_context::generic::lambdas::mark_instance_typed_lam_0(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    id.into_obj(),
                    mctx.into_obj(),
                ),
            )
        });
    }
    for (id, v) in wb.assigned {
        m.modify_mctx(|mctx| crate::meta::imports::metavar_context_assign(mctx, id, v));
    }
    for (id, fvars, pending) in wb.delayed_assigns {
        m.modify_mctx(|mctx| {
            use lean_types::lean::metavar_context::{
                DelayedMetavarAssignment, DelayedMetavarAssignmentApi as _, MetavarContextApi as _,
            };
            use slean_rt::containers::PersistentHashMapExt as _;
            mctx.update_d_assignment(|d| {
                d.insert(
                    id,
                    DelayedMetavarAssignment::mk(lean_obj::LArray::from_vec(fvars), pending),
                )
            })
        });
    }
    for (id, v) in wb.lassigned {
        crate::meta::imports::assign_level_mvar(m, id, v);
    }
    if !wb.postponed.is_empty() {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::basic::{
            DefEqContext, DefEqContextApi as _, PostponedEntry, PostponedEntryApi as _,
            StateApi as _,
        };
        use slean_rt::containers::PersistentArrayExt as _;
        let r = m.inner().ref_();
        let def_eq_ctx = |l: &Expr, r: &Expr| {
            let (lctx, insts) = (lctx.clone(), insts.clone());
            lean_types::Option::some(DefEqContext::mk(l.clone(), r.clone(), lctx, insts))
        };
        let ctx_q = match def_eq_pair {
            Some((l, r)) => def_eq_ctx(l, r),
            None => m.context().def_eq_ctx_q().clone(),
        };
        m.state().update(|s| {
            let mut ps = s.postponed().clone();
            let s = s.with_postponed(slean_rt::containers::PersistentArrayExt::empty());
            for (lhs, rhs, ctx) in wb.postponed {
                let ctx = ctx.map_or_else(|| ctx_q.clone(), |(l, r)| def_eq_ctx(&l, &r));
                ps = ps.push(PostponedEntry::mk(r.clone(), lhs, rhs, ctx));
            }
            s.with_postponed(ps)
        });
    }
    advance_ngen(m, wb.ngen);
}

/// Meta's name generator past the names the engine took (`mkFreshFVarId`, `mkFreshExprMVar`):
/// Lean keeps them whatever the answer, a failed `checkpointDefEq` restoring no name generator
/// (`Core.restore`).
fn advance_ngen(m: &mut MetaM<'_>, idx: u64) {
    if idx > current_ngen(m).1 {
        m.inner_mut().state().update(|s| {
            let g = s.ngen().clone().with_idx(lean_obj::Nat::from_u64(idx));
            s.with_ngen(g)
        });
    }
}

thread_local! {
    /// The name generator's index after the last promoted question ([`advance_ngen`]).
    static NATIVE_NGEN: Cell<u64> = const { Cell::new(0) };
}

/// What a native `true` writes into Meta's state ([`WriteBack`]), or why it cannot be written:
/// a metavariable the engine made at another local context (under a binder, or a smaller
/// context) or marked instance-typed, a term the encoding cannot express.
///
/// With `reach` (the terms the caller writes besides), a metavariable made at another local
/// context is left out when nothing written reaches it: not those terms, not the types of the
/// metavariables written, not the values of the assignments written, not the instance-typed
/// set. Lean keeps its declaration, which nothing names (Step 4 keeps no exact `_uniq` parity);
/// its name stays taken (the generator is written as it is).
fn write_back(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    reach: Option<&[ExprId]>,
) -> Result<WriteBack, &'static str> {
    use lean_types::lean::expr::MVarIdApi as _;
    use lean_types::lean::metavar_context::MetavarKind as K;
    let mut memo = FxHashMap::default();
    let a = &chk.ctx.arena;
    let mut left_out: FxHashSet<ExprId> = FxHashSet::default();
    if let Some(roots) = reach {
        let base_len = a.base_lctx.len();
        let scopes = chk.ctx.native_scopes.borrow();
        let can_erase_subset = |src: &[u32], dst: &[u32]| -> bool {
            dst.iter().all(|k| src.contains(k))
                && src.iter().all(|&k| {
                    dst.contains(&k)
                        || (k & slean_meta_arena::LOCAL_FVAR == 0
                            && chk.ctx.dec.fvar_objs.get(k as usize).is_some())
                })
        };
        let can_write_lctx = |d: &slean_meta_arena::MVarDecl| -> bool {
            if *d.lctx == *a.base_lctx {
                return true;
            }
            if scopes.iter().any(|(codes, _)| {
                d.lctx.len() == base_len + codes.len()
                    && d.lctx[..base_len] == a.base_lctx[..]
                    && d.lctx[base_len..] == codes[..]
            }) {
                return true;
            }
            if can_erase_subset(&a.base_lctx, &d.lctx) {
                return true;
            }
            chk.ctx
                .mvar_lctxs
                .iter()
                .any(|(src_codes, _)| can_erase_subset(src_codes, &d.lctx))
        };
        left_out = a
            .created_mvars()
            .filter(|d| !can_write_lctx(d))
            .map(|d| d.term)
            .collect();
        drop(scopes);
        if !left_out.is_empty() {
            let reached = roots.iter().any(|&e| mentions_any(chk, e, &left_out))
                || a.created_mvars()
                    .any(|d| !left_out.contains(&d.term) && mentions_any(chk, d.ty, &left_out))
                || a.engine_assigned().iter().any(|&m| {
                    !left_out.contains(&m)
                        && a.value(m).is_some_and(|v| mentions_any(chk, v, &left_out))
                })
                || a.engine_instance_typed().any(|m| left_out.contains(&m));
            if reached {
                return Err("a metavariable at another local context");
            }
        }
    }
    let mut mvars = Vec::new();
    let mut delayed_assigns = Vec::new();
    for d in a.created_mvars() {
        // One a call into Lean declared there already (the native `simp`'s closures).
        if left_out.contains(&d.term) || chk.ctx.mvar_ids.iter().any(|(t, _)| *t == d.term) {
            continue;
        }
        let base_len = a.base_lctx.len();
        let under = chk
            .ctx
            .native_scopes
            .borrow()
            .iter()
            .find_map(|(codes, l)| {
                (d.lctx.len() == base_len + codes.len()
                    && d.lctx[..base_len] == a.base_lctx[..]
                    && d.lctx[base_len..] == codes[..])
                    .then(|| l.clone())
            });
        let lctx_plan = if *d.lctx == *a.base_lctx {
            LctxPlan::Base
        } else if let Some(l) = under {
            LctxPlan::Under(l)
        } else if d.lctx.iter().all(|k| a.base_lctx.contains(k)) {
            let mut erased = Vec::new();
            for &k in a.base_lctx.iter() {
                if !d.lctx.contains(&k) {
                    if k & slean_meta_arena::LOCAL_FVAR != 0 {
                        return Err("a metavariable at another local context");
                    }
                    let Some(o) = chk.ctx.dec.fvar_objs.get(k as usize) else {
                        return Err("a metavariable at another local context");
                    };
                    erased.push(<lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone());
                }
            }
            LctxPlan::Subset(erased)
        } else if let Some(plan) = chk.ctx.mvar_lctxs.iter().find_map(|(src_codes, src_lctx)| {
            if !d.lctx.iter().all(|k| src_codes.contains(k)) {
                return None;
            }
            let mut erased = Vec::new();
            for &k in src_codes.iter() {
                if !d.lctx.contains(&k) {
                    if k & slean_meta_arena::LOCAL_FVAR != 0 {
                        return None;
                    }
                    let o = chk.ctx.dec.fvar_objs.get(k as usize)?;
                    erased.push(<lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone());
                }
            }
            Some(LctxPlan::SubsetOf(src_lctx.clone(), erased))
        }) {
            plan
        } else {
            return Err("a metavariable at another local context");
        };
        let TExprView::MVar(n) = chk.st.expr_view(d.term) else {
            return Err("a metavariable that is not one");
        };
        let ty = encode(chk, d.ty, &mut memo).ok_or("a type the encoding cannot express")?;
        let kind = match d.kind {
            slean_meta_arena::MVarKind::Natural => K::Natural,
            slean_meta_arena::MVarKind::Synthetic => K::Synthetic,
            slean_meta_arena::MVarKind::SyntheticOpaque => K::SyntheticOpaque,
        };
        let new_id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
        if let Some(da) = a.delayed(d.term) {
            let mut dfvars = Vec::with_capacity(da.fvars.len());
            for &fv in &da.fvars {
                dfvars.push(
                    encode(chk, fv, &mut memo)
                        .ok_or("a delayed assignment fvar the encoding cannot express")?,
                );
            }
            let TExprView::MVar(pn) = chk.st.expr_view(da.pending) else {
                return Err("a delayed assignment pending metavariable that is not one");
            };
            let pending_id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, pn));
            delayed_assigns.push((new_id.clone(), dfvars, pending_id));
        }
        mvars.push((new_id, ty, kind, d.num_scope_args, lctx_plan));
    }
    let mut lmvars = Vec::new();
    for d in a.created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            return Err("a universe metavariable that is not one");
        };
        lmvars.push(lean_types::lean::level::LevelMVarId::mk(
            chk.ctx.name_obj(&chk.st, n),
        ));
    }
    let mut assigned = Vec::new();
    // Once each, with its value now (a metavariable is on the trail again when its value was
    // replaced by its instantiation, `MCtx::compress`).
    let mut written: slean_meta_arena::FxHashSet<ExprId> = Default::default();
    for &m in a.engine_assigned() {
        if left_out.contains(&m) || !written.insert(m) {
            continue;
        }
        let (Some(v), TExprView::MVar(n)) = (a.value(m), chk.st.expr_view(m)) else {
            return Err("an assignment the trail lost");
        };
        let v = encode(chk, v, &mut memo).ok_or("a value the encoding cannot express")?;
        assigned.push((
            lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            v,
        ));
    }
    let mut lassigned = Vec::new();
    let mut lwritten: slean_meta_arena::FxHashSet<LevelId> = Default::default();
    for &l in a.engine_assigned_levels() {
        if !lwritten.insert(l) {
            continue;
        }
        let (Some(v), TLevelView::MVar(n)) = (a.level_value(l), chk.st.level_view(l)) else {
            return Err("a universe assignment the trail lost");
        };
        lassigned.push((
            lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            encode_level(chk, v),
        ));
    }
    let mut instance_typed = Vec::new();
    for m in a.engine_instance_typed() {
        let TExprView::MVar(n) = chk.st.expr_view(m) else {
            return Err("an instance-typed metavariable that is not one");
        };
        instance_typed.push(lean_types::lean::expr::MVarId::mk(
            chk.ctx.name_obj(&chk.st, n),
        ));
    }
    let postponed: Vec<_> = a
        .engine_postponed()
        .iter()
        .map(|p| {
            let mut enc = |e| encode(chk, e, &mut memo);
            let ctx = p.ctx.and_then(|(l, r)| Some((enc(l)?, enc(r)?)));
            (encode_level(chk, p.lhs), encode_level(chk, p.rhs), ctx)
        })
        .collect();
    Ok(WriteBack {
        mvars,
        lmvars,
        assigned,
        delayed_assigns,
        lassigned,
        instance_typed,
        postponed,
        ngen: a.ngen.idx,
    })
}

/// Lean's `KVMap` for an arena `MData` id (`nbe_bridge` `KvTable` slot, `_sleanKV` slot, or
/// explicit non-marker entries).
pub(super) fn encode_mdata(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: slean_term::MDataId,
) -> Option<lean_types::lean::data::kv_map::KVMap> {
    use lean_types::lean::data::kv_map::{
        DataValue as LDV, DataValueApi as _, KVMap as LKV, KVMapApi as _,
    };
    let kv = chk.st.mdata(m);
    // Loaded constants from `slean_kernel_lean::nbe_bridge` carry `[(ANONYMOUS, Nat(slot))]`
    // pointing into `nbe_bridge`'s `KvTable` (`LOCAL_KV` slots are never exposed here).
    if let [(n, slean_term::DataValue::Nat(slean_term::NatValue::Small(slot)))] = kv.0.as_slice()
        && *n == slean_term::NameId::ANONYMOUS
    {
        let o = slean_kernel_lean::nbe_bridge::meta_kv_obj(*slot)?;
        return Some(<LKV as Value>::cast_ref(&o).clone());
    }
    for &(n, ref dv) in &kv.0 {
        if let slean_term::DataValue::Nat(slean_term::NatValue::Small(slot)) = dv
            && chk.ctx.name_obj(&chk.st, n) == *N_SLEAN_KV.get()
        {
            let o = chk.ctx.dec.kv_objs.get(*slot as usize)?;
            return Some(<LKV as Value>::cast_ref(o).clone());
        }
    }
    // The kernel loader's marker of a loaded constant's metadata (`[(anonymous, slot)]`, which
    // only its own encoder maps back to the object) is no map of Lean's.
    if kv.0.iter().any(|&(n, _)| n == NameId::ANONYMOUS) {
        return None;
    }
    let mut entries = Vec::with_capacity(kv.0.len());
    for &(n, ref dv) in &kv.0 {
        // Never emit an internal marker map with an anonymous key as a literal `KVMap`.
        if n == slean_term::NameId::ANONYMOUS {
            return None;
        }
        let ldv = match dv {
            slean_term::DataValue::String(s) => {
                LDV::of_string(lean_obj::LString::new(chk.st.str(*s)))
            }
            slean_term::DataValue::Bool(b) => LDV::of_bool(*b),
            slean_term::DataValue::Name(nm) => LDV::of_name(chk.ctx.name_obj(&chk.st, *nm)),
            slean_term::DataValue::Nat(slean_term::NatValue::Small(v)) => {
                LDV::of_nat(lean_obj::Nat::from_u64(*v))
            }
            slean_term::DataValue::Nat(slean_term::NatValue::Big(id)) => {
                let limbs = chk.st.nat(*id).to_u64_digits();
                LDV::of_nat(lean_obj::Nat::from_limbs(&limbs))
            }
            slean_term::DataValue::Int { .. } | slean_term::DataValue::Syntax(_) => return None,
        };
        entries.push(lean_types::Prod::new(chk.ctx.name_obj(&chk.st, n), ldv));
    }
    Some(LKV::mk(lean_types::List::from_vec(entries)))
}

/// Whether `e` has one of the metavariables `ms`.
fn mentions_any(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ms: &FxHashSet<ExprId>,
) -> bool {
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_expr_mvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            TExprView::MVar(_) => {
                if ms.contains(&x) {
                    return true;
                }
            }
            TExprView::App(f, b) => {
                todo.push(f);
                todo.push(b);
            }
            TExprView::Pi(_, d, b, _) | TExprView::Lam(_, d, b, _) => {
                todo.push(d);
                todo.push(b);
            }
            TExprView::Let(_, t, v, b, _) => {
                todo.push(t);
                todo.push(v);
                todo.push(b);
            }
            TExprView::MData(_, b) | TExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    false
}

/// Lean's term for `e`: the object it was decoded from when it was ([`Dec::rev`]), else built
/// from its parts (a free variable of the question's by its object, a metavariable by its
/// name). `None`: a variable of the checker's, or metadata the decoder did not keep whole.
fn encode(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    use lean_types::lean::expr::{
        BinderInfo as LBI, ExprApi as _, Literal, LiteralApi as _, MVarIdApi as _,
    };
    if let Some(o) = chk.ctx.dec.original(e) {
        return Some(o);
    }
    if let Some(x) = memo.get(&e) {
        return Some(x.clone());
    }
    let closed = {
        let x = chk.st.expr(e);
        !x.has_fvar() && !x.has_mvar()
    };
    if closed && let Some(x) = chk.ctx.imported.borrow().encoded.get(&e) {
        return Some(x.clone());
    }
    let bi = |b: TBinderInfo| match b {
        TBinderInfo::Default => LBI::Default,
        TBinderInfo::Implicit => LBI::Implicit,
        TBinderInfo::StrictImplicit => LBI::StrictImplicit,
        TBinderInfo::InstImplicit => LBI::InstImplicit,
    };
    let name = |n: NameId| chk.ctx.name_obj(&chk.st, n);
    let r = match chk.st.expr_view(e) {
        TExprView::BVar(i) => Expr::bvar(lean_obj::Nat::small(i as usize)),
        TExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => {
            let o = chk.ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize)?;
            Expr::fvar(<lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone())
        }
        TExprView::FVar(FVarId(i)) => {
            let locals = chk.ctx.native_locals.borrow();
            match locals.get(&i) {
                Some(o) => {
                    Expr::fvar(<lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone())
                }
                None => {
                    // A binder the engine opened under the name Meta's `mkFreshFVarId` gives it
                    // (noted in `fvar_ngen`): a term that outlives it (an assignment
                    // `elimMVarDeps` made) names it as Meta's state does.
                    use slean_meta_arena::ArenaCtx as _;
                    let idx = *chk.ctx.mctx().fvar_ngen.get(&i)?;
                    let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
                    Expr::fvar(lean_types::lean::expr::FVarId::mk(Name::num(
                        prefix,
                        lean_obj::Nat::from_u64(idx),
                    )))
                }
            }
        }
        TExprView::MData(m, b) => Expr::mdata(encode_mdata(chk, m)?, encode(chk, b, memo)?),
        TExprView::MVar(n) => Expr::mvar(lean_types::lean::expr::MVarId::mk(name(n))),
        TExprView::Sort(l) => Expr::sort(encode_level(chk, l)),
        TExprView::Const(c, ls) => {
            let us: Vec<lean_types::lean::level::Level> = chk
                .st
                .levels(ls)
                .iter()
                .map(|&l| encode_level(chk, l))
                .collect();
            Expr::r#const(name(c), lean_types::List::from_vec(us))
        }
        TExprView::App(f, a) => Expr::app(encode(chk, f, memo)?, encode(chk, a, memo)?),
        TExprView::Lam(n, d, b, i) => {
            Expr::lam(name(n), encode(chk, d, memo)?, encode(chk, b, memo)?, bi(i))
        }
        TExprView::Pi(n, d, b, i) => {
            Expr::forall_e(name(n), encode(chk, d, memo)?, encode(chk, b, memo)?, bi(i))
        }
        TExprView::Let(n, t, v, b, nondep) => Expr::let_e(
            name(n),
            encode(chk, t, memo)?,
            encode(chk, v, memo)?,
            encode(chk, b, memo)?,
            nondep,
        ),
        TExprView::NatSmall(v) => Expr::lit(Literal::nat_val(lean_obj::Nat::from_u64(v))),
        TExprView::NatBig(n) => {
            let limbs = chk.st.nat(n).to_u64_digits();
            Expr::lit(Literal::nat_val(lean_obj::Nat::from_limbs(&limbs)))
        }
        TExprView::Str(s) => Expr::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(s)))),
        TExprView::Proj(n, i, x) => Expr::proj(name(n), proj_index(chk, i)?, encode(chk, x, memo)?),
    };
    memo.insert(e, r.clone());
    if closed {
        chk.ctx.imported.borrow_mut().encoded.insert(e, r.clone());
    }
    Some(r)
}

/// Lean's universe for `l` (a metavariable by its name).
fn encode_level(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    l: LevelId,
) -> lean_types::lean::level::Level {
    use lean_types::lean::level::{Level, LevelApi as _};
    match chk.st.level_view(l) {
        TLevelView::Zero => Level::zero(),
        TLevelView::Succ(a) => Level::succ(encode_level(chk, a)),
        TLevelView::Max(a, b) => Level::max(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::IMax(a, b) => Level::imax(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::Param(n) => Level::param(chk.ctx.name_obj(&chk.st, n)),
        TLevelView::MVar(n) => Level::mvar(lean_types::lean::level::LevelMVarId::mk(
            chk.ctx.name_obj(&chk.st, n),
        )),
    }
}

/// Meta's name generator (`Core.State.ngen`): its prefix and next index.
fn current_ngen(m: &MetaM<'_>) -> (Name, u64) {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    m.inner().with_state(|s| {
        let g = s.as_obj().ctor().expect("Core.State").field(2).clone();
        let g = NameGenerator::from_obj(g);
        (
            g.name_prefix().clone(),
            g.idx().to_u64().unwrap_or(u64::MAX),
        )
    })
}

/// The Meta context of the question `m` is at (its configuration, options and environment).
/// What the engine reads of Meta's options: `maxSynthPendingDepth`, the option flags,
/// `smartUnfolding`, `backward.reducibleClassField`.
#[derive(Clone, Copy)]
struct OptionValues {
    max_synth_pending_depth: u32,
    flags: slean_meta_arena::Flags,
    smart_unfolding: bool,
    reducible_class_field: bool,
    exponent_threshold: u64,
}

/// [`OptionValues`] of `opts`, read again only when the options object changes.
fn option_values_of(opts: &lean_types::lean::data::options::Options) -> OptionValues {
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static LAST: RefCell<Option<(Obj, OptionValues)>> = const { RefCell::new(None) };
    }
    LAST.with_fresh(|l| {
        if let Some((o, v)) = &*l.borrow()
            && o.addr() == opts.as_obj().addr()
        {
            return *v;
        }
        let b = crate::core::rt::imports::option_flags_of_options(opts);
        let (name, def) = crate::meta::imports::max_synth_pending_depth_option();
        let v = OptionValues {
            max_synth_pending_depth: crate::core::rt::options::get_nat(opts, &name, def) as u32,
            flags: slean_meta_arena::Flags {
                respect_transparency: b & 0x001 != 0,
                respect_transparency_types: b & 0x002 != 0,
                respect_transparency_instance_search_types: b & 0x004 != 0,
                implicit_bump: b & 0x008 != 0,
                reducible_class_field: b & 0x010 != 0,
                lazy_proj_delta: b & 0x020 != 0,
                lazy_whnf_core: b & 0x040 != 0,
                throw_on_stuck_after_app: b & 0x100 != 0,
            },
            smart_unfolding: crate::data::data::options::get_bool(
                opts,
                N_SMART_UNFOLDING.get(),
                true,
            ),
            reducible_class_field: crate::data::data::options::get_bool(
                opts,
                N_REDUCIBLE_CLASS_FIELD.get(),
                true,
            ),
            exponent_threshold: crate::core::rt::options::get_nat(
                opts,
                N_EXPONENT_THRESHOLD.get(),
                256,
            ) as u64,
        };
        *l.borrow_mut() = Some((opts.as_obj().clone(), v));
        v
    })
}

/// What the engine reads of Meta's `Config` (the context's own fields aside), read again only
/// when the configuration object changes.
#[derive(Clone, Copy)]
struct ConfigValues {
    acfg: slean_meta_arena::Config,
    transparency: crate::meta::basic::TransparencyMode,
    proj: ProjMode,
}

/// [`ConfigValues`] of Meta's current configuration.
fn config_values(m: &MetaM<'_>) -> ConfigValues {
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::meta::basic::ProjReductionKind as PK;
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static LAST: RefCell<Option<(Obj, ConfigValues)>> = const { RefCell::new(None) };
    }
    let cfg = m.context().keyed_config().config();
    LAST.with_fresh(|l| {
        if let Some((o, v)) = &*l.borrow()
            && o.addr() == cfg.as_obj().addr()
        {
            return *v;
        }
        let proj = cfg.proj();
        let v = ConfigValues {
            acfg: arena_config_fields(&cfg),
            transparency: cfg.transparency(),
            proj: match proj {
                PK::No => ProjMode::No,
                PK::Yes => ProjMode::WhnfCore,
                PK::YesWithDeltaI => ProjMode::AtMostInstances,
                _ => ProjMode::Whnf,
            },
        };
        *l.borrow_mut() = Some((cfg.as_obj().clone(), v));
        v
    })
}

/// Meta's configuration `cfg` as the engine's, the context's own fields taken from `base`
/// (`withConfigWithKey` replaces the configuration, not the context).
pub(crate) fn arena_config(
    cfg: &lean_types::lean::meta::basic::Config,
    base: slean_meta_arena::Config,
) -> slean_meta_arena::Config {
    slean_meta_arena::Config {
        in_type_class_resolution: base.in_type_class_resolution,
        univ_approx: base.univ_approx,
        synth_pending_depth: base.synth_pending_depth,
        max_synth_pending_depth: base.max_synth_pending_depth,
        ..arena_config_fields(cfg)
    }
}

/// The engine's configuration for Meta's `cfg`, the context's fields at their zero.
fn arena_config_fields(cfg: &lean_types::lean::meta::basic::Config) -> slean_meta_arena::Config {
    use lean_types::lean::meta::basic::ProjReductionKind as PK;
    let proj = cfg.proj();
    slean_meta_arena::Config {
        transparency: to_arena_transparency(cfg.transparency()),
        beta: cfg.beta(),
        iota: cfg.iota(),
        zeta: cfg.zeta(),
        zeta_have: cfg.zeta_have(),
        zeta_delta: cfg.zeta_delta(),
        zeta_unused: cfg.zeta_unused(),
        proj: match proj {
            PK::No => slean_meta_arena::ProjMode::No,
            PK::Yes => slean_meta_arena::ProjMode::Yes,
            PK::YesWithDeltaI => slean_meta_arena::ProjMode::YesWithDeltaI,
            _ => slean_meta_arena::ProjMode::YesWithDelta,
        },
        eta_struct: cfg.eta_struct() as u8,
        proof_irrelevance: cfg.proof_irrelevance(),
        assign_synthetic_opaque: cfg.assign_synthetic_opaque(),
        can_unfold_at_matcher: cfg.can_unfold_predicate_config(),
        fo_approx: cfg.fo_approx(),
        ctx_approx: cfg.ctx_approx(),
        const_approx: cfg.const_approx(),
        quasi_pattern_approx: cfg.quasi_pattern_approx(),
        is_def_eq_stuck_ex: cfg.is_def_eq_stuck_ex(),
        unification_hints: cfg.unification_hints(),
        offset_cnstrs: cfg.offset_cnstrs(),
        config_univ_approx: cfg.univ_approx(),
        // The context's own fields ([`new_meta_ctx`]).
        in_type_class_resolution: false,
        univ_approx: false,
        synth_pending_depth: 0,
        max_synth_pending_depth: 0,
    }
}

fn new_meta_ctx<'a>(
    m: &MetaM<'_>,
    dec: &'a mut Dec,
    arena: &'a mut slean_meta_arena::MCtx,
) -> MetaCtx<'a> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ov = option_values_of(&m.inner().options());
    let cv = config_values(m);
    let mut acfg = cv.acfg;
    acfg.in_type_class_resolution = m.context().in_type_class_resolution();
    acfg.univ_approx = m.context().univ_approx();
    acfg.synth_pending_depth = m
        .context()
        .synth_pending_depth()
        .to_u64()
        .unwrap_or(u64::MAX)
        .min(u32::MAX as u64) as u32;
    acfg.max_synth_pending_depth = ov.max_synth_pending_depth;
    let heartbeat_limit = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let cold = m.inner().ctx().to_cold();
        let max = cold.max_heartbeats().to_u64().unwrap_or(u64::MAX);
        (max != 0).then(|| {
            cold.init_heartbeats()
                .to_u64()
                .unwrap_or(u64::MAX)
                .saturating_add(max)
        })
    };
    let cancel_tk = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.inner().ctx().to_cold().cancel_tk_q().get().cloned()
    };
    MetaCtx {
        dec,
        heartbeat_limit,
        cancel_tk,
        steps_unchecked: std::cell::Cell::new(0),
        matcher_fvars: Vec::new(),
        zeta: acfg.zeta,
        zeta_delta: acfg.zeta_delta,
        lookup: std::rc::Rc::new(RefCell::new(crate::env::environment::set_recording_deps(
            m.with_env_ref(|e| e.clone()),
            false,
        ))),
        env: m.with_env_ref(|e| e.clone()),
        transparency: cv.transparency,
        arena,
        mvar_ids: Vec::new(),
        mvar_lctxs: Vec::new(),
        acfg,
        aflags: ov.flags,
        hints: None,
        hint_tree: None,
        proj: cv.proj,
        beta: acfg.beta,
        iota: acfg.iota,
        eta_struct: acfg.eta_struct,
        smart_unfolding: ov.smart_unfolding,
        lctx: m.lctx().clone(),
        reducible_class_field: ov.reducible_class_field,
        exponent_threshold: ov.exponent_threshold,
        lval_scope: None,
        native_locals: Default::default(),
        native_scopes: Default::default(),
        options: m.inner().options().as_obj().clone(),
        names: RefCell::new(FxHashMap::default()),
        unfold: RefCell::new(FxHashMap::default()),
        session_kept: false,
        matchers: RefCell::new(FxHashMap::default()),
        classes: RefCell::new(FxHashMap::default()),
        facts: RefCell::new(FxHashMap::default()),
        sunfold_values: RefCell::new(FxHashMap::default()),
        name_ids: RefCell::new(FxHashMap::default()),
        recorded_reads: std::cell::Cell::new(0),
        imported: RefCell::new(ImportedMemo::default()),
        zeta_delta_set: m.context().zeta_delta_set().clone(),
        zeta_fvars: RefCell::new(FxHashMap::default()),
        mvar_lets: Cell::new(false),
        session_locals: RefCell::new(FxHashMap::default()),
        simp_trees: RefCell::new(FxHashMap::default()),
        cache_sets: Vec::new(),
        spare_caches: Vec::new(),
        synth: None,
        outside_local_insts: Vec::new(),
        synth_seed: None,
        simp: None,
        ignore_transparency: false,
        meta_tiers: None,
        unfold_axioms: RefCell::new(Vec::new()),
        defeq_trace: None,
        synth_tracing: false,
        diag_on: m.inner().is_diagnostics_enabled(),
        diag_instances: RefCell::new(Vec::new()),
        track_zeta_delta: m.context().track_zeta_delta(),
        cache_infer_type: m.context().cache_infer_type(),
        thrown: None,
        custom_can_unfold: m
            .context()
            .custom_can_unfold_predicate_q()
            .get()
            .cloned()
            .map(|pred| CustomCanUnfold {
                pred: lean_obj::closure::Closure::from_obj(pred),
                base_cfg: m.config_ref().clone(),
                core_ctx: m.inner().ctx().clone(),
                core_ref: lean_obj::monad::LeanRef::alloc(m.inner().get_state()),
                error: RefCell::new(None),
            }),
        defeq_stop: Cell::new(None),
        exponent_warnings: RefCell::new(Vec::new()),
        max_rec_depth: {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let max = m
                .inner()
                .ctx()
                .to_cold()
                .max_rec_depth()
                .to_u64()
                .unwrap_or(512);
            // `maxRecDepth` itself (0: no limit): the engine's stack budget bounds it as the
            // thread's stack bounds Lean (`slean_meta_arena::checker::stack_budget`).
            if max == 0 {
                u32::MAX
            } else {
                max.max(512).min(u64::from(u32::MAX)) as u32
            }
        },
        whnf_rec_budget: {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let c = m.inner().ctx();
            let max = c.to_cold().max_rec_depth().to_u64().unwrap_or(512) as u32;
            if max == 0 {
                u32::MAX
            } else {
                let curr = c.curr_rec_depth().to_u64().unwrap_or(0) as u32;
                max.saturating_sub(curr)
            }
        },
        synth_memo: None,
    }
}

/// Asks the native engine `want` about `input`, metavariables read from `mctx` (the context before
/// the call) when given: its answer, none when its input is not one the arena decodes or (a
/// `check`) under a custom `canUnfold?` predicate.
fn shadow_at(
    m: &MetaM<'_>,
    class: Class,
    input: &Expr,
    want: Want<'_>,
    mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    ngen: Option<(Name, u64)>,
) -> Option<Promotion> {
    use lean_types::lean::meta::basic::ContextApi as _;
    // A custom `canUnfold?` predicate is a Lean closure in `MetaM`: the checker cannot ask it.
    let custom = m.context().custom_can_unfold_predicate_q().get().is_some();
    // A question is counted and reported only when asked (`defeq-native-stats`): a native run
    // writes nothing of its own on standard error.
    let quiet = !native_stats_on();
    // Meta's `check` answers under a custom predicate.
    if custom && matches!(want, Want::Check(_)) {
        return None;
    }
    let kenv = m.inner().with_state(|s| {
        // `Environment.base.private`: the kernel environment of everything this branch added.
        let base = s
            .env()
            .as_obj()
            .ctor()
            .expect("an environment")
            .field(0)
            .clone();
        base.ctor().expect("a visibility map").field(0).clone()
    });
    let kenv = slean_kernel_lean::environment::Environment::from_obj(kenv);
    let lctx = m.lctx().clone();
    // Local instances are collected lazily inside `synth_pending_outside` for `Want::Native`
    // (avoiding O(|local_insts|) transitive FVar/MVar collection on the >99% of `isDefEq` calls
    // that never run `synthPending`); `Want::Rewrite` collects them up front.
    let local_insts: Vec<Expr> = if matches!(want, Want::Rewrite(..) | Want::KAbstract(..)) {
        use lean_types::lean::metavar_context::LocalInstanceApi as _;
        m.local_instances()
            .iter()
            .map(|li| li.fvar().clone())
            .collect()
    } else {
        Vec::new()
    };
    let mctx = mctx.unwrap_or_else(|| m.mctx());
    meta_tiers::MetaTiers::drop_kept();
    // A metavariable the engine assigns by `synthPending` is resolved natively in its context.
    // Closed, mvar-free `whnf` / `whnfCore` calls (no `MVar`, no `FVar`, no custom `canUnfold?`)
    // skip `Box<SynthSeed>` + `LeanTiers` + `synth_options`.
    let mvar_free_whnf = matches!(want, Want::NativeTerm(..))
        && !custom
        && !input.has_expr_mvar()
        && !input.has_level_mvar()
        && !input.has_fvar();
    let mut too_big = false;
    let mut was_kept = false;
    let mut session_kept = false;
    // The arena's own costs: entering it (until the question starts) and leaving it (timed
    // only when counted).
    let timed = !quiet;
    let t_enter = timed.then(std::time::Instant::now);
    let mut enter_ns = 0;
    // What the question's resolutions leave in Meta's resolution cache.
    let mut lean_out: Option<Box<synth_shadow::LeanTiers>> = None;
    let mut meta_out: Option<Box<meta_tiers::MetaTiers>> = None;
    let mut t_exit = None;
    // The arena and the decoder's records, kept between questions on one store, used in place
    // (a question never starts another on its thread: one that would is skipped).
    let outcome = {
        let mut persist = take_persist(&lctx);
        let Persist {
            arena,
            dec,
            session,
            imported,
            spare,
            kept: kept_caches,
            synth_memo,
            meta_locals,
            spare_mctx,
        } = &mut *persist;
        let mut ctx = new_meta_ctx(m, dec, spare_mctx);
        // Meta's `inferType` takes its telescopes' names on a miss of its own cache: an inference
        // question follows that cache, and files what Meta would have (spec 027 FR41). Under
        // `diagnostics`, every question follows Meta's `whnf` cache, whose hits count no
        // unfolding (spec 027 FR43).
        let diag = m.inner().is_diagnostics_enabled();
        if class.infer_family() || diag {
            ctx.meta_tiers = Some(meta_tiers::MetaTiers::of(m, class.infer_family(), diag));
        }
        if matches!(
            want,
            Want::Native(_) | Want::Rewrite(..) | Want::KAbstract(..)
        ) {
            let (synth_tr, defeq_tr) = synth_shadow::arena_trace_flags(m);
            if synth_tr || defeq_tr {
                ctx.defeq_trace = Some(Vec::new());
                ctx.synth_tracing = synth_tr;
            }
        }
        {
            // The engine's cache keys are Meta's only if its configuration is Meta's.
            use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
            use slean_meta_arena::ArenaCtx as _;
            let native = ctx.config().lean_key();
            let lean = m.context().keyed_config().key();
            if native != lean && !quiet {
                with_stats(|s| {
                    let s = &mut s[class as usize];
                    if s.key_mismatch == 0 {
                        eprintln!(
                            "{}-shadow: configuration key native {native:#x} Lean {lean:#x}",
                            s.class
                        );
                    }
                    s.key_mismatch += 1;
                });
            }
        }
        if !mvar_free_whnf {
            ctx.synth_seed = Some(Box::new(synth_shadow::SynthSeed {
                mctx: mctx.clone(),
                opts: synth_shadow::synth_options(&m.inner().options()),
                // Native `isDefEq` and `rewrite` metavariables live at the question's local context,
                // with its local instances (spec 027 FR20, FR21).
                base_local_instances: Some(m.local_instances().clone()),
                lean: None,
                lazy_lean: Some(synth_shadow::LazyLeanTiers::of(m)),
                nested_telescope: Default::default(),
                id: synth_shadow::SynthSeed::next_id(),
            }));
        }
        let fallback = ctx.constants();
        let _locals_guard = guard_persist_locals(meta_locals);
        let out = slean_kernel_lean::nbe_bridge::with_persistent_meta_checker(
            &kenv,
            &fallback,
            arena,
            ctx,
            |chk, kept| {
                enter_ns = t_enter.map_or(0, |t| t.elapsed().as_nanos() as u64);
                // `SLEAN_DEBUG=drop-native-caches`: every question starts on a fresh overlay, as
                // one does after another thread's kernel check thawed the store (spec 027 FR43's
                // test).
                let kept = kept && !drop_native_caches();
                was_kept = kept;
                if !kept {
                    chk.ctx.dec.reset(lctx.clone());
                    *session = None;
                    *imported = ImportedMemo::default();
                    *kept_caches = None;
                    *synth_memo = None;
                }
                chk.ctx.synth_memo = synth_memo.take();
                *chk.ctx.imported.borrow_mut() = std::mem::take(imported);
                chk.ctx.spare_caches = std::mem::take(spare);
                take_kept_caches(
                    chk,
                    if kept && chk.ctx.custom_can_unfold.is_none() {
                        kept_caches.take()
                    } else {
                        None
                    },
                );
                let out = shadow_question(
                    chk,
                    session,
                    class,
                    input,
                    want,
                    (&lctx, &local_insts),
                    &mctx,
                    ngen,
                    timed,
                );
                *session = Some(GlueSession::take(chk));
                lean_out = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.take());
                meta_out = chk.ctx.meta_tiers.take();
                *synth_memo = chk.ctx.synth_memo.take();
                *imported = std::mem::take(&mut *chk.ctx.imported.borrow_mut());
                session_kept = chk.ctx.session_kept;
                if chk.ctx.custom_can_unfold.is_none() {
                    *kept_caches = Some(keep_caches(chk));
                }
                *spare = std::mem::take(&mut chk.ctx.spare_caches);
                too_big = chk.st.num_local_exprs() > ARENA_EXPRS_MAX
                    || chk.ctx.dec.roots.len() > ARENA_ROOTS_MAX;
                t_exit = timed.then(std::time::Instant::now);
                out
            },
        );
        drop(_locals_guard);
        if !too_big {
            put_persist(persist);
        }
        out
    };
    // The native answer stands for Meta's (or its search ends stuck, keeping what it cached): the
    // entries its resolutions' nested queries made go to Meta's cache, as Meta's own would.
    if let Some(l) = lean_out
        && !l.is_empty_output()
        && matches!(
            &outcome,
            Outcome::Native {
                promotion: Promotion::Answer(..)
                    | Promotion::Stuck
                    | Promotion::Rewritten(_)
                    | Promotion::Term(_),
                ..
            }
        )
    {
        l.keep();
    }
    // So do the entries its inferences leave in Meta's own caches.
    if let Some(t) = meta_out
        && matches!(
            &outcome,
            Outcome::Native {
                promotion: Promotion::Answer(..)
                    | Promotion::Stuck
                    | Promotion::Rewritten(_)
                    | Promotion::Term(_)
                    | Promotion::InferFailed(_)
                    | Promotion::Truth(..),
                ..
            }
        )
    {
        t.keep();
    }
    let exit_ns = t_exit.map_or(0, |t| t.elapsed().as_nanos() as u64);
    let promotion = match outcome {
        // Questions are counted only when asked (`SLEAN_DEBUG=defeq-native-stats`).
        Outcome::Native { promotion, .. } if quiet => return Some(promotion),
        Outcome::Skipped if quiet => return None,
        Outcome::Native {
            decode_ns,
            native_ns,
            promotion,
        } => {
            let kind = match &promotion {
                Promotion::Answer(..)
                | Promotion::Rewritten(_)
                | Promotion::Term(_)
                | Promotion::Abstracted(_)
                | Promotion::InferFailed(_)
                | Promotion::Truth(..) => 0,
                Promotion::Stuck => 1,
                Promotion::Fallback(why) => {
                    with_stats(|all| {
                        *all[class as usize]
                            .fallbacks
                            .get_or_insert_with(FxHashMap::default)
                            .entry(why.clone())
                            .or_insert(0) += 1;
                    });
                    2
                }
            };
            with_stats(|all| {
                let s = &mut all[class as usize];
                s.promoted[kind] += 1;
                s.decode_ns += decode_ns;
                s.native_ns += native_ns;
            });
            Some(promotion)
        }
        Outcome::Skipped => None,
    };
    record_question(class, promotion.is_none(), was_kept);
    with_stats(|all| {
        let s = &mut all[class as usize];
        s.enter_ns += enter_ns;
        s.exit_ns += exit_ns;
        s.sessions_kept += session_kept as u64;
    });
    promotion
}

/// The key of the checker's caches in the context's reduction settings: what its reductions
/// depend on ([`slean_meta_arena::Config::reduction_key`]).
fn cache_key(ctx: &MetaCtx) -> u32 {
    use slean_meta_arena::ArenaCtx as _;
    ctx.config().reduction_key() | (ctx.env.is_exporting() as u32) << 25
}

/// The checker's caches for the settings keyed `from` parked, those for `to` taken out (empty
/// the first time): settings that reduce alike share theirs.
fn switch_caches(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, from: u32, to: u32) {
    if from == to {
        return;
    }
    // A few sets at most: a list, the sets exchanged in place.
    let mut sets = std::mem::take(&mut chk.ctx.cache_sets);
    match sets.iter().position(|(k, _)| *k == to) {
        Some(i) => {
            chk.swap_caches(&mut sets[i].1);
            sets[i].0 = from;
        }
        None => {
            let mut caches = chk.ctx.spare_caches.pop().unwrap_or_default();
            chk.swap_caches(&mut caches);
            sets.push((from, caches));
        }
    }
    chk.ctx.cache_sets = sets;
}

/// The most emptied cache sets kept for the next questions, and the largest room a kept one may
/// have (emptying it costs its room).
const SPARE_CACHES: usize = 4;
const SPARE_ROOM: usize = 1 << 16;

/// The question's starting caches: the last question's [`KeptCaches`] when the overlay, Meta's
/// environment and options are the same (the set for this question's settings in the checker,
/// the others parked), else emptied sets ([`MetaCtx::spare_caches`], whose room the earlier
/// questions grew). Inside [`rerun_with_diagnostics`], an environment whose kernel environments
/// read the same ([`same_kernel_reads`]) and options that differ only in `diagnostics` are the
/// same; elsewhere under `diagnostics` only Meta's caches outlive a question (spec 027 FR43).
fn take_kept_caches(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    kept: Option<KeptCaches>,
) {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let key = cache_key(&chk.ctx);
    let rerun = DIAGNOSTICS_RERUN.with(Cell::get);
    match kept {
        Some(k)
            if (rerun || !chk.ctx.diag_on)
                && k.reader == slean_record::reader()
                && (k.base.ptr_eq(chk.ctx.env.base().as_obj())
                    || rerun && same_kernel_reads(&k.base, &chk.ctx.env))
                && k.async_consts_map
                    .ptr_eq(chk.ctx.env.async_consts_map().as_obj())
                && k.local_realization_ctx_map
                    .ptr_eq(chk.ctx.env.local_realization_ctx_map().as_obj())
                && k.all_realizations
                    .ptr_eq(chk.ctx.env.all_realizations().as_obj())
                && (k.options.addr() == chk.ctx.options.addr()
                    || rerun && same_options_but_diagnostics(&k.options, &chk.ctx.options)) =>
        {
            chk.repeats_run = rerun;
            for (k2, mut c) in k.sets {
                if chk.ctx.diag_on {
                    c.retain_closed_whnf(&chk.st);
                }
                if k2 == key {
                    chk.swap_caches(&mut c);
                } else {
                    chk.ctx.cache_sets.push((k2, c));
                }
            }
        }
        k => {
            for (_, mut c) in k.into_iter().flat_map(|k| k.sets) {
                if chk.ctx.spare_caches.len() < SPARE_CACHES && c.room() <= SPARE_ROOM {
                    c.clear();
                    chk.ctx.spare_caches.push(c);
                }
            }
            if let Some(mut c) = chk.ctx.spare_caches.pop() {
                chk.swap_caches(&mut c);
            }
        }
    }
}

/// The question's cache sets, their facts about closed terms kept for the next questions
/// ([`KeptCaches`]); a set past [`KEPT_ROOM`] is dropped.
fn keep_caches(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> KeptCaches {
    let key = cache_key(&chk.ctx);
    let mut current = chk.ctx.spare_caches.pop().unwrap_or_default();
    chk.swap_caches(&mut current);
    let mut sets = vec![(key, current)];
    sets.extend(std::mem::take(&mut chk.ctx.cache_sets));
    sets.retain_mut(|(_, c)| {
        if c.room() > KEPT_ROOM {
            return false;
        }
        c.retain_closed(&chk.st);
        true
    });
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    KeptCaches {
        reader: slean_record::reader(),
        base: chk.ctx.env.base().as_obj().clone(),
        async_consts_map: chk.ctx.env.async_consts_map().as_obj().clone(),
        local_realization_ctx_map: chk.ctx.env.local_realization_ctx_map().as_obj().clone(),
        all_realizations: chk.ctx.env.all_realizations().as_obj().clone(),
        options: chk.ctx.options.clone(),
        sets,
    }
}

/// What the checker and the context loaded in one question that the next one may keep while the
/// arena and Meta's environment stay the same: the constants the loader decoded, the names of
/// the checker's constants. Reduction caches are not kept ([`slean_meta_arena::Session`]).
struct GlueSession {
    kernel: slean_meta_arena::Session,
    names: FxHashMap<NameId, Name>,
    matchers: FxHashMap<(NameId, slean_term::LevelsId, bool), (ExprId, ExprId)>,
    classes: FxHashMap<NameId, bool>,
    unfold: FxHashMap<(u8, bool, NameId), UnfoldCached>,
    facts: FxHashMap<NameId, std::rc::Rc<ConstFacts>>,
    sunfold_values: FxHashMap<(NameId, slean_term::LevelsId), ExprId>,
    locals: FxHashMap<NameId, Obj>,
    name_ids: FxHashMap<usize, (Obj, NameId)>,
    simp_trees: FxHashMap<usize, (Obj, simp_native::TreeMemo)>,
    env: Obj,
    base: Obj,
    async_consts_map: Obj,
    local_realization_ctx_map: Obj,
    all_realizations: Obj,
    is_exporting: bool,
    /// Whose reads it was loaded with ([`slean_record::reader`]).
    reader: u64,
}

impl GlueSession {
    /// The question's session, taken from the checker and the context.
    fn take(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> GlueSession {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        GlueSession {
            kernel: chk.take_session(),
            names: std::mem::take(&mut *chk.ctx.names.borrow_mut()),
            matchers: std::mem::take(&mut *chk.ctx.matchers.borrow_mut()),
            classes: std::mem::take(&mut *chk.ctx.classes.borrow_mut()),
            unfold: std::mem::take(&mut *chk.ctx.unfold.borrow_mut()),
            facts: std::mem::take(&mut *chk.ctx.facts.borrow_mut()),
            sunfold_values: std::mem::take(&mut *chk.ctx.sunfold_values.borrow_mut()),
            locals: std::mem::take(&mut *chk.ctx.session_locals.borrow_mut()),
            name_ids: std::mem::take(&mut *chk.ctx.name_ids.borrow_mut()),
            simp_trees: std::mem::take(&mut *chk.ctx.simp_trees.borrow_mut()),
            env: chk.ctx.env.as_obj().clone(),
            base: chk.ctx.env.base().as_obj().clone(),
            async_consts_map: chk.ctx.env.async_consts_map().as_obj().clone(),
            local_realization_ctx_map: chk.ctx.env.local_realization_ctx_map().as_obj().clone(),
            all_realizations: chk.ctx.env.all_realizations().as_obj().clone(),
            is_exporting: chk.ctx.env.is_exporting(),
            reader: slean_record::reader(),
        }
    }

    /// Continues the session on the question's checker.
    fn put(self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
        chk.put_session(self.kernel);
        *chk.ctx.names.borrow_mut() = self.names;
        *chk.ctx.matchers.borrow_mut() = self.matchers;
        *chk.ctx.classes.borrow_mut() = self.classes;
        *chk.ctx.unfold.borrow_mut() = self.unfold;
        *chk.ctx.facts.borrow_mut() = self.facts;
        *chk.ctx.sunfold_values.borrow_mut() = self.sunfold_values;
        *chk.ctx.session_locals.borrow_mut() = self.locals;
        *chk.ctx.name_ids.borrow_mut() = self.name_ids;
        *chk.ctx.simp_trees.borrow_mut() = self.simp_trees;
    }
}

/// `k` run where `realizeValue` runs its action, for a constant of realization context `rc`
/// (`local`: this file's): with a fresh `Meta.Context` (Lean's default configuration and no custom
/// `canUnfold?` predicate) on the context's environment and options. What the question decoded and
/// found in its own is put aside; what `k` does is kept for the next one's.
fn in_realization<'c, T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'c>>,
    rc: &lean_types::lean::environment::RealizationContext,
    local: bool,
    k: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'c>>) -> T,
) -> T {
    use lean_types::lean::environment::RealizationContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let opts = option_values_of(rc.opts());
    let env = crate::env::environment::realization_env(&chk.ctx.env, rc);
    let lookup = chk.ctx.lookup.replace(env.clone());
    let session = GlueSession::take(chk);
    let mut caches = Box::<slean_meta_arena::Caches>::default();
    chk.swap_caches(&mut caches);
    let config = chk.ctx.config();
    let zeta_track = chk.zeta_track.take();
    let beats = slean_leanobj::abi::heartbeats();
    let hidden = chk.ctx.unfold_axioms.borrow().len();
    macro_rules! aside {
        ($($field:ident = $value:expr,)*) => {{
            $(let $field = std::mem::replace(&mut chk.ctx.$field, $value);)*
            chk.ctx.set_config(slean_meta_arena::Config {
                in_type_class_resolution: false,
                univ_approx: false,
                synth_pending_depth: 0,
                max_synth_pending_depth: opts.max_synth_pending_depth,
                ..config.with_meta_defaults()
            });
            let locals = slean_kernel_lean::nbe_bridge::swap_meta_locals(Vec::new());
            let kept = chk.ctx.imported.borrow_mut().realizations[local as usize].take();
            let (mut prev, caches_kept) = kept.unzip();
            let kept = continue_session(chk, &mut prev);
            take_kept_caches(chk, caches_kept.filter(|_| kept));
            let r = k(chk);
            let mut own = GlueSession::take(chk);
            let loaded = slean_kernel_lean::nbe_bridge::swap_meta_locals(locals);
            own.locals.extend(loaded);
            let kept = (own, keep_caches(chk));
            chk.ctx.imported.borrow_mut().realizations[local as usize] = Some(kept);
            $(chk.ctx.$field = $field;)*
            r
        }};
    }
    let r = aside! {
        options = rc.opts().as_obj().clone(),
        aflags = opts.flags,
        smart_unfolding = opts.smart_unfolding,
        reducible_class_field = opts.reducible_class_field,
        exponent_threshold = opts.exponent_threshold,
        custom_can_unfold = None,
        hints = Some(crate::meta::unification_hint::recorded_hints_tree(&env)),
        hint_tree = None,
        meta_tiers = None,
        defeq_trace = None,
        synth_tracing = false,
        diag_on = false,
        track_zeta_delta = false,
        cache_infer_type = true,
        heartbeat_limit = None,
        recorded_reads = Cell::new(0),
        cache_sets = Vec::new(),
        env = env,
    };
    chk.ctx.set_config(config);
    chk.ctx.unfold_axioms.borrow_mut().truncate(hidden);
    slean_leanobj::abi::set_heartbeats(beats);
    chk.zeta_track = zeta_track;
    chk.swap_caches(&mut caches);
    chk.ctx.spare_caches.push(caches);
    session.put(chk);
    chk.ctx.lookup.replace(lookup);
    r
}

/// Continues the previous question's session on `chk` (`false`: none, not in this environment, or
/// another command's, whose reads the current one's recording does not have: spec 031 FR88).
/// In another environment, what it decoded holds while each of this file's constants it loaded is
/// the same object there (a constant declared again, as after backtracking, is another): the
/// decoded constants, values and facts about them carry over, attributes (reducibility, classes)
/// are asked again.
fn continue_session(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    session: &mut Option<GlueSession>,
) -> bool {
    let Some(mut prev) = session.take() else {
        slean_kernel_lean::nbe_bridge::take_meta_locals();
        return false;
    };
    prev.locals
        .extend(slean_kernel_lean::nbe_bridge::take_meta_locals());
    if prev.reader != slean_record::reader() {
        return false;
    }
    if !prev.env.ptr_eq(chk.ctx.env.as_obj()) {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        // `Environment.setExporting` changes `find` / `can_unfold` visibility for both local and
        // imported `module` constants (`base.public` vs `base.private`): never reuse `prev.kernel`
        // across an exporting flip.
        let cur_exp = chk.ctx.env.is_exporting();
        if prev.is_exporting != cur_exp {
            return false;
        }
        let cur_base = chk.ctx.env.base().as_obj();
        let cur_ac = chk.ctx.env.async_consts_map().as_obj();
        let cur_lrc = chk.ctx.env.local_realization_ctx_map().as_obj();
        let cur_ar = chk.ctx.env.all_realizations().as_obj();
        if prev.base.ptr_eq(cur_base)
            && prev.async_consts_map.ptr_eq(cur_ac)
            && prev.local_realization_ctx_map.ptr_eq(cur_lrc)
            && prev.all_realizations.ptr_eq(cur_ar)
        {
            prev.env = chk.ctx.env.as_obj().clone();
        } else {
            // Each constant's name from the session's own names when it has it: the question's
            // context starts without them (they come back with `put`), and rebuilding each name
            // for each constant was a fifth of this check.
            let same = prev.locals.iter().all(|(&n, o)| {
                // The constant's own name, else the session's name for its id: an id of the
                // session's overlay may be one this checker's overlay does not hold (a new session
                // drops the overlay's ids).
                let name = match prev.names.get(&n) {
                    Some(name) => name.clone(),
                    None => {
                        use lean_types::lean::declaration::ConstantValApi as _;
                        let c = <lean_types::lean::declaration::ConstantInfo as Value>::cast_ref(o);
                        crate::env::environment::constant_val_ref(c).name().clone()
                    }
                };
                // `skipRealize`: a reserved name's predicate reads environment extensions, which a
                // realization's environment forbids reading unrecorded; Meta asks none here. What
                // the session read of the constant was recorded when it loaded it.
                slean_record::unrecorded(|| {
                    crate::env::environment::find(&chk.ctx.env, &name, true)
                        .is_some_and(|c| c.as_obj().ptr_eq(o))
                })
            });
            if !same {
                return false;
            }
            prev.kernel.forget_missing();
            prev.unfold.clear();
            prev.classes.clear();
            prev.facts.clear();
            prev.sunfold_values.clear();
            prev.matchers.clear();
            prev.env = chk.ctx.env.as_obj().clone();
            prev.base = cur_base.clone();
            prev.async_consts_map = cur_ac.clone();
            prev.local_realization_ctx_map = cur_lrc.clone();
            prev.all_realizations = cur_ar.clone();
            prev.is_exporting = cur_exp;
        }
    }
    prev.put(chk);
    true
}

/// Nanoseconds of the questions' setup by step (all threads): begin, decoding the inputs, collect,
/// hints, local contexts and declarations, lending and the rest, the starting context.
static SETUP_NS: [std::sync::atomic::AtomicU64; 7] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 7];

/// The overlay's size past which the arena starts over (its terms are never freed otherwise).
const ARENA_EXPRS_MAX: usize = 4 << 20;
/// The most declarations of one variable outside a question's local context kept
/// ([`Dec::outside_decl`]): one past them is not compared.
const OUTSIDE_DECLS_MAX: usize = 8;
/// The number of decoded roots kept alive past which the arena starts over.
const ARENA_ROOTS_MAX: usize = 1 << 20;

/// The shadow's arena between questions on one thread: the checker's overlay and the decoder's
/// records of what it decoded there.
pub struct Persist {
    arena: slean_kernel_lean::nbe_bridge::MetaArena,
    dec: Dec,
    session: Option<GlueSession>,
    imported: ImportedMemo,
    /// Emptied cache sets ([`recycle_caches`]).
    spare: Vec<Box<slean_meta_arena::Caches>>,
    /// The last question's facts about closed terms ([`KeptCaches`]).
    kept: Option<KeptCaches>,
    /// Decoded instance-tree memo tied strictly to this `Persist`'s `arena` overlay.
    synth_memo: Option<synth_shadow::SynthMemo>,
    /// Overlay-local constants loaded into this `Persist`'s `arena` (`nbe_bridge::META_LOCALS`),
    /// swapped into the thread-local only while this `Persist` is active so nested overlays on
    /// the same thread never cross-contaminate `GlueSession.locals` `NameId`s.
    meta_locals: Vec<(NameId, Obj)>,
    /// Reusable `MCtx` buffer kept warm across questions so `start`/`leaving` avoid allocating
    /// and freeing 36 `Vec`/`FxHashMap` fields on every `isDefEq`/`whnf` call.
    spare_mctx: slean_meta_arena::MCtx,
}

/// RAII guard that swaps a [`Persist`] slot's `meta_locals` into `nbe_bridge`'s thread-local
/// buffer on creation and restores the enclosing overlay's buffer on drop (even on unwind).
pub(super) struct PersistLocalsGuard<'a> {
    slot: &'a mut Vec<(NameId, Obj)>,
    outer: Vec<(NameId, Obj)>,
}

impl Drop for PersistLocalsGuard<'_> {
    fn drop(&mut self) {
        *self.slot =
            slean_kernel_lean::nbe_bridge::swap_meta_locals(std::mem::take(&mut self.outer));
    }
}

pub(super) fn guard_persist_locals(slot: &mut Vec<(NameId, Obj)>) -> PersistLocalsGuard<'_> {
    let outer = slean_kernel_lean::nbe_bridge::swap_meta_locals(std::mem::take(slot));
    PersistLocalsGuard { slot, outer }
}

/// The facts a question's caches hold about closed terms (no free variable, no metavariable:
/// [`slean_meta_arena::Caches::retain_closed`]), by settings key, for the next questions on the same
/// overlay while Meta's environment and options are the same objects: a closed term reduces the
/// same way then, as Meta's own caches (whnf, inferType, `defEqPerm`) assume across its calls. For
/// the same command's only, when its reads are recorded: they were found by reading constants.
struct KeptCaches {
    /// Whose reads they were found with ([`slean_record::reader`]).
    reader: u64,
    base: Obj,
    async_consts_map: Obj,
    local_realization_ctx_map: Obj,
    all_realizations: Obj,
    options: Obj,
    sets: Vec<(u32, Box<slean_meta_arena::Caches>)>,
}

thread_local! {
    /// Whether this thread's questions are `mkUnfoldAxiomsNote`'s check again
    /// ([`rerun_with_diagnostics`]).
    static DIAGNOSTICS_RERUN: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f`, `mkUnfoldAxiomsNote`'s `isDefEq` again under `withSetOption diagnostics true` (to
/// count the definitions it tries to unfold that are not exposed), on the caches the failed check
/// left. Lean runs it in the failed check's own Meta state, whose cache (`Meta.State.cache`: the
/// `whnf` of every closed term the check reduced) neither the option nor the kernel's diagnostics
/// (`Kernel.enableDiag`, which `withSetOption diagnostics` switches on in the environment's kernel
/// environment) touch: an unexposed definition the check reached only through such a term is not
/// tried again, and not counted. Here, the engine's kept caches outlive those two changes (and
/// only those) for `f`'s questions.
pub fn rerun_with_diagnostics<T>(f: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            DIAGNOSTICS_RERUN.with(|c| c.set(self.0));
        }
    }
    let _reset = Reset(DIAGNOSTICS_RERUN.with(|c| c.replace(true)));
    f()
}

/// Whether the options `a` and `b` (`Lean.Options`) differ at most in `diagnostics`: the same
/// `hasTrace`, and the same entries in key order, by identity, that one left out (setting an
/// option shares every other entry's value).
fn same_options_but_diagnostics(a: &Obj, b: &Obj) -> bool {
    use lean_types::lean::data::options::{Options, OptionsApi as _};
    if a.ptr_eq(b) {
        return true;
    }
    let (a, b) = (Options::cast_ref(a), Options::cast_ref(b));
    if a.has_trace() != b.has_trace() {
        return false;
    }
    let diag = crate::meta::check::N_DIAGNOSTICS_OPT.get();
    // An in-order walk of `Std.DTreeMap.Internal.Impl`: `inner size k v l r` (a constructor with
    // five fields), `leaf` (a scalar).
    let entries = |map: &Obj| -> Option<Vec<(Obj, Obj)>> {
        let mut out = Vec::new();
        let mut stack: Vec<(Obj, bool)> = vec![(map.clone(), false)];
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
            if lean_types::externs::init::prelude::name_beq(
                <lean_types::init::prelude::Name as Value>::cast_ref(k),
                diag,
            ) {
                continue;
            }
            out.push((k.clone(), v.clone()));
        }
        Some(out)
    };
    let (Some(ea), Some(eb)) = (entries(a.map()), entries(b.map())) else {
        return false;
    };
    ea.len() == eb.len()
        && ea.iter().zip(&eb).all(|((ka, va), (kb, vb))| {
            va.ptr_eq(vb)
                && (ka.ptr_eq(kb)
                    || lean_types::externs::init::prelude::name_beq(
                        <lean_types::init::prelude::Name as Value>::cast_ref(ka),
                        <lean_types::init::prelude::Name as Value>::cast_ref(kb),
                    ))
        })
}

/// Whether the kernel environments `base` (an `Environment.base`) and `env`'s read the same to a
/// reduction: the same constants and extension states, in their private and public views. Their
/// diagnostics may differ (`Kernel.enableDiag`, and the unfold counters a check under diagnostics
/// moves).
fn same_kernel_reads(base: &Obj, env: &lean_types::lean::environment::LeanEnvironment) -> bool {
    use lean_types::lean::environment::{
        KernelEnvironment, KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMap,
        VisibilityMapApi as _,
    };
    let a = <VisibilityMap<KernelEnvironment> as Value>::cast_ref(base);
    let b = env.base();
    let same = |x: &KernelEnvironment, y: &KernelEnvironment| {
        x.constants_unrecorded()
            .as_obj()
            .ptr_eq(y.constants_unrecorded().as_obj())
            && x.extensions().as_obj().ptr_eq(y.extensions().as_obj())
    };
    same(a.private(), b.private()) && same(a.public(), b.public())
}

/// The largest room a kept cache set may have (keeping it costs its room at every question).
const KEPT_ROOM: usize = 1 << 16;

slean_base::session_cache! {
    // Boxed: a question takes and gives back a pointer, not the slot's kilobytes (spec 027 FR39).
    // spec 003 FR22: the bound session's, gone when the thread's binding changes (a task's end,
    // another session's work): a slot holds what its last question decoded and kept (its kept
    // caches' kernel environment, its glue session, its instance memo), its session's objects. A
    // plain thread-local kept them in every idle worker: Lake's kept about 35 of FLT's
    // environments alive at once in a build running one module at a time.
    static PERSIST: RefCell<Vec<Box<Persist>>> = RefCell::new(Vec::new());
}

/// Takes a warm [`Persist`] slot for this thread (up to 2 kept warm so re-entrant native
/// `synthInstance` / `isDefEq` inside `simp_native` closures never cold-decode the arena).
pub fn take_persist(lctx: &lean_types::lean::local_context::LocalContext) -> Box<Persist> {
    PERSIST
        .with(|p| p.fresh().try_borrow_mut().ok().and_then(|mut g| g.pop()))
        .unwrap_or_else(|| {
            Box::new(Persist {
                arena: Default::default(),
                dec: dec_seal::persist_new_dec(lctx.clone()),
                session: None,
                imported: ImportedMemo::default(),
                spare: Vec::new(),
                kept: None,
                synth_memo: None,
                meta_locals: Vec::new(),
                spare_mctx: slean_meta_arena::MCtx::default(),
            })
        })
}

/// Marker of the top warm `Persist`'s decoded instance tree, for `synth_shadow::native_main`.
pub(super) fn top_synth_marker() -> Option<lean_types::lean::meta::basic::SynthInstanceCacheKey> {
    PERSIST.with(|p| {
        p.fresh().try_borrow().ok().and_then(|g| {
            g.last()
                .and_then(|s| s.synth_memo.as_ref().and_then(|m| m.marker.clone()))
        })
    })
}

/// Returns a warm [`Persist`] slot to this thread's pool (at most 2 kept).
pub fn put_persist(persist: Box<Persist>) {
    let _ = PERSIST.with(|p| {
        p.fresh().try_borrow_mut().map(|mut g| {
            if g.len() < 2 {
                g.push(persist);
            }
        })
    });
}

/// How many warm [`Persist`] slots this thread keeps for the bound session.
pub fn warm_persists() -> usize {
    PERSIST
        .try_with(|p| p.fresh().try_borrow().map_or(0, |g| g.len()))
        .unwrap_or(0)
}

/// One question on the checker, decoded and run natively.
#[allow(clippy::too_many_arguments)]
fn shadow_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    session: &mut Option<GlueSession>,
    class: Class,
    input: &Expr,
    want: Want<'_>,
    (lctx, local_insts): (&lean_types::lean::local_context::LocalContext, &[Expr]),
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    ngen: Option<(Name, u64)>,
    timed: bool,
) -> Outcome {
    let t0 = timed.then(std::time::Instant::now);
    let lap = |i: usize, t: &mut Option<std::time::Instant>| {
        if let Some(t) = t {
            let now = std::time::Instant::now();
            SETUP_NS[i].fetch_add(
                (now - *t).as_nanos() as u64,
                std::sync::atomic::Ordering::Relaxed,
            );
            *t = now;
        }
    };
    let mut t = t0;
    chk.ctx.dec.begin(lctx.clone(), Some(mctx.clone()));
    if matches!(
        want,
        Want::Native(_) | Want::NativeTerm(..) | Want::Rewrite(..) | Want::KAbstract(..)
    ) {
        chk.ctx.dec.allow_foreign_fvars = true;
    }
    // A check whose term is mostly new to the arena costs more to decode than Meta takes to check
    // it ([`NATIVE_FRESH_MAX`]): Meta checks.
    if let Want::Check(_) = want {
        chk.ctx.dec.fresh_limit = Some(NATIVE_FRESH_MAX);
    }
    lap(0, &mut t);
    let other = match &want {
        Want::NativeTerm(_, NativeArg::Value(v)) => v,
        Want::Native(out)
        | Want::Rewrite(out, ..)
        | Want::Check(out)
        | Want::NativeTerm(out, _)
        | Want::KAbstract(out, _) => out,
    };
    let sides = match &want {
        Want::NativeTerm(_, arg) if !matches!(arg, NativeArg::Value(_)) => chk
            .ctx
            .dec
            .expr(&mut chk.st, input.as_obj())
            .map(|id| (id, id)),
        _ => chk
            .ctx
            .dec
            .expr(&mut chk.st, input.as_obj())
            .and_then(|id| {
                chk.ctx
                    .dec
                    .expr(&mut chk.st, other.as_obj())
                    .map(|rid| (id, rid))
            }),
    };
    chk.ctx.dec.fresh_limit = None;
    let Some((id, rid)) = sides else {
        return Outcome::Skipped;
    };
    lap(1, &mut t);
    // Fast path: hash-consing already proved `input` and `other` are structurally identical,
    // so `isDefEq` is unconditionally `true` with no assignments — skip `dec.collect` and
    // context setup entirely.
    if id == rid && matches!(want, Want::Native(_)) && chk.ctx.defeq_trace.is_none() {
        return Outcome::Native {
            decode_ns: t0.map_or(0, |s| s.elapsed().as_nanos() as u64),
            native_ns: 0,
            promotion: Promotion::Answer(true, None),
        };
    }
    let lazy_all = matches!(
        want,
        Want::Native(_) | Want::NativeTerm(..) | Want::Rewrite(..) | Want::KAbstract(..)
    );
    let mvar_free_whnf = matches!(want, Want::NativeTerm(..))
        && chk.ctx.custom_can_unfold.is_none()
        && !chk.st.expr(id).has_mvar()
        && !chk.st.expr(id).has_fvar();
    if !lazy_all {
        let mut roots = vec![id, rid];
        roots.extend(
            local_insts
                .iter()
                .filter_map(|li| chk.ctx.dec.expr(&mut chk.st, li.as_obj())),
        );
        chk.ctx.dec.collect_limit = Some(COLLECT_MAX);
        let collected = chk.ctx.dec.collect(&mut chk.st, &roots);
        chk.ctx.dec.collect_limit = None;
        if collected.is_none() {
            return Outcome::Skipped;
        }
    } else if !local_insts.is_empty() {
        // `Want::Rewrite` still decodes local-instance fvar ordinals (their declarations stay lazy).
        for li in local_insts {
            let _ = chk.ctx.dec.expr(&mut chk.st, li.as_obj());
        }
    }
    lap(2, &mut t);
    // The unification hints' heads, as the checker's names (skipped for mvar-free whnf).
    if !mvar_free_whnf {
        chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
    }
    lap(3, &mut t);
    // The question's local context: a new metavariable's at its position.
    let base_lctx = if mvar_free_whnf {
        std::rc::Rc::from([])
    } else {
        chk.ctx.dec.lctx_list(&mut chk.st, lctx)
    };
    // Each metavariable's local context: its free variables in order, numbered as the
    // decoded ones (the others numbered after them, without declarations: no term the
    // checker sees mentions them).
    let mut decls = Vec::with_capacity(chk.ctx.dec.mvars.len());
    let mut ids = Vec::with_capacity(chk.ctx.dec.mvars.len());
    let mut mvar_lctxs = Vec::new();
    for i in std::mem::take(&mut chk.ctx.dec.mvars) {
        let (mlctx, scope) = chk.ctx.dec.lctx_scope(&mut chk.st, &i.lctx);
        if *mlctx != *base_lctx
            && !mvar_lctxs
                .iter()
                .any(|(c, _): &(std::rc::Rc<[u32]>, _)| **c == *mlctx)
        {
            mvar_lctxs.push((mlctx.clone(), i.lctx));
        }
        decls.push(slean_meta_arena::MVarDecl {
            term: i.term,
            ty: i.ty,
            lctx: mlctx,
            scope,
            kind: match i.kind {
                0 => slean_meta_arena::MVarKind::Natural,
                1 => slean_meta_arena::MVarKind::Synthetic,
                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
            },
            depth: i.depth,
            num_scope_args: i.num_scope_args,
            instance_typed: i.instance_typed,
        });
        ids.push((i.term, i.id));
    }
    chk.ctx.mvar_lctxs = mvar_lctxs;
    lap(4, &mut t);
    chk.ctx.dec.sync_fvar_decls_len();
    // The previous question's session continues ([`continue_session`]).
    if continue_session(chk, session) {
        chk.ctx.session_kept = true;
    }
    let ldecls = std::mem::take(&mut chk.ctx.dec.lmvars)
        .into_iter()
        .map(|i| slean_meta_arena::LMVarDecl {
            level: i.level,
            depth: i.depth,
        })
        .collect::<Vec<_>>();
    // The context's depths, and what was assigned before the call (the base).
    let (depth, level_assign_depth) = {
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        (
            mctx.depth().to_u64().unwrap_or(0) as u32,
            mctx.level_assign_depth().to_u64().unwrap_or(0) as u32,
        )
    };
    let base = (
        std::mem::take(&mut chk.ctx.dec.eassigned),
        std::mem::take(&mut chk.ctx.dec.lassigned),
    );
    let delayed_assigns = std::mem::take(&mut chk.ctx.dec.delayed_assigns);
    // Meta's name generator before the call: the engine takes names where Meta does.
    let ngen = ngen.map(|(prefix, idx)| slean_meta_arena::NameGen {
        prefix: chk.ctx.dec.ngen_prefix_id(&mut chk.st, prefix.as_obj()),
        idx,
    });
    // The context the engine starts from.
    let make_ctx = move |decls,
                         ldecls,
                         eassigned,
                         lassigned,
                         delayed: FxHashMap<ExprId, slean_meta_arena::DelayedAssign>,
                         base_lctx| {
        let mut a = slean_meta_arena::MCtx::new(
            depth,
            level_assign_depth,
            decls,
            ldecls,
            eassigned,
            lassigned,
        );
        for (m, da) in delayed {
            a.add_delayed(m, da);
        }
        if let Some(g) = ngen {
            a.ngen = g;
        }
        a.base_lctx = base_lctx;
        a
    };
    lap(5, &mut t);
    if lazy_all {
        chk.ctx
            .arena
            .reset_for_question(depth, level_assign_depth, base_lctx, ngen);
        chk.ctx.arena.has_lazy_expr_assigns =
            !chk.ctx.dec.e_assign_empty.1 || !chk.ctx.dec.d_assign_empty.1;
        chk.ctx.arena.has_lazy_level_assigns = !chk.ctx.dec.l_assign_empty.1;
    } else {
        *chk.ctx.arena = make_ctx(decls, ldecls, base.0, base.1, delayed_assigns, base_lctx);
        if lazy_all {
            chk.ctx.arena.has_lazy_expr_assigns =
                !chk.ctx.dec.e_assign_empty.1 || !chk.ctx.dec.d_assign_empty.1;
            chk.ctx.arena.has_lazy_level_assigns = !chk.ctx.dec.l_assign_empty.1;
        }
    }
    lap(6, &mut t);
    chk.ctx.mvar_ids = ids;
    let decode_ns = t0.map_or(0, |t| t.elapsed().as_nanos() as u64);
    let t1 = std::time::Instant::now();
    if let Want::KAbstract(_, occs) = want {
        let prev = begin_native(chk);
        let res = slean_meta_arena::rewrite::kabstract(chk, id, rid, occs);
        finish_native(chk, &res, prev);
        // not a Lean exception: the native engine's.
        let promotion = match res {
            Ok(r) => match write_back(chk, Some(&[r])) {
                Ok(wb) => match encode(chk, r, &mut FxHashMap::default()) {
                    Some(x) => Promotion::Abstracted(Box::new((wb, x))),
                    None => Promotion::Fallback("a term the encoding cannot express".into()),
                },
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome::Native {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    if let Want::Rewrite(_, cfg, symm) = want {
        let prev = begin_native(chk);
        let res = slean_meta_arena::rewrite::rewrite(chk, id, rid, symm, cfg);
        finish_native(chk, &res, prev);
        // not a Lean exception: the native engine's.
        let promotion = match res {
            Ok(r) => match rewritten(chk, r) {
                Ok(wr) => Promotion::Rewritten(Box::new(wr)),
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome::Native {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    if let Want::Check(_) = want {
        // `Meta.check` natively: its effects (the universe constraints it propagates) written
        // back when the term checks; a type error, or a check the engine cannot finish, is Meta's
        // to report.
        let res = slean_meta_arena::check::check(chk, id, slean_meta_arena::Transparency::All);
        {
            use slean_meta_arena::ArenaCtx as _;
            NATIVE_READS.with(|r| r.set(chk.ctx.recorded_reads()));
            NATIVE_NGEN.with(|c| c.set(chk.ctx.mctx().ngen.idx));
        }
        // not a Lean exception: the native engine's.
        let promotion = match res {
            Ok(true) => match write_back(chk, Some(&[])) {
                Ok(wb) => Promotion::Answer(true, Some(wb)),
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Ok(false) => Promotion::Fallback("a type error: Meta's check reports it".to_string()),
            Err(e) => Promotion::Fallback(e.msg.clone()),
        };
        return Outcome::Native {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    if let Want::NativeTerm(_, arg) = want {
        let prev = begin_native(chk);
        // A term (a reduction, a type, `getLevel`'s universe as its sort), or a predicate's answer.
        use slean_meta_arena::infer as inf;
        let some = |r: Option<ExprId>| r.map(|r| (0, r)).ok_or(0);
        let res: Result<Result<(u8, ExprId), u8>, _> = match class {
            Class::Level => inf::get_level(chk, id).map(|l| Ok((0, chk.st.mk_sort(l)))),
            Class::IsProp => inf::is_prop(chk, id).map(|b| Err(b as u8)),
            Class::IsProof => inf::is_proof(chk, id).map(|b| Err(b as u8)),
            Class::IsType => inf::is_type(chk, id).map(|b| Err(b as u8)),
            Class::IsTypeFormer => inf::is_type_former(chk, id).map(|b| Err(b as u8)),
            Class::TypeFormerTypeLevel => {
                inf::type_former_type_level(chk, id).map(|l| some(l.map(|l| chk.st.mk_sort(l))))
            }
            Class::UnfoldDefinition => {
                // `unfoldDefinition? (ignoreTransparency := flag)`
                chk.ctx.ignore_transparency = matches!(arg, NativeArg::Flag(true));
                let r = slean_meta_arena::defeq::unfold_definition(chk, id);
                chk.ctx.ignore_transparency = false;
                r.map(some)
            }
            Class::ReduceRecMatcher => reduce_rec_matcher(chk, id).map(some),
            Class::ReduceMatcher => reduce_matcher_question(chk, id),
            Class::ReduceProj => reduce_proj_question(chk, id).map(some),
            Class::CheckedAssign => {
                slean_meta_arena::checked_assign(chk, id, rid).map(|b| Err(b as u8))
            }
            Class::UnfoldProjInst => match chk.st.expr_view(chk.st.app_head(id)) {
                TExprView::Const(c, _) => unfold_proj_inst(chk, id, c).map(some),
                _ => Ok(Err(0)),
            },
            Class::Whnf => {
                // `whnfImp`'s own `withIncRecDepth` ran before the question, so the engine's
                // outermost `whnf` is that frame: it may go one frame deeper than a `whnf` made
                // inside another question, whose own frame is still to count.
                chk.ctx.whnf_rec_budget = chk.ctx.whnf_rec_budget.saturating_add(1);
                chk.whnf(id).map(|r| Ok((0, r)))
            }
            Class::Infer => slean_meta_arena::infer::infer_type(chk, id).map(|r| Ok((0, r))),
            _ => chk.whnf_core(id, false, false).map(|r| Ok((0, r))),
        };
        finish_native(chk, &res, prev);
        let promotion = match res {
            Ok(Err(b)) => {
                let a = &chk.ctx.arena;
                let clean = a.engine_assigned().is_empty()
                    && a.engine_assigned_levels().is_empty()
                    && a.num_postponed() == 0
                    && a.created_mvars().next().is_none()
                    && a.created_lmvars().next().is_none()
                    && a.engine_instance_typed().next().is_none();
                if clean {
                    Promotion::Truth(b, None)
                } else {
                    match write_back(chk, Some(&[])) {
                        Ok(wb) => Promotion::Truth(b, Some(wb)),
                        Err(why) => Promotion::Fallback(why.to_string()),
                    }
                }
            }
            Ok(Ok((tag, out_id))) => {
                let a = &chk.ctx.arena;
                let clean = a.engine_assigned().is_empty()
                    && a.engine_assigned_levels().is_empty()
                    && a.num_postponed() == 0
                    && a.created_mvars().next().is_none()
                    && a.created_lmvars().next().is_none()
                    && a.engine_instance_typed().next().is_none();
                // A type is never its term's `None` ("unchanged").
                let unchanged = out_id == id && !class.infer_family();
                if unchanged && clean {
                    Promotion::Term(Box::new((None, None, tag)))
                } else {
                    let wb = if clean {
                        Ok(None)
                    } else {
                        write_back(chk, Some(&[out_id])).map(Some)
                    };
                    match wb {
                        Ok(wb) => {
                            if unchanged {
                                Promotion::Term(Box::new((wb, None, tag)))
                            } else {
                                let mut memo = FxHashMap::default();
                                match encode(chk, out_id, &mut memo) {
                                    Some(expr) => Promotion::Term(Box::new((wb, Some(expr), tag))),
                                    None => Promotion::Fallback(
                                        "whnf: a term the encoding cannot express".into(),
                                    ),
                                }
                            }
                        }
                        Err(why) => Promotion::Fallback(why.to_string()),
                    }
                }
            }
            // not a Lean exception: the native engine's.
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome::Native {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    // `Want::Native`: the native engine answers for Meta, its effects written back on `true`.
    let prev = begin_native(chk);
    let res = slean_meta_arena::defeq::is_def_eq_question(chk, id, rid);
    finish_native(chk, &res, prev);
    // not a Lean exception: the native engine's.
    let promotion = match res {
        Ok(false) => Promotion::Answer(false, None),
        Ok(true) => match write_back(chk, Some(&[])) {
            Ok(wb) => Promotion::Answer(true, Some(wb)),
            Err(why) => Promotion::Fallback(why.to_string()),
        },
        Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
        Err(e) => engine_error(chk, &e),
    };
    Outcome::Native {
        decode_ns,
        native_ns: if timed {
            t1.elapsed().as_nanos() as u64
        } else {
            0
        },
        promotion,
    }
}

/// Ensures every free variable in `lean_insts` (and its transitive `fvar_closure` / mvars)
/// is decoded and registered on `chk`, used for lazy `local_insts` collection in
/// `synth_pending_outside`.
pub(super) fn ensure_local_insts_collected(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    lean_insts: &[lean_types::lean::metavar_context::LocalInstance],
) {
    use lean_types::lean::expr::ExprView as EV;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    if lean_insts.is_empty() {
        return;
    }
    let mut need = false;
    for li in lean_insts {
        if let EV::Fvar { fvar_id } = li.fvar().view() {
            let want = chk
                .ctx
                .name_id(&mut chk.st, <Name as Value>::cast_ref(fvar_id.as_obj()));
            match chk.ctx.dec.fvar_names.get(&want).copied() {
                Some(k) if chk.ctx.dec.collected_fvars.contains(k) => {}
                _ => {
                    need = true;
                    break;
                }
            }
        }
    }
    if !need {
        return;
    }
    let mut roots = Vec::with_capacity(lean_insts.len());
    for li in lean_insts {
        if let Some(id) = chk.ctx.dec.expr(&mut chk.st, li.fvar().as_obj()) {
            roots.push(id);
        }
    }
    chk.ctx.dec.collect_limit = None;
    let _ = chk.ctx.dec.collect(&mut chk.st, &roots);

    let mvars = std::mem::take(&mut chk.ctx.dec.mvars);
    for i in mvars {
        if chk.ctx.arena.decl(i.term).is_none() {
            let (mlctx, mscope) = chk.ctx.dec.lctx_scope(&mut chk.st, &i.lctx);
            if *mlctx != *chk.ctx.arena.base_lctx
                && !chk.ctx.mvar_lctxs.iter().any(|(c, _)| **c == *mlctx)
            {
                chk.ctx.mvar_lctxs.push((mlctx.clone(), i.lctx));
            }
            let base_val = chk.ctx.dec.eassigned.remove(&i.term);
            chk.ctx.arena.add_decl(
                slean_meta_arena::MVarDecl {
                    term: i.term,
                    ty: i.ty,
                    lctx: mlctx,
                    scope: mscope,
                    kind: match i.kind {
                        0 => slean_meta_arena::MVarKind::Natural,
                        1 => slean_meta_arena::MVarKind::Synthetic,
                        _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                    },
                    depth: i.depth,
                    num_scope_args: i.num_scope_args,
                    instance_typed: i.instance_typed,
                },
                base_val,
            );
            chk.ctx.mvar_ids.push((i.term, i.id));
        }
    }
    let lmvars = std::mem::take(&mut chk.ctx.dec.lmvars);
    for i in lmvars {
        if !chk.ctx.arena.has_level_decl(i.level) {
            let base_val = chk.ctx.dec.lassigned.remove(&i.level);
            chk.ctx.arena.add_level_decl(
                slean_meta_arena::LMVarDecl {
                    level: i.level,
                    depth: i.depth,
                },
                base_val,
            );
        }
    }
    let delayed_assigns = std::mem::take(&mut chk.ctx.dec.delayed_assigns);
    for (m, da) in delayed_assigns {
        chk.ctx.arena.add_delayed(m, da);
    }
    chk.ctx.dec.sync_fvar_decls_len();
}

/// Counts a question in the class's statistics: one whose input the arena did not decode when
/// `skipped`, one run on the arena kept from an earlier one when `kept`.
fn record_question(class: Class, skipped: bool, kept: bool) {
    with_stats(|all| {
        let s = &mut all[class as usize];
        s.questions += 1;
        s.skipped += skipped as u64;
        s.kept += kept as u64;
        let now = std::time::Instant::now();
        if s.last.is_none_or(|t| now.duration_since(t).as_secs() >= 10) {
            s.last = Some(now);
            report(s);
        }
    });
}

enum Outcome {
    /// The input is not one the arena decodes.
    Skipped,
    /// The engine's answer, and what decoding the question and running the engine took.
    Native {
        decode_ns: u64,
        native_ns: u64,
        promotion: Promotion,
    },
}

/// Decoding into a checker's overlay: Lean's terms by address, free variables as foreign ones
/// numbered in order. What it records is kept between questions on one overlay (the terms it
/// decoded keep their ids there); what a question's context says (declarations of
/// metavariables, values, depths) is read per question ([`Dec::collect`]).
/// The projection index the engine's index `i` stands for ([`BIG_PROJ_IDX`]); `None` for one no
/// question decoded.
pub(super) fn proj_index(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    i: u32,
) -> Option<lean_obj::Nat> {
    Some(match i.checked_sub(BIG_PROJ_IDX) {
        Some(k) => chk.ctx.dec.big_proj.get(k as usize)?.clone(),
        None => lean_obj::Nat::small(i as usize),
    })
}

/// The first projection index that stands for an index of [`Dec::big_proj`]: a projection's
/// index is a natural number of any size, the engine's a `u32`; an index from here on is no
/// field of any structure, so every check the engine makes of it fails as Lean's does.
const BIG_PROJ_IDX: u32 = 1 << 31;

struct Dec {
    lctx: lean_types::lean::local_context::LocalContext,
    /// The projection indices of [`BIG_PROJ_IDX`] or more decoded, in order: the engine's index
    /// `BIG_PROJ_IDX + k` is the `k`th (spec 027 FR41).
    big_proj: Vec<lean_obj::Nat>,
    /// The terms decoded since [`Dec::begin`] (objects no earlier question decoded), and the most the
    /// question may decode (`None`: no bound): past it, [`Dec::expr`] answers `None` and the question
    /// is left to Meta (a big input built afresh can cost as much to decode as Meta's answer).
    pub(crate) fresh: usize,
    pub(crate) fresh_limit: Option<usize>,
    /// The most entries [`Dec::collect`] visits before it gives up ([`COLLECT_MAX`]); `None`
    /// without limit (the shadow's comparison after a call).
    pub(crate) collect_limit: Option<usize>,
    /// When true (used by `synth_shadow::native_main`, which has no Obj fallback), free variables
    /// absent from the ambient `LocalContext` (e.g. from another metavariable's local context or
    /// cleared macro binders) still get an ordinal with no local declaration instead of skipping.
    pub(crate) allow_foreign_fvars: bool,
    /// Names and universe levels by address, each with its object, kept alive while the table keys
    /// it: a name or level object decoded on its own (a delayed assignment's pending metavariable,
    /// a level given apart from any term) is freed once Meta drops it, and the next object
    /// allocated at its address would read the freed one's id (`Int.mul_comm` decoded as
    /// `H1.w.mul_comm`, spec 027 FR20).
    names: FxHashMap<usize, (Obj, NameId)>,
    levels: FxHashMap<usize, (Obj, LevelId)>,
    /// Terms by address: the objects are reached from [`Dec::roots`] ([`Dec::expr`] keeps each
    /// root, and a term keeps its subterms).
    exprs: FxHashMap<usize, ExprId>,
    /// Free variable (by address, and by name) -> index; the variables in order.
    fvars: FxHashMap<usize, u32>,
    fvar_names: FxHashMap<NameId, u32>,
    fvar_objs: Vec<Obj>,
    /// The free variables' declarations by index (`None`: not decoded, as for a variable only a
    /// metavariable's local context names).
    fvar_decls: Vec<Option<LocalDecl>>,
    /// The declaration object each of [`Dec::fvar_decls`] was decoded from (kept): a variable's
    /// declaration can change under the same id (`changeLocalDecl`), and a name can name another
    /// variable later (pretty printing's `_pp_uniq` names): [`Dec::collect`] reads the question's.
    fvar_decl_objs: Vec<Option<Obj>>,
    /// The declarations metavariables' local contexts give the variables they hold (each object
    /// once, at most [`OUTSIDE_DECLS_MAX`]), for a variable outside the question's local context
    /// (a binder of another goal's context: [`Dec::outside_decl`]).
    outside_decls: FxHashMap<u32, Vec<Obj>>,
    /// The decoded metavariables (universe metavariables) by name: their ids in Meta.
    mvar_ids: FxHashMap<NameId, lean_types::lean::expr::MVarId>,
    lmvar_ids: FxHashMap<NameId, lean_types::lean::level::LevelMVarId>,
    /// Local contexts (by address): their free variables in order and lazy scope set.
    lctx_lists: FxHashMap<usize, (Obj, std::rc::Rc<[u32]>, slean_meta_arena::ScopeSet)>,
    /// Memoized `PersistentArrayNode` subtrees of `LocalContext.decls` (by node address): turns
    /// sequential `do`-block `LocalContext` extensions from O(n) per statement into O(log_32 n).
    lctx_nodes: FxHashMap<usize, (Obj, std::rc::Rc<[u32]>)>,
    /// Memoized `LocalDecl` object address -> decoded fvar ordinal (avoids `fvar_ordinal` +
    /// `outside_decls` work on unchanged `tail` elements across `do`-block statements).
    decl_ordinals: FxHashMap<usize, (Obj, u32)>,
    /// The objects decoded, kept alive: the records above are by address.
    roots: Vec<Obj>,
    /// Universe parameters replaced while decoding (a definition's value at its levels).
    lsubst: Vec<(Name, LevelId)>,
    /// The question's metavariable context: a metavariable is decoded as itself; its
    /// declaration ([`MVarInfo`], [`LMVarInfo`]) and its value, when assigned, are read by
    /// [`Dec::collect`] into [`Dec::eassigned`] ([`Dec::lassigned`]): Meta instantiates where
    /// it does, and so does the engine.
    mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    mvars: Vec<MVarInfo>,
    lmvars: Vec<LMVarInfo>,
    eassigned: FxHashMap<ExprId, ExprId>,
    lassigned: FxHashMap<LevelId, LevelId>,
    /// The object each term was first decoded from: what a promoted answer writes back for it.
    /// Local overlay ids (`LOCAL_BIT`) live in the dense `rev_local` vec to avoid per-node hashing.
    rev: FxHashMap<ExprId, Obj>,
    rev_local: Vec<Option<Obj>>,
    /// The terms [`Dec::collect`] visited for the question ([`Seen`]).
    seen: Seen,
    /// The question's free variables whose declarations' metavariables [`Dec::collect`]
    /// registered: the only ones the engine may read the declaration of
    /// ([`MetaCtx::foreign_local_decl`]).
    pub(crate) collected_fvars: CollectedFVars,
    /// The question's delayed-assigned metavariables ([`MetaCtx::stuck_mvar`]).
    delayed: FxHashSet<ExprId>,
    /// Decoded delayed metavariable assignments (`dAssignment`).
    pub(super) delayed_assigns: FxHashMap<ExprId, slean_meta_arena::DelayedAssign>,
    /// The universe levels [`Dec::collect_level`] visited for the question.
    seen_levels: Seen<LevelId>,
    /// [`Dec::collect_level`]'s stack, kept for the next call.
    level_stack: Vec<LevelId>,
    collect_stack: Vec<ExprId>,
    /// The universe levels [`Dec::collect_level`] has walked (counted for [`Dec::collect_limit`]).
    level_visits: usize,
    /// What each free variable's declaration reaches, transitively through the declarations of
    /// the variables it names: its metavariables and universe-metavariable levels, by the
    /// variable's ordinal ([`Dec::fvar_closure`]). Kept across questions and local contexts:
    /// one is checked against the declarations it was computed from, at most once a question
    /// (a `do` block's every `let` makes a new local context whose earlier declarations are the
    /// same objects).
    fvar_closures: Vec<Option<std::rc::Rc<FVarClosure>>>,
    /// Whether every free variable of a term (a simp cache entry's key, result or proof) is in a
    /// call's local context, by term, with that context's key (`simp_native::scope_key`): the
    /// entries a call's cache shares with the previous call's are checked once.
    pub(crate) scope_verdicts: FxHashMap<ExprId, (u128, bool)>,
    /// The local context ([`Dec::lctx_epoch`]) under which each closure was last computed or
    /// checked: the same context object has the same declarations.
    closure_checked: Vec<u32>,
    /// Counts the questions' local contexts: a new number whenever a question's local context is
    /// another object than the one before.
    lctx_epoch: u32,
    /// The closures computed so far ([`FVarClosure::version`]).
    closure_versions: u64,
    /// Universe metavariables' depths and values read from the question's metavariable context,
    /// by name, for the `lDecls` and `lAssignment` map objects they were read from: the same
    /// maps answer the same.
    ldepths: (Option<Obj>, FxHashMap<NameId, u32>),
    lvalues: (Option<Obj>, FxHashMap<NameId, Option<LevelId>>),
    /// Cached emptiness flags for `mctx.{d_assignment, e_assignment, l_assignment, instance_typed_m_vars}`,
    /// checked once per map object pointer (`ptr_eq`) to skip PHM walks on empty maps.
    pub(super) d_assign_empty: (Option<Obj>, bool),
    pub(super) e_assign_empty: (Option<Obj>, bool),
    pub(super) l_assign_empty: (Option<Obj>, bool),
    inst_typed_empty: (Option<Obj>, bool),
    /// Decoded `MetavarDecl` fields keyed by the immutable Lean `MetavarDecl` object address
    /// (kept alive in the entry): avoids repeated `lctx_list`, `expr(d.type)`, `name(d.user_name)`,
    /// and `Nat::to_u64` across questions even when `mctx.decls()` adds new metavariables.
    decoded_mvar_decls: FxHashMap<usize, (Obj, ExprId, NameId, u8, u32, u32)>,
    /// Skip eager `fvar_closure` inside [`Dec::collect`] (`MetaCtx::foreign_local_decl` decodes
    /// demanded free variables lazily on demand).
    pub(super) lazy_fvars: bool,
    /// Reused scratch buffers for [`Dec::fvar_closure`] (zero per-miss heap allocs).
    fvar_seen: Seen,
    fvar_stack: Vec<ExprId>,
    /// Cached `unificationHintExtension` tree keyed by `env.base()` object pointer (`ptr_eq`).
    hints_cache: Option<(
        Obj,
        lean_types::lean::meta::discr_tree::types::DiscrTree<Name>,
    )>,
    /// 1-entry fast path for consecutive `lctx_list` lookups on the exact same `LocalContext`.
    last_lctx_list: Option<(Obj, std::rc::Rc<[u32]>)>,
    /// 1-entry fast path for `NameGen.prefix` (`ngen.name_prefix()`) across consecutive questions.
    last_ngen_prefix: Option<(Obj, NameId)>,
    /// The metadata map objects numbered by [`Dec::kv_slot`], by address and in slot order.
    kv_slots: FxHashMap<usize, u64>,
    kv_objs: Vec<Obj>,
}

/// O(1) generation-stamped set of foreign free-variable ordinals collected for one question.
#[derive(Default)]
pub(crate) struct CollectedFVars {
    epoch: u32,
    marks: Vec<u32>,
    /// Per-question cache for `foreign_is_let`: `epoch << 1` = `cdecl`, `(epoch << 1) | 1` = `ldecl`.
    let_marks: Vec<u32>,
}

impl CollectedFVars {
    #[inline]
    pub(crate) fn next_question(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 || self.epoch >= (u32::MAX >> 1) {
            self.marks.fill(0);
            self.let_marks.fill(0);
            self.epoch = 1;
        }
    }
    #[inline]
    pub(crate) fn contains(&self, k: u32) -> bool {
        self.marks.get(k as usize).copied() == Some(self.epoch)
    }
    #[inline]
    pub(crate) fn is_let_cached(&self, k: u32) -> Option<bool> {
        let v = self.let_marks.get(k as usize).copied().unwrap_or(0);
        let tag = self.epoch << 1;
        if (v & !1) == tag {
            Some((v & 1) != 0)
        } else {
            None
        }
    }
    #[inline]
    pub(crate) fn set_is_let(&mut self, k: u32, is_let: bool) {
        let i = k as usize;
        if self.let_marks.len() <= i {
            self.let_marks.resize(i + 1, 0);
        }
        self.let_marks[i] = (self.epoch << 1) | u32::from(is_let);
    }
    #[inline]
    pub(crate) fn insert_slice(&mut self, ks: &[u32]) {
        let mut max = 0usize;
        for &k in ks {
            let i = k as usize;
            if i >= max {
                max = i + 1;
            }
        }
        if self.marks.len() < max {
            self.marks.resize(max, 0);
        }
        let g = self.epoch;
        for &k in ks {
            self.marks[k as usize] = g;
        }
    }
}

/// The terms [`Dec::collect`] visited for one question: the overlay's terms by index, each marked
/// with the question's number (so that a new question starts with none visited without clearing
/// anything), and the store's in a set. `collect` visits ~77 terms a question, tens of thousands
/// of questions a file: hashing each visit into a set it then cleared was a third of `collect`.
struct Seen<I = ExprId> {
    question: u32,
    local: Vec<u32>,
    store: FxHashSet<I>,
}

/// The ids [`Seen`] marks: an overlay one by index, a store one in a set.
trait SeenId: Copy + Eq + std::hash::Hash {
    fn is_local(self) -> bool;
    fn index(self) -> usize;
}

impl SeenId for ExprId {
    fn is_local(self) -> bool {
        ExprId::is_local(self)
    }
    fn index(self) -> usize {
        ExprId::index(self)
    }
}

impl SeenId for LevelId {
    fn is_local(self) -> bool {
        LevelId::is_local(self)
    }
    fn index(self) -> usize {
        LevelId::index(self)
    }
}

/// Question 1, no term visited: a new overlay term's mark (0) is never the question's, even for a
/// `collect` without a [`Dec::begin`] first.
impl<I> Default for Seen<I> {
    fn default() -> Self {
        Seen {
            question: 1,
            local: Vec::new(),
            store: FxHashSet::default(),
        }
    }
}

impl<I: SeenId> Seen<I> {
    /// A new question: no term visited.
    fn next_question(&mut self) {
        self.question = self.question.wrapping_add(1);
        if self.question == 0 {
            self.local.fill(0);
            self.question = 1;
        }
        self.store.clear();
    }

    /// Marks `e` visited; whether it was not yet.
    fn insert(&mut self, e: I) -> bool {
        if !e.is_local() {
            return self.store.insert(e);
        }
        let i = e.index();
        if i >= self.local.len() {
            self.local.resize(i + 1, 0);
        }
        if self.local[i] == self.question {
            return false;
        }
        self.local[i] = self.question;
        true
    }
}

/// A free variable's declaration's metavariables and universe levels with metavariables, through
/// the declarations of the variables it names ([`Dec::fvar_closure`]).
struct FVarClosure {
    mvars: Vec<ExprId>,
    levels: Vec<LevelId>,
    /// The variable and the free variables its declaration reaches.
    fvars: Vec<u32>,
    /// The declaration object it was computed from, by address (kept alive in [`Dec::roots`]).
    decl: usize,
    /// Its index inside `LocalContext.decls` (`PersistentArray`), for O(1) validation without
    /// hashing the `FVarId` into `fvar_id_to_decl`.
    decl_index: Option<usize>,
    /// The free variables the declaration names, each with the version of the closure of it
    /// merged here.
    children: Vec<(u32, u64)>,
    /// Which of the variable's closures this is: a parent computed from an older one is stale.
    version: u64,
}

/// An unassigned expression metavariable the shadow decoded.
struct MVarInfo {
    term: ExprId,
    ty: ExprId,
    user_name: NameId,
    lctx: lean_types::lean::local_context::LocalContext,
    id: lean_types::lean::expr::MVarId,
    /// `MetavarKind` (0 natural, 1 synthetic, 2 syntheticOpaque), `depth`, `numScopeArgs`,
    /// `isInstanceTyped`.
    kind: u8,
    depth: u32,
    num_scope_args: u32,
    instance_typed: bool,
}

/// An unassigned universe metavariable the shadow decoded.
struct LMVarInfo {
    level: LevelId,
    depth: u32,
}

/// Sealed construction guard so only [`take_persist`] and [`Dec::reset`] can construct a [`Dec`];
/// callbacks (such as `MetaCtx::delta`) can never spin up a throwaway `Dec` disconnected from
/// `MetaCtx::dec`'s `kv_objs`/`fvar_objs` tables.
mod dec_seal {
    pub(super) struct PersistOnly(());

    pub(super) fn persist_new_dec(
        lctx: lean_types::lean::local_context::LocalContext,
    ) -> super::Dec {
        super::Dec::new_sealed(lctx, PersistOnly(()))
    }

    pub(super) fn persist_reset_dec(
        dec: &mut super::Dec,
        lctx: lean_types::lean::local_context::LocalContext,
    ) {
        *dec = super::Dec::new_sealed(lctx, PersistOnly(()));
    }
}

impl Dec {
    /// A projection index as the engine's: itself below [`BIG_PROJ_IDX`], else the index of its
    /// entry of [`Dec::big_proj`] past it (`None` once those run out).
    pub(super) fn proj_idx(&mut self, idx: &lean_obj::Nat) -> Option<u32> {
        if let Some(i) = idx.to_u64()
            && i < BIG_PROJ_IDX as u64
        {
            return Some(i as u32);
        }
        let k = match self.big_proj.iter().position(|n| n == idx) {
            Some(k) => k,
            None => {
                self.big_proj.push(idx.clone());
                self.big_proj.len() - 1
            }
        };
        u32::try_from(k).ok()?.checked_add(BIG_PROJ_IDX)
    }

    fn new_sealed(
        lctx: lean_types::lean::local_context::LocalContext,
        _seal: dec_seal::PersistOnly,
    ) -> Self {
        Dec {
            lctx,
            fresh: 0,
            fresh_limit: None,
            collect_limit: None,
            allow_foreign_fvars: false,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            fvars: FxHashMap::default(),
            fvar_names: FxHashMap::default(),
            fvar_objs: Vec::new(),
            fvar_decls: Vec::new(),
            fvar_decl_objs: Vec::new(),
            outside_decls: FxHashMap::default(),
            big_proj: Vec::new(),
            mvar_ids: FxHashMap::default(),
            lmvar_ids: FxHashMap::default(),
            lctx_lists: FxHashMap::default(),
            lctx_nodes: FxHashMap::default(),
            decl_ordinals: FxHashMap::default(),
            roots: Vec::new(),
            lsubst: Vec::new(),
            mctx: None,
            mvars: Vec::new(),
            lmvars: Vec::new(),
            eassigned: FxHashMap::default(),
            lassigned: FxHashMap::default(),
            rev: FxHashMap::default(),
            rev_local: Vec::new(),
            seen: Seen::default(),
            collected_fvars: CollectedFVars::default(),
            delayed: FxHashSet::default(),
            delayed_assigns: FxHashMap::default(),
            seen_levels: Seen::default(),
            level_stack: Vec::new(),
            collect_stack: Vec::new(),
            level_visits: 0,
            fvar_closures: Vec::new(),
            scope_verdicts: FxHashMap::default(),
            closure_checked: Vec::new(),
            lctx_epoch: 1,
            closure_versions: 0,
            ldepths: (None, FxHashMap::default()),
            lvalues: (None, FxHashMap::default()),
            d_assign_empty: (None, true),
            e_assign_empty: (None, true),
            l_assign_empty: (None, true),
            inst_typed_empty: (None, true),
            decoded_mvar_decls: FxHashMap::default(),
            lazy_fvars: false,
            fvar_seen: Seen::default(),
            fvar_stack: Vec::new(),
            hints_cache: None,
            last_lctx_list: None,
            last_ngen_prefix: None,
            kv_slots: FxHashMap::default(),
            kv_objs: Vec::new(),
        }
    }

    /// Resets this [`Persist`]-owned decoder when the persistent arena overlay is recreated.
    pub(super) fn reset(&mut self, lctx: lean_types::lean::local_context::LocalContext) {
        dec_seal::persist_reset_dec(self, lctx);
    }

    /// Ensures `fvar_decls.len() == fvar_objs.len()` so direct indexing by foreign fvar ordinal
    /// matches `fvar_objs` without moving tables out of `Dec`.
    #[inline]
    pub(super) fn sync_fvar_decls_len(&mut self) {
        self.fvar_decls.resize(self.fvar_objs.len(), None);
    }

    /// Decodes `root` under a temporary universe-parameter substitution `lsubst` (used by
    /// `MetaCtx::delta` for `_sunfold` definitions) directly into this decoder so metadata
    /// (`kv_objs`/`kv_slots`), names, and roots stay in the question's single [`Dec`] while
    /// keeping `exprs`/`levels`/`rev` isolated from the uninstantiated template object.
    fn expr_with_lsubst(
        &mut self,
        st: &mut Local<'_>,
        root: &Obj,
        lsubst: Vec<(Name, LevelId)>,
    ) -> Option<ExprId> {
        let saved_exprs = std::mem::take(&mut self.exprs);
        let saved_levels = std::mem::take(&mut self.levels);
        let saved_lsubst = std::mem::replace(&mut self.lsubst, lsubst);
        let saved_fresh_limit = self.fresh_limit.take();
        let res = self.expr(st, root);
        self.fresh_limit = saved_fresh_limit;
        self.lsubst = saved_lsubst;
        self.levels = saved_levels;
        self.exprs = saved_exprs;
        res
    }

    /// A new question: its local context and metavariable context.
    fn begin(
        &mut self,
        lctx: lean_types::lean::local_context::LocalContext,
        mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    ) {
        self.fresh = 0;
        self.fresh_limit = None;
        self.collect_limit = None;
        self.allow_foreign_fvars = false;
        if !lctx.as_obj().ptr_eq(self.lctx.as_obj()) {
            self.lctx_epoch = self.lctx_epoch.wrapping_add(1);
            if self.lctx_epoch == 0 {
                self.closure_checked.fill(0);
                self.lctx_epoch = 1;
            }
        }
        self.lctx = lctx;
        let same_mctx = match (&self.mctx, &mctx) {
            (Some(prev), Some(cur)) => prev.as_obj().ptr_eq(cur.as_obj()),
            (None, None) => true,
            _ => false,
        };
        if !same_mctx && let Some(ref mc) = mctx {
            use lean_types::lean::metavar_context::MetavarContextApi as _;
            use slean_rt::containers::PersistentHashMapExt as _;
            let dm = mc.d_assignment().as_obj();
            if !self.d_assign_empty.0.as_ref().is_some_and(|o| o.ptr_eq(dm)) {
                self.d_assign_empty = (Some(dm.clone()), mc.d_assignment().is_empty());
            }
            let em = mc.e_assignment().as_obj();
            if !self.e_assign_empty.0.as_ref().is_some_and(|o| o.ptr_eq(em)) {
                self.e_assign_empty = (Some(em.clone()), mc.e_assignment().is_empty());
            }
            let lm = mc.l_assignment().as_obj();
            if !self.l_assign_empty.0.as_ref().is_some_and(|o| o.ptr_eq(lm)) {
                self.l_assign_empty = (Some(lm.clone()), mc.l_assignment().is_empty());
            }
            let im = mc.instance_typed_m_vars().as_obj();
            if !self
                .inst_typed_empty
                .0
                .as_ref()
                .is_some_and(|o| o.ptr_eq(im))
            {
                self.inst_typed_empty = (Some(im.clone()), mc.instance_typed_m_vars().is_empty());
            }
        }
        if !same_mctx {
            self.mctx = mctx;
        }
        self.mvars.clear();
        self.lmvars.clear();
        self.eassigned.clear();
        self.lassigned.clear();
        self.seen.next_question();
        self.seen_levels.next_question();
        self.collected_fvars.next_question();
        self.delayed.clear();
        self.delayed_assigns.clear();
    }

    /// Registers for the question what the decoded terms `roots` mention, reading the question's
    /// contexts: each metavariable's declaration and value, each universe metavariable's depth
    /// and value, each free variable's declaration (decoded once). `None` on a free variable
    /// missing from the local context.
    fn collect(&mut self, st: &mut Local<'_>, roots: &[ExprId]) -> Option<()> {
        let mut stack = std::mem::take(&mut self.collect_stack);
        stack.clear();
        stack.extend_from_slice(roots);
        // What it visits, against `collect_limit`: each term taken off the stack, each closure's
        // entries, each universe level `collect_level` walks.
        let limit = self.collect_limit.unwrap_or(usize::MAX);
        let mut visits = 0usize;
        let levels_before = self.level_visits;
        while let Some(e) = stack.pop() {
            visits += 1;
            if visits.saturating_add(self.level_visits - levels_before) > limit {
                return None;
            }
            let n = st.expr(e);
            if !(n.has_mvar() || n.has_fvar()) || !self.seen.insert(e) {
                continue;
            }
            match st.expr_view(e) {
                TExprView::MVar(n) => self.register_mvar(st, e, n, &mut stack)?,
                TExprView::FVar(FVarId(k)) if k & FOREIGN_FVAR != 0 => {
                    if self.lazy_fvars {
                        continue;
                    }
                    let j = k & !FOREIGN_FVAR;
                    if self.collected_fvars.contains(j) {
                        continue;
                    }
                    self.ensure_fvar_closure(st, j as usize)?;
                    let Some(c) = self.fvar_closures.get(j as usize).and_then(|o| o.as_ref())
                    else {
                        self.collected_fvars.insert_slice(&[j]);
                        continue;
                    };
                    let (mvars_len, levels_len, fvars_len) =
                        (c.mvars.len(), c.levels.len(), c.fvars.len());
                    visits = visits.saturating_add(mvars_len + levels_len + fvars_len);
                    if visits.saturating_add(self.level_visits - levels_before) > limit {
                        return None;
                    }
                    stack.extend(c.mvars.iter().copied());
                    self.collected_fvars.insert_slice(&c.fvars);
                    if levels_len > 0 {
                        let c = c.clone();
                        for &l in &c.levels {
                            self.collect_level(st, l);
                        }
                    }
                }
                TExprView::Sort(l) => {
                    if st.level(l).has_mvar() {
                        self.collect_level(st, l);
                    }
                }
                TExprView::Const(_, ls) => {
                    let len = st.levels(ls).len();
                    for i in 0..len {
                        let l = st.levels(ls)[i];
                        if st.level(l).has_mvar() {
                            self.collect_level(st, l);
                        }
                    }
                }
                TExprView::App(f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                TExprView::Lam(_, t, b, _) | TExprView::Pi(_, t, b, _) => {
                    stack.push(t);
                    stack.push(b);
                }
                TExprView::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                TExprView::MData(_, x) | TExprView::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        self.collect_stack = stack;
        Some(())
    }

    /// Decodes and registers ONLY demanded foreign free variable `j` itself (no recursive
    /// `fvar_closure`): child free variables mentioned in `d.ty`/`d.value` stay lazy until
    /// `MetaCtx::foreign_local_decl` is called on them.
    fn collect_one_fvar(&mut self, st: &mut Local<'_>, j: u32) -> Option<()> {
        if self.collected_fvars.contains(j) {
            return Some(());
        }
        let Some(d) = self.fvar_decl(st, j as usize) else {
            if self.allow_foreign_fvars {
                self.collected_fvars.insert_slice(&[j]);
                return Some(());
            }
            return None;
        };
        self.collected_fvars.insert_slice(&[j]);
        let mut roots = [d.ty, d.ty];
        let mut n = 0usize;
        if st.expr(d.ty).has_mvar() {
            roots[n] = d.ty;
            n += 1;
        }
        if let Some(v) = d.value
            && st.expr(v).has_mvar()
        {
            roots[n] = v;
            n += 1;
        }
        if n > 0 {
            let _ = self.collect(st, &roots[..n]);
        }
        Some(())
    }

    /// Ensures `self.fvar_closures[k]` is computed and valid for `self.lctx_epoch`, returning its
    /// version with zero `Rc::clone` on cache hits and O(1) `PersistentArray::get` validation.
    fn ensure_fvar_closure(&mut self, st: &mut Local<'_>, k: usize) -> Option<u64> {
        let question = self.lctx_epoch;
        if let Some(Some(c)) = self.fvar_closures.get(k) {
            let expected_decl = c.decl;
            let cached_decl_matches = self
                .fvar_decl_objs
                .get(k)
                .and_then(|o| o.as_ref())
                .is_some_and(|o| o.addr() == expected_decl);
            if cached_decl_matches && self.closure_checked[k] == question {
                return Some(c.version);
            }
            let decl_index = c.decl_index;
            let version = c.version;
            if cached_decl_matches && self.decl_addr_matches(k, expected_decl, decl_index) {
                let n_children = c.children.len();
                if n_children == 0 {
                    self.closure_checked[k] = question;
                    return Some(version);
                }
                let c = c.clone();
                if c.children
                    .iter()
                    .all(|&(j, v)| self.ensure_fvar_closure(st, j as usize) == Some(v))
                {
                    self.closure_checked[k] = question;
                    return Some(version);
                }
            }
        }
        self.fvar_closure(st, k).map(|c| c.version)
    }

    /// Fast O(1) check whether free variable `k`'s current declaration object has address
    /// `expected`: tries `lctx.decls[decl_index]` (2 array loads, zero `Name` hashing) before
    /// falling back to `lctx.fvar_id_to_decl().find(id)`.
    #[inline]
    fn decl_addr_matches(&self, k: usize, expected: usize, decl_index: Option<usize>) -> bool {
        if let Some(idx) = decl_index {
            use slean_rt::containers::PersistentArrayExt;
            if let Some(d) = PersistentArrayExt::get(self.lctx.decls(), idx).and_then(|o| o.get())
                && d.as_obj().addr() == expected
            {
                return true;
            }
        }
        self.decl_addr(k) == Some(expected)
    }

    /// What the declaration of the question's free variable `k` reaches ([`FVarClosure`]). The
    /// one computed before stands while the declaration is the same object and the closures of
    /// the variables it names are the ones merged into it; checked once a local context.
    fn fvar_closure(&mut self, st: &mut Local<'_>, k: usize) -> Option<std::rc::Rc<FVarClosure>> {
        let question = self.lctx_epoch;
        if let Some(Some(c)) = self.fvar_closures.get(k) {
            let cached_decl_matches = self
                .fvar_decl_objs
                .get(k)
                .and_then(|o| o.as_ref())
                .is_some_and(|o| o.addr() == c.decl);
            if cached_decl_matches && self.closure_checked[k] == question {
                return Some(c.clone());
            }
            let c = c.clone();
            if cached_decl_matches
                && self.decl_addr_matches(k, c.decl, c.decl_index)
                && c.children
                    .iter()
                    .all(|&(j, v)| self.ensure_fvar_closure(st, j as usize) == Some(v))
            {
                self.closure_checked[k] = question;
                return Some(c);
            }
        }
        let Some(d) = self.fvar_decl(st, k) else {
            if self.allow_foreign_fvars {
                let c = std::rc::Rc::new(FVarClosure {
                    decl: 0,
                    decl_index: None,
                    version: 0,
                    mvars: Vec::new(),
                    levels: Vec::new(),
                    fvars: vec![k as u32],
                    children: Vec::new(),
                });
                return Some(c);
            }
            return None;
        };
        let decl_obj = self.fvar_decl_objs.get(k)?.as_ref()?;
        let decl = decl_obj.addr();
        let decl_index = {
            let ld = <lean_types::lean::local_context::LocalDecl as Value>::cast_ref(decl_obj);
            match ld.view() {
                LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                    index.to_u64().map(|i| i as usize)
                }
            }
        };
        // Fast path: closed local declaration with no value (`n : Nat`, `b : Bool`, `p : Prop`).
        if d.value.is_none() && !(st.expr(d.ty).has_mvar() || st.expr(d.ty).has_fvar()) {
            self.closure_versions += 1;
            let c = std::rc::Rc::new(FVarClosure {
                mvars: Vec::new(),
                levels: Vec::new(),
                fvars: vec![k as u32],
                decl,
                decl_index,
                children: Vec::new(),
                version: self.closure_versions,
            });
            if self.fvar_closures.len() <= k {
                self.fvar_closures.resize(k + 1, None);
                self.closure_checked.resize(k + 1, 0);
            }
            self.fvar_closures[k] = Some(c.clone());
            self.closure_checked[k] = question;
            return Some(c);
        }
        let mut mvars = Vec::new();
        let mut levels = Vec::new();
        let mut fvars = vec![k as u32];
        let mut children = Vec::new();
        let mut seen = std::mem::take(&mut self.fvar_seen);
        seen.next_question();
        let mut stack = std::mem::take(&mut self.fvar_stack);
        stack.clear();
        stack.push(d.ty);
        stack.extend(d.value);
        while let Some(e) = stack.pop() {
            let n = st.expr(e);
            if !(n.has_mvar() || n.has_fvar()) || !seen.insert(e) {
                continue;
            }
            match st.expr_view(e) {
                TExprView::MVar(_) => mvars.push(e),
                TExprView::FVar(FVarId(k2)) if k2 & FOREIGN_FVAR != 0 => {
                    let j = k2 & !FOREIGN_FVAR;
                    let c = match self.fvar_closure(st, j as usize) {
                        Some(c) => c,
                        None => {
                            self.fvar_seen = seen;
                            self.fvar_stack = stack;
                            return None;
                        }
                    };
                    mvars.extend(c.mvars.iter().copied());
                    levels.extend(c.levels.iter().copied());
                    fvars.extend(c.fvars.iter().copied());
                    children.push((j, c.version));
                }
                TExprView::Sort(l) => {
                    if st.level(l).has_mvar() {
                        levels.push(l);
                    }
                }
                TExprView::Const(_, ls) => {
                    for &l in st.levels(ls) {
                        if st.level(l).has_mvar() {
                            levels.push(l);
                        }
                    }
                }
                TExprView::App(f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                TExprView::Lam(_, t, b, _) | TExprView::Pi(_, t, b, _) => {
                    stack.push(t);
                    stack.push(b);
                }
                TExprView::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                TExprView::MData(_, x) | TExprView::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        self.fvar_seen = seen;
        self.fvar_stack = stack;
        mvars.sort_unstable();
        mvars.dedup();
        levels.sort_unstable();
        levels.dedup();
        fvars.sort_unstable();
        fvars.dedup();
        children.sort_unstable();
        children.dedup();
        self.closure_versions += 1;
        let c = std::rc::Rc::new(FVarClosure {
            mvars,
            levels,
            fvars,
            decl,
            decl_index,
            children,
            version: self.closure_versions,
        });
        if self.fvar_closures.len() <= k {
            self.fvar_closures.resize(k + 1, None);
            self.closure_checked.resize(k + 1, 0);
        }
        self.fvar_closures[k] = Some(c.clone());
        self.closure_checked[k] = question;
        Some(c)
    }

    /// The address of the declaration object [`Dec::fvar_decl`] reads for free variable `k`
    /// now: the question's local context's, else the one decoded before.
    fn decl_addr(&self, k: usize) -> Option<usize> {
        let fv = self.fvar_objs.get(k)?;
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv);
        match self.lctx.fvar_id_to_decl().find(id) {
            Some(d) => Some(d.as_obj().addr()),
            None => self.fvar_decl_objs.get(k)?.as_ref().map(Obj::addr),
        }
    }

    /// The metavariable `e` (named `n`): its declaration and value in the question's context.
    /// A delayed-assigned metavariable gets no declaration: the engine declines at it
    /// (`expandDelayedAssigned?`).
    fn register_mvar(
        &mut self,
        st: &mut Local<'_>,
        e: ExprId,
        n: NameId,
        stack: &mut Vec<ExprId>,
    ) -> Option<()> {
        let (Some(mctx), Some(id)) = (self.mctx.clone(), self.mvar_ids.get(&n).cloned()) else {
            return Some(());
        };
        if !self.d_assign_empty.1
            && let Some(da) = crate::meta::meta_basic::mctx_delayed_assignment(&mctx, &id)
        {
            use lean_types::lean::expr::ExprView;
            use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
            self.delayed.insert(e);
            let mut fvars = Vec::with_capacity(da.fvars().len());
            for fv in da.fvars().iter() {
                let ExprView::Fvar { fvar_id } = fv.view() else {
                    return Some(());
                };
                let k = self.fvar_ordinal(st, fvar_id.as_obj());
                fvars.push(st.mk_fvar(FVarId(FOREIGN_FVAR | k)));
            }
            let pid = da.mvar_id_pending().clone();
            let pn = self.name(st, pid.as_obj());
            self.mvar_ids.entry(pn).or_insert(pid);
            let pending = st.mk_mvar(pn);
            stack.push(pending);
            self.delayed_assigns
                .insert(e, slean_meta_arena::DelayedAssign { fvars, pending });
        }
        let Some(d) = crate::meta::meta_basic::mctx_find_decl(&mctx, &id) else {
            return Some(());
        };
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let d_addr = d.as_obj().addr();
        let (ty, user_name, kind, depth, num_scope_args) =
            if let Some(&(_, ty, un, kind, depth, nsa)) = self.decoded_mvar_decls.get(&d_addr) {
                (ty, un, kind, depth, nsa)
            } else {
                // Register free variables in `d.lctx()` once per distinct `MetavarDecl` object.
                if !d.lctx().as_obj().ptr_eq(self.lctx.as_obj()) {
                    let _ = self.lctx_list(st, d.lctx());
                }
                let ty = self.expr(st, d.r#type().as_obj())?;
                let un = self.name(st, d.user_name().as_obj());
                let kind = d.kind() as u8;
                let depth = d.depth().to_u64().unwrap_or(0) as u32;
                let nsa = d.num_scope_args().to_u64().unwrap_or(0) as u32;
                if self.decoded_mvar_decls.len() >= 4096 {
                    self.decoded_mvar_decls.clear();
                }
                self.decoded_mvar_decls
                    .insert(d_addr, (d.as_obj().clone(), ty, un, kind, depth, nsa));
                (ty, un, kind, depth, nsa)
            };
        stack.push(ty);
        let instance_typed = !self.inst_typed_empty.1 && mctx.instance_typed_m_vars().contains(&id);
        self.mvars.push(MVarInfo {
            term: e,
            ty,
            user_name,
            lctx: d.lctx().clone(),
            id: id.clone(),
            kind,
            depth,
            num_scope_args,
            instance_typed,
        });
        if !self.e_assign_empty.1
            && let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(&mctx, &id)
        {
            let vid = self.expr(st, v.as_obj())?;
            self.eassigned.insert(e, vid);
            stack.push(vid);
        }
        Some(())
    }

    /// The universe metavariables of `l`: their depths and values in the question's context.
    fn collect_level(&mut self, st: &mut Local<'_>, l: LevelId) {
        let mut stack = std::mem::take(&mut self.level_stack);
        stack.clear();
        stack.push(l);
        while let Some(l) = stack.pop() {
            self.level_visits += 1;
            if !st.level(l).has_mvar() || !self.seen_levels.insert(l) {
                continue;
            }
            match st.level_view(l) {
                TLevelView::Succ(a) => stack.push(a),
                TLevelView::Max(a, b) | TLevelView::IMax(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                TLevelView::MVar(n) => {
                    let (Some(mctx), Some(id)) =
                        (self.mctx.clone(), self.lmvar_ids.get(&n).cloned())
                    else {
                        continue;
                    };
                    use lean_types::lean::metavar_context::MetavarContextApi as _;
                    use slean_rt::containers::PersistentHashMapExt as _;
                    let decls = mctx.l_decls().as_obj();
                    if !self.ldepths.0.as_ref().is_some_and(|o| o.ptr_eq(decls)) {
                        self.ldepths = (Some(decls.clone()), FxHashMap::default());
                    }
                    let depth = match self.ldepths.1.get(&n) {
                        Some(&d) => d,
                        None => {
                            let d =
                                crate::data::vocab::metavar_context::find_level_depth_q(&mctx, &id)
                                    .get()
                                    .map_or(0, |d| d.to_u64().unwrap_or(0) as u32);
                            self.ldepths.1.insert(n, d);
                            d
                        }
                    };
                    self.lmvars.push(LMVarInfo { level: l, depth });
                    let values = mctx.l_assignment().as_obj();
                    if !self.lvalues.0.as_ref().is_some_and(|o| o.ptr_eq(values)) {
                        self.lvalues = (Some(values.clone()), FxHashMap::default());
                    }
                    let value = match self.lvalues.1.get(&n) {
                        Some(&v) => v,
                        None => {
                            let v = mctx.l_assignment().find(&id).cloned().map(|v| {
                                self.roots.push(v.as_obj().clone());
                                self.level(st, &v)
                            });
                            self.lvalues.1.insert(n, v);
                            v
                        }
                    };
                    if let Some(vid) = value {
                        self.lassigned.insert(l, vid);
                        stack.push(vid);
                    }
                }
                _ => {}
            }
        }
        self.level_stack = stack;
    }

    /// Decodes one `LocalDecl` to its fvar ordinal and registers it in `outside_decls` once per
    /// immutable `LocalDecl` object address.
    #[inline]
    fn decl_ordinal(
        &mut self,
        st: &mut Local<'_>,
        d: &lean_types::lean::local_context::LocalDecl,
    ) -> u32 {
        let addr = d.as_obj().addr();
        if let Some(&(_, k)) = self.decl_ordinals.get(&addr) {
            return k;
        }
        let k = match d.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                self.fvar_ordinal(st, fvar_id.as_obj())
            }
            LocalDeclView::_Phantom(..) => unreachable!(),
        };
        let ds = self.outside_decls.entry(k).or_default();
        if ds.len() < OUTSIDE_DECLS_MAX && !ds.iter().any(|x| x.ptr_eq(d.as_obj())) {
            ds.push(d.as_obj().clone());
        }
        if self.decl_ordinals.len() >= 4096 {
            self.decl_ordinals.clear();
        }
        self.decl_ordinals.insert(addr, (d.as_obj().clone(), k));
        k
    }

    /// Memoized ordinal list of an immutable `PersistentArrayNode<Option<LocalDecl>>`.
    fn lctx_node_ordinals(
        &mut self,
        st: &mut Local<'_>,
        node: &lean_types::lean::data::persistent_array::PersistentArrayNode<
            lean_types::Option<lean_types::lean::local_context::LocalDecl>,
        >,
    ) -> std::rc::Rc<[u32]> {
        use lean_types::lean::data::persistent_array::PersistentArrayNodeView;
        let addr = node.as_obj().addr();
        if let Some((_, l)) = self.lctx_nodes.get(&addr) {
            return l.clone();
        }
        let mut out = Vec::new();
        match node.view() {
            PersistentArrayNodeView::Node { cs } => {
                for c in cs.iter() {
                    let sub = self.lctx_node_ordinals(st, c);
                    out.extend_from_slice(&sub);
                }
            }
            PersistentArrayNodeView::Leaf { vs } => {
                out.reserve(vs.len());
                for v in vs.iter() {
                    if let Some(d) = v.get() {
                        out.push(self.decl_ordinal(st, d));
                    }
                }
            }
            PersistentArrayNodeView::_Phantom(..) => unreachable!(),
        }
        let rc: std::rc::Rc<[u32]> = out.into();
        if self.lctx_nodes.len() >= 2048 {
            self.lctx_nodes.clear();
        }
        self.lctx_nodes
            .insert(addr, (node.as_obj().clone(), rc.clone()));
        rc
    }

    /// Returns `recorded_hints_tree(env)` cached by `env.base()` pointer identity.
    pub(super) fn hints_tree(
        &mut self,
        env: &lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::meta::discr_tree::types::DiscrTree<Name> {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        let base = env.base().as_obj();
        if let Some((b, t)) = &self.hints_cache
            && b.ptr_eq(base)
        {
            return t.clone();
        }
        let t = crate::meta::unification_hint::recorded_hints_tree(env);
        self.hints_cache = Some((base.clone(), t.clone()));
        t
    }

    /// Returns `name_kept(st, prefix)` with a 1-pointer fast path for `NameGen.prefix`.
    #[inline]
    fn ngen_prefix_id(&mut self, st: &mut Local<'_>, prefix: &Obj) -> NameId {
        if let Some((p, id)) = &self.last_ngen_prefix
            && p.ptr_eq(prefix)
        {
            return *id;
        }
        let id = self.name_kept(st, prefix);
        self.last_ngen_prefix = Some((prefix.clone(), id));
        id
    }

    /// The free variables of the local context `lctx` in order (numbered as decoded ones), using
    /// structural `PersistentArrayNode` sharing so sequential `do`-block extensions are O(log_32 n).
    fn lctx_list(
        &mut self,
        st: &mut Local<'_>,
        lctx: &lean_types::lean::local_context::LocalContext,
    ) -> std::rc::Rc<[u32]> {
        if let Some((o, l)) = &self.last_lctx_list
            && o.ptr_eq(lctx.as_obj())
        {
            return l.clone();
        }
        if let Some((_, l, _)) = self.lctx_lists.get(&lctx.as_obj().addr()) {
            let l = l.clone();
            self.last_lctx_list = Some((lctx.as_obj().clone(), l.clone()));
            return l;
        }
        use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
        let ds = lctx.decls();
        let root_ords = self.lctx_node_ordinals(st, ds.root());
        let tail = ds.tail();
        let l: std::rc::Rc<[u32]> = if tail.is_empty() {
            root_ords
        } else {
            let mut out = Vec::with_capacity(root_ords.len() + tail.len());
            out.extend_from_slice(&root_ords);
            for v in tail.iter() {
                if let Some(d) = v.get() {
                    out.push(self.decl_ordinal(st, d));
                }
            }
            out.into()
        };
        let scope = slean_meta_arena::ScopeSet::new(l.clone());
        if self.lctx_lists.len() >= 2048 {
            self.lctx_lists.clear();
        }
        self.lctx_lists.insert(
            lctx.as_obj().addr(),
            (lctx.as_obj().clone(), l.clone(), scope),
        );
        self.last_lctx_list = Some((lctx.as_obj().clone(), l.clone()));
        l
    }

    /// [`Dec::lctx_list`] and its lazy [`ScopeSet`], made once per local context with zero eager
    /// hash-set allocation.
    pub(crate) fn lctx_scope(
        &mut self,
        st: &mut Local<'_>,
        lctx: &lean_types::lean::local_context::LocalContext,
    ) -> (std::rc::Rc<[u32]>, slean_meta_arena::ScopeSet) {
        let addr = lctx.as_obj().addr();
        if let Some((_, l, s)) = self.lctx_lists.get(&addr) {
            return (l.clone(), s.clone());
        }
        let _ = self.lctx_list(st, lctx);
        let (_, l, s) = self.lctx_lists.get(&addr).expect("just inserted");
        (l.clone(), s.clone())
    }

    /// [`Dec::name`] of a name no decoded term holds: the object is kept, so that its address
    /// keeps naming it.
    fn name_kept(&mut self, st: &mut Local<'_>, n: &Obj) -> NameId {
        if !self.names.contains_key(&n.addr()) {
            self.roots.push(n.clone());
        }
        self.name(st, n)
    }

    fn name(&mut self, st: &mut Local<'_>, n: &Obj) -> NameId {
        if n.is_scalar() {
            return NameId::ANONYMOUS;
        }
        if let Some(&(_, id)) = self.names.get(&n.addr()) {
            return id;
        }
        let nn = <Name as Value>::cast_ref(n);
        let id = match nn.view() {
            NameView::Anonymous => NameId::ANONYMOUS,
            NameView::Str { pre, str: s } => {
                let p = self.name(st, pre.as_obj());
                slean_kernel_lean::nbe_bridge::intern_name_str(st, p, s.as_str())
            }
            NameView::Num { pre, i } => {
                let p = self.name(st, pre.as_obj());
                st.intern_name(TNameView::Num(p, i.to_u64().unwrap_or(u64::MAX)))
            }
        };
        self.names.insert(n.addr(), (n.clone(), id));
        id
    }

    fn level(&mut self, st: &mut Local<'_>, l: &Level) -> LevelId {
        if l.as_obj().is_scalar() {
            return LevelId::ZERO;
        }
        if let Some(&(_, id)) = self.levels.get(&l.as_obj().addr()) {
            return id;
        }
        let v = match l.view() {
            LevelView::Zero => TLevelView::Zero,
            LevelView::Succ { a0 } => TLevelView::Succ(self.level(st, a0)),
            // At universe levels ([`Dec::lsubst`]: `instantiateValueLevelParams`), a `max` or
            // `imax` with a parameter is rebuilt as `Level.substParams` does (`mkLevelMax'`).
            LevelView::Max { a0, a1 } => {
                let (a, b) = (self.level(st, a0), self.level(st, a1));
                if !self.lsubst.is_empty() && l.has_param() {
                    let id = slean_kernel::mk_level_max_prime(st, a, b);
                    self.levels
                        .insert(l.as_obj().addr(), (l.as_obj().clone(), id));
                    return id;
                }
                TLevelView::Max(a, b)
            }
            LevelView::Imax { a0, a1 } => {
                let (a, b) = (self.level(st, a0), self.level(st, a1));
                if !self.lsubst.is_empty() && l.has_param() {
                    let id = slean_kernel::mk_level_imax_prime(st, a, b);
                    self.levels
                        .insert(l.as_obj().addr(), (l.as_obj().clone(), id));
                    return id;
                }
                TLevelView::IMax(a, b)
            }
            LevelView::Param { a0 } => {
                if let Some((_, id)) = self.lsubst.iter().find(|(n, _)| n == a0) {
                    let id = *id;
                    self.levels
                        .insert(l.as_obj().addr(), (l.as_obj().clone(), id));
                    return id;
                }
                TLevelView::Param(self.name(st, a0.as_obj()))
            }
            LevelView::Mvar { a0 } => {
                let n = self.name(st, a0.as_obj());
                self.lmvar_ids.entry(n).or_insert_with(|| a0.clone());
                TLevelView::MVar(n)
            }
        };
        let id = st.intern_level(v);
        self.levels
            .insert(l.as_obj().addr(), (l.as_obj().clone(), id));
        id
    }

    #[inline]
    fn record_rev(&mut self, id: ExprId, o: &Obj) {
        // Under a non-empty `lsubst` (e.g. `_sunfold` instantiation), the Lean object `o` still
        // carries the uninstantiated universe parameters and does NOT equal `id`.
        if !self.lsubst.is_empty() {
            return;
        }
        let raw = id.raw();
        if raw & slean_term::LOCAL_BIT != 0 {
            let idx = (raw & !slean_term::LOCAL_BIT) as usize;
            if idx >= self.rev_local.len() {
                self.rev_local.resize(idx + 1, None);
            }
            if self.rev_local[idx].is_none() {
                self.rev_local[idx] = Some(o.clone());
            }
        } else {
            self.rev.entry(id).or_insert_with(|| o.clone());
        }
    }

    #[inline]
    fn intern_const_levels(
        &mut self,
        st: &mut Local<'_>,
        us: &lean_types::List<Level>,
    ) -> slean_term::LevelsId {
        if us.is_nil() {
            return slean_term::LevelsId::EMPTY;
        }
        let mut buf = [LevelId::ZERO; 8];
        let mut n = 0usize;
        let mut overflow: Option<Vec<LevelId>> = None;
        for l in us.iter() {
            let id = self.level(st, l);
            if let Some(ref mut v) = overflow {
                v.push(id);
            } else if n < buf.len() {
                buf[n] = id;
                n += 1;
            } else {
                let mut v = Vec::with_capacity(16);
                v.extend_from_slice(&buf);
                v.push(id);
                overflow = Some(v);
            }
        }
        match overflow {
            Some(v) => st.intern_levels(&v),
            None => st.intern_levels(&buf[..n]),
        }
    }

    #[inline]
    fn decode_mdata_kv(
        &mut self,
        st: &mut Local<'_>,
        e: &Expr,
        data_0: &Obj,
    ) -> slean_term::MDataId {
        let exact = [
            N_SUNFOLD_MATCH.get(),
            N_SUNFOLD_MATCH_ALT.get(),
            N_INACCESSIBLE.get(),
        ]
        .into_iter()
        .find(|kind| {
            crate::data::vocab::expr3::annotation_q(kind, e)
                .get()
                .is_some()
        });
        let kv = match exact {
            Some(kind) => KVMap(vec![(self.name(st, kind.as_obj()), DataValue::Bool(true))]),
            None => {
                let mut v = Vec::with_capacity(2);
                if crate::data::vocab::expr3::pattern_with_ref_q(e)
                    .get()
                    .is_some()
                {
                    let n = self.name(st, N_PAT_WITH_REF.get().as_obj());
                    v.push((n, DataValue::Bool(true)));
                }
                let slot = self.kv_slot(data_0);
                let n = self.name(st, N_SLEAN_KV.get().as_obj());
                v.push((n, DataValue::Nat(slean_term::NatValue::Small(slot))));
                KVMap(v)
            }
        };
        st.intern_mdata(kv)
    }

    /// The term, children first; `None` on a free variable missing from the local context.
    /// Uses direct recursion up to depth 96 (zero heap `stack`/`done` allocs and single `view()`
    /// dispatch per node), falling back to an explicit stack only for deeply nested terms.
    fn expr(&mut self, st: &mut Local<'_>, root: &Obj) -> Option<ExprId> {
        if let Some(&id) = self.exprs.get(&root.addr()) {
            return Some(id);
        }
        self.roots.push(root.clone());
        self.expr_rec_miss(st, root, 0)
    }

    #[inline]
    fn expr_rec(&mut self, st: &mut Local<'_>, o: &Obj, depth: u32) -> Option<ExprId> {
        if let Some(&id) = self.exprs.get(&o.addr()) {
            return Some(id);
        }
        if depth >= 96 {
            return self.expr_iter(st, o);
        }
        self.expr_rec_miss(st, o, depth)
    }

    fn expr_rec_miss(&mut self, st: &mut Local<'_>, o: &Obj, depth: u32) -> Option<ExprId> {
        let e = <Expr as Value>::cast_ref(o);
        let d = depth + 1;
        let v = match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                TExprView::BVar(de_bruijn_index.to_u64().unwrap_or(u64::MAX) as u32)
            }
            ExprView::Fvar { fvar_id } => {
                let k = self.fvar(st, fvar_id.as_obj())?;
                TExprView::FVar(FVarId(FOREIGN_FVAR | k))
            }
            ExprView::Mvar { mvar_id } => {
                let n = self.name(st, mvar_id.as_obj());
                self.mvar_ids.entry(n).or_insert_with(|| mvar_id.clone());
                TExprView::MVar(n)
            }
            ExprView::Sort { u } => TExprView::Sort(self.level(st, u)),
            ExprView::Const { decl_name, us } => {
                let n = self.name(st, decl_name.as_obj());
                let ls = self.intern_const_levels(st, us);
                TExprView::Const(n, ls)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.expr_rec(st, r#fn.as_obj(), d)?;
                let a = self.expr_rec(st, arg.as_obj(), d)?;
                TExprView::App(f, a)
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = self.expr_rec(st, binder_type.as_obj(), d)?;
                let b = self.expr_rec(st, body.as_obj(), d)?;
                let n = self.name(st, binder_name.as_obj());
                TExprView::Lam(n, ty, b, binder_info_of(binder_info as u8))
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty = self.expr_rec(st, binder_type.as_obj(), d)?;
                let b = self.expr_rec(st, body.as_obj(), d)?;
                let n = self.name(st, binder_name.as_obj());
                TExprView::Pi(n, ty, b, binder_info_of(binder_info as u8))
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let ty = self.expr_rec(st, r#type.as_obj(), d)?;
                let val = self.expr_rec(st, value.as_obj(), d)?;
                let b = self.expr_rec(st, body.as_obj(), d)?;
                let n = self.name(st, decl_name.as_obj());
                TExprView::Let(n, ty, val, b, nondep)
            }
            ExprView::Lit { a0 } => match a0.view() {
                lean_types::lean::expr::LiteralView::NatVal { val } => match val.to_u64() {
                    Some(v) => TExprView::NatSmall(v),
                    None => {
                        let limbs = val.limbs().expect("a big numeral's limbs");
                        self.fresh += 1;
                        let id = st.mk_nat_from_limbs(limbs);
                        self.exprs.insert(o.addr(), id);
                        self.record_rev(id, o);
                        return Some(id);
                    }
                },
                lean_types::lean::expr::LiteralView::StrVal { val } => {
                    TExprView::Str(st.intern_str(val.as_str()))
                }
            },
            ExprView::Mdata { data_0, expr } => {
                let inner = self.expr_rec(st, expr.as_obj(), d)?;
                let m = self.decode_mdata_kv(st, e, data_0.as_obj());
                TExprView::MData(m, inner)
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let inner = self.expr_rec(st, r#struct.as_obj(), d)?;
                let s = self.name(st, type_name.as_obj());
                TExprView::Proj(s, self.proj_idx(idx)?, inner)
            }
        };
        self.fresh += 1;
        if self.fresh_limit.is_some_and(|l| self.fresh > l) {
            return None;
        }
        let id = st.intern_expr(v);
        self.exprs.insert(o.addr(), id);
        self.record_rev(id, o);
        Some(id)
    }

    /// Explicit-stack fallback for terms nested deeper than 96 levels.
    fn expr_iter(&mut self, st: &mut Local<'_>, root: &Obj) -> Option<ExprId> {
        let mut stack: Vec<(&Obj, bool)> = vec![(root, false)];
        let mut done: Vec<ExprId> = Vec::new();
        while let Some((o, expanded)) = stack.pop() {
            let e = <Expr as Value>::cast_ref(o);
            if !expanded {
                if let Some(&id) = self.exprs.get(&o.addr()) {
                    done.push(id);
                    continue;
                }
                stack.push((o, true));
                match e.view() {
                    ExprView::App { r#fn, arg } => {
                        stack.push((arg.as_obj(), false));
                        stack.push((r#fn.as_obj(), false));
                    }
                    ExprView::Lam {
                        binder_type, body, ..
                    }
                    | ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push((body.as_obj(), false));
                        stack.push((binder_type.as_obj(), false));
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        stack.push((body.as_obj(), false));
                        stack.push((value.as_obj(), false));
                        stack.push((r#type.as_obj(), false));
                    }
                    ExprView::Mdata { expr, .. } => stack.push((expr.as_obj(), false)),
                    ExprView::Proj { r#struct, .. } => stack.push((r#struct.as_obj(), false)),
                    _ => {}
                }
                continue;
            }
            let pop = |done: &mut Vec<ExprId>, n: usize| -> [ExprId; 3] {
                let base = done.len() - n;
                let mut k = [ExprId::NONE; 3];
                k[..n].copy_from_slice(&done[base..]);
                done.truncate(base);
                k
            };
            let v = match e.view() {
                ExprView::Bvar { de_bruijn_index } => {
                    TExprView::BVar(de_bruijn_index.to_u64().unwrap_or(u64::MAX) as u32)
                }
                ExprView::Fvar { fvar_id } => {
                    let k = self.fvar(st, fvar_id.as_obj())?;
                    TExprView::FVar(FVarId(FOREIGN_FVAR | k))
                }
                ExprView::Mvar { mvar_id } => {
                    let n = self.name(st, mvar_id.as_obj());
                    self.mvar_ids.entry(n).or_insert_with(|| mvar_id.clone());
                    TExprView::MVar(n)
                }
                ExprView::Sort { u } => TExprView::Sort(self.level(st, u)),
                ExprView::Const { decl_name, us } => {
                    let n = self.name(st, decl_name.as_obj());
                    let ls = self.intern_const_levels(st, us);
                    TExprView::Const(n, ls)
                }
                ExprView::App { .. } => {
                    let k = pop(&mut done, 2);
                    TExprView::App(k[0], k[1])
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
                    let k = pop(&mut done, 2);
                    let n = self.name(st, binder_name.as_obj());
                    let bi = binder_info_of(binder_info as u8);
                    if matches!(e.view(), ExprView::Lam { .. }) {
                        TExprView::Lam(n, k[0], k[1], bi)
                    } else {
                        TExprView::Pi(n, k[0], k[1], bi)
                    }
                }
                ExprView::LetE {
                    decl_name, nondep, ..
                } => {
                    let k = pop(&mut done, 3);
                    let n = self.name(st, decl_name.as_obj());
                    TExprView::Let(n, k[0], k[1], k[2], nondep)
                }
                ExprView::Lit { a0 } => match a0.view() {
                    lean_types::lean::expr::LiteralView::NatVal { val } => match val.to_u64() {
                        Some(v) => TExprView::NatSmall(v),
                        None => {
                            let limbs = val.limbs().expect("a big numeral's limbs");
                            self.fresh += 1;
                            let id = st.mk_nat_from_limbs(limbs);
                            self.exprs.insert(o.addr(), id);
                            self.record_rev(id, o);
                            done.push(id);
                            continue;
                        }
                    },
                    lean_types::lean::expr::LiteralView::StrVal { val } => {
                        TExprView::Str(st.intern_str(val.as_str()))
                    }
                },
                ExprView::Mdata { data_0, .. } => {
                    let k = pop(&mut done, 1);
                    let m = self.decode_mdata_kv(st, e, data_0.as_obj());
                    TExprView::MData(m, k[0])
                }
                ExprView::Proj { type_name, idx, .. } => {
                    let k = pop(&mut done, 1);
                    let s = self.name(st, type_name.as_obj());
                    TExprView::Proj(s, self.proj_idx(idx)?, k[0])
                }
            };
            self.fresh += 1;
            if self.fresh_limit.is_some_and(|l| self.fresh > l) {
                return None;
            }
            let id = st.intern_expr(v);
            self.exprs.insert(o.addr(), id);
            self.record_rev(id, o);
            done.push(id);
        }
        done.pop()
    }

    /// The object term `e` was first decoded from, if the decoder decoded it.
    pub(crate) fn original(&self, e: ExprId) -> Option<Expr> {
        let raw = e.raw();
        if raw & slean_term::LOCAL_BIT != 0 {
            self.rev_local
                .get((raw & !slean_term::LOCAL_BIT) as usize)
                .and_then(|o| o.as_ref())
                .map(|o| <Expr as Value>::from_obj(o.clone()))
        } else {
            self.rev
                .get(&e)
                .map(|o| <Expr as Value>::from_obj(o.clone()))
        }
    }

    /// The number of the metadata map object `kv` ([`Dec::expr`]'s `_sleanKV` entries), the object
    /// kept: its address is its identity.
    fn kv_slot(&mut self, kv: &Obj) -> u64 {
        if let Some(&s) = self.kv_slots.get(&kv.addr())
            && (s as usize) < self.kv_objs.len()
        {
            return s;
        }
        self.roots.push(kv.clone());
        let s = self.kv_objs.len() as u64;
        self.kv_objs.push(kv.clone());
        self.kv_slots.insert(kv.addr(), s);
        s
    }

    /// The number of free variable `fv`, registered when new (without a declaration: for a
    /// variable a metavariable's local context names).
    fn fvar_ordinal(&mut self, st: &mut Local<'_>, fv: &Obj) -> u32 {
        if let Some(&k) = self.fvars.get(&fv.addr()) {
            return k;
        }
        // One free variable may be several objects (an `FVarId` built again from its name): it
        // is the same variable when its name is, as `LocalContext.isSubPrefixOf` compares
        // them. The object is kept: it is recorded by address.
        self.roots.push(fv.clone());
        let n = self.name(st, fv);
        let k = match self.fvar_names.get(&n) {
            Some(&k) => k,
            None => {
                let k = self.fvar_objs.len() as u32;
                self.fvar_objs.push(fv.clone());
                self.fvar_names.insert(n, k);
                k
            }
        };
        self.fvars.insert(fv.addr(), k);
        k
    }

    /// The number of free variable `fv`; `None` when it is new and the local context lacks it.
    fn fvar(&mut self, st: &mut Local<'_>, fv: &Obj) -> Option<u32> {
        if let Some(&k) = self.fvars.get(&fv.addr()) {
            return Some(k);
        }
        self.roots.push(fv.clone());
        let n = self.name(st, fv);
        if !self.fvar_names.contains_key(&n) && !self.allow_foreign_fvars {
            let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv);
            self.lctx.fvar_id_to_decl().find(id)?;
        }
        Some(self.fvar_ordinal(st, fv))
    }

    /// The declaration of free variable `k` in the question's local context: decoded when it is
    /// another object than the one decoded before; the one decoded before when the context
    /// lacks the variable (`None` when there is none).
    fn fvar_decl(&mut self, st: &mut Local<'_>, k: usize) -> Option<LocalDecl> {
        let fv = self.fvar_objs.get(k)?.clone();
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(&fv);
        if self.fvar_decls.len() <= k {
            self.fvar_decls.resize(k + 1, None);
        }
        if self.fvar_decl_objs.len() <= k {
            self.fvar_decl_objs.resize(k + 1, None);
        }
        let d = match self.lctx.fvar_id_to_decl().find(id).cloned() {
            Some(d) => d,
            None => {
                if self.fvar_decls[k].is_some() {
                    return self.fvar_decls[k];
                }
                let (decl, o) = self.outside_decl(st, k as u32)?;
                self.roots.push(o.clone());
                self.fvar_decls[k] = Some(decl);
                self.fvar_decl_objs[k] = Some(o);
                if k < self.fvar_closures.len() {
                    self.fvar_closures[k] = None;
                    self.closure_checked[k] = 0;
                }
                return Some(decl);
            }
        };
        if let (Some(old), Some(o)) = (self.fvar_decls[k], &self.fvar_decl_objs[k])
            && o.ptr_eq(d.as_obj())
        {
            return Some(old);
        }
        // Kept: its user name is recorded by address.
        self.roots.push(d.as_obj().clone());
        let decl = self.decode_local_decl(st, &d)?;
        self.fvar_decls[k] = Some(decl);
        self.fvar_decl_objs[k] = Some(d.as_obj().clone());
        if k < self.fvar_closures.len() {
            self.fvar_closures[k] = None;
            self.closure_checked[k] = 0;
        }
        Some(decl)
    }

    /// The declaration of the variable `k` the question's local context lacks (a binder of another
    /// goal's context), from the question's metavariables' local contexts that declare it: when
    /// they all decode to the same declaration (one declaration is often several objects, one per
    /// local context built afresh).
    fn outside_decl(&mut self, st: &mut Local<'_>, k: u32) -> Option<(LocalDecl, Obj)> {
        let ds = self.outside_decls.get(&k).cloned().unwrap_or_default();
        let mut found: Option<(LocalDecl, Obj)> = None;
        for o in ds {
            let d = <lean_types::lean::local_context::LocalDecl as Value>::cast_ref(&o).clone();
            let decl = self.decode_local_decl(st, &d)?;
            match &found {
                Some((f, _)) if (f.ty, f.value, f.bi) != (decl.ty, decl.value, decl.bi) => {
                    return None;
                }
                Some(_) => {}
                None => found = Some((decl, o)),
            }
        }
        found
    }

    /// The local declaration `d`, decoded.
    fn decode_local_decl(
        &mut self,
        st: &mut Local<'_>,
        d: &lean_types::lean::local_context::LocalDecl,
    ) -> Option<LocalDecl> {
        Some(match d.view() {
            LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                ..
            } => LocalDecl {
                name: self.name(st, user_name.as_obj()),
                ty: self.expr(st, r#type.as_obj())?,
                value: None,
                bi: binder_info_of(bi as u8),
            },
            LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                ..
            } => LocalDecl {
                name: self.name(st, user_name.as_obj()),
                ty: self.expr(st, r#type.as_obj())?,
                value: Some(self.expr(st, value.as_obj())?),
                bi: TBinderInfo::Default,
            },
        })
    }
}

fn binder_info_of(b: u8) -> TBinderInfo {
    match b {
        0 => TBinderInfo::Default,
        1 => TBinderInfo::Implicit,
        2 => TBinderInfo::StrictImplicit,
        _ => TBinderInfo::InstImplicit,
    }
}

/// The first metavariable decoded unassigned whose value after the call differs between Meta
/// (`after`) and the shadow, rendered.

#[path = "synth_shadow.rs"]
pub(crate) mod synth_shadow;

#[path = "meta_tiers.rs"]
pub(crate) mod meta_tiers;

#[path = "simp_native.rs"]
pub(crate) mod simp_native;

/// `getUnfoldableConst? c` for a constant the environment's current view lacks: Lean's `Unknown
/// constant`. An imported `_private.` declaration only the private view has is let through: Lean's
/// exporting view has it as it is (`backward.privateInPublic`, e.g. `IO.PromisePointed`), slean's
/// omits it.
fn unknown_constant(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
) -> slean_kernel::R<()> {
    use crate::core::private_name::{is_private_name, private_prefix_q};
    use crate::env::environment as env;
    let n = chk.ctx.name_obj(&chk.st, c);
    let e = &chk.ctx.env;
    if e.is_exporting() && is_private_name(&n) {
        let anonymous = lean_types::init::prelude::Name::anonymous();
        let own = crate::core::modifiers::mk_private_name(e, anonymous);
        if private_prefix_q(&n).get() != Some(&own)
            && env::find(&env::set_exporting(e.clone(), false), &n, false).is_some()
        {
            return Ok(());
        }
    }
    chk.ctx.thrown = Some(Thrown::UnknownConstant(c));
    slean_meta_arena::decline("getUnfoldableConst?: an unknown constant")
}

/// The compiled entries of Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean` that answer natively.
pub mod exports {
    use super::*;
    use crate::meta::imports::MetaResult;

    /// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`, spec 027 FR20).
    #[lean_obj::lean_export("Lean.Meta.isExprDefEqAuxImpl", symbol = "lean_is_expr_def_eq", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_def_eq_native(m, t, s)
    }

    /// `checkedAssignImpl mvarId val` (`@[export lean_checked_assign]`, spec 027 FR42).
    #[lean_obj::lean_export("Lean.Meta.checkedAssignImpl", symbol = "lean_checked_assign", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn checked_assign_impl(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<bool> {
        super::checked_assign_native(m, &id, &val)
    }
}

/// The closed constants of Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean` (spec 016): compiled
/// Rust, each computed once, on first use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__1___boxed" / 8;
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__3___boxed" / 9;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM", module = "Lean.Meta.ExprDefEq")] pub c_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm "Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM" = {
        let v936_x_1 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0());
        let v936_x_2 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0());
        ctor(0, [v936_x_2.clone(), v936_x_1.clone()], 0).finish()
    } }
}
