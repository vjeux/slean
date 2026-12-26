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
use crate::core::rt::core_m::Depth;
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::discr_tree::lookup;
use crate::meta::form::MetaObjects;
use crate::meta::heads::{self, CoreStep, DeltaStep};
use crate::meta_match::match_::matcher_info;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::ConstantKind;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::meta::basic::AbstractMVarsResult;
use lean_types::lean::meta::congr_theorems::{
    CongrArgKind as LeanCongrArgKind, CongrTheorem as LeanCongrTheorem,
};
use lean_types::lean::meta::synth_instance::Instance;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::NameLit;
use slean_base::number::Cut;
use slean_kernel::error::LocalDecl;
use slean_kernel::walk::{self, Walk};
use slean_leanobj::form::{Kept, Term, binder_info_obj};
use slean_meta_arena::congr_theorems::{CongrArgKind, CongrTheorem};
use slean_meta_arena::ctx::{Effects, FOREIGN_FVAR, ReduceCtx};
use slean_meta_arena::form::{self, Quick};
use slean_meta_arena::{Counted, Counts, Throw, Vars};
use slean_rt::containers::PersistentHashMapExt as _;
use slean_term::Terms as _;
use slean_term::{
    BinderInfo as TBinderInfo, DataValue, ExprId, ExprView as TExprView, FVarId, KVMap, LevelId,
    LevelView as TLevelView, Local, NameId, NatValue, Natural, TermsMut,
};
use std::cell::{Cell, RefCell};

names! {
    N_SUNFOLD_MATCH = "sunfoldMatch";
    N_SUNFOLD_MATCH_ALT = "sunfoldMatchAlt";
    N_INACCESSIBLE = "_inaccessible";
    N_ACC_REC = "Acc.rec";
    N_WF_REC = "WellFounded.rec";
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
    TypeFormerTypeLevel = 9,
    UnfoldDefinition = 10,
    ReduceRecMatcher = 11,
    ReduceMatcher = 12,
    ReduceProj = 13,
    UnfoldProjInst = 14,
    CheckedAssign = 15,
    FunInfo = 16,
    AbstractMVars = 17,
    Synth = 18,
    SynthPending = 19,
    Instances = 20,
    AppBuilder = 21,
    Omega = 22,
}

impl Class {
    /// Meta's `inferType` and what is asked of it (`getLevel`, `isProp`, `isProof`, `isType`, `getFunInfo`).
    fn infer_family(self) -> bool {
        matches!(
            self,
            Class::Infer
                | Class::Level
                | Class::IsProp
                | Class::IsProof
                | Class::IsType
                | Class::TypeFormerTypeLevel
                | Class::FunInfo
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
    /// The native engine answers `isExprDefEqAux input other`, asked by itself: no checkpoint is
    /// around it, so what it wrote into Meta's state stays, whatever it answers ([`Left::written`]).
    Aux(&'a Expr),
    /// The native engine runs `MVarId.rewrite`'s core for Meta ([`rewrite`]): the rule's proof
    /// `input` rewriting `other` (right to left when the flag is set).
    Rewrite(&'a Expr, &'a slean_meta_arena::rewrite::RewriteConfig, bool),
    /// The native engine runs `Meta.whnf` or `Meta.whnfCore` (selected by `Class`) for Meta;
    /// `other` is `input`.
    NativeTerm(&'a Expr, NativeArg<'a>),
    /// The native engine runs `kabstract input other occs` for Meta ([`kabstract`]).
    KAbstract(&'a Expr, &'a slean_meta_arena::rewrite::Occs),
    /// The native engine answers a question of [`ask`]'s about these terms, the first of them `input`.
    Ask(&'a [&'a Expr], &'a mut Asked<'a>),
}

/// The engine as a question of Meta's has it.
type Engine<'a, 'c> = slean_meta_arena::Checker<'a, MetaCtx<'c>>;

/// A question of [`ask`]'s, on the engine's terms: what its answer writes into Meta's state. The answer it keeps itself.
type Asked<'q> =
    dyn FnMut(&mut Engine<'_, '_>, &[ExprId]) -> Result<Option<WriteBack>, NoAnswer> + 'q;

/// Why [`Asked`] has no answer.
enum NoAnswer {
    /// The engine stopped.
    Stop(Box<slean_meta_arena::Stop>),
    /// Its answer, or what it writes, can't be told Lean.
    Untold(&'static str),
}

/// Nothing counts as heartbeats (spec 001 FR5) until this is dropped, but for what's done in [`OffTheCount::but_for`]: what
/// slean makes there is in Lean before, or never.
struct OffTheCount(Cell<u64>);

impl OffTheCount {
    fn from_here() -> OffTheCount {
        OffTheCount(Cell::new(slean_leanobj::abi::heartbeats()))
    }

    /// `f`, which counts.
    fn but_for<T>(&self, f: impl FnOnce() -> T) -> T {
        slean_leanobj::abi::set_heartbeats(self.0.get());
        let r = f();
        self.0.set(slean_leanobj::abi::heartbeats());
        r
    }
}

impl Drop for OffTheCount {
    fn drop(&mut self) {
        slean_leanobj::abi::set_heartbeats(self.0.get());
    }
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
    /// A question of [`ask`]'s is answered: what that writes into Meta's state.
    Asked(Option<Box<WriteBack>>),
    /// An inference that failed where Meta's `inferType` throws.
    Throws(Box<MetaException>),
    /// A native predicate's answer (`false`, `true`, or `LBool.undef` as 2) and what it writes
    /// into Meta's state.
    Truth(u8, Option<WriteBack>),
}

/// An exception of `Meta`'s that ended a question, on Lean's terms ([`slean_meta_arena::error::Thrown`]).
pub(crate) struct MetaException {
    what: Throw<Expr, Name>,
    /// The local context and local instances it's thrown in: with the binders the engine had open.
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    /// The transparency and the depth it's thrown at.
    transparency: TransparencyMode,
    depth: (lean_obj::Nat, lean_obj::Nat),
    /// What the question made and assigned until there: an exception takes nothing back.
    values: Option<WriteBack>,
    /// What the message's context has besides: the metavariables of a depth that ended with the exception, and what
    /// was known there.
    shown: Shown,
}

/// Metavariables to declare while a message is made, with their numbers, and what they and others stand for there.
#[derive(Default)]
struct Shown {
    mvars: Vec<(lean_types::lean::expr::MVarId, lean_obj::Nat, Name, Expr)>,
    lmvars: Vec<(lean_types::lean::level::LevelMVarId, lean_obj::Nat)>,
    values: Vec<(lean_types::lean::expr::MVarId, Expr)>,
    delayed: Vec<(
        lean_types::lean::expr::MVarId,
        Vec<Expr>,
        lean_types::lean::expr::MVarId,
    )>,
    levels: Vec<(lean_types::lean::level::LevelMVarId, Level)>,
}

/// The digits of a numeral.
fn nat_lit(e: &Expr) -> String {
    use lean_types::lean::expr::LiteralView;
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => val.to_string(),
            LiteralView::StrVal { .. } => unreachable!("a numeral"),
        },
        _ => unreachable!("a numeral"),
    }
}

/// Meta's `inferType` error for `t` (Lean v4.36.0 `src/Lean/Meta/InferType.lean`:
/// `throwFunctionExpected`, `throwIncorrectNumberOfLevels`, `inferProjType`'s, `throwTypeExpected`,
/// `inferTypeImp.infer`'s bound variable, `getConstInfo`'s unknown constant).
pub(crate) fn throw_meta<T>(
    m: &mut MetaM<'_>,
    t: Throw<Expr, Name>,
) -> crate::meta::imports::MetaResult<T> {
    use crate::core::rt::message::indent_expr;
    let msg = match t {
        Throw::FunctionExpected(f) => crate::m!("function expected", indent_expr(&f)),
        Throw::IncorrectLevels(c) => crate::m!("incorrect number of universe levels ", c),
        Throw::InvalidProjection(p, st) => crate::m!(
            "invalid projection",
            indent_expr(&p),
            "\nfrom type",
            indent_expr(&st)
        ),
        Throw::TypeExpected(ty) => crate::m!("type expected", indent_expr(&ty)),
        Throw::Panicked => return Err(crate::core::rt::monad_env::default_exception()),
        Throw::AppBuilder(op, (wrong, x), more) => {
            use crate::meta::app_builder::{exception_msg, has_type_msg};
            // Two of them are one interpolated text.
            let msg = match more {
                Some((text, y)) if text == "\nhas type" => crate::m!(wrong, has_type_msg(&x, &y)),
                Some((text, y)) => crate::m!(wrong, indent_expr(&x), text, indent_expr(&y)),
                None => crate::m!(wrong, indent_expr(&x)),
            };
            exception_msg(op, msg)
        }
        Throw::TooManyArgs(op, app, n) => too_many_args(op, &app, n),
        Throw::NoInstance(ty) => {
            return crate::meta::synth_instance::throw_failed_to_synthesize(m, &ty);
        }
        Throw::NotAClass(ty) => crate::m!("type class instance expected", indent_expr(&ty)),
        Throw::LevelNotPositive(sort) => match sort.view() {
            ExprView::Sort { u } => crate::m!(
                "invalid universe level, ",
                crate::core::rt::message::of_level(u),
                " is not greater than 0"
            ),
            _ => unreachable!("a sort"),
        },
        Throw::MissingNoConfusion(c, false) => crate::m!("mkNoConfusion: Missing ", c),
        Throw::MissingNoConfusion(c, true) => {
            crate::m!("mkNoConfusion: Missing ", c, " or noConfusion_of_Nat")
        }
        Throw::NoConstructors(a, b) => {
            crate::m!("mkNoConfusion: No manifest constructors in ", a, " = ", b)
        }
        Throw::UnexpectedEquality(eq, ty) => crate::m!(
            "mkNoConfusion: unexpected equality `",
            eq,
            "` as next argument to",
            crate::data::vocab::message_inline::inline_expr(ty)
        ),
        Throw::HCongrArity(f, n, got) => crate::m!(
            "failed to generate `hcongr` theorem: expected ",
            crate::core::rt::message::of_text(&nat_lit(&n)),
            " arguments, but got ",
            crate::core::rt::message::of_text(&got.to_string()),
            " for",
            indent_expr(&f)
        ),
        Throw::Text(text) => crate::m!(text),
        Throw::With(text, e) => crate::m!(text, e),
        Throw::OmegaFailed(atoms, left) => crate::tactic::elab::tactic::omega::failed(&atoms, left),
        Throw::AppTypeMismatch(f, a) => {
            return crate::meta::check::throw_app_type_mismatch(m, &f, &a);
        }
        Throw::LetTypeMismatch(v, ty, nondep) => {
            return crate::meta::check::throw_let_type_mismatch(m, v, ty, nondep);
        }
        Throw::InvalidLet(v, v_ty, ty) => {
            use crate::meta::check::exports::mk_has_type_but_is_expected_msg;
            let none = lean_types::Option::none();
            let why = mk_has_type_but_is_expected_msg(m, v_ty, ty, none, &lean_obj::LArray::new())?;
            crate::m!("invalid let declaration, term", indent_expr(&v), why)
        }
        Throw::LooseBVar(b) => crate::m!("unexpected bound variable ", b),
        Throw::UnknownConstant(n) => {
            return crate::core::rt::monad_env::throw_unknown_constant(m, n);
        }
        Throw::NoRealizations => {
            let e = crate::env::environment::no_import_realizations();
            return Err(crate::meta::realize::io_error_exception(m, e));
        }
        Throw::StringLitToCtor => return crate::meta::basic_misc::throw_string_lit_to_ctor(),
        Throw::NoValue(n) => crate::m!(
            "Not a definition or theorem: ",
            crate::data::vocab::message_format::of_const_name_port(n, false)
        ),
        Throw::UndeclaredLevel(n) => crate::m!("unknown universe metavariable `?", n, "`"),
        Throw::UnknownFVar(x) => match x.view() {
            ExprView::Fvar { fvar_id } => {
                return crate::meta::imports::fvar_id_throw_unknown(m, fvar_id.clone());
            }
            _ => unreachable!("a free variable"),
        },
        Throw::UnknownMVar(x) => match x.view() {
            ExprView::Mvar { mvar_id } => {
                crate::m!("unknown metavariable '?", mvar_id.name().clone(), "'")
            }
            _ => unreachable!("a metavariable"),
        },
        Throw::UndeclaredMVar(x) => match x.view() {
            ExprView::Mvar { mvar_id } => {
                crate::m!("unknown metavariable `?", mvar_id.name().clone(), "`")
            }
            _ => unreachable!("a metavariable"),
        },
    };
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `mkAppM`'s and `mkAppOptM`'s message, whose name `op` is, for the function that `app` applies to `n` arguments too
/// many.
fn too_many_args(op: &'static str, app: &Expr, n: usize) -> MessageData {
    use crate::core::rt::message::{indent_d, indent_expr, of_array_expr, of_format};
    let (mut f, mut xs) = (app, Vec::with_capacity(n));
    while let ExprView::App { r#fn, arg } = f.view()
        && xs.len() < n
    {
        xs.push(arg.clone());
        f = r#fn;
    }
    xs.reverse();
    let xs = of_array_expr(&LArray::from_vec(xs));
    let msg = match op {
        "mkAppM" => crate::m!(
            "too many explicit arguments provided to",
            indent_expr(f),
            "\narguments",
            indent_d(xs)
        ),
        _ => crate::m!(
            "too many arguments provided to",
            indent_expr(f),
            of_format(Format::line()),
            "arguments",
            xs
        ),
    };
    crate::meta::app_builder::exception_msg(op, msg)
}

/// An engine error that is not `isDefEqStuck`: where an inference failed, Meta's `inferType`
/// exception, whatever the question; else the engine's own decline (no Lean exception).
fn engine_error(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &slean_meta_arena::Stop,
) -> Promotion {
    exception_of(chk, e).map_or_else(
        || Promotion::Fallback(e.to_string()),
        |t| Promotion::Throws(Box::new(t)),
    )
}

/// Meta's `inferType` throws where the engine's failed ([`Promotion::Throws`]), past the names
/// its telescopes took and with the entries its cache got.
fn throw_settled<T>(
    m: &mut MetaM<'_>,
    left: Left,
    f: MetaException,
) -> crate::meta::imports::MetaResult<T> {
    settle(m, left)?;
    throw_exception(m, f)
}

/// Meta's `inferType` exception, its message's context the binders the engine was under.
pub(crate) fn throw_exception<T>(
    m: &mut MetaM<'_>,
    mut f: MetaException,
) -> crate::meta::imports::MetaResult<T> {
    if let Some(wb) = f.values {
        apply_write_back(m, None, wb);
    }
    let mctx = m.mctx();
    m.with_local_context(f.lctx, f.insts, |m| {
        use crate::data::vocab::metavar_context as vocab;
        let (lctx, insts) = (m.lctx().clone(), m.local_instances().clone());
        m.modify_mctx(|mctx| {
            mctx.with_depth(f.depth.0)
                .with_level_assign_depth(f.depth.1)
        });
        for (id, number, name, ty) in std::mem::take(&mut f.shown.mvars) {
            let (lctx, insts) = (lctx.clone(), insts.clone());
            let kind = lean_types::lean::metavar_context::MetavarKind::Natural;
            m.modify_mctx(|mctx| {
                vocab::add_expr_mvar_decl(
                    mctx.with_mvar_counter(number),
                    id,
                    name,
                    lctx,
                    insts,
                    ty,
                    kind,
                    lean_obj::Nat::small(0),
                )
            });
        }
        for (id, number) in std::mem::take(&mut f.shown.lmvars) {
            m.modify_mctx(|mctx| {
                let mctx = mctx.with_lmvar_counter(number);
                vocab::add_level_mvar_decl(mctx, id)
            });
        }
        m.modify_mctx(|mctx| f.shown.known_in(mctx));
        let r = m.with_transparency(f.transparency, |m| throw_meta(m, f.what));
        // (The message keeps the context it was made in.)
        m.modify_mctx(|_| mctx);
        r
    })
}

impl Shown {
    /// `mctx` with the values that it lacks.
    fn known_in(
        self,
        mut mctx: lean_types::lean::metavar_context::MetavarContext,
    ) -> lean_types::lean::metavar_context::MetavarContext {
        use crate::meta::imports::{
            metavar_context_assign, metavar_context_get_expr_assignment_core_q as value_of,
        };
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        for (id, v) in self.values {
            if value_of(&mctx, &id).get().is_none() {
                mctx = metavar_context_assign(mctx, id, v);
            }
        }
        for (id, xs, pending) in self.delayed {
            if crate::meta::meta_basic::mctx_delayed_assignment(&mctx, &id).is_none() {
                mctx = assign_delayed(mctx, id, xs, pending);
            }
        }
        for (id, v) in self.levels {
            if mctx.l_assignment().find(&id).is_none() {
                mctx = mctx.update_l_assignment(|la| la.insert(id, v));
            }
        }
        mctx
    }
}

/// What a native question leaves for Meta's state besides its answer ([`settle`]).
struct Left {
    /// What it rests on that a search's cache entry records ([`NATIVE_DEPS`]).
    deps: synth_shadow::LeanDeps,
    eff: Option<Box<NativeEffects>>,
    /// What it wrote besides, however it ended ([`Want::Aux`], [`NATIVE_WRITTEN`]).
    written: Option<Box<WriteBack>>,
}

/// Asks the native question `ask`: its answer, and what it leaves. What a question around it left
/// so far (`ask` can run code that asks again) is kept aside.
fn asking<T>(ask: impl FnOnce() -> T) -> (T, Left) {
    let deps = NATIVE_DEPS.take();
    let eff = NATIVE_EFFECTS.with(|e| e.borrow_mut().take());
    let written = NATIVE_WRITTEN.take();
    let r = ask();
    let left = Left {
        deps: NATIVE_DEPS.replace(deps),
        eff: NATIVE_EFFECTS.with(|e| std::mem::replace(&mut *e.borrow_mut(), eff)),
        written: NATIVE_WRITTEN.replace(written),
    };
    (r, left)
}

/// What a question leaves written into Meta's state, however it ended: its search dependencies,
/// the entries its tiers kept for Meta's caches, with Meta's numbers past its own, and for Lean's, its
/// effects. Then the exception it ended with is thrown, as Lean's code throws it: after what it
/// recorded until there.
fn settle(m: &mut MetaM<'_>, left: Left) -> crate::meta::imports::MetaResult<()> {
    synth_shadow::record_search_deps(m.inner_mut(), left.deps)?;
    flush_kept(m)?;
    let mut eff = left.eff;
    if let Some(wb) = left.written {
        // (what the question traced has the metavariables as they were before it)
        if let Some(eff) = &mut eff {
            flush_trace(m, eff)?;
        }
        apply_write_back(m, None, *wb);
    }
    flush_native_effects(m, eff)
}

/// What the last question left for Meta's caches and Lean's, filed there.
fn flush_kept(m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
    meta_tiers::MetaTiers::flush_kept(m);
    synth_shadow::LeanTiers::flush_kept(m)
}

/// [`settle`] for a question that answered, then what the answer writes ([`apply_write_back`]).
fn settle_answer(
    m: &mut MetaM<'_>,
    left: Left,
    def_eq_pair: Option<(&Expr, &Expr)>,
    wb: Option<WriteBack>,
) -> crate::meta::imports::MetaResult<()> {
    settle(m, left)?;
    if let Some(wb) = wb {
        apply_write_back(m, def_eq_pair, wb);
    }
    Ok(())
}

/// The exception of `Meta`'s that ended a question with `e`, on Lean's terms.
fn exception_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &slean_meta_arena::Stop,
) -> Option<MetaException> {
    match e {
        slean_meta_arena::Stop::Throws(t) => meta_exception(chk, t),
        _ => None,
    }
}

/// How far Meta's numbers are: the generator's next name, and the next metavariables' ([`counters`]).
#[derive(Clone, Default)]
struct Numbers {
    names: Natural,
    mvars: slean_meta_arena::Counters,
}

impl Numbers {
    /// Those of a question so far.
    fn of(m: &slean_meta_arena::MCtx) -> Numbers {
        Numbers {
            names: m.ngen.idx.clone(),
            mvars: m.counters.clone(),
        }
    }
}

/// `mctx` with its next metavariables' numbers at least `to`.
fn counted_to(
    mctx: lean_types::lean::metavar_context::MetavarContext,
    to: slean_meta_arena::Counters,
) -> lean_types::lean::metavar_context::MetavarContext {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let now = counters(&mctx);
    let mctx = match to.mvars > now.mvars {
        true => mctx.with_mvar_counter((&to.mvars).into()),
        false => mctx,
    };
    match to.levels > now.levels {
        true => mctx.with_lmvar_counter((&to.levels).into()),
        false => mctx,
    }
}

/// The numbers of the next metavariables in `mctx` (`?m.5` and `?u.5` in a message).
fn counters(
    mctx: &lean_types::lean::metavar_context::MetavarContext,
) -> slean_meta_arena::Counters {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    slean_meta_arena::Counters {
        mvars: mctx.mvar_counter().into(),
        levels: mctx.lmvar_counter().into(),
    }
}

/// `t`, on Lean's terms; `None` where one of them can't be encoded.
fn meta_exception(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    t: &slean_meta_arena::error::Thrown,
) -> Option<MetaException> {
    let mut at = lean_context(chk, &t.lctx, false)?;
    let mut terms = Vec::new();
    let what = t.what.clone().map(
        chk,
        |chk, x| {
            terms.push(x);
            encode(chk, x, &mut at.memo)
        },
        |chk, n| chk.ctx.name_obj(&chk.st, n),
    )?;
    let values = write_back(chk, Some(&terms)).ok();
    terms.append(&mut at.handed);
    terms.extend(t.known.exprs.iter().map(|x| x.1));
    terms.extend(t.known.delayed.iter().map(|x| x.1.pending));
    let shown = shown_of(chk, &terms, &t.known, &mut at.memo);
    Some(MetaException {
        what,
        lctx: at.lctx,
        insts: at.insts,
        transparency: of_arena_transparency(t.transparency),
        depth: ((&t.depth.0).into(), (&t.depth.1).into()),
        values,
        shown,
    })
}

/// What was `known` of metavariables at some place, on Lean's terms by `on_lean`, but for those that have none.
fn known_of<'a>(
    chk: &slean_meta_arena::Checker<'a, MetaCtx<'a>>,
    known: &slean_meta_arena::error::Known,
    mut on_lean: impl FnMut(&slean_meta_arena::Checker<'a, MetaCtx<'a>>, ExprId) -> Option<Expr>,
) -> Shown {
    let mvar_id = |m| {
        let TExprView::MVar(n) = chk.st.expr_view(m) else {
            unreachable!("a metavariable")
        };
        lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n))
    };
    let level = |&(l, v): &(LevelId, LevelId)| {
        let TLevelView::MVar(n) = chk.st.level_view(l) else {
            unreachable!("a universe metavariable")
        };
        let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
        (id, encode_level(chk, v))
    };
    let mut shown = Shown {
        levels: known.levels.iter().map(level).collect(),
        ..Shown::default()
    };
    for &(m, v) in &known.exprs {
        if let Some(v) = on_lean(chk, v) {
            shown.values.push((mvar_id(m), v));
        }
    }
    for (m, d) in &known.delayed {
        if let Ok((xs, pending)) = encode_delayed(chk, d, |x| on_lean(chk, x)) {
            shown.delayed.push((mvar_id(*m), xs, pending));
        }
    }
    shown
}

/// What a message with `terms` needs in its context: the metavariables in these, and in their types, that neither the
/// question found nor its answer makes, those of a depth that ended; and what was `known` where it was thrown.
fn shown_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    terms: &[ExprId],
    known: &slean_meta_arena::error::Known,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Shown {
    use crate::meta::meta_basic::mctx_find_decl;
    // (A message that knows of one value less is better than none.)
    let mut shown = known_of(chk, known, |chk, x| encode(chk, x, memo));
    let mut seen_levels = FxHashSet::default();
    let mut walk: Walk = Walk::over(terms);
    let mut levels: Vec<LevelId> = known.levels.iter().map(|x| x.1).collect();
    while let Some(e) = walk.next(&chk.st, |_, n| n.has_mvar()) {
        match chk.st.expr_view(e) {
            TExprView::MVar(n) => {
                let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
                let mctx = chk.ctx.dec.mctx.as_ref();
                let found = mctx.is_some_and(|m| mctx_find_decl(m, &id).is_some());
                let a = &chk.ctx.arena;
                if found || a.created_mvars().any(|d| d.term == e) {
                    continue;
                }
                let made = a.created_mvar_indices().iter().find(|m| m.term == e);
                let (Some(made), Some(ty)) = (made.cloned(), a.decl(e).map(|d| d.ty)) else {
                    continue;
                };
                walk.also(ty);
                let Some(ty) = encode(chk, ty, memo) else {
                    continue;
                };
                let name = chk.ctx.name_obj(&chk.st, made.user_name);
                shown.mvars.push((id, (&made.index).into(), name, ty));
            }
            TExprView::Sort(l) => levels.push(l),
            TExprView::Const(_, ls) => levels.extend_from_slice(chk.st.levels(ls)),
            _ => {}
        }
    }
    while let Some(l) = levels.pop() {
        if !seen_levels.insert(l) {
            continue;
        }
        match chk.st.level_view(l) {
            TLevelView::Succ(a) => levels.push(a),
            TLevelView::Max(a, b) | TLevelView::IMax(a, b) => levels.extend([a, b]),
            TLevelView::MVar(n) => {
                let a = &chk.ctx.arena;
                let made = a.created_level_indices().iter().find(|(m, _)| *m == l);
                if let Some((_, number)) = made
                    && !a.created_lmvars().any(|d| d.level == l)
                {
                    let id = chk.ctx.name_obj(&chk.st, n);
                    let id = lean_types::lean::level::LevelMVarId::mk(id);
                    shown.lmvars.push((id, number.into()));
                }
            }
            _ => {}
        }
    }
    shown
}

/// The `FVarId` Lean's code and messages get for the engine's own variable `i`: the one Meta's
/// `mkFreshFVarId` gave its binder (`fvar_ngen`), or, where the engine took none for it (a `dsimp`'s
/// binder), one taken now: no other variable has it.
fn own_fvar_id(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    i: u32,
) -> lean_types::lean::expr::FVarId {
    use slean_meta_arena::ArenaCtx as _;
    let known = chk.ctx.mctx().fvar_ngen.get(&i).cloned();
    let idx = known.unwrap_or_else(|| {
        let idx = chk.ctx.mctx_mut().take_names(1);
        chk.ctx.mctx_mut().fvar_ngen.insert(i, idx.clone());
        idx
    });
    let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
    lean_types::lean::expr::FVarId::mk(Name::num(prefix, (&idx).into()))
}

/// Lean's local context at a place of the engine's ([`lean_context`]).
pub(super) struct LeanContext {
    pub(super) lctx: lean_types::lean::local_context::LocalContext,
    pub(super) insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    /// The engine's variables in it, the binders open there, with their names.
    pub(super) vars: Vec<(ExprId, lean_types::lean::expr::FVarId)>,
    /// Their types and values.
    pub(super) handed: Vec<ExprId>,
    /// [`encode`]'s, with those variables.
    pub(super) memo: FxHashMap<ExprId, Expr>,
}

/// Lean's local context and local instances at `at`: its home's, then the binders the engine has open there, in
/// order, each declared as Meta's telescope declares it, by the name that Meta's `mkFreshFVarId` gives it
/// ([`own_fvar_id`]), its type and value as they stand, or, `filled`, with the metavariables' values in them. `None` where a
/// declaration can't be encoded.
fn lean_context(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    at: &slean_meta_arena::Lctx,
    filled: bool,
) -> Option<LeanContext> {
    use crate::data::vocab::local_context::{mk_let_decl, mk_local_decl};
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
    let (base, own) = at.split_own();
    let (mut lctx, mut insts) = chk.ctx.lean_lctx(&base)?;
    let mut memo = FxHashMap::default();
    let mut vars = Vec::with_capacity(own.len());
    let mut handed = Vec::new();
    let kind = lean_types::lean::local_context::LocalDeclKind::Default;
    let mut declared = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, x, memo: &mut _| {
        let x = match filled {
            true => slean_meta_arena::inst_shown(chk, x),
            false => x,
        };
        handed.push(x);
        encode(chk, x, memo)
    };
    for k in own {
        let i = k & !slean_meta_arena::LOCAL_FVAR;
        let x = chk.st.mk_fvar(FVarId(i));
        let d = chk.local_decl(x)?;
        let id = own_fvar_id(chk, i);
        let user = chk.ctx.name_obj(&chk.st, d.name);
        let ty = declared(chk, d.ty, &mut memo)?;
        lctx = match d.value {
            None => mk_local_decl(lctx, id.clone(), user, ty, binder_info_obj(d.bi), kind),
            Some(v) => {
                let v = declared(chk, v, &mut memo)?;
                mk_let_decl(lctx, id.clone(), user, ty, v, false, kind)
            }
        };
        memo.insert(x, Expr::fvar(id.clone()));
        vars.push((x, id));
    }
    // The binders' instances the engine's telescopes kept aside (`withNewLocalInstances`).
    for &(class, k) in at.insts() {
        let x = chk.st.mk_fvar(FVarId(k & !slean_meta_arena::LOCAL_FVAR));
        if let Some(x) = memo.get(&x) {
            insts = insts.push(LocalInstance::mk(
                chk.ctx.name_obj(&chk.st, class),
                x.clone(),
            ));
        }
    }
    Some(LeanContext {
        lctx,
        insts,
        vars,
        handed,
        memo,
    })
}

/// A native rewrite's result as Lean's terms ([`rewrite`]).
pub(crate) struct Rewritten {
    /// The rewrite, or why Meta throws.
    pub result: RewriteOutcome,
    /// The rule's telescope's metavariables.
    pub mvars: Vec<Expr>,
    /// Their binders' infos.
    pub binder_infos: Vec<lean_types::lean::expr::BinderInfo>,
}

/// A native rewrite's outcome as Lean's terms
/// ([`slean_meta_arena::rewrite::Outcome`]).
pub(crate) enum RewriteOutcome {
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
    MotiveNotTypeCorrect(Expr, Option<MetaException>),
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

struct WriteBack {
    /// Each with its number (`MetavarDecl.index`).
    mvars: Vec<(
        lean_obj::Nat,
        lean_types::lean::expr::MVarId,
        Name,
        Expr,
        lean_types::lean::metavar_context::MetavarKind,
        lean_obj::Nat,
        lean_types::lean::local_context::LocalContext,
        lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    )>,
    lmvars: Vec<(lean_obj::Nat, lean_types::lean::level::LevelMVarId)>,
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
    /// Whether the constraints Meta's state had before are gone ([`slean_meta_arena::MCtx::waiting_lost`]).
    waiting_lost: bool,
    numbers: Numbers,
}

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// The counts of every thread, reported every 10 seconds and when the process exits.
static STATS: crate::sync::Mutex<[Stats; 23]> = crate::sync::Mutex::new([
    Stats::new("whnf"),
    Stats::new("whnfCore"),
    Stats::new("isDefEq"),
    Stats::new("isDefEq(mvars)"),
    Stats::new("inferType"),
    Stats::new("getLevel"),
    Stats::new("isProp"),
    Stats::new("isProof"),
    Stats::new("isType"),
    Stats::new("typeFormerTypeLevel"),
    Stats::new("unfoldDefinition?"),
    Stats::new("reduceRecMatcher?"),
    Stats::new("reduceMatcher?"),
    Stats::new("reduceProj?"),
    Stats::new("unfoldProjInst?"),
    Stats::new("checkedAssign"),
    Stats::new("getFunInfo"),
    Stats::new("abstractMVars"),
    Stats::new("synthInstance?"),
    Stats::new("synthPending"),
    Stats::new("getInstances"),
    Stats::new("mkAppM and the like"),
    Stats::new("omega"),
]);

fn with_stats<T>(f: impl FnOnce(&mut [Stats; 23]) -> T) -> T {
    static HOOKED: crate::sync::Once = crate::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::ending::at_exit(|| {
            let all = STATS.lock().unwrap_or_else(|e| e.into_inner());
            all.iter().for_each(report);
        })
    });
    f(&mut STATS.lock().unwrap_or_else(|e| e.into_inner()))
}

struct Stats {
    class: &'static str,
    /// Questions asked.
    questions: u64,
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
    slean_base::eprintln!(
        "{}-shadow arena: kept for {} of {} questions, session for {}, configuration key differs on {} (entering {:.1} ms, leaving {:.1} ms)",
        s.class,
        s.kept,
        s.questions,
        s.sessions_kept,
        s.key_mismatch,
        s.enter_ns as f64 / 1e6,
        s.exit_ns as f64 / 1e6
    );
    if s.promoted.iter().any(|&n| n > 0) {
        let mut why: Vec<(&String, &u64)> = s.fallbacks.iter().flat_map(|m| m.iter()).collect();
        // order: each reason is there once
        why.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        why.truncate(12);
        slean_base::eprintln!(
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
        slean_base::eprintln!(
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

/// A local context of Lean's, with its local instances ([`MetaCtx::homes`]).
struct HomeContext {
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    /// The number of its declarations: the first home of the same local context, whose instances
    /// may be others.
    decls: u32,
    /// Its variables, as the engine's.
    vars: slean_meta_arena::Lctx,
    /// Its instances, as the engine's, from the first time they are asked for.
    decoded_insts: Option<std::rc::Rc<[(NameId, ExprId)]>>,
    /// What was found of its declarations, while the engine works in another ([`Dec::enter`],
    /// [`MetaCtx::zeta_delta_fvar`]).
    marks: Option<LctxMarks>,
    zeta_fvars: FxHashMap<u32, ZetaFVar>,
}

impl HomeContext {
    fn new(
        lctx: lean_types::lean::local_context::LocalContext,
        insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
        decls: u32,
    ) -> Self {
        HomeContext {
            lctx,
            insts,
            decls,
            vars: Default::default(),
            decoded_insts: None,
            marks: None,
            zeta_fvars: FxHashMap::default(),
        }
    }
}

/// The Meta context the checker reduces under: the free variables of the shadowed term (foreign
/// to the checker, [`FOREIGN_FVAR`]) with their declarations, and Meta's `zeta` switches.
pub(super) struct MetaCtx<'a> {
    /// The question's single decoder (owned by [`Persist`], borrowed exclusively for the duration
    /// of this checker call): single source of truth for `fvar_objs`, `fvar_decls`, `kv_objs`,
    /// `kv_slots`, `collected_fvars`, and `delayed` — eliminating `std::mem::take` lending dances
    /// and making `kv_objs` / `fvar_objs` desynchronization impossible by construction.
    dec: &'a mut Dec,
    /// `Core.Context`'s `initHeartbeats`, which a type class search counts anew from its start
    /// (`withCurrHeartbeats`), and `maxHeartbeats` (0: no limit).
    init_heartbeats: u64,
    max_heartbeats: u64,
    /// The elaboration's cancellation token (`Core.Context.cancelTk?`), read with the session's
    /// cancel ([`MetaCtx::interrupted`]).
    cancel_tk: Option<lean_types::init::system::cancel_token::CancelToken>,
    /// The question's steps, some of which ask whether it is to stop.
    steps: slean_rt::wanted::Steps,
    /// What decides delta: Meta's transparency over the environment's reducibility statuses
    /// (`canUnfoldDefault`, or `canUnfoldAtMatcher`).
    env: lean_types::lean::environment::LeanEnvironment,
    /// `env`, where the question's loader finds a constant ([`MetaCtx::constants`]).
    lookup: &'a RefCell<Option<lean_types::lean::environment::LeanEnvironment>>,
    /// The native metavariable context: the unassigned metavariables decoded and what the
    /// shadow assigned them (slean-meta-arena), each one's Lean `MVarId` and local context: the
    /// thread's warm slot's, borrowed, so that a context moves no kilobytes (spec 027 FR39).
    arena: &'a mut slean_meta_arena::MCtx,
    mvar_ids: Vec<(ExprId, lean_types::lean::expr::MVarId)>,
    /// Lean's local contexts the question's metavariables live in, by [`slean_meta_arena::Home`]:
    /// first the question's own.
    homes: Vec<HomeContext>,
    /// Which of them, past the first, are of the local context at an address.
    homes_at: FxHashMap<usize, Vec<u32>>,
    /// Meta's configuration, and what reductions go by of it ([`MetaCtx::set_config`]).
    acfg: slean_meta_arena::Config,
    rules: slean_meta_arena::Rules,
    /// The options the engine reads.
    opts: CountedOptions,
    /// How often it was asked whether a constant unfolds
    /// ([`slean_meta_arena::ctx::UnkeyedReads::unfolds`]).
    unfolds_asked: Cell<u64>,
    /// The head constants unification hints start with, and whether one starts otherwise;
    /// Meta's `unificationHints` setting.
    /// The unification hints' tree.
    hints: Option<lean_types::lean::meta::discr_tree::types::DiscrTree<Name>>,
    /// The local context smart unfolding bodies are decoded under (they are closed).
    lctx: lean_types::lean::local_context::LocalContext,
    /// What the session looked up, the thread's ([`Shared`]): the question's once it's in its session
    /// ([`continue_session`]), before that the last one's, which may have been in another environment.
    tables: Option<&'a SessionTables>,
    /// Whether the question continues the previous one's session ([`GlueSession`]).
    session_kept: bool,
    /// The environment the previous question left its session and caches in ([`session_env`]).
    last_env: Option<std::rc::Rc<SessionEnv>>,
    /// What was read of imported constants, kept with the arena ([`ImportedMemo`]).
    imported: &'a RefCell<ImportedMemo>,
    /// Meta's `zetaDeltaSet`.
    zeta_delta_set:
        lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>,
    /// Whether a variable of Meta's local context reduces to its value
    /// ([`slean_meta_arena::ctx::ReduceCtx::zeta_delta_fvar`]), by number.
    zeta_fvars: RefCell<FxHashMap<u32, ZetaFVar>>,
    /// How many of Core's macro scopes the question took ([`slean_meta_arena::ArenaCtx::fresh_binder_name`]).
    macro_scopes: usize,
    /// The `FVarId` of each of the engine's binders an exception shows ([`declare_binders`]), by the checker's
    /// own variable number: how [`encode`] writes those variables.
    native_locals: std::cell::RefCell<FxHashMap<u32, Obj>>,
    /// Meta's options, for what a nested resolution reads of them.
    options: Obj,
    /// What the running resolution's cache entry records, else the question's own searches', noted as
    /// the engine reads it (`Core.State.recordedDeps`; spec 023 FR38).
    deps: RefCell<synth_shadow::Deps>,
    /// LOCAL ONLY: type class resolution's question (synth_shadow).
    synth: Option<Box<synth_shadow::SynthState>>,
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
    /// What the question's options ask to be traced ([`traced::asked`]).
    pub(crate) traced: slean_meta_arena::trace::Asked,
    /// What was traced in them, each event with the metavariables that there were (spec 023 FR36, FR79).
    pub(crate) trace: Vec<(traced::Then, slean_meta_arena::trace::Event)>,
    /// The exceptions that these events show, by [`slean_meta_arena::trace::Exception`]'s number.
    shown_exceptions: Vec<traced::Thrown>,
    /// How often the question panicked at a metavariable that nobody declared.
    pub(crate) undeclared_met: u32,
    /// Whether `diagnostics` is enabled for this question.
    pub(crate) diag_on: bool,
    /// Instances a type class search tried when `diag_on` is true (`recordInstance`).
    pub(crate) diag_instances: RefCell<Vec<NameId>>,
    /// The `recordSynthPendingFailure` entries of `synthPending` when `diag_on` is true: the class
    /// type as Lean's key, and for the message as the search's metavariable context instantiated it
    /// then (Lean's keeps that context).
    pub(crate) diag_synth_pending: RefCell<Vec<(Expr, synth_shadow::EngineTerm)>>,
    /// Whether `Meta.Context.trackZetaDelta` is enabled for this question.
    track_zeta_delta: bool,
    /// `Meta.Context.cacheInferType` for this question.
    cache_infer_type: bool,
    /// Custom `canUnfold?` Lean closure (`withCanUnfoldPred` / `withCbvOpaqueGuard`), when set.
    custom_can_unfold: Option<CustomCanUnfold>,
    /// Runtime stop condition (`maxRecDepth` / `maxHeartbeats` / `interrupted`) hit during the
    /// question, outside any type class search.
    defeq_stop: Cell<Option<slean_meta_arena::DefEqStop>>,
    /// The one that had been hit where the text of a trace's node is made, for the text to say.
    ended_by: Cell<Option<slean_meta_arena::DefEqStop>>,
    /// The exception a type class search of the question ended with.
    pub(super) search_error: Option<Box<synth_shadow::SearchError>>,
    /// The first exponent and the first shift that `checkExponent` and `checkShiftLeft` refused with a warning: Lean warns
    /// of one of each in a declaration (`logMessageKind`), and unfolding `2 ^ n` step by step meets `n` of them.
    refused: RefCell<Vec<Refused>>,
    /// `currRecDepth` where the question is asked, and `maxRecDepth` (`u32::MAX` for 0, no limit:
    /// the thread's stack bounds the engine as it bounds Lean).
    rec_depth: Depth,
    /// `synthPendingDepth` where the question is asked, and `maxSynthPendingDepth`.
    pending: Depth,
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
pub(super) fn to_arena_transparency(t: TransparencyMode) -> slean_meta_arena::Transparency {
    use TransparencyMode as T;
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

pub(super) fn of_arena_transparency(t: slean_meta_arena::Transparency) -> TransparencyMode {
    use TransparencyMode as T;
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

/// `env`'s kernel environment, its private declarations included (`env.base.private`).
fn kernel_env(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> slean_kernel_lean::environment::Imports {
    let base = env.as_obj().ctor().expect("an environment").field(0);
    let private = base.ctor().expect("a visibility map").field(0);
    slean_kernel_lean::environment::Imports::from_obj(private.clone())
}

impl<'a> MetaCtx<'a> {
    /// Finds a constant in the environment the question is in when it asks, for its loader: the
    /// kernel's, else (this file's, not checked yet) Meta's. (`Environment.find?`, Meta's, gives an import's before the module's
    /// own, and `Kernel.Environment.find?` since v4.37 the module's own.)
    pub(super) fn constants(&self) -> impl Fn(&Obj) -> Option<Obj> + use<'a> {
        use lean_types::lean::environment::{
            KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
        };
        use slean_rt::containers::const_map::ConstMapExt as _;
        let env = self.lookup;
        move |n| {
            let n = <Name as Value>::cast_ref(n);
            let env = env.borrow();
            let env = env.as_ref()?;
            let kernels = env.base().private().constants_unrecorded().find_prime(n);
            kernels
                .cloned()
                .or_else(|| crate::env::environment::find_meta(env, n, false))
                .map(|c| c.into_obj())
        }
    }

    /// The session's tables.
    fn tables(&self) -> &'a SessionTables {
        self.tables.expect("a question that is in its session")
    }

    /// Goes on under the engine's configuration `c`.
    fn set_config(&mut self, c: slean_meta_arena::Config) {
        self.acfg = c;
        self.rules = slean_meta_arena::Rules::of(&c);
    }

    /// The configuration's transparency.
    fn transparency(&self) -> TransparencyMode {
        of_arena_transparency(self.acfg.transparency)
    }
}

impl slean_meta_arena::ArenaCtx for MetaCtx<'_> {
    fn mdata_eq(
        chk: &slean_meta_arena::Checker<'_, Self>,
        a: slean_term::MDataId,
        b: slean_term::MDataId,
    ) -> bool {
        let (Some(a), Some(b)) = (encode_mdata(chk, a), encode_mdata(chk, b)) else {
            return false;
        };
        slean_leanobj::expr_eq::kvmap_eq(a.as_obj(), b.as_obj())
    }

    fn mdata_hash(
        chk: &slean_meta_arena::Checker<'_, Self>,
        m: slean_term::MDataId,
    ) -> Option<u64> {
        encode_mdata(chk, m).map(|kv| slean_kernel_lean::nbe_bridge::kvmap_hash(kv.as_obj()))
    }

    fn mctx(&self) -> &slean_meta_arena::MCtx {
        self.arena
    }

    fn mctx_mut(&mut self) -> &mut slean_meta_arena::MCtx {
        self.arena
    }

    fn enter_mctx_depth(&mut self) {
        if let Some(s) = &mut self.simp {
            s.enter_mctx_depth();
        }
    }

    fn leave_mctx_depth(&mut self) {
        simp_native::leave_mctx_depth(self);
    }

    fn with_lctx<'a, T>(
        chk: &mut slean_meta_arena::Checker<'a, Self>,
        lctx: &slean_meta_arena::Lctx,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'a, Self>) -> T,
    ) -> T {
        let (from, to) = (chk.context, chk.ctx.home(lctx.home()).decls);
        let outer = chk.ctx.arena.enter(lctx);
        chk.ctx.read_decls_of(from, to);
        chk.context = to;
        let r = k(chk);
        chk.context = from;
        chk.ctx.read_decls_of(to, from);
        chk.ctx.arena.leave(outer);
        r
    }

    fn local_decl_in(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        lctx: &slean_meta_arena::Lctx,
        x: ExprId,
    ) -> Option<LocalDecl> {
        let (from, to) = (chk.context, chk.ctx.home(lctx.home()).decls);
        chk.ctx.read_decls_of(from, to);
        let d = chk.local_decl(x);
        chk.ctx.read_decls_of(to, from);
        d
    }

    fn config(&self) -> slean_meta_arena::Config {
        self.acfg
    }

    fn realize_fun_info(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
        key: (ExprId, u32),
        full: bool,
        k: impl FnOnce(
            &mut slean_meta_arena::Checker<'_, Self>,
        ) -> slean_meta_arena::R<slean_meta_arena::funinfo::FunInfo>,
    ) -> slean_meta_arena::R<std::rc::Rc<slean_meta_arena::funinfo::FunInfo>> {
        let name = chk.ctx.name_obj(&chk.st, c);
        let env = &chk.ctx.env;
        let Some(rc) = crate::env::environment::realization_ctx(env, &name) else {
            return slean_meta_arena::error::throw(chk, Throw::NoRealizations);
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

    fn with_config<'c, T>(
        chk: &mut slean_meta_arena::Checker<'c, Self>,
        cfg: slean_meta_arena::Config,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'c, Self>) -> T,
    ) -> T {
        let old = (chk.ctx.acfg, chk.ctx.rules);
        if old.0 == cfg {
            return f(chk);
        }
        chk.ctx.set_config(cfg);
        let r = f(chk);
        (chk.ctx.acfg, chk.ctx.rules) = old;
        r
    }

    fn flags(&self) -> slean_meta_arena::Flags {
        self.opts.read().flags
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

    fn is_subobject_field(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        s: NameId,
        field: NameId,
    ) -> bool {
        let (s, field) = (
            chk.ctx.name_obj(&chk.st, s),
            chk.ctx.name_obj(&chk.st, field),
        );
        crate::env::structure::is_subobject_field_q(chk.ctx.env.clone(), s, field)
            .get()
            .is_some()
    }

    fn fresh_binder_name(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> slean_meta_arena::R<NameId> {
        let hygienic =
            crate::meta::meta_tactic::intro::is_hygienic(Value::cast_ref(&chk.ctx.options));
        let n = chk.ctx.name_obj(&chk.st, n);
        let fresh = if hygienic {
            // `simp`'s run shares Core's state with the code of Lean's that it calls; a question leaves its scopes to
            // `ask`.
            if !simp_native::take_macro_scope(chk) {
                chk.ctx.macro_scopes += 1;
            }
            // (The scope is seen nowhere: no answer names the variable, and a goal shows it as `n✝`.)
            let (at, scope) = (Name::anonymous(), Nat::small(0));
            slean_init::core_data::init::prelude::add_macro_scope(at, n, scope)
        } else {
            let at = chk.ctx.arena.current_lctx();
            let Some(at) = lean_context(chk, &at, false) else {
                return slean_meta_arena::decline("a goal's local context can't be written");
            };
            crate::data::vocab::local_context::get_unused_name(&at.lctx, &n)
        };
        Ok(chk.ctx.name_id(&mut chk.st, &fresh))
    }

    fn is_class(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        if let Some(&b) = chk.ctx.tables().classes.borrow().get(&c) {
            return b;
        }
        let n = chk.ctx.name_obj(&chk.st, c);
        let b = crate::env::class::is_class(chk.ctx.env.clone(), &n);
        chk.ctx.tables().classes.borrow_mut().insert(c, b);
        b
    }

    fn synth_pending(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: ExprId,
    ) -> slean_meta_arena::R<bool> {
        if chk.ctx.synth.is_some() {
            slean_meta_arena::synth::synth_pending(chk, m)
        } else if chk.ctx.synth_seed.is_some() {
            synth_shadow::synth_pending_outside(chk, m)
        } else {
            slean_meta_arena::default_synth_pending(chk, m)
        }
    }

    fn try_synth_instance(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        if chk.ctx.synth.is_some() {
            slean_meta_arena::synth::try_synth_instance(chk, ty)
        } else if chk.ctx.synth_seed.is_some() {
            synth_shadow::synth_instance_outside(chk, ty)
        } else {
            slean_meta_arena::decline("trySynthInstance: no instances here")
        }
    }

    fn out_param_positions(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Vec<Cut>> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let pos = crate::env::class::get_out_param_positions_q(chk.ctx.env.clone(), &n);
        pos.get().map(|a| a.iter().map(Nat::cut).collect())
    }

    fn is_matcher(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, c);
        crate::meta::imports::may_be_matcher_name(&n)
            && crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n).is_some()
    }

    fn matcher_discrs(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<(Cut, Cut)> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n)?;
        let first = matcher_info::get_first_discr_pos(&i);
        Some((first, i.num_discrs().cut()))
    }

    fn matcher_arity(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> Option<Cut> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::meta::imports::get_matcher_info_q(&chk.ctx.env, &n)?;
        Some(matcher_info::arity(&i))
    }

    fn unfold_proj_inst(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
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
    ) -> Option<Option<&'static slean_meta_arena::offset::NatHead>> {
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

    fn check_unfoldable(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> slean_meta_arena::R<bool> {
        // spec 027 FR20: `getUnfoldableConst?` (`isDeltaCandidate?`) throws Lean's `Unknown
        // constant` for a constant the environment's current view lacks.
        match with_const_facts(chk, c, |f, env| f.kind(env)) {
            None => unknown_constant(chk, c),
            Some(kind) => Ok(matches!(kind, ConstantKind::Defn | ConstantKind::Thm)),
        }
    }

    fn cache_infer_type(&self) -> bool {
        self.cache_infer_type
    }

    fn lean_infer_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<ExprId> {
        meta_tiers::lean_infer_cached(chk, e)
    }

    fn lean_infer_insert(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ty: ExprId,
    ) -> bool {
        meta_tiers::lean_infer_insert(chk, e, ty)
    }

    fn realizes_values(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, c);
        crate::env::environment::are_realizations_enabled_for_const(&chk.ctx.env, &n)
    }

    fn lean_fun_info_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
        n: usize,
    ) -> Option<std::rc::Rc<slean_meta_arena::funinfo::FunInfo>> {
        meta_tiers::lean_fun_info_cached(chk, f, n)
    }

    fn lean_fun_info_insert(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
        n: usize,
        info: &slean_meta_arena::funinfo::FunInfo,
    ) -> bool {
        meta_tiers::lean_fun_info_insert(chk, f, n, info)
    }

    fn charge_heartbeats(&self, n: u64) {
        self.charge(n);
    }

    fn forget_exception(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        chk.ctx.search_error = None;
        simp_native::forget_thrown();
    }

    fn check_heartbeats(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<()> {
        // By the step, not by the terms it made: what the overlay already holds from earlier
        // questions on the thread (which the scheduling decides) would decide the count.
        chk.ctx.charge(slean_meta_arena::beats::UNIFY);
        if chk.ctx.past_heartbeat_limit() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxHeartbeats("isDefEq")));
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

    fn check_system_at(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        heartbeats: u64,
        place: &'static str,
    ) -> slean_meta_arena::R<()> {
        // (DIFFERENCES.md, Heartbeats)
        chk.ctx.charge(heartbeats);
        if !chk.ctx.past_heartbeat_limit() {
            return Ok(());
        }
        if chk.ctx.simp.is_some() {
            // (The code of `simp`'s that catches exceptions sees this one.)
            return Err(simp_native::throw_max_heartbeats(chk, place));
        }
        let stop = slean_meta_arena::DefEqStop::MaxHeartbeats(place);
        chk.ctx.defeq_stop.set(Some(stop));
        slean_meta_arena::decline("checkSystem: maxHeartbeats")
    }

    fn decl_index(chk: &mut slean_meta_arena::Checker<'_, Self>, x: FVarId) -> Natural {
        let k = (x.0 & !slean_meta_arena::ctx::FOREIGN_FVAR) as usize;
        chk.ctx.fvar_index(k).unwrap_or_else(|| {
            crate::data::panic::option_get_bang_none(Nat::small(0));
            Natural::ZERO
        })
    }

    fn record_defeq_stop(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        stop: slean_meta_arena::DefEqStop,
    ) {
        if chk.ctx.defeq_stop.get().is_none() {
            chk.ctx.defeq_stop.set(Some(stop));
        }
    }

    fn stopped(&self) -> bool {
        self.defeq_stop.get().is_some()
    }

    fn note_recorded_read(&self, read: slean_meta_arena::RecordedRead) {
        self.deps.borrow_mut().note_read(read);
    }

    fn unification_hint_candidates(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        t: ExprId,
    ) -> slean_meta_arena::R<Vec<NameId>> {
        let Some(d) = chk.ctx.hints.clone() else {
            return Ok(Vec::new());
        };
        let hints = lookup::matches(chk, &d, t)?;
        Ok((hints.iter().map(|n| chk.ctx.name_id(&mut chk.st, n))).collect())
    }

    fn check_exponent(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: &Natural,
        warn: bool,
    ) -> bool {
        chk.ctx
            .note_recorded_read(slean_meta_arena::RecordedRead::ExponentiationThreshold);
        let limit = chk.ctx.opts.read().exponent_threshold;
        let within = match n.to_u64() {
            Some(n) => n <= limit,
            // (`limit` is `u64::MAX` for a threshold past it)
            None => {
                limit == u64::MAX
                    && *n <= (&exponent_threshold(Options::cast_ref(&chk.ctx.options))).into()
            }
        } && slean_meta_arena::rules::fits_the_runtime(n);
        if !within && warn {
            chk.ctx.refuse(Refused::Exponent(n.clone()));
        }
        within
    }

    fn check_shift_left(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        a: &slean_term::Natural,
        n: &slean_term::Natural,
    ) -> bool {
        if a.is_zero() {
            return true;
        }
        chk.ctx
            .note_recorded_read(slean_meta_arena::RecordedRead::ShiftLeftThreshold);
        let limit = chk.ctx.opts.read().shift_left_threshold;
        let within =
            n.to_u64().is_some_and(|n| n <= limit) && slean_meta_arena::rules::fits_the_runtime(n);
        if !within {
            chk.ctx.refuse(Refused::Shift(n.clone()));
        }
        within
    }

    fn nat_pow(b: &Natural, e: &Natural) -> Natural {
        crate::meta::form::nat_pow(b, e)
    }

    fn nat_shift_left(n: &Natural, s: &Natural) -> Natural {
        (&slean_rt::nat::shiftl(&n.into(), &s.into())).into()
    }

    fn log_mark(chk: &slean_meta_arena::Checker<'_, Self>) -> usize {
        chk.ctx.refused.borrow().len()
    }

    fn log_rollback(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: usize) {
        chk.ctx.refused.borrow_mut().truncate(mark);
    }

    fn is_annotation(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: slean_term::MDataId,
        kind: NameLit,
    ) -> bool {
        let kind = Self::static_name(chk, kind);
        let kind = chk.ctx.name_obj(&chk.st, kind);
        is_annotation(chk, m, &kind)
    }

    fn is_pattern_annotation(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: slean_term::MDataId,
    ) -> bool {
        is_annotation(chk, m, N_INACCESSIBLE.get())
            || lean_kv(chk, m)
                .is_some_and(|kv| crate::data::vocab::expr3::is_pattern_annotation(&kv))
    }

    fn env_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        synth_shadow::env_mark(chk)
    }

    fn env_rollback(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: usize) {
        synth_shadow::env_rollback(chk, mark)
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
                let pos = chk.ctx.dec.fvar_ordinal(&mut chk.st, fid.as_obj());
                out.push(chk.st.mk_fvar(FVarId(FOREIGN_FVAR | pos)));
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

    fn aux_parent_projection_info(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<(Cut, bool)> {
        use lean_types::lean::proj_fns::AuxParentProjectionInfoApi as _;
        let n = chk.ctx.name_obj(&chk.st, c);
        let i = crate::core::proj_fns::get_aux_parent_projection_info_q(chk.ctx.env.clone(), n)
            .get()
            .cloned()?;
        Some((i.num_params().cut(), i.from_class()))
    }

    fn decode_mvar(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId) -> bool {
        chk.ctx.decode_mvar_self(&mut chk.st, m)
    }

    fn decode_level_mvar(chk: &mut slean_meta_arena::Checker<'_, Self>, l: LevelId) -> bool {
        chk.ctx.decode_level_mvar_self(&mut chk.st, l)
    }

    fn part_panic(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        part: slean_meta_arena::Part,
    ) -> ExprId {
        use crate::data::vocab::expr::{
            app_arg_bang, app_fn_bang, binding_body_bang, binding_domain_bang,
        };
        let none = Expr::bvar(Nat::small(0));
        // They report the panic.
        let e = match part {
            slean_meta_arena::Part::Fn => app_fn_bang(&none),
            slean_meta_arena::Part::Arg => app_arg_bang(&none),
            slean_meta_arena::Part::Domain => binding_domain_bang(&none),
            slean_meta_arena::Part::Body => binding_body_bang(&none),
        };
        chk.ctx.dec.expr(&mut chk.st, e.as_obj())
    }

    fn out_of_bounds(chk: &mut slean_meta_arena::Checker<'_, Self>) -> ExprId {
        let report = lean_obj::LString::new("Error: index out of bounds");
        crate::core::rt::monad_env::report_panic(report);
        let c = Self::static_name(chk, name!("_inhabitedExprDummy"));
        chk.st.mk_const(c, slean_term::LevelsId::EMPTY)
    }

    fn undeclared_level(chk: &mut slean_meta_arena::Checker<'_, Self>, l: LevelId) -> Natural {
        if let TLevelView::MVar(n) = chk.st.level_view(l)
            && let Some(mctx) = &chk.ctx.dec.mctx
        {
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            // It reports the panic.
            crate::data::vocab::metavar_context::get_level_depth(mctx, id);
        }
        chk.ctx.undeclared_met += 1;
        Natural::ZERO
    }

    fn undeclared_mvar(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId) -> Natural {
        synth_shadow::undeclared(chk, m).map_or(Natural::ZERO, |d| Natural::from(d.depth()))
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
        let ty = chk.ctx.dec.expr(&mut chk.st, ty.as_obj());
        let ps = ps.iter().map(|n| chk.ctx.dec.name(&mut chk.st, n.as_obj()));
        Some((ps.collect(), ty))
    }

    fn asked(chk: &slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::trace::Asked {
        chk.ctx.traced
    }

    fn trace_push(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::trace::Event,
    ) {
        let then = traced::Then::now(&chk.ctx.arena);
        chk.ctx.trace.push((then, ev));
    }

    fn keep_exception(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        stop: &slean_meta_arena::Stop,
    ) -> slean_meta_arena::trace::Exception {
        let thrown = traced::Thrown::of(chk, stop);
        let kept = &mut chk.ctx.shown_exceptions;
        let number = u32::try_from(kept.len()).expect("fewer exceptions than 2^32");
        kept.push(thrown);
        slean_meta_arena::trace::Exception(number)
    }

    fn always_catch<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<T>,
    ) -> slean_meta_arena::R<Option<T>> {
        // (What ended the question before is still what it ends with, and `k` may show it.)
        let before = chk.ctx.defeq_stop.take();
        let around = chk.ctx.ended_by.replace(before);
        let error = chk.ctx.search_error.clone();
        let r = simp_native::keeping_thrown(|| k(chk));
        let limit = chk.ctx.defeq_stop.replace(before);
        chk.ctx.ended_by.set(around);
        chk.ctx.search_error = error;
        match r {
            Ok(r) => Ok(Some(r)),
            // (Not where the engine has no answer.)
            Err(stop) => match *stop {
                slean_meta_arena::Stop::Declined(_) if limit.is_none() => Err(stop),
                _ => Ok(None),
            },
        }
    }

    fn is_unnamed(chk: &slean_meta_arena::Checker<'_, Self>, x: FVarId) -> bool {
        let object = (x.0 & FOREIGN_FVAR != 0)
            .then(|| chk.ctx.dec.fvar_objs.get((x.0 & !FOREIGN_FVAR) as usize));
        let named = |x: &Obj| matches!(<Name as Value>::cast_ref(x).view(), NameView::Anonymous);
        object.flatten().is_some_and(named)
    }

    fn report_panic(report: &'static str) {
        // (Its exception comes when the question is answered.)
        crate::core::rt::monad_env::report_panic(lean_obj::LString::new(report));
    }

    fn take_back_empty_context(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        use slean_meta_arena::trace::Event;
        chk.ctx
            .trace
            .pop_if(|(_, ev)| matches!(ev, Event::Context(_)))
            .is_some()
    }

    fn synth_instance(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        if chk.ctx.simp.is_some() {
            <Self as slean_meta_arena::simp::SimpHost>::simp_synth_instance(chk, ty)
        } else {
            synth_shadow::synth_instance_outside(chk, ty)
        }
    }
}

/// The keys of the engine's terms in Lean's trees (spec 027 FR66).
impl lookup::KeyObjects for slean_meta_arena::Checker<'_, MetaCtx<'_>> {
    fn name_obj(&mut self, n: NameId) -> Name {
        self.ctx.name_obj(&self.st, n)
    }

    fn name_hash(&self, n: NameId) -> u64 {
        self.st.name_hash(n)
    }

    fn fvar_obj(&mut self, FVarId(i): FVarId) -> lean_types::lean::expr::FVarId {
        if i & FOREIGN_FVAR != 0
            && let Some(x) = self.ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize)
        {
            return Value::from_obj(x.clone());
        }
        synth_shadow::trace_fvar_id(self, i)
    }

    fn index_obj(&mut self, i: u32) -> lean_obj::Nat {
        slean_kernel_lean::nbe_bridge::meta_field_number(i).expect("an index that Lean gave")
    }

    fn nat_obj(&mut self, n: NatValue) -> lean_obj::Nat {
        slean_kernel_lean::codec::nat_obj(&self.st, n)
    }

    fn str_obj(&mut self, s: slean_term::StrId) -> lean_obj::LString {
        lean_obj::LString::new(self.st.str(s))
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
    let mut out = Vec::new();
    walk_node(ds.root(), &mut out);
    for v in ds.tail().iter() {
        out.push(v.get().cloned());
    }
    out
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
                let info = dec.mvar_info(st, m, id, d.clone(), &mctx);
                let value = (!dec.e_assign_empty.1)
                    .then(|| crate::meta::meta_basic::mctx_expr_assignment(&mctx, &info.id));
                let value = value.flatten().map(|v| dec.expr(st, v.as_obj()));
                self.declare_mvar(st, info, value);
                ok = true;
            }
        }
        self.dec.sync_fvar_decls_len();
        ok
    }

    /// The context `home` ([`MetaCtx::homes`]).
    fn home(&self, home: slean_meta_arena::Home) -> &HomeContext {
        &self.homes[home.0 as usize]
    }

    /// The question's own local context, as the engine's.
    fn question_lctx(&mut self, st: &mut Local<'_>) -> slean_meta_arena::Lctx {
        let l = self.dec.lctx_list(st, &self.homes[0].lctx);
        self.homes[0].vars = l.clone();
        l
    }

    /// The home of the variables and instances of Lean's local context `lctx` with the local
    /// instances `insts`.
    fn home_of(
        &mut self,
        st: &mut Local<'_>,
        lctx: &lean_types::lean::local_context::LocalContext,
        insts: &lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    ) -> slean_meta_arena::Home {
        let same = |i: &u32| {
            let own = &self.homes[*i as usize].insts;
            own.as_obj().ptr_eq(insts.as_obj()) || own.iter().eq(insts.iter())
        };
        let question = self.homes[0].lctx.as_obj().ptr_eq(lctx.as_obj());
        let at = self.homes_at.get(&lctx.as_obj().addr());
        let mut homes = question
            .then_some(0)
            .into_iter()
            .chain(at.into_iter().flatten().copied());
        if let Some(i) = homes.clone().find(same) {
            return slean_meta_arena::Home(i);
        }
        let i = self.homes.len() as u32;
        let decls = homes.next().unwrap_or(i);
        self.homes_at
            .entry(lctx.as_obj().addr())
            .or_default()
            .push(i);
        let vars = self.dec.lctx_list(st, lctx);
        self.homes.push(HomeContext {
            vars: vars.at(slean_meta_arena::Home(i)),
            ..HomeContext::new(lctx.clone(), insts.clone(), decls)
        });
        slean_meta_arena::Home(i)
    }

    /// The local context `lctx` of a metavariable of Lean's, with its local instances `insts`.
    fn lctx_of(
        &mut self,
        st: &mut Local<'_>,
        lctx: &lean_types::lean::local_context::LocalContext,
        insts: &lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    ) -> slean_meta_arena::Lctx {
        let home = self.home_of(st, lctx, insts);
        match home {
            slean_meta_arena::Home::QUESTION => self.dec.lctx_list(st, lctx),
            _ => self.home(home).vars.clone(),
        }
    }

    /// Reads the foreign variables' declarations in the local context of the home `to` from here,
    /// no longer in that of `from` ([`HomeContext::decls`]).
    fn read_decls_of(&mut self, from: u32, to: u32) {
        if from == to {
            return;
        }
        let (from, to) = (from as usize, to as usize);
        let zeta = std::mem::take(&mut self.homes[to].zeta_fvars);
        self.homes[from].zeta_fvars = self.zeta_fvars.replace(zeta);
        self.homes[from].marks = Some(self.dec.marks());
        self.lctx = self.homes[to].lctx.clone();
        self.dec.enter(self.lctx.clone(), self.homes[to].marks);
    }

    /// The metavariable `i`, assigned `value`, as the engine declares it.
    fn mvar_decl(&mut self, st: &mut Local<'_>, i: &MVarInfo) -> slean_meta_arena::MVarDecl {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        slean_meta_arena::MVarDecl {
            term: i.term,
            ty: i.ty,
            lctx: self.lctx_of(st, i.decl.lctx(), i.decl.local_instances()),
            kind: match i.kind {
                0 => slean_meta_arena::MVarKind::Natural,
                1 => slean_meta_arena::MVarKind::Synthetic,
                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
            },
            depth: i.depth.clone(),
            num_scope_args: i.num_scope_args.clone(),
            instance_typed: i.instance_typed,
            user_name: i.user_name,
        }
    }

    /// Declares the metavariable `i` to the engine, assigned `value`.
    fn declare_mvar(&mut self, st: &mut Local<'_>, i: MVarInfo, value: Option<ExprId>) {
        let d = self.mvar_decl(st, &i);
        self.arena.add_decl(d, value);
        self.mvar_ids.push((i.term, i.id));
    }

    /// The metavariables [`Dec::collect`] registered, for the question's context
    /// ([`slean_meta_arena::MCtx::new`]): their declarations, and what they are in Lean.
    fn take_mvar_decls(
        &mut self,
        st: &mut Local<'_>,
    ) -> (
        Vec<slean_meta_arena::MVarDecl>,
        Vec<(ExprId, lean_types::lean::expr::MVarId)>,
    ) {
        let infos = std::mem::take(&mut self.dec.mvars);
        let infos = infos.into_iter();
        let decls = infos.map(|i| (self.mvar_decl(st, &i), (i.term, i.id)));
        decls.unzip()
    }

    /// Declares to the engine what [`Dec::collect`] registered while it runs.
    fn declare_collected(&mut self, st: &mut Local<'_>) {
        for i in std::mem::take(&mut self.dec.mvars) {
            if self.arena.decl(i.term).is_none() {
                let value = self.dec.eassigned.remove(&i.term);
                self.declare_mvar(st, i, value);
            }
        }
        for d in std::mem::take(&mut self.dec.lmvars) {
            if !self.arena.has_level_decl(d.level) {
                let value = self.dec.lassigned.remove(&d.level);
                self.arena.add_level_decl(d, value);
            }
        }
        for (m, da) in std::mem::take(&mut self.dec.delayed_assigns) {
            self.arena.add_delayed(m, da);
        }
        self.dec.sync_fvar_decls_len();
    }

    /// Notes for the engine whether the question's context has values that it hasn't read ([`slean_meta_arena::MCtx`]'s
    /// `nothing_assigned`).
    fn note_unread_assignments(&mut self) {
        let dec = &*self.dec;
        self.arena.has_lazy_expr_assigns = !dec.e_assign_empty.1 || !dec.d_assign_empty.1;
        self.arena.has_lazy_level_assigns = !dec.l_assign_empty.1;
    }

    /// Declares to the engine while it runs the metavariables that the term `e` of Lean's leads to, which the question's own
    /// terms may not.
    fn declare_what(&mut self, st: &mut Local<'_>, e: ExprId) {
        if st.expr(e).has_mvar() {
            self.dec.on_demand(|dec| dec.collect(st, &[e]));
            self.declare_collected(st);
        }
    }

    /// Declares to the engine what the term `x` of Lean's names, as `mctx` has it: Lean's context now, where code of Lean's
    /// may have assigned a metavariable since the question began.
    pub(super) fn declare_as_in(
        &mut self,
        st: &mut Local<'_>,
        mctx: lean_types::lean::metavar_context::MetavarContext,
        x: ExprId,
    ) {
        let begun = self.dec.mctx.clone();
        self.dec.read_mctx(Some(mctx));
        self.dec.collect(st, &[x]);
        self.dec.read_mctx(begun);
        self.declare_collected(st);
    }

    /// Lean's local context and local instances of a metavariable the engine made in `lctx`; `None`
    /// where it is under a binder of the engine's.
    fn lean_lctx(
        &self,
        lctx: &slean_meta_arena::Lctx,
    ) -> Option<(
        lean_types::lean::local_context::LocalContext,
        lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    )> {
        use lean_types::lean::expr::ExprView;
        use lean_types::lean::metavar_context::LocalInstanceApi as _;
        if lctx.iter().any(|k| k & slean_meta_arena::LOCAL_FVAR != 0) {
            return None;
        }
        let home = self.home(lctx.home());
        let mut l = home.lctx.clone();
        if lctx.partial() {
            for k in home.vars.iter().filter(|k| !lctx.contains(k)) {
                let id = self.dec.fvar_objs.get(*k as usize)?;
                l = crate::data::vocab::local_context::erase(l, Value::cast_ref(id));
            }
        }
        let insts = match (lctx.bare(), lctx.partial()) {
            (true, _) => lean_obj::LArray::new(),
            (_, false) => home.insts.clone(),
            _ => {
                let kept = home.insts.iter().filter(|li| match li.fvar().view() {
                    ExprView::Fvar { fvar_id } => {
                        crate::data::vocab::local_context::contains(&l, fvar_id)
                    }
                    _ => true,
                });
                lean_obj::LArray::from_vec(kept.cloned().collect())
            }
        };
        Some((l, insts))
    }

    /// Decodes a single universe metavariable `l` on demand from `self.dec.mctx` into `self.arena`.
    pub(super) fn decode_level_mvar_self(&mut self, st: &mut Local<'_>, l: LevelId) -> bool {
        if self.arena.has_level_decl(l) {
            return true;
        }
        let TLevelView::MVar(n) = st.level_view(l) else {
            return false;
        };
        let Some((depth, value)) = self.dec.level_mvar_state(st, n) else {
            return false;
        };
        let decl = slean_meta_arena::LMVarDecl { level: l, depth };
        self.arena.add_level_decl(decl, value);
        true
    }

    /// spec 044 FR9: whether the elaboration is interrupted (`checkSystem`'s `checkInterrupted`), at this step of the
    /// question's ([`slean_rt::wanted::Steps`]).
    pub(crate) fn interrupted(&self) -> bool {
        let token = self.cancel_tk.as_ref().map(lean_obj::Value::as_obj);
        self.steps.should_stop(token).is_some()
    }

    /// `checkMaxHeartbeatsCore`'s test: more than `max` heartbeats (0: no limit) since
    /// `initHeartbeats`.
    pub(crate) fn heartbeats_past(&self, max: u64) -> bool {
        max != 0 && slean_leanobj::abi::heartbeats().saturating_sub(self.init_heartbeats) > max
    }

    /// Counts `n` heartbeats, but no further than just past the elaboration's limit, at which whoever asks for it next ends: one
    /// step can take many times what all before it took together (a term's parts are counted as often as they occur). What's spent
    /// stays with code that goes on after code with a budget of its own (`withCurrHeartbeats`).
    fn count(&self, n: u64) {
        let spent = slean_leanobj::abi::heartbeats().saturating_sub(self.init_heartbeats);
        let left = match self.max_heartbeats {
            0 => u64::MAX,
            max => max.saturating_add(1).saturating_sub(spent),
        };
        lean_obj::charge(n.min(left));
    }

    /// Charges for a step that takes `n` heartbeats in Lean ([`slean_meta_arena::beats::charged`]).
    pub(crate) fn charge(&self, n: u64) {
        self.count(slean_meta_arena::beats::charged(n));
    }

    /// `checkMaxHeartbeats`'s: past the elaboration's own limit.
    pub(crate) fn past_heartbeat_limit(&self) -> bool {
        self.heartbeats_past(self.max_heartbeats)
    }

    /// How the free variable `k` is declared where the engine works (looked up once a local context).
    fn declared_as(&mut self, k: u32) -> Declared {
        if let Some(d) = self.dec.collected_fvars.declared_as(k) {
            return d;
        }
        let Some(o) = self.dec.fvar_objs.get(k as usize) else {
            return Declared::Nowhere;
        };
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
        let Some(d) = self.lctx.fvar_id_to_decl().find(id) else {
            return Declared::Nowhere;
        };
        let d = Declared::of(d);
        self.dec.collected_fvars.set_declared_as(k, d);
        d
    }

    /// The index (`LocalDecl.index`) of free variable `k`'s declaration in the question's local
    /// context.
    pub(crate) fn fvar_index(&self, k: usize) -> Option<Natural> {
        let fv = self.dec.fvar_objs.get(k)?;
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv);
        let d = self.lctx.fvar_id_to_decl().find(id)?;
        match d.view() {
            LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                Some(index.into())
            }
        }
    }

    /// Runs `f` at transparency `t` (and `canUnfold` predicate `at_matcher`).
    fn with_transparency<T>(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        t: TransparencyMode,
        at_matcher: bool,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> T,
    ) -> T {
        use slean_meta_arena::ArenaCtx as _;
        let config = slean_meta_arena::Config {
            transparency: to_arena_transparency(t),
            can_unfold_at_matcher: at_matcher,
            ..chk.ctx.config()
        };
        MetaCtx::with_config(chk, config, f)
    }

    /// The checker's name for Lean's `n`.
    fn name_id(&self, st: &mut Local<'_>, n: &Name) -> NameId {
        store_name(st, n, &mut *self.tables().name_ids.borrow_mut())
    }

    fn name_obj(&self, st: &Local<'_>, n: NameId) -> Name {
        slean_kernel_lean::names::name_obj(st, n, &mut *self.tables().names.borrow_mut())
    }
}

/// Lean's `n` in the checker's store. For a name that is none of a store's, which only unsafe code makes
/// ([`slean_kernel_lean::names::Unfit`]), the process stops: taken for another name, it would mean what
/// that one means.
fn store_name(
    st: &mut Local<'_>,
    n: &Name,
    ids: &mut impl slean_kernel_lean::names::NameIds,
) -> NameId {
    let id = slean_kernel_lean::names::name_id(st, n, ids);
    id.unwrap_or_else(|why| panic!("{}", why.reason()))
}

impl ReduceCtx for MetaCtx<'_> {
    const FOREIGN_FVARS: bool = true;
    const MVARS: bool = true;

    /// The room below the caller on Lean's thread (spec 027 FR20): 1 GiB stacks
    /// (`slean_rt::init::thread_stack_size`), less what the elaboration holds above.
    fn stack_room() -> Option<usize> {
        Some(slean_base::stack::left())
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
    ) -> slean_meta_arena::R<Option<ExprId>> {
        slean_meta_arena::whnf_delayed_assigned(chk, f, e)
    }

    fn loose_bvar<T>(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<T> {
        // (The exception comes at the question's end.)
        let report = lean_obj::LString::new(crate::meta::whnf::LOOSE_BVAR);
        crate::core::rt::monad_env::report_panic(report);
        slean_meta_arena::error::throw(chk, Throw::Panicked)
    }

    fn static_name(chk: &mut slean_meta_arena::Checker<'_, Self>, lit: NameLit) -> NameId {
        // A `'static` literal keeps its address for the process's life: the same literal, the
        // same name (two copies of one text are two entries for the same name).
        let key = (lit.text().as_ptr() as usize, lit.text().len());
        if let Some(&n) = chk.ctx.imported.borrow().names.get(&key) {
            return n;
        }
        let n = chk.st.mk_name_lit(lit);
        chk.ctx.imported.borrow_mut().names.insert(key, n);
        n
    }

    fn zeta_delta_fvar(&self, fv: FVarId) -> bool {
        // `whnfEasyCases`: a `let` variable (not a `have`) of Meta's local context reduces when it
        // is an implementation detail, with `zetaDelta`, or when `zetaDeltaSet` has it. The
        // checker's own variables follow `zetaDelta`.
        if fv.0 & FOREIGN_FVAR == 0 {
            return self.acfg.zeta_delta;
        }
        let k = fv.0 & !FOREIGN_FVAR;
        // What the variable's declaration decides, whatever the configuration (which changes
        // within a question, `withInferTypeConfig` among others): `Some(always)` for a `let`
        // (`always` when an implementation detail or in `zetaDeltaSet`), `None` for another
        // declaration; an unknown variable follows `zetaDelta`.
        let known = self.zeta_fvars.borrow().get(&k).copied();
        let zeta = match known {
            Some(x) => x,
            None => {
                let x = match self.dec.fvar_objs.get(k as usize) {
                    Some(o) => {
                        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(o);
                        match self.lctx.fvar_id_to_decl().find(id) {
                            Some(d) => match d.view() {
                                LocalDeclView::Ldecl { nondep: false, .. } => ZetaFVar::Let(
                                    crate::data::vocab::local_context::is_implementation_detail(d)
                                        || crate::meta::imports::fvar_id_set_contains(
                                            &self.zeta_delta_set,
                                            id,
                                        ),
                                ),
                                _ => ZetaFVar::Not,
                            },
                            None => ZetaFVar::Unknown,
                        }
                    }
                    None => ZetaFVar::Unknown,
                };
                self.zeta_fvars.borrow_mut().insert(k, x);
                x
            }
        };
        match zeta {
            ZetaFVar::Let(always) => always || self.acfg.zeta_delta,
            ZetaFVar::Not => false,
            ZetaFVar::Unknown => self.acfg.zeta_delta,
        }
    }

    fn tracks_zeta_delta(&self) -> bool {
        self.track_zeta_delta
    }

    fn effects(&self) -> Option<(Effects, Effects)> {
        Some(self.arena.effects())
    }

    fn repeat(&mut self, effects: Effects) {
        self.arena.repeat(effects);
    }

    fn traces_anything(&self) -> bool {
        self.traced.any()
    }

    fn rules(&self) -> slean_meta_arena::Rules {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        use slean_meta_arena::ArenaCtx as _;
        debug_assert_eq!(self.rules, slean_meta_arena::Rules::of(&self.config()));
        // (A matcher's discriminant is reduced without the predicate, `whnfMatcher`.)
        let rules = self.rules.exporting(self.env.is_exporting());
        rules.under_a_predicate(self.custom_can_unfold())
    }

    fn custom_can_unfold(&self) -> bool {
        self.custom_can_unfold.is_some() && !self.acfg.can_unfold_at_matcher
    }

    fn aside<'a, T>(
        chk: &mut slean_meta_arena::Checker<'a, Self>,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'a, Self>) -> T,
    ) -> T {
        let beats = slean_leanobj::abi::heartbeats();
        let reads = (chk.ctx.opts.reads.get(), chk.ctx.unfolds_asked.get());
        let stop = chk.ctx.defeq_stop.get();
        let tiers = chk.ctx.meta_tiers.take();
        let limit = std::mem::take(&mut chk.ctx.max_heartbeats);
        let realized = std::mem::take(&mut chk.ctx.imported.borrow_mut().fun_infos);
        let r = slean_meta_arena::unnamed(chk, k);
        chk.ctx.imported.borrow_mut().fun_infos = realized;
        chk.ctx.max_heartbeats = limit;
        chk.ctx.meta_tiers = tiers;
        chk.ctx.defeq_stop.set(stop);
        chk.ctx.opts.reads.set(reads.0);
        chk.ctx.unfolds_asked.set(reads.1);
        slean_leanobj::abi::set_heartbeats(beats);
        r
    }

    fn reduction_generation(&self) -> Option<[u64; 3]> {
        Some(self.arena.reduction_generation())
    }

    fn heartbeats(&self) -> u64 {
        slean_leanobj::abi::heartbeats()
    }

    fn meta_keeps(&mut self, effects: Effects) {
        self.arena.meta_keeps(effects);
    }

    fn unkeyed_reads(&self) -> slean_meta_arena::ctx::UnkeyedReads {
        slean_meta_arena::ctx::UnkeyedReads {
            options: self.opts.reads.get(),
            unfolds: self.unfolds_asked.get(),
        }
    }

    fn note_unkeyed(&self, reads: u32) {
        use slean_meta_arena::ctx::UnkeyedReads as U;
        if reads & U::OPTION != 0 {
            self.opts.read();
        }
        if reads & U::UNFOLD != 0 {
            self.unfolds_asked.set(self.unfolds_asked.get() + 1);
        }
    }

    fn lean_whnf_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<ExprId> {
        meta_tiers::lean_whnf_cached(chk, e)
    }

    fn lean_whnf_insert(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        r: ExprId,
    ) -> bool {
        meta_tiers::lean_whnf_insert(chk, e, r)
    }

    fn foreign_local_decl(&mut self, st: &mut Local<'_>, fv: FVarId) -> Option<LocalDecl> {
        let k = fv.0 & !FOREIGN_FVAR;
        if k >= PLACEHOLDER_FVAR {
            return self.imported.borrow().placeholder_decl;
        }
        if self.declared_as(k) == Declared::Nowhere {
            return None;
        }
        if self.dec.collected_fvars.contains(k) {
            return self.dec.fvar_decls.get(k as usize).copied().flatten();
        }
        // On-demand decode & collection of `k` (and only `k`'s transitive closure): avoids
        // eagerly decoding every `FVar`'s dependent type in `Dec::collect` before `isDefEq`.
        self.dec.on_demand(|dec| dec.collect_one_fvar(st, k));
        self.declare_collected(st);
        self.dec.fvar_decls.get(k as usize).copied().flatten()
    }

    fn declared_fvar(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_meta_arena::R<()> {
        let TExprView::FVar(FVarId(k)) = chk.st.expr_view(e) else {
            return Ok(());
        };
        // The checker's own and the matchers' variables are declared.
        let own = k & FOREIGN_FVAR == 0;
        let k = k & !FOREIGN_FVAR;
        if own || k >= PLACEHOLDER_FVAR {
            return Ok(());
        }
        if chk.ctx.declared_as(k) != Declared::Nowhere {
            return Ok(());
        }
        let failure = slean_meta_arena::Throw::UnknownFVar(e);
        slean_meta_arena::error::throw(chk, failure)
    }

    fn const_in_view<'a>(
        chk: &slean_meta_arena::Checker<'a, Self>,
        n: NameId,
        c: slean_meta_arena::CRef<'a>,
    ) -> Option<slean_meta_arena::CRef<'a>> {
        use slean_term::decl::{AxiomVal, ConstantInfo};
        if !chk.ctx.env.is_exporting() {
            return Some(c);
        }
        let kind = with_const_facts(chk, n, |f, env| f.kind(env));
        match (kind, &*c) {
            (None, _) => None,
            (Some(ConstantKind::Axiom), held @ (ConstantInfo::Defn(_) | ConstantInfo::Thm(_))) => {
                let axiom = || {
                    std::rc::Rc::new(ConstantInfo::Axiom(AxiomVal {
                        cval: held.cval().clone(),
                        is_unsafe: held.is_unsafe(),
                    }))
                };
                let c = with_const_facts(chk, n, |f, _| f.unexposed.get_or_init(axiom).clone());
                Some(slean_meta_arena::CRef::Over(c))
            }
            _ => Some(c),
        }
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
        self.declared_as(k) == Declared::Let
    }

    fn unfold_ok(&self, st: &Local<'_>, c: &slean_term::decl::ConstantInfo) -> bool {
        // `getUnfoldableConst?` (Lean/Meta/GetUnfoldableConst.lean): a theorem never unfolds.
        if matches!(c, slean_term::decl::ConstantInfo::Thm(_)) {
            return false;
        }
        self.unfolds_asked.set(self.unfolds_asked.get() + 1);
        let n = c.name();
        let key = (
            (self.transparency() as u8) | ((self.env.is_exporting() as u8) << 4),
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
            && let Some(&cached) = self.tables().unfold.borrow().get(&key)
        {
            return cached == UnfoldCached::Yes;
        }
        let name = self.name_obj(st, n);
        let hidden = !matches!(
            heads::kind_in_view(&self.env, &name),
            Some(ConstantKind::Defn | ConstantKind::Thm)
        );
        let cached = if hidden {
            UnfoldCached::Hidden
        } else if let Some(cu) = custom {
            use lean_types::lean::meta::basic::ConfigApi as _;
            let cfg = cu
                .base_cfg
                .clone()
                .with_transparency(self.transparency())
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
            self.transparency(),
            self.acfg.can_unfold_at_matcher,
            &name,
        ) {
            UnfoldCached::Yes
        } else {
            UnfoldCached::No
        };
        if custom.is_none() {
            self.tables().unfold.borrow_mut().insert(key, cached);
        }
        cached == UnfoldCached::Yes
    }

    /// Meta's `whnfCore` reductions the kernel does not know: a matcher's application
    /// (`reduceMatcher?`), and an auxiliary recursor's or `noConfusion`'s unfolded
    /// (`isAuxDef`, `deltaBetaDefinition`).
    fn reduce_app(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        in_whnf_core: bool,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        let f = chk.st.app_head(e);
        let TExprView::Const(c, _) = chk.st.expr_view(f) else {
            return Ok(None);
        };
        let facts = const_facts(chk, c);
        let said = facts.named_matcher.then(|| said(chk, c));
        let env = &chk.ctx.env;
        let matcher = said.as_ref().and_then(|s| s.matcher(env, &facts));
        let step = heads::core_step(
            facts.kind(env),
            || matcher.is_some(),
            || facts.aux_recursor(env),
        );
        let args = |chk: &slean_meta_arena::Checker<'_, Self>| {
            slean_meta_arena::app_spine_small(&chk.st, e).1
        };
        let r = match step {
            CoreStep::Stays => return Ok(None),
            CoreStep::Axiom => {
                // (`reduceRecMatcher?` doesn't count it.)
                if in_whnf_core {
                    record_unfold_axiom(chk, c);
                }
                return Ok(None);
            }
            CoreStep::Matcher => {
                let info = matcher.expect("the step says so");
                let args = args(chk);
                return reduce_matcher(chk, f, &args, info);
            }
            CoreStep::AuxDef => {
                let r = delta_beta(chk, e)?;
                // (`whnfCore` counts it before it finds that the head has too many universes, or too few.)
                if r.is_some() || in_whnf_core {
                    chk.count(Counted::Unfold, c);
                }
                return Ok(r);
            }
            CoreStep::Rec | CoreStep::Quot => {
                let args = args(chk);
                match chk.find_or_load_const(c).as_deref() {
                    Some(slean_term::decl::ConstantInfo::Rec(rv)) => {
                        reduce_rec(chk, c, e, rv, &args)?
                    }
                    Some(slean_term::decl::ConstantInfo::Quot(q)) => {
                        reduce_quot_rec(chk, q.kind, &args)?
                    }
                    _ => None,
                }
            }
        };
        if r.is_some() {
            chk.count(Counted::Unfold, c);
        }
        Ok(r)
    }

    /// Meta's `unfoldDefinition?` where it is not the kernel's delta: smart unfolding (the
    /// `_sunfold` body, kept only when `smartUnfoldingReduce?` reduces its marked matches and the
    /// structural recursion's argument reduces to a constructor; a constant alone with a
    /// `_sunfold` body does not unfold), a matcher, which delta never unfolds (`whnfCore` reduces
    /// it), and `unfoldProjInstWhenInstances?` for a head the transparency does not unfold.
    fn delta(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_meta_arena::R<slean_meta_arena::ctx::Delta> {
        use slean_meta_arena::ctx::Delta;
        let f = chk.st.app_head(e);
        let TExprView::Const(c, ls) = chk.st.expr_view(f) else {
            return Ok(Delta::Stop);
        };
        let has_args = f != e;
        // `matchConstAux (ignoreTransparency := true)`: consume before any early exit so a failed
        // unfolding never leaves `ignore_transparency` set for the next `delta` call.
        let ignore = std::mem::take(&mut chk.ctx.ignore_transparency);
        let kind = with_const_facts(chk, c, |f, env| f.kind(env));
        let info = if kind == Some(ConstantKind::Defn) {
            // (The environment has it: one that can't be read is an error, not a constant to leave alone.)
            chk.ensure(c)?;
            chk.find_const(c)
        } else {
            None
        };
        let how = heads::Unfolding {
            alone: !has_args,
            ignoring: ignore,
            mode: chk.ctx.transparency(),
        };
        let unfolds = || info.as_ref().is_some_and(|c| chk.ctx.unfold_ok(&chk.st, c));
        match heads::delta_step(kind, how, unfolds) {
            DeltaStep::Stays => return Ok(Delta::Stop),
            DeltaStep::Unknown => return unknown_constant(chk, c),
            DeltaStep::Axiom => {
                record_unfold_axiom(chk, c);
                return Ok(Delta::Stop);
            }
            DeltaStep::Instance => {
                return Ok(match unfold_proj_inst(chk, e, c)? {
                    Some(r) => Delta::To(r),
                    None => Delta::Stop,
                });
            }
            DeltaStep::Unfolds => {}
        }
        let Some(info) = info else {
            return Ok(Delta::Stop);
        };
        if chk.st.levels(ls).len() != info.cval().level_params.len() {
            return Ok(Delta::Stop);
        }
        let facts = const_facts(chk, c);
        // The `smartUnfolding` option is read for a constant with a `_sunfold` body and for a
        // matcher: any other unfolds alike without it.
        let said = said(chk, c);
        let Some(sunfold) = said.sunfold(&chk.ctx.env, &facts) else {
            // `unfoldDefinition?`: an application of a matcher is left to `whnfCore`; the
            // matcher alone (its `.const` case) unfolds like any definition (`cond.match_1 =?=
            // List.filter.match_1`, two matchers with the same value).
            if has_args
                && facts.named_matcher
                && said.matcher(&chk.ctx.env, &facts).is_some()
                && chk.ctx.opts.read().smart_unfolding
            {
                return Ok(Delta::Stop);
            }
            return unfold_default(chk, e, c, &facts, has_args);
        };
        if !chk.ctx.opts.read().smart_unfolding {
            return unfold_default(chk, e, c, &facts, has_args);
        }
        if !has_args {
            return Ok(Delta::Stop);
        }
        let mut args = Vec::new();
        chk.st.app_spine(e, &mut args);
        // `deltaBetaDefinition fAuxInfo fLvls e.getAppRevArgs (preserveMData := true)`: the
        // `_sunfold` body at these levels, decoded once for the session.
        let exporting = chk.ctx.env.is_exporting();
        let known = if sunfold.imported {
            chk.ctx
                .imported
                .borrow()
                .sunfold_values
                .get(&(c, ls, exporting))
                .copied()
        } else {
            chk.ctx
                .tables()
                .sunfold_values
                .borrow()
                .get(&(c, ls))
                .copied()
        };
        let v = match known {
            Some(v) => v,
            None => {
                let lvls: Vec<LevelId> = chk.st.levels(ls).to_vec();
                if sunfold.params.len() != lvls.len() {
                    return Ok(Delta::Stop);
                }
                let params = sunfold.params.iter().cloned();
                let lsubst: Vec<(Name, LevelId)> = params.zip(lvls).collect();
                let dec = &mut *chk.ctx.dec;
                let v = dec.expr_with_lsubst(&mut chk.st, sunfold.value.as_obj(), lsubst);
                if sunfold.imported {
                    chk.ctx
                        .imported
                        .borrow_mut()
                        .sunfold_values
                        .insert((c, ls, exporting), v);
                } else {
                    chk.ctx
                        .tables()
                        .sunfold_values
                        .borrow_mut()
                        .insert((c, ls), v);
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
            chk.count(Counted::Unfold, c);
            return Ok(Delta::To(r));
        };
        let Some(&rec_arg) = pos.of(&args) else {
            return Ok(Delta::Stop);
        };
        use TransparencyMode as T;
        let t = chk.ctx.transparency();
        let at_matcher = chk.ctx.acfg.can_unfold_at_matcher
            || matches!(t, T::Reducible | T::Instances | T::Implicit);
        let w = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(rec_arg))?;
        if is_constructor_app(chk, w)? {
            chk.count(Counted::Unfold, c);
            Ok(Delta::To(r))
        } else {
            Ok(Delta::Stop)
        }
    }

    fn check_whnf(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        spent: slean_meta_arena::ctx::Spent,
    ) -> slean_meta_arena::R<()> {
        use slean_meta_arena::ctx::Spent;
        match spent {
            Spent::Step => chk.ctx.charge(slean_meta_arena::beats::WHNF),
            Spent::Again(n) => chk.ctx.count(n),
        }
        if chk.ctx.past_heartbeat_limit() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::MaxHeartbeats("whnf")));
            return slean_meta_arena::decline("whnf: maxHeartbeats");
        }
        if chk.ctx.interrupted() {
            chk.ctx
                .defeq_stop
                .set(Some(slean_meta_arena::DefEqStop::Interrupted));
            return slean_meta_arena::decline("whnf: interrupted");
        }
        Ok(())
    }

    fn rec_depth(&self) -> (u32, u32) {
        (self.rec_depth.here, self.rec_depth.limit)
    }

    fn throw_max_rec_depth<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
    ) -> slean_meta_arena::R<T> {
        use slean_meta_arena::simp::{SimpHost as _, SimpThrow};
        // In a type class search, the search's to report ([`slean_meta_arena::synth::main`]).
        if chk.ctx.simp.is_some() && chk.ctx.synth.is_none() {
            return Err(Self::simp_throw(chk, SimpThrow::MaxRecDepth));
        }
        use slean_meta_arena::ArenaCtx as _;
        Self::record_defeq_stop(chk, slean_meta_arena::DefEqStop::MaxRecDepth);
        slean_meta_arena::decline("maxRecDepth")
    }

    /// `whnfImp`'s `reduceNat?` (`withNatValue` leaves an argument with free variables alone:
    /// `hasNotBit`'s `Nat.shiftRight 8 [x].ctorIdx`).
    fn reduce_nat(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        slean_meta_arena::offset::reduce_nat(chk, e)
    }

    /// Meta's `proj` setting: `whnfCore` of the structure, or `whnfAtMostI` (`whnf` at
    /// `instances` transparency when the current one is `default`, `all` or `implicit`).
    fn proj_struct(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        x: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        use TransparencyMode as T;
        use slean_meta_arena::ProjMode;
        match chk.ctx.acfg.proj {
            ProjMode::YesWithDelta | ProjMode::No => Ok(None),
            ProjMode::Yes => chk.whnf_core(x).map(Some),
            ProjMode::YesWithDeltaI => {
                if matches!(chk.ctx.transparency(), T::All | T::Default | T::Implicit) {
                    let m = chk.ctx.acfg.can_unfold_at_matcher;
                    MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x)).map(Some)
                } else {
                    Ok(None)
                }
            }
        }
    }

    fn beta(&self) -> bool {
        self.acfg.beta
    }

    fn iota(&self) -> bool {
        self.acfg.iota
    }

    fn proj(&self) -> bool {
        self.acfg.proj != slean_meta_arena::ProjMode::No
    }

    fn zeta(&self) -> bool {
        self.acfg.zeta
    }

    fn zeta_have(&self) -> bool {
        self.acfg.zeta_have
    }

    fn zeta_unused(&self) -> bool {
        self.acfg.zeta_unused
    }

    fn string_lit_to_ctor(&self) -> bool {
        self.acfg.string_lit_to_ctor
    }

    fn throw_string_lit_to_ctor<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
    ) -> slean_meta_arena::R<T> {
        slean_meta_arena::error::throw(chk, Throw::StringLitToCtor)
    }

    fn zeta_delta(&self) -> bool {
        self.acfg.zeta_delta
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
) -> slean_meta_arena::R<Option<ExprId>> {
    use TransparencyMode as T;
    let major_idx = rv.major_idx();
    if major_idx >= args.len() {
        return Ok(None);
    }
    let TExprView::Const(_, rls) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    let rname = chk.ctx.name_obj(&chk.st, rec_name);
    let wf = rname == *N_ACC_REC.get() || rname == *N_WF_REC.get();
    let mut major = if wf && chk.ctx.transparency() == T::Default {
        let m = chk.ctx.acfg.can_unfold_at_matcher;
        let x = args[major_idx];
        MetaCtx::with_transparency(chk, T::All, m, |chk| chk.whnf(x))?
    } else {
        slean_meta_arena::rules::major_for_its_rule(chk, rv, rls, args[major_idx])?
    };
    let induct = major_induct(chk, rv);
    if rv.k
        && let Some(induct) = induct
    {
        major = to_ctor_when_k(chk, rv, induct, major)?;
    }
    major = match chk.st.expr_view(major) {
        TExprView::Nat(NatValue::Small(_)) | TExprView::Nat(NatValue::Big(_)) => {
            chk.nat_lit_to_constructor(major)
        }
        TExprView::Str(_) => {
            let c = slean_meta_arena::rules::string_lit_ctor(chk, major)?;
            chk.whnf(c)?
        }
        _ => major,
    };
    major = slean_meta_arena::offset::cleanup_nat_offset_major(chk, major)?;
    if let Some(induct) = induct {
        major = to_ctor_when_structure(chk, rv, induct, major)?;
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
    let rhs = chk.st.mk_apps(rhs, &args[..rv.first_index_idx()]);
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
    let mut ty = rv.cval.ty;
    for _ in 0..rv.major_idx() {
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
) -> slean_meta_arena::R<ExprId> {
    use TransparencyMode as T;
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
    let t = if matches!(chk.ctx.transparency(), T::All) {
        T::All
    } else {
        T::Default
    };
    // `withAtLeastTransparency .default <| withNewMCtxDepth <| isDefEq majorType newType`.
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let ok = MetaCtx::with_transparency(chk, t, m, |chk| {
        slean_meta_arena::with_new_mctx_depth(chk, |chk| {
            slean_meta_arena::defeq::is_def_eq(chk, ty, new_ty)
        })
    })?;
    Ok(if ok { ctor_app } else { major })
}

/// The first constructor of the inductive type `d`.
fn first_ctor(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, d: NameId) -> Option<NameId> {
    let info = chk.find_or_load_const(d)?;
    match &*info {
        slean_term::decl::ConstantInfo::Induct(v) => v.ctors.first().copied(),
        _ => None,
    }
}

/// `toCtorWhenStructure inductName major`: a major premise of a non-recursive structure that is no
/// constructor application, nor a literal that stands for one (`isConstructorApp?`), becomes `C.mk params (proj₁ major) ...`, the fields
/// through the structure's projection functions where it has them (`mkProjFn`), with eta for
/// structures on (`etaStruct`) and where the Lean version expands it
/// ([`slean_meta_arena::rules::expands_major`]).
fn to_ctor_when_structure(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    rv: &slean_term::decl::RecursorVal,
    induct: NameId,
    major: ExprId,
) -> slean_meta_arena::R<ExprId> {
    let iname = chk.ctx.name_obj(&chk.st, induct);
    let eta = match chk.ctx.acfg.eta_struct {
        0 => true,
        1 => !crate::meta::imports::is_class(&chk.ctx.env, &iname),
        _ => false,
    };
    if !eta || !chk.is_non_rec_structure(induct) {
        return Ok(major);
    }
    if slean_meta_arena::ctor::constructor_app(chk, major)?.is_some() {
        return Ok(major);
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
    if !slean_meta_arena::rules::expands_major(chk, rv, ty)? {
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
) -> slean_meta_arena::R<Option<ExprId>> {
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
/// How a free variable is declared.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Declared {
    Other,
    Let,
    /// Not in the current local context.
    Nowhere,
}

impl Declared {
    fn of(d: &lean_types::lean::local_context::LocalDecl) -> Declared {
        match d.view() {
            LocalDeclView::Ldecl { nondep: false, .. } => Declared::Let,
            LocalDeclView::Ldecl { nondep: true, .. } | LocalDeclView::Cdecl { .. } => {
                Declared::Other
            }
        }
    }
}

/// What reduction asks of a constant in Meta's environment (at one `env.is_exporting()` visibility):
/// auxiliary recursor, projection info, and `findAsync?` visibility, none of which another file can
/// change of an imported one (what it can: [`Said`]). Kept per `(NameId, is_exporting)` in
/// [`ImportedMemo`] for imported constants so `is_exporting` flips never leak private facts into
/// exporting views or vice versa.
pub(crate) struct ConstFacts {
    name: Name,
    imported: bool,
    /// Whether the name is a matcher's ([`crate::meta::imports::may_be_matcher_name`]).
    named_matcher: bool,
    aux_recursor: std::cell::OnceCell<bool>,
    projection: std::cell::OnceCell<Option<slean_meta_arena::ProjInfo>>,
    kind: std::cell::OnceCell<Option<ConstantKind>>,
    /// A definition or a theorem whose value the view does not show, as the axiom it shows
    /// ([`slean_meta_arena::ctx::ReduceCtx::const_in_view`]).
    unexposed: std::cell::OnceCell<std::rc::Rc<slean_term::decl::ConstantInfo>>,
}

/// What a file can say of any constant, an imported one too: that it is a matcher
/// (`Match.Extension.addMatcherInfo`), and what its `_sunfold` body is (a constant of that name).
/// Asked again in each environment.
#[derive(Default)]
pub(crate) struct Said {
    matcher:
        std::cell::OnceCell<Option<lean_types::lean::meta::r#match::matcher_info::MatcherInfo>>,
    sunfold: std::cell::OnceCell<Option<Sunfold>>,
}

/// A constant's `_sunfold` body: its universe parameters and value, and whether it is an imported
/// constant itself, which stays what it is.
struct Sunfold {
    params: Vec<Name>,
    value: Expr,
    imported: bool,
}

/// `c`'s [`Said`] in the session's environment.
fn said(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, c: NameId) -> std::rc::Rc<Said> {
    chk.ctx
        .tables()
        .said
        .borrow_mut()
        .entry(c)
        .or_default()
        .clone()
}

impl Said {
    /// `getMatcherInfo?`, of a constant whose name is a matcher's
    fn matcher(
        &self,
        env: &lean_types::lean::environment::LeanEnvironment,
        facts: &ConstFacts,
    ) -> Option<&lean_types::lean::meta::r#match::matcher_info::MatcherInfo> {
        self.matcher
            .get_or_init(|| crate::meta::imports::get_matcher_info_q(env, &facts.name))
            .as_ref()
    }

    /// `unfoldDefinition?`: `env.find? (skipRealize := true) (mkSmartUnfoldingNameFor c)`; a
    /// `_sunfold` not realized yet leaves `c` to its own value (`fib 50 = 12586269025 := rfl`
    /// unfolds `Nat.brecOn`, whose `below` shares every value, not the exponential `_sunfold`).
    fn sunfold(
        &self,
        env: &lean_types::lean::environment::LeanEnvironment,
        facts: &ConstFacts,
    ) -> Option<&Sunfold> {
        self.sunfold
            .get_or_init(|| {
                let sname = Name::str(facts.name.clone(), lean_obj::LString::new("_sunfold"));
                crate::env::environment::find(env, &sname, true).and_then(|ci| match ci.view() {
                    ConstantInfoView::DefnInfo { val } => Some(Sunfold {
                        params: val
                            .to_constant_val()
                            .level_params()
                            .iter()
                            .cloned()
                            .collect(),
                        value: val.value().clone(),
                        imported: crate::env::environment::is_imported_const(env, &sname),
                    }),
                    _ => None,
                })
            })
            .as_ref()
    }
}

impl ConstFacts {
    /// `isAuxRecursor`
    fn aux_recursor(&self, env: &lean_types::lean::environment::LeanEnvironment) -> bool {
        *self
            .aux_recursor
            .get_or_init(|| crate::meta::completion_name::is_aux_recursor(env, &self.name))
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
                    num_params: p.num_params().cut(),
                    from_class: p.from_class(),
                })
        })
    }

    /// [`heads::kind_in_view`]
    fn kind(&self, env: &lean_types::lean::environment::LeanEnvironment) -> Option<ConstantKind> {
        *self
            .kind
            .get_or_init(|| heads::kind_in_view(env, &self.name))
    }
}

/// What reduction read of imported constants, kept with the arena across Meta's environments
/// (an imported constant does not change while the imports stay, unlike this file's, whose
/// names a later environment may give to other constants): their [`ConstFacts`], matchers'
/// types and values and imported `_sunfold` bodies at universe levels (keyed by `env.is_exporting()` so
/// exporting/private scopes never share visibility-dependent answers); and the engine's own names
/// ([`slean_meta_arena::ArenaCtx::static_name`]).
#[derive(Default)]
pub(crate) struct ImportedMemo {
    nat_heads: Option<slean_meta_arena::NatHeads>,
    /// By the literal's address and length (a word's hash, not its text's).
    names: FxHashMap<(usize, usize), NameId>,
    /// Matchers' values with their alternatives in place ([`MatcherBody`]), by value and the numbers
    /// of arguments before the alternatives and of these, the placeholder variables made so far, and
    /// their declaration.
    matcher_bodies: FxHashMap<(ExprId, usize, usize), std::rc::Rc<MatcherBody>>,
    placeholders: usize,
    placeholder_decl: Option<LocalDecl>,
    facts: FxHashMap<(NameId, bool), std::rc::Rc<ConstFacts>>,
    /// What the last questions left in Meta's `isDefEq` caches.
    answers: def_eq_answers::Answers,
    matchers: FxHashMap<(NameId, slean_term::LevelsId, bool, bool), ExprId>,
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
    realizations: [Option<(GlueSession, KeptFacts)>; 2],
}

/// Runs `op` on `c`'s [`ConstFacts`] borrowed in place (zero `Rc::clone`/`Rc::drop`), probing the
/// local-file table first when `c.is_local()`.
#[inline]
fn with_const_facts<R>(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
    op: impl FnOnce(&ConstFacts, &lean_types::lean::environment::LeanEnvironment) -> R,
) -> R {
    let exporting = chk.ctx.env.is_exporting();
    if c.is_local() {
        if let Some(f) = chk.ctx.tables().facts.borrow().get(&c) {
            return op(f, &chk.ctx.env);
        }
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return op(f, &chk.ctx.env);
        }
    } else {
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return op(f, &chk.ctx.env);
        }
        if let Some(f) = chk.ctx.tables().facts.borrow().get(&c) {
            return op(f, &chk.ctx.env);
        }
    }
    let f = const_facts(chk, c);
    op(&f, &chk.ctx.env)
}

/// The constant `c`'s [`ConstFacts`], asked of the environment once for the session (for the
/// arena, per `env.is_exporting()` visibility when imported).
fn const_facts(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
) -> std::rc::Rc<ConstFacts> {
    let exporting = chk.ctx.env.is_exporting();
    if c.is_local() {
        if let Some(f) = chk.ctx.tables().facts.borrow().get(&c) {
            return f.clone();
        }
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return f.clone();
        }
    } else {
        if let Some(f) = chk.ctx.imported.borrow().facts.get(&(c, exporting)) {
            return f.clone();
        }
        if let Some(f) = chk.ctx.tables().facts.borrow().get(&c) {
            return f.clone();
        }
    }
    let name = chk.ctx.name_obj(&chk.st, c);
    let imported = crate::env::environment::is_imported_const(&chk.ctx.env, &name);
    let f = std::rc::Rc::new(ConstFacts {
        named_matcher: crate::meta::imports::may_be_matcher_name(&name),
        name,
        imported,
        aux_recursor: Default::default(),
        projection: Default::default(),
        kind: Default::default(),
        unexposed: Default::default(),
    });
    if imported {
        chk.ctx
            .imported
            .borrow_mut()
            .facts
            .insert((c, exporting), f.clone());
    } else {
        chk.ctx.tables().facts.borrow_mut().insert(c, f.clone());
    }
    f
}

/// `recordUnfoldAxiom c`, kept for the question's end when diagnostics are on; not for work that Lean's run doesn't do
/// ([`slean_meta_arena::MCtx::is_silent`]).
fn record_unfold_axiom(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, c: NameId) {
    if chk.ctx.diag_on && !chk.ctx.arena.is_silent() {
        chk.ctx.unfold_axioms.borrow_mut().push(c);
    }
}

/// `unfoldDefault` on the checker, of `e` headed by `c`: the value applied to the arguments and beta-reduced
/// (`deltaBetaDefinition`; a constant alone, its value as it is), and at `reducible` with
/// `backward.whnf.reducibleClassField` a class field unfolded goes on through its instance's
/// projection, reduced at `instances` (`reduceProj?`), when it reduces.
fn unfold_default(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    c: NameId,
    facts: &ConstFacts,
    has_args: bool,
) -> slean_meta_arena::R<slean_meta_arena::ctx::Delta> {
    use TransparencyMode as T;
    use slean_meta_arena::ctx::Delta;
    let Some(e1) = delta_beta(chk, e)? else {
        return Ok(Delta::Stop);
    };
    chk.count(Counted::Unfold, c);
    if !has_args
        || chk.ctx.transparency() != T::Reducible
        || !facts.projection(chk).is_some_and(|p| p.from_class)
        || !chk.ctx.opts.read().flags.reducible_class_field
    {
        return Ok(Delta::To(e1));
    }
    let mut rargs = Vec::new();
    let f = chk.st.app_spine(e1, &mut rargs);
    let TExprView::Proj(_, i, x) = chk.st.expr_view(f) else {
        return Ok(Delta::To(e1));
    };
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let x = MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x))?;
    let Some(r) = chk.project_core(x, i)? else {
        return Ok(Delta::To(e1));
    };
    let r = chk.st.mk_apps(r, &rargs);
    Ok(Delta::To(slean_meta_arena::assign::head_beta(chk, r)))
}

/// `unfoldProjInst? e` on the checker: `e` headed by the class projection `c`, unfolded at
/// `default` transparency, its instance projection reduced at `instances` (`reduceProj?`) and
/// the result applied to the remaining arguments (`headBeta`). `None`: no class projection, or
/// an instance that does not reduce to a constructor.
fn unfold_proj_inst(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    c: NameId,
) -> slean_meta_arena::R<Option<ExprId>> {
    use TransparencyMode as T;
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
    let Some(e1) = delta_beta(chk, e)? else {
        return Ok(None);
    };
    let mut args = Vec::new();
    let f = chk.st.app_spine(e1, &mut args);
    let TExprView::Proj(_, i, x) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    let m = chk.ctx.acfg.can_unfold_at_matcher;
    let x = MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x))?;
    let Some(r) = chk.project_core(x, i)? else {
        return Ok(None);
    };
    // `recordUnfold declName`: only here, not where the instance stays as it is.
    chk.count(Counted::Unfold, c);
    let r = chk.st.mk_apps(r, &args);
    Ok(Some(slean_meta_arena::assign::head_beta(chk, r)))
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

/// `deltaBetaDefinition` of `e`'s head at `e`'s arguments: the definition's value at the head's
/// universe levels, `betaRev` the arguments (through the value's metadata, not into a value that is
/// an application itself), whatever the transparency and the configuration's `beta`. `None`: no
/// definition with a value at the head.
fn delta_beta(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<Option<ExprId>> {
    let mut args = Vec::new();
    let value = chk.unfold_head_value(e, &mut args)?;
    Ok(value.map(|v| beta(chk, v, &args)))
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
    is_annotation(chk, m, kind).then_some(b)
}

/// `annotation?`'s test of the metadata `m`: `kind := true` and nothing else.
fn is_annotation(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: slean_term::MDataId,
    kind: &Name,
) -> bool {
    if let Some(kv) = lean_kv(chk, m) {
        return crate::data::vocab::expr3::is_annotation(&kv, kind);
    }
    let k = chk.ctx.name_id(&mut chk.st, kind);
    let kv = chk.st.mdata(m);
    kv.0.len() == 1 && kv.0[0] == (k, DataValue::Bool(true))
}

/// Lean's map for the metadata `m` when the engine holds it by reference (`DataValue::Kept`), as it does
/// all but the annotations [`Dec::decode_mdata_kv`] spells out: a loaded constant's by its slot in the
/// loader's table, a decoded term's by its slot in the decoder's.
fn lean_kv(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: slean_term::MDataId,
) -> Option<lean_types::lean::data::kv_map::KVMap> {
    chk.st.mdata(m).0.iter().find_map(|(_, v)| {
        let DataValue::Kept(by, slot) = v else {
            return None;
        };
        let kv = match by {
            // (A check's own metadata, `LOCAL_KV`, is never in a term here.)
            slean_term::Keeper::Declarations => slean_kernel_lean::nbe_bridge::meta_kv_obj(*slot)?,
            slean_term::Keeper::Question => chk
                .ctx
                .dec
                .kv_objs
                .get(usize::try_from(*slot).ok()?)?
                .clone(),
        };
        Some(lean_types::lean::data::kv_map::KVMap::cast_ref(&kv).clone())
    })
}

/// `smartUnfoldingReduce? e` on the checker (Lean/Meta/WHNF.lean): the term rebuilt with each
/// match marked `sunfoldMatch` reduced to its alternative's body (`sunfoldMatchAlt`); `None`
/// when one does not reduce.
fn smart_unfolding_reduce(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<Option<ExprId>> {
    match chk.st.expr_view(e) {
        TExprView::Let(n, t, v, b, nondep) => {
            let Some(v) = smart_unfolding_reduce(chk, v)? else {
                return Ok(None);
            };
            slean_meta_arena::synth::with_let_decl(chk, (n, t, v, nondep), |chk, x| {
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
            })
        }
        TExprView::Lam(..) => slean_meta_arena::synth::lambda_telescope(chk, e, |chk, xs, b| {
            let r = smart_unfolding_reduce(chk, b)?;
            Ok(r.map(|r| chk.mk_lambda(xs, r)))
        }),
        TExprView::App(f, a) => {
            if let Some(e) = slean_meta_arena::rules::smart_unfolding_cond(chk, e)? {
                return smart_unfolding_reduce(chk, e);
            }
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
) -> slean_meta_arena::R<Option<ExprId>> {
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
    let r = slean_meta_arena::assign::head_beta(chk, r);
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
) -> slean_meta_arena::R<Option<ExprId>> {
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
) -> slean_meta_arena::R<Matched> {
    use TransparencyMode as T;
    if matcher_info::arity(info) > args.len() {
        return Ok(Matched::Partial);
    }
    let num_alts = matcher_info::num_alts(info);
    let prefix = matcher_info::get_first_alt_pos(info).min(args.len());
    // The matcher's value at its universe levels (a closed term, kept for the session).
    let TExprView::Const(c, us_id) = chk.st.expr_view(f) else {
        return Ok(Matched::Not);
    };
    // `getConstInfo declName`
    if with_const_facts(chk, c, |f, env| f.kind(env)).is_none() {
        return unknown_constant(chk, c);
    }
    let t = chk.ctx.transparency();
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
            .tables()
            .matchers
            .borrow()
            .get(&(c, us_id, need_dite))
            .copied()
    };
    let cval = match known {
        Some(x) => x,
        None => {
            let Some(ci) = chk.find_or_load_const(c) else {
                return Ok(Matched::Not);
            };
            let ps = ci.cval().level_params.clone();
            let us = chk.st.levels(us_id).to_vec();
            if ps.len() != us.len() {
                return Ok(Matched::Not);
            }
            // `instantiateValueLevelParams constInfo declLevels`
            let Some(value) = chk.constant_value(c) else {
                let failure = slean_meta_arena::Throw::NoValue(c);
                return slean_meta_arena::error::throw(chk, failure);
            };
            let mut cval = chk.instantiate_level_params(value, &ps, &us);
            // `reduceMatcher?` (Lean/Meta/WHNF.lean): at `reducible`/`instances`/`implicit`,
            // unfold nested `dite` constants in the matcher's value once (cached per matcher).
            if need_dite {
                cval = unfold_nested_dite(chk, cval);
            }
            if imported {
                chk.ctx
                    .imported
                    .borrow_mut()
                    .matchers
                    .insert((c, us_id, exporting, need_dite), cval);
            } else {
                chk.ctx
                    .tables()
                    .matchers
                    .borrow_mut()
                    .insert((c, us_id, need_dite), cval);
            }
            cval
        }
    };
    // `auxApp`: the value applied to the prefix; `forallBoundedTelescope (← inferType auxApp) numAlts`: a variable for each
    // alternative.
    let aux = chk.st.mk_apps(cval, &args[..prefix]);
    let hs = slean_meta_arena::infer::matcher_alternatives(chk, aux, num_alts)?;
    // The value with other variables in the alternatives' places already ([`MatcherBody`]): applied to the prefix, only the
    // `casesOn` tree's spine is instantiated.
    let body = matcher_body(chk, cval, prefix, num_alts);
    let (app, alts) = match &body {
        Some(body) => (chk.st.mk_apps(body.lam, &args[..prefix]), &body.alts),
        None => (chk.st.mk_apps(aux, &hs), &hs),
    };
    let r = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(app))?;
    let mut rargs = Vec::new();
    let rf = chk.st.app_spine(r, &mut rargs);
    if let Some(j) = alts.iter().position(|&h| h == rf) {
        let res = chk.st.mk_apps(args[prefix + j], &rargs);
        let res = chk.st.mk_apps(res, &args[prefix + num_alts..]);
        return Ok(Matched::Reduced(slean_meta_arena::assign::head_beta(
            chk, res,
        )));
    }
    // `.stuck auxApp`: who asks by name sees it with the telescope's own variables.
    Ok(Matched::Stuck(match &body {
        Some(body) if faithful && body.alts.len() == hs.len() => {
            let r = chk.abstract_fvars(r, &body.alts);
            chk.instantiate_rev(r, &hs)
        }
        _ => r,
    }))
}

/// `unfoldNestedDIte e` (Lean/Meta/WHNF.lean): if `e` contains any `dite` application, replace
/// each `dite` constant (pre-order, without recursing into replacements) by its definition value
/// instantiated at its universe levels; otherwise return `e` unchanged.
fn unfold_nested_dite(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> ExprId {
    let dite = <MetaCtx as ReduceCtx>::static_name(chk, name!("dite"));
    let applied = |x| {
        matches!(chk.st.expr_view(x), TExprView::App(..))
            && matches!(chk.st.expr_view(chk.st.app_head(x)), TExprView::Const(c, _) if c == dite)
    };
    if !walk::find(&chk.st, e, |_, _| true, applied) {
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
) -> Option<Cut> {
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
                    .cut()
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
) -> slean_meta_arena::R<bool> {
    let mut args = Vec::new();
    let h = chk.st.app_spine(e, &mut args);
    match chk.st.expr_view(h) {
        TExprView::Nat(NatValue::Small(_)) | TExprView::Nat(NatValue::Big(_)) => {
            Ok(args.is_empty())
        }
        TExprView::Str(_) => slean_meta_arena::decline("isConstructorApp: a string literal"),
        TExprView::Const(c, _) => {
            if let Some(info) = chk.find_or_load_const(c)
                && let slean_term::decl::ConstantInfo::Ctor(cv) = &*info
            {
                return Ok(cv.arity() == args.len());
            }
            for lit in [
                name!("OfNat.ofNat"),
                name!("Neg.neg"),
                name!("Int.negSucc"),
                name!("BitVec.ofNat"),
                name!("Char.ofNat"),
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

/// The first index of the placeholder variables ([`MatcherBody`]) among the foreign ones: far
/// past any question's own.
const PLACEHOLDER_FVAR: u32 = Vars::Placeholder.first() & !FOREIGN_FVAR;

/// [`MatcherBody`] of the matcher value `cval` (memoized by it for the overlay); `None` when the
/// value is not a `fun` of `prefix + num_alts` binders.
fn matcher_body(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    cval: ExprId,
    prefix: usize,
    num_alts: usize,
) -> Option<std::rc::Rc<MatcherBody>> {
    let key = (cval, prefix, num_alts);
    if let Some(b) = chk.ctx.imported.borrow().matcher_bodies.get(&key) {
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
        let c = MetaCtx::static_name(chk, name!("_slean.matcherAlternative"));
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
        im.placeholders += num_alts;
        first
    };
    let alts: Vec<ExprId> = (first..first + num_alts)
        .map(|i| chk.st.mk_fvar(Vars::Placeholder.nth(i)))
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
        .insert(key, body.clone());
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
                None => throw_meta(m, Throw::UnknownMVar(x.clone())),
            };
        }
        ExprView::Sort { u } => return Ok(Expr::sort(Level::succ(u.clone()))),
        ExprView::Lit { a0 } => return Ok(crate::data::vocab::expr::literal_type(a0)),
        ExprView::Bvar { .. } => return throw_meta(m, Throw::LooseBVar(x.clone())),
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
    use crate::data::data::budgeted_cache as budgeted;
    if let Some(k) = &key {
        let cache = m.with_state(|s| s.cache().infer_type().clone());
        match budgeted::find(&cache, k, budgeted::DEFAULT_BUDGET) {
            budgeted::Found::Hit(t) => return Ok(t),
            budgeted::Found::Miss => {}
            // `onEvict`: `modifyInferTypeCache fun _ => c`.
            budgeted::Found::Evicted(c) => crate::meta::imports::modify_meta_cache_field(
                m,
                crate::meta::imports::CACHE_INFER_TYPE,
                |_: InferTypeCache| c,
            ),
        }
    }
    // (`checkInferTypeCache` looks for a cancellation where its cache has no answer)
    m.inner_mut().check_interrupted()?;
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
            |c: InferTypeCache| budgeted::insert(c, k, t),
        );
    }
    Ok(ty)
}

/// `Meta.InferTypeCache`: one candidate per hash, verified by a budgeted comparison and taken out when the budget
/// runs out.
type InferTypeCache = lean_types::lean::data::budgeted_cache::BudgetedCache<
    lean_types::lean::meta::basic::ExprConfigCacheKey,
    Expr,
>;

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

/// A native predicate (`isProp`, `isProof`, `isType`), its effects written back.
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
    let (mctx, ngen) = (Some(m.mctx()), Some(current_ngen(m)));
    let (out, left) = asking(|| shadow_at(m, class, e, Want::NativeTerm(e, arg), mctx, ngen));
    match out {
        Promotion::Term(boxed) => {
            let (wb, term, tag) = *boxed;
            settle_answer(m, left, None, wb)?;
            Ok(Ok((tag, term.unwrap_or_else(|| e.clone()))))
        }
        Promotion::Truth(b, wb) => {
            settle_answer(m, left, None, wb)?;
            Ok(Err(b))
        }
        Promotion::Stuck => stuck(m, left),
        Promotion::Throws(t) => throw_settled(m, left, *t),
        out => unanswered(m, class, left, out),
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

/// `synthPendingImp` of the metavariable `e` (Lean/Meta/SynthInstance.lean).
pub fn synth_pending_native(m: &mut MetaM<'_>, e: &Expr) -> crate::meta::imports::MetaResult<bool> {
    native_answer(m, Class::SynthPending, e)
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

/// `reduceMatcher? e` on the checker: the reduced alternative (tag 0) or the stuck term (tag 1),
/// else not a matcher (0) or a partial application (1).
fn reduce_matcher_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<Result<(u8, ExprId), u8>> {
    let mut args = Vec::new();
    let e = slean_meta_arena::offset::consume_mdata(chk, e);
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

/// Why a question has no answer where the engine gave one of another kind.
const ANOTHER_KIND: &str = "it gave an answer to another question";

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
        Class::TypeFormerTypeLevel => "typeFormerTypeLevel",
        Class::UnfoldDefinition => "unfoldDefinition?",
        Class::ReduceRecMatcher => "reduceRecMatcher?",
        Class::ReduceMatcher => "reduceMatcher?",
        Class::ReduceProj => "reduceProj?",
        Class::UnfoldProjInst => "unfoldProjInst?",
        Class::CheckedAssign => "checkedAssign",
        Class::FunInfo => "getFunInfo",
        Class::AbstractMVars => "abstractMVars",
        Class::Synth => "synthInstance?",
        Class::SynthPending => "synthPending",
        Class::Instances => "getInstances",
        Class::AppBuilder => "mkAppM",
        Class::Omega => "omega",
    };
    let msg = crate::core::rt::message::of_text_string(lean_obj::LString::new(&format!(
        "internal error: the native `{what}` declined: {why} (spec 027 FR20)"
    )));
    crate::meta::imports::throw_error_meta(m, msg)
}

/// A question that gave no answer: the exception of Lean's that ended it ([`settle`]), else
/// [`declined`].
fn unanswered<T>(
    m: &mut MetaM<'_>,
    class: Class,
    left: Left,
    out: Promotion,
) -> crate::meta::imports::MetaResult<T> {
    settle(m, left)?;
    match out {
        Promotion::Fallback(why) => declined(m, class, &why),
        _ => declined(m, class, ANOTHER_KIND),
    }
}

/// Which of Meta's functions asks whether two terms are definitionally equal.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DefEq {
    /// `isExprDefEq` (`isDefEq`): the caches emptied, a checkpoint around the comparison.
    Whole,
    /// `isExprDefEqAux`: the comparison alone, as a program calls it itself.
    Aux,
}

/// Native expression definitional equality (`Lean.Meta.isExprDefEq` / `lean_is_expr_def_eq`,
/// spec 027 FR20, spec 006 FR11): the old Obj `ExprDefEq` engine is deleted; every call runs on
/// `slean-meta-arena::defeq`, but where two terms say it by themselves and nothing is traced ([`is_def_eq_quick`]).
///
/// `checkpointDefEq`: a no, and an exception that a `try` catches, leave the metavariables and the postponed
/// constraints as they were. Under `SLEAN_DEBUG=recheck` anything else panics.
pub fn is_def_eq_native(
    m: &mut MetaM<'_>,
    question: DefEq,
    t: Expr,
    s: Expr,
) -> crate::meta::imports::MetaResult<bool> {
    if question == DefEq::Aux || !slean_base::rechecking() {
        return is_def_eq_answer(m, question, t, s);
    }
    let before = (m.mctx(), crate::meta::meta_basic::get_postponed(m));
    let r = is_def_eq_answer(m, question, t.clone(), s.clone());
    let no = match &r {
        Ok(b) => !b,
        Err(ex) => crate::meta::meta_basic::caught(ex),
    };
    let after = (m.mctx(), crate::meta::meta_basic::get_postponed(m));
    let same =
        after.0.as_obj().ptr_eq(before.0.as_obj()) && after.1.as_obj().ptr_eq(before.1.as_obj());
    assert!(
        !no || same,
        "slean recheck: `isDefEq` failed and left other metavariables than it found: {} =?= {}",
        crate::meta::imports::expr_dbg_to_string(&t).as_str(),
        crate::meta::imports::expr_dbg_to_string(&s).as_str(),
    );
    r
}

fn is_def_eq_answer(
    m: &mut MetaM<'_>,
    question: DefEq,
    t: Expr,
    s: Expr,
) -> crate::meta::imports::MetaResult<bool> {
    let mvars = t.has_expr_mvar() || t.has_level_mvar() || s.has_expr_mvar() || s.has_level_mvar();
    let class = if mvars {
        Class::DefEqMVars
    } else {
        Class::DefEq
    };
    if !traced::asked(m).any()
        && let Some(answer) = is_def_eq_quick(m, question, &t, &s)
    {
        return answer;
    }
    let (mctx, ngen) = (Some(m.mctx()), Some(current_ngen(m)));
    let want = match question {
        DefEq::Whole => Want::Native(&s),
        DefEq::Aux => Want::Aux(&s),
    };
    let (out, left) = asking(|| shadow_at(m, class, &t, want, mctx, ngen));
    match out {
        Promotion::Answer(b, wb) => {
            settle_answer(m, left, Some((&t, &s)), wb)?;
            Ok(b)
        }
        Promotion::Stuck => stuck(m, left),
        Promotion::Throws(t) => throw_settled(m, left, *t),
        out => unanswered(m, class, left, out),
    }
}

/// `isDefEq` where two terms say it by themselves ([`form::quick_def_eq`]), with what Lean's function does before it says
/// so: the limits (spec 027 FR57) and, for `isExprDefEq`, its caches emptied. The engine isn't asked, whose question
/// starts with reading all of both. `None`: they don't say.
fn is_def_eq_quick(
    m: &mut MetaM<'_>,
    question: DefEq,
    t: &Expr,
    s: &Expr,
) -> Option<crate::meta::imports::MetaResult<bool>> {
    let mut kept = Kept::default();
    let quick = form::quick_def_eq(&mut MetaObjects::new(&mut kept, m), Term(t), Term(s));
    if quick == Quick::Undef {
        return None;
    }
    if question == DefEq::Whole {
        // `resetDefEqPermCaches`, `checkpointDefEq`
        def_eq_answers::write(m, [Some(None); 2]);
    }
    Some(m.with_inc_rec_depth(|m| {
        m.check_system("isDefEq")?;
        match quick {
            Quick::Known(b) => Ok(b),
            // `checkpointDefEq`: what a failure assigned or postponed is taken back. (Without a universe
            // metavariable it leaves nothing.)
            Quick::Levels(u, v) if question == DefEq::Whole && (u.has_mvar() || v.has_mvar()) => {
                crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
                    sorts_def_eq(m, question, t, s, u, v)
                })
            }
            Quick::Levels(u, v) => sorts_def_eq(m, question, t, s, u, v),
            Quick::Undef => unreachable!("answered above"),
        }
    }))
}

/// `isDefEqQuick (.sort u) (.sort v)`: `isLevelDefEqAux u v`, in the context of the question `t =?= s`
/// where that is `isExprDefEq`'s (its `withReader`), which a postponed level constraint keeps.
fn sorts_def_eq(
    m: &mut MetaM<'_>,
    question: DefEq,
    t: &Expr,
    s: &Expr,
    u: &Level,
    v: &Level,
) -> crate::meta::imports::MetaResult<bool> {
    use crate::meta::level_def_eq::is_level_def_eq_aux_impl;
    use lean_types::lean::meta::basic::{ContextApi as _, DefEqContext, DefEqContextApi as _};
    if question == DefEq::Aux || m.context().def_eq_ctx_q().get().is_some() {
        return is_level_def_eq_aux_impl(m, u.clone(), v.clone());
    }
    let question = DefEqContext::mk(
        t.clone(),
        s.clone(),
        m.lctx().clone(),
        m.local_instances().clone(),
    );
    let ctx = crate::core::rt::core_m::copy_of(m.context())
        .with_def_eq_ctx_q(lean_types::Option::some(question));
    m.with_meta_ctx(&ctx, |m| is_level_def_eq_aux_impl(m, u.clone(), v.clone()))
}

/// A native rewrite's write-back ([`write_back`]) and result as Lean's terms.
fn rewritten(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    asked: &Expr,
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
        O::MotiveNotTypeCorrect { motive, .. } => reach.push(*motive),
        O::MotiveDependent { motive, e, lhs } => reach.extend([*motive, *e, *lhs]),
    }
    let wb = write_back(chk, Some(&reach))?;
    let mut memo = FxHashMap::default();
    let r = encode_rewritten(chk, asked, r, &mut memo);
    Ok((wb, r.ok_or("a term the encoding cannot express")?))
}

/// A native rewrite's result as Lean's terms.
fn encode_rewritten(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    asked: &Expr,
    r: slean_meta_arena::rewrite::Rewritten,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Rewritten> {
    use slean_meta_arena::rewrite::Outcome as O;
    let why = match r.outcome {
        O::MotiveNotTypeCorrect {
            why: Some(ref t), ..
        } => Some(MetaException {
            values: None,
            ..meta_exception(chk, t)?
        }),
        _ => None,
    };
    let e_new = match r.outcome {
        O::Done {
            made_of: Some((e_abst, rhs)),
            ..
        } => {
            let e_abst = encode_made_of(chk, asked, false, e_abst, memo)?;
            // (The rule's side has the objects that it has in the rule, before those that the goal has.)
            let rhs = arena_codec::Asked::with_first_one_last(&chk.ctx.dec.asked, || {
                encode(chk, rhs, memo)
            });
            Some(slean_leanobj::instantiate::instantiate1(&e_abst, &rhs?))
        }
        O::Done { e_new, .. } => encode_made_of(chk, asked, false, e_new, memo),
        _ => None,
    };
    let mut enc = |e: ExprId| encode(chk, e, memo);
    let result = match r.outcome {
        O::Done {
            eq_proof,
            binder_name_hint,
            ..
        } => RewriteOutcome::Done(e_new?, enc(eq_proof)?, binder_name_hint),
        O::NoInstance { pattern, target } => {
            RewriteOutcome::NoInstance(enc(pattern)?, enc(target)?)
        }
        O::NotEq { heq, ty } => RewriteOutcome::NotEq(enc(heq)?, enc(ty)?),
        O::PatternMVar { lhs, ty } => RewriteOutcome::PatternMVar(enc(lhs)?, enc(ty)?),
        O::MotiveNotTypeCorrect { motive, .. } => {
            RewriteOutcome::MotiveNotTypeCorrect(enc(motive)?, why)
        }
        O::MotiveDependent { motive, e, lhs } => {
            RewriteOutcome::MotiveDependent(enc(motive)?, enc(e)?, enc(lhs)?)
        }
    };
    let mvars = r
        .mvars
        .iter()
        .map(|&m| enc(m))
        .collect::<Option<Vec<_>>>()?;
    let binder_infos = r.binder_infos.iter().map(|&b| binder_info_obj(b)).collect();
    Some(Rewritten {
        result,
        mvars,
        binder_infos,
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
    let (mctx, ngen) = (Some(m.mctx()), Some(current_ngen(m)));
    let want = Want::KAbstract(p, &occs);
    let (out, left) = asking(|| shadow_at(m, Class::DefEqMVars, e, want, mctx, ngen));
    let r = match out {
        Promotion::Abstracted(r) => r,
        Promotion::Stuck => return stuck(m, left),
        Promotion::Throws(t) => return throw_settled(m, left, *t),
        Promotion::Fallback(why) => {
            settle(m, left)?;
            return Ok(Err(why));
        }
        _ => return Ok(Err("an answer that is not an abstraction".into())),
    };
    settle(m, left)?;
    let (wb, r) = *r;
    apply_write_back(m, None, wb);
    Ok(Ok(r))
}

/// Asks the engine `run` about `inputs`, and gives its answer as Lean has it. `terms`: the engine's terms in the answer, whose
/// metavariables Lean must know; `lean` writes it on Lean's terms, or can't.
fn ask<T, L>(
    m: &mut MetaM<'_>,
    class: Class,
    inputs: &[&Expr],
    run: impl FnOnce(&mut Engine<'_, '_>, &[ExprId]) -> slean_meta_arena::R<T>,
    terms: impl FnOnce(&T) -> Vec<ExprId>,
    lean: impl FnOnce(&Engine<'_, '_>, T) -> Option<L>,
) -> crate::meta::imports::MetaResult<L> {
    let (mut once, mut answer, mut scopes) = (Some((run, terms, lean)), None, 0);
    let mut asked = |chk: &mut Engine<'_, '_>, ids: &[ExprId]| {
        let (run, terms, lean) = once.take().expect("asked once");
        let prev = begin_native(chk);
        let r = run(chk, ids);
        finish_native(chk, prev);
        scopes = chk.ctx.macro_scopes;
        let r = r.map_err(NoAnswer::Stop)?;
        let written = written(chk, &terms(&r)).map_err(NoAnswer::Untold)?;
        let r = lean(chk, r).ok_or(NoAnswer::Untold("a term the encoding cannot express"))?;
        answer = Some(r);
        Ok(written)
    };
    let (mctx, ngen) = (Some(m.mctx()), Some(current_ngen(m)));
    let want = Want::Ask(inputs, &mut asked);
    let (out, left) = asking(|| shadow_at(m, class, inputs[0], want, mctx, ngen));
    if scopes != 0 {
        use lean_types::lean::core_m::StateApi as _;
        m.inner_mut().state().update(|s| {
            let next = s.next_macro_scope().add(&lean_obj::Nat::small(scopes));
            s.with_next_macro_scope(next)
        });
    }
    match (out, answer) {
        (Promotion::Asked(wb), Some(answer)) => {
            settle_answer(m, left, None, wb.map(|wb| *wb))?;
            Ok(answer)
        }
        (Promotion::Stuck, _) => stuck(m, left),
        (Promotion::Throws(t), _) => throw_settled(m, left, *t),
        (out, _) => unanswered(m, class, left, out),
    }
}

/// Asks the engine for a term, which `run` makes of `xs`, for `mkAppM` and its like.
pub(super) fn ask_term(
    m: &mut MetaM<'_>,
    xs: &[&Expr],
    run: impl FnOnce(&mut Engine<'_, '_>, &[ExprId]) -> slean_meta_arena::R<ExprId>,
) -> crate::meta::imports::MetaResult<Expr> {
    let lean = |chk: &Engine<'_, '_>, e| encode(chk, e, &mut FxHashMap::default());
    ask(m, Class::AppBuilder, xs, run, |&e| vec![e], lean)
}

/// Asks the engine a question of `omega`'s, about these terms (one at least).
pub(crate) fn omega(
    m: &mut MetaM<'_>,
    question: slean_meta_arena::omega::Question,
    terms: &[&Expr],
) -> crate::meta::imports::MetaResult<Vec<Expr>> {
    let lean = |chk: &Engine<'_, '_>, es: Vec<ExprId>| {
        let mut memo = FxHashMap::default();
        es.into_iter().map(|e| encode(chk, e, &mut memo)).collect()
    };
    let run = |chk: &mut Engine<'_, '_>, terms: &[ExprId]| question.answer(chk, terms);
    ask(m, Class::Omega, terms, run, Vec::clone, lean)
}

/// Whether anything that a question of `m`'s does is traced.
pub(crate) fn is_traced(m: &MetaM<'_>) -> bool {
    traced::asked(m).any()
}

/// What the engine makes by the steps of `plan` of the terms `given`, in one question ([`slean_meta_arena::grind::proof`]).
pub(crate) fn make_proofs(
    m: &mut MetaM<'_>,
    plan: &mut slean_meta_arena::grind::proof::Plan,
    given: &[Expr],
) -> crate::meta::imports::MetaResult<Vec<Expr>> {
    let named = plan.named();
    let inputs: Vec<&Expr> = named.iter().map(|&i| &given[i as usize]).collect();
    let run = |chk: &mut Engine<'_, '_>, terms: &[ExprId]| {
        let at = |i| named.binary_search(&i).expect("a term that the steps name");
        plan.make(chk, |i| terms[at(i)])
    };
    let lean = |chk: &Engine<'_, '_>, made: Vec<ExprId>| {
        let mut memo = FxHashMap::default();
        made.iter().map(|&e| encode(chk, e, &mut memo)).collect()
    };
    ask(m, Class::AppBuilder, &inputs, run, Vec::clone, lean)
}

/// The engine's `CongrArgKind`s as Lean's.
fn congr_kinds(kinds: &[CongrArgKind]) -> LArray<lean_types::Boxed<LeanCongrArgKind>> {
    let lean = |k: &CongrArgKind| match k {
        CongrArgKind::Fixed => LeanCongrArgKind::Fixed,
        CongrArgKind::FixedNoParam => LeanCongrArgKind::FixedNoParam,
        CongrArgKind::Eq => LeanCongrArgKind::Eq,
        CongrArgKind::Cast => LeanCongrArgKind::Cast,
        CongrArgKind::HEq => LeanCongrArgKind::Heq,
        CongrArgKind::SubsingletonInst => LeanCongrArgKind::SubsingletonInst,
    };
    LArray::from_vec(kinds.iter().map(lean).map(lean_types::Boxed::new).collect())
}

/// Lean's `CongrArgKind`s as the engine's.
fn engine_congr_kinds(kinds: &LArray<lean_types::Boxed<LeanCongrArgKind>>) -> Vec<CongrArgKind> {
    let engine = |k: LeanCongrArgKind| match k {
        LeanCongrArgKind::Fixed => CongrArgKind::Fixed,
        LeanCongrArgKind::FixedNoParam => CongrArgKind::FixedNoParam,
        LeanCongrArgKind::Eq => CongrArgKind::Eq,
        LeanCongrArgKind::Cast => CongrArgKind::Cast,
        LeanCongrArgKind::Heq => CongrArgKind::HEq,
        LeanCongrArgKind::SubsingletonInst => CongrArgKind::SubsingletonInst,
    };
    kinds.iter().map(|k| engine(k.get())).collect()
}

/// A congruence theorem of the engine's as Lean's.
fn encode_congr(chk: &Engine<'_, '_>, t: &CongrTheorem) -> Option<LeanCongrTheorem> {
    let mut memo = FxHashMap::default();
    let ty = encode(chk, t.ty, &mut memo)?;
    let proof = encode(chk, t.proof, &mut memo)?;
    Some(LeanCongrTheorem::mk(ty, proof, congr_kinds(&t.kinds)))
}

/// `mkHCongrWithArity f n` (Lean/Meta/CongrTheorems.lean).
pub fn mk_hcongr_with_arity(
    m: &mut MetaM<'_>,
    f: &Expr,
    n: lean_obj::Nat,
) -> crate::meta::imports::MetaResult<LeanCongrTheorem> {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(n);
    let run = |chk: &mut Engine<'_, '_>, x: &[ExprId]| {
        slean_meta_arena::congr_theorems::mk_hcongr_with_arity(chk, x[0], x[1])
    };
    let terms = |t: &CongrTheorem| vec![t.ty, t.proof];
    let lean = |chk: &Engine<'_, '_>, t| encode_congr(chk, &t);
    ask(m, Class::AppBuilder, &[f, &n], run, terms, lean)
}

/// `mkCongrSimpCore? f info kinds inst_implicit_rhs` (Lean/Meta/CongrTheorems.lean).
pub fn mk_congr_simp_core(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &lean_types::lean::meta::basic::FunInfo,
    kinds: &LArray<lean_types::Boxed<LeanCongrArgKind>>,
    inst_implicit_rhs: bool,
) -> crate::meta::imports::MetaResult<Option<LeanCongrTheorem>> {
    let (info, kinds) = (meta_tiers::dec_fun_info(info), engine_congr_kinds(kinds));
    let run = |chk: &mut Engine<'_, '_>, x: &[ExprId]| {
        slean_meta_arena::congr_theorems::mk_congr_simp_core(
            chk,
            x[0],
            &info,
            &kinds,
            inst_implicit_rhs,
        )
    };
    let terms = |t: &Option<CongrTheorem>| t.iter().flat_map(|t| [t.ty, t.proof]).collect();
    let lean = |chk: &Engine<'_, '_>, t: Option<CongrTheorem>| match t {
        None => Some(None),
        Some(t) => Some(Some(encode_congr(chk, &t)?)),
    };
    ask(m, Class::AppBuilder, &[f], run, terms, lean)
}

/// `getCongrSimpKinds f info` (Lean/Meta/CongrTheorems.lean).
pub fn congr_simp_kinds(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &lean_types::lean::meta::basic::FunInfo,
) -> crate::meta::imports::MetaResult<LArray<lean_types::Boxed<LeanCongrArgKind>>> {
    let info = meta_tiers::dec_fun_info(info);
    let run = |chk: &mut Engine<'_, '_>, x: &[ExprId]| {
        slean_meta_arena::congr_theorems::congr_simp_kinds(chk, x[0], &info)
    };
    let lean = |_: &Engine<'_, '_>, kinds: Vec<_>| Some(congr_kinds(&kinds));
    ask(m, Class::AppBuilder, &[f], run, |_| Vec::new(), lean)
}

/// `getCongrSimpKindsForArgZero info` (Lean/Meta/CongrTheorems.lean), which asks nothing else.
pub fn congr_simp_kinds_for_arg_zero(
    info: &lean_types::lean::meta::basic::FunInfo,
) -> LArray<lean_types::Boxed<LeanCongrArgKind>> {
    use slean_meta_arena::congr_theorems::congr_simp_kinds_for_arg_zero;
    let info = meta_tiers::dec_fun_info(info);
    congr_kinds(&congr_simp_kinds_for_arg_zero::<MetaCtx<'_>>(&info))
}

/// `getFunInfoAux f n`'s analysis (Lean/Meta/FunInfo.lean; `n` = `usize::MAX`: all of `f`'s
/// parameters), which `checkFunInfoCache` runs where nothing holds the answer.
pub fn fun_info(
    m: &mut MetaM<'_>,
    f: &Expr,
    n: usize,
) -> crate::meta::imports::MetaResult<lean_types::lean::meta::basic::FunInfo> {
    let run =
        |chk: &mut Engine<'_, '_>, f: &[ExprId]| slean_meta_arena::funinfo::analyze(chk, f[0], n);
    let lean = |_: &Engine<'_, '_>, info| Some(meta_tiers::enc_fun_info(&info));
    ask(m, Class::FunInfo, &[f], run, |_| Vec::new(), lean)
}

/// `abstractMVars e levels` (Lean/Meta/AbstractMVars.lean).
pub fn abstract_mvars(
    m: &mut MetaM<'_>,
    e: &Expr,
    levels: bool,
) -> crate::meta::imports::MetaResult<AbstractMVarsResult> {
    let run = |chk: &mut Engine<'_, '_>, e: &[ExprId]| {
        Ok(slean_meta_arena::synth::abstract_mvars(chk, e[0], levels)?.0)
    };
    let lean = |chk: &Engine<'_, '_>, r| encode_abstracted(chk, &r);
    ask(m, Class::AbstractMVars, &[e], run, |r| vec![r.expr], lean)
}

/// `synthInstanceCore? ty maxResultSize?` (Lean/Meta/SynthInstance.lean).
pub fn synth_instance(
    m: &mut MetaM<'_>,
    ty: &Expr,
    max_result_size: Option<Natural>,
) -> crate::meta::imports::MetaResult<Option<Expr>> {
    let run = |chk: &mut Engine<'_, '_>, ty: &[ExprId]| {
        synth_shadow::synth_instance_question(chk, ty[0], max_result_size)
    };
    let lean = |chk: &Engine<'_, '_>, r: Option<ExprId>| match r {
        None => Some(None),
        Some(r) => Some(Some(encode(chk, r, &mut FxHashMap::default())?)),
    };
    ask(
        m,
        Class::Synth,
        &[ty],
        run,
        |r| r.iter().copied().collect(),
        lean,
    )
}

/// `SynthInstance.getInstances ty` (Lean/Meta/SynthInstance.lean).
pub fn get_instances(
    m: &mut MetaM<'_>,
    ty: &Expr,
) -> crate::meta::imports::MetaResult<LArray<Instance>> {
    let run =
        |chk: &mut Engine<'_, '_>, ty: &[ExprId]| synth_shadow::get_instances_question(chk, ty[0]);
    let terms = |r: &Vec<(ExprId, _)>| r.iter().map(|i| i.0).collect();
    let lean = |chk: &Engine<'_, '_>, r: Vec<_>| encode_instances(chk, &r);
    ask(m, Class::Instances, &[ty], run, terms, lean)
}

/// `getInstances`' instances as Lean's: each term with the order of its subgoals.
fn encode_instances(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &[(ExprId, std::rc::Rc<[Natural]>)],
) -> Option<LArray<Instance>> {
    let mut memo = FxHashMap::default();
    let r = r.iter().map(|(e, order)| {
        let order = order.iter().map(Nat::from);
        let order = LArray::from_vec(order.collect());
        Some(Instance::mk(encode(chk, *e, &mut memo)?, order, false))
    });
    Some(LArray::from_vec(r.collect::<Option<_>>()?))
}

/// An abstracted term as Meta's `AbstractMVarsResult`.
fn encode_abstracted(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &slean_meta_arena::synth::AbstractResult,
) -> Option<AbstractMVarsResult> {
    let mut memo = FxHashMap::default();
    let names = r.param_names.iter().map(|&n| chk.ctx.name_obj(&chk.st, n));
    let mvars = r.mvars.iter().map(|&m| encode(chk, m, &mut memo));
    let mvars = lean_obj::LArray::from_vec(mvars.collect::<Option<_>>()?);
    let expr = encode(chk, r.expr, &mut memo)?;
    Some(AbstractMVarsResult::mk(
        lean_obj::LArray::from_vec(names.collect()),
        mvars,
        expr,
    ))
}

/// spec 027 FR21: a native `kabstract` or rewrite whose `isDefEq` met Meta's `isDefEqStuck`
/// exception (under `isDefEqStuckEx`, a type class resolution's) throws it, as Meta's does: what
/// the question read and cached kept, its effects flushed, the generator past its names.
fn stuck<T>(m: &mut MetaM<'_>, left: Left) -> crate::meta::imports::MetaResult<T> {
    settle(m, left)?;
    crate::meta::basic_misc::throw_is_def_eq_stuck()
}

/// `MVarId.rewrite`'s core (spec 027 FR21): the native engine rewrites `e` by the rule's proof
/// `heq` in one question, its effects written into Meta's state (the rule's metavariables
/// declared and named as its binders, their assignments, the traces, diagnostics and zeta-delta
/// variables of its `isDefEq`s and searches), a rewrite Meta fails included. `Err`: why the
/// engine declines the question.
pub(crate) fn rewrite(
    m: &mut MetaM<'_>,
    heq: &Expr,
    e: &Expr,
    symm: bool,
    config: &lean_types::init::meta::defs::Config,
) -> crate::meta::imports::MetaResult<Result<Rewritten, String>> {
    let cfg = rewrite_config(config);
    let (mctx, ngen) = (Some(m.mctx()), Some(current_ngen(m)));
    let want = Want::Rewrite(e, &cfg, symm);
    let (out, mut left) = asking(|| shadow_at(m, Class::DefEqMVars, heq, want, mctx, ngen));
    let r = match out {
        Promotion::Rewritten(r) => r,
        Promotion::Stuck => return stuck(m, left),
        Promotion::Throws(t) => return throw_settled(m, left, *t),
        Promotion::Fallback(why) => {
            settle(m, left)?;
            return Ok(Err(why));
        }
        _ => return Ok(Err("an answer that is not a rewrite".into())),
    };
    let (wb, r) = *r;
    // The traces, diagnostics and zeta-delta variables of the rewrite's `isDefEq`s and searches, or
    // the exception that stopped one.
    if let Some(eff) = left.eff.as_mut() {
        // Meta's `check` runs again only for a reason the engine can't say (`motive_check_error`).
        if let RewriteOutcome::MotiveNotTypeCorrect(_, None) = &r.result {
            eff.trace.drop_failed_check();
        }
    }
    settle(m, left)?;
    apply_write_back(m, None, wb);
    Ok(Ok(r))
}

thread_local! {
    /// What the last promoted answer rests on: Meta records it as its own code would, for an
    /// enclosing type class search's cache entry.
    static NATIVE_DEPS: RefCell<synth_shadow::LeanDeps> = RefCell::default();
    /// Trace, diagnostics, and `trackZetaDelta` side effects recorded by the last promoted
    /// native `is_def_eq` answer (spec 023 FR79).
    static NATIVE_EFFECTS: RefCell<Option<Box<NativeEffects>>> = const { RefCell::new(None) };
}

/// (Kept behind a pointer: most questions have none.)
struct NativeEffects {
    trace: traced::Traced,
    diag_counts: Vec<(Counted, Name, u64)>,
    diag_instances: Vec<Name>,
    synth_pending_failures: Vec<(Expr, synth_shadow::EngineTerm)>,
    unfold_axioms: Vec<Name>,
    zeta_delta_fvars: Vec<lean_types::lean::expr::FVarId>,
    defeq_stop: Option<slean_meta_arena::DefEqStop>,
    search_error: Option<Box<synth_shadow::SearchError>>,
    /// What the question had assigned when `defeq_stop` or `search_error` ended it, after the
    /// rollbacks Lean itself makes for that exception (spec 023 FR102).
    assigned_until_then: Option<Box<WriteBack>>,
    refused: Vec<Refused>,
    custom_unfold_err: Option<lean_types::lean::exception::Exception>,
    /// What Meta's `inferType` throws where a native `simp` run's inference failed.
    exception: Option<MetaException>,
}

/// The exception Lean throws where the engine stopped for `stop`.
fn throw_stop(
    m: &mut MetaM<'_>,
    stop: slean_meta_arena::DefEqStop,
) -> crate::meta::imports::MetaResult<()> {
    use crate::core::rt::imports::throw_max_heartbeat_at;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use slean_meta_arena::DefEqStop as S;
    match stop {
        S::MaxRecDepth => Err(crate::core::rt::core_m::max_rec_depth_error(
            m.inner().ctx().r#ref().clone(),
        )),
        S::MaxHeartbeats(place) => {
            let max = m.inner().ctx().to_cold().max_heartbeats().clone();
            let opt = Name::str(Name::anonymous(), lean_obj::LString::new("maxHeartbeats"));
            throw_max_heartbeat_at(m.inner_mut(), place, &opt, &max)
        }
        S::SynthHeartbeats => {
            let max = crate::meta::synth_instance::get_max_heartbeats(m.options());
            let opt = crate::meta::imports::synth_instance_max_heartbeats_option();
            throw_max_heartbeat_at(m.inner_mut(), "typeclass", opt.name(), &max)
        }
        S::Interrupted => m.inner_mut().check_interrupted(),
    }
}

/// What a question traced, taken out of its effects, written into Meta's state: with the metavariables as that has them.
fn flush_trace(m: &mut MetaM<'_>, eff: &mut NativeEffects) -> crate::meta::imports::MetaResult<()> {
    let trace = std::mem::take(&mut eff.trace);
    if trace.is_empty() {
        return Ok(());
    }
    trace.into_trace(m)
}

/// Writes a question's effects into Meta's state, then throws the exception it met, if one: what
/// Lean recorded before an exception (traces, diagnostics) stays in its state (spec 023 FR102,
/// FR105).
fn flush_native_effects(
    m: &mut MetaM<'_>,
    eff: Option<Box<NativeEffects>>,
) -> crate::meta::imports::MetaResult<()> {
    let Some(eff) = eff else {
        return Ok(());
    };
    let mut eff = *eff;
    for n in std::mem::take(&mut eff.refused) {
        n.warn(m)?;
    }
    flush_trace(m, &mut eff)?;
    crate::meta::basic_state::record_counts(m, eff.diag_counts);
    for n in eff.diag_instances {
        crate::meta::imports::record_instance(m, n)?;
    }
    for (ty, shown) in eff.synth_pending_failures {
        shown.within(m, |m, shown| {
            crate::meta::basic_state::record_synth_pending_failure(m, ty, &shown)
        })?;
    }
    for n in eff.unfold_axioms {
        crate::meta::basic_state::record_unfold_axiom(m, n);
    }
    for fv in eff.zeta_delta_fvars {
        crate::meta::basic_misc::add_zeta_delta_fvar_id(m, fv);
    }
    if let Some(ex) = eff.custom_unfold_err {
        return Err(ex);
    }
    if let Some(f) = eff.exception {
        return throw_exception(m, f);
    }
    if let Some(wb) = eff.assigned_until_then {
        apply_write_back(m, None, *wb);
    }
    if let Some(e) = eff.search_error {
        return e.throw(m);
    }
    match eff.defeq_stop {
        Some(stop) => throw_stop(m, stop),
        None => Ok(()),
    }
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
/// What a question counted, with Lean's names, in its order.
fn counts_of(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    counts: Option<Counts>,
) -> Vec<(Counted, Name, u64)> {
    let counts = counts.into_iter().flat_map(Counts::in_order);
    counts
        .map(|((what, n), count)| (what, chk.ctx.name_obj(&chk.st, n), count))
        .collect()
}

/// Starts a native question: what it counts is its own ([`finish_native`]).
fn begin_native(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<Counts> {
    let diag = chk.ctx.diag_on;
    diag.then(|| chk.counts.replace(Default::default()))
        .flatten()
}

/// Ends a native question: the counts its caller's again (`prev`), and the options read and the effects left for its
/// caller.
fn finish_native(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, prev: Option<Counts>) {
    let diag = chk.ctx.diag_on;
    let counts = diag
        .then(|| std::mem::replace(&mut chk.counts, prev))
        .flatten();
    NATIVE_DEPS.set(synth_shadow::LeanDeps::noted(chk));
    stash_native_effects(chk, counts);
}

/// The limit, interruption or search error that ended the question, taken, and what the question
/// had assigned until then; not where that can't be written (a value naming a variable of the
/// engine's own binder). A search error is an ordinary exception, so any `checkpointDefEq` around
/// it has already put its own comparison back: what remains is what Lean leaves assigned.
fn take_stop(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> (
    Option<slean_meta_arena::DefEqStop>,
    Option<Box<synth_shadow::SearchError>>,
    Option<Box<WriteBack>>,
) {
    let stop = chk.ctx.defeq_stop.take();
    let search_error = chk.ctx.search_error.take();
    let wb = (stop.is_some() || search_error.is_some())
        .then(|| write_back(chk, Some(&[])).ok())
        .flatten();
    (stop, search_error, wb.map(Box::new))
}

fn stash_native_effects(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    counts: Option<Counts>,
) {
    let (defeq_stop, search_error, assigned_until_then) = take_stop(chk);
    let custom_unfold_err = chk
        .ctx
        .custom_can_unfold
        .as_ref()
        .and_then(|cu| cu.error.borrow_mut().take());
    let has_trace = !chk.ctx.trace.is_empty();
    let has_diag = chk.ctx.diag_on
        && (counts.as_ref().is_some_and(|m| !m.is_empty())
            || !chk.ctx.diag_instances.borrow().is_empty()
            || !chk.ctx.diag_synth_pending.borrow().is_empty());
    let has_axioms = !chk.ctx.unfold_axioms.borrow().is_empty();
    let zeta_delta_fvars = take_zeta_delta_fvars(chk);
    let has_zd = !zeta_delta_fvars.is_empty();
    let has_refused = !chk.ctx.refused.borrow().is_empty();
    if defeq_stop.is_some()
        || search_error.is_some()
        || custom_unfold_err.is_some()
        || has_trace
        || has_diag
        || has_axioms
        || has_zd
        || has_refused
    {
        let trace = std::mem::take(&mut chk.ctx.trace);
        let trace = traced::Traced::of(chk, trace);
        let diag_counts = counts_of(chk, counts);
        let diag_instances = chk
            .ctx
            .diag_instances
            .borrow_mut()
            .drain(..)
            .map(|n| chk.ctx.name_obj(&chk.st, n))
            .collect();
        let synth_pending_failures = std::mem::take(&mut *chk.ctx.diag_synth_pending.borrow_mut());
        let unfold_axioms = chk
            .ctx
            .unfold_axioms
            .borrow_mut()
            .drain(..)
            .map(|n| chk.ctx.name_obj(&chk.st, n))
            .collect();
        let refused = std::mem::take(&mut *chk.ctx.refused.borrow_mut());
        NATIVE_EFFECTS.with(|e| {
            *e.borrow_mut() = Some(Box::new(NativeEffects {
                trace,
                diag_counts,
                diag_instances,
                synth_pending_failures,
                unfold_axioms,
                zeta_delta_fvars,
                defeq_stop,
                search_error,
                assigned_until_then,
                refused,
                custom_unfold_err,
                exception: None,
            }));
        });
    }
}

/// A native `true`'s effects in Meta's state: the engine's metavariables declared (at the
/// question's local context and local instances), its universe metavariables declared, its
/// assignments made, Meta's numbers moved past the engine's.
fn apply_write_back(m: &mut MetaM<'_>, def_eq_pair: Option<(&Expr, &Expr)>, wb: WriteBack) {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let before = counters(&m.mctx());
    let lctx = m.lctx().clone();
    let insts = m.local_instances().clone();
    for (index, id, user_name, ty, kind, nsa, mlctx, minst) in wb.mvars {
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::add_expr_mvar_decl(
                mctx.with_mvar_counter(index),
                id,
                user_name,
                mlctx,
                minst,
                ty,
                kind,
                nsa,
            )
        });
    }
    for (index, id) in wb.lmvars {
        // Once: a call into Lean's code may have declared it already (`level_exports_of`).
        m.modify_mctx(|mctx| {
            use slean_rt::containers::PersistentHashMapExt as _;
            if mctx.l_decls().find(&id).is_some() {
                mctx
            } else {
                let mctx = mctx.with_lmvar_counter(index);
                crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id)
            }
        });
    }
    m.modify_mctx(|mctx| counted_to(mctx, before));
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
        m.modify_mctx(|mctx| assign_delayed(mctx, id, fvars, pending));
    }
    for (id, v) in wb.lassigned {
        crate::meta::imports::assign_level_mvar(m, id, v);
    }
    if wb.waiting_lost || !wb.postponed.is_empty() {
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
            let mut ps = if wb.waiting_lost {
                slean_rt::containers::PersistentArrayExt::empty()
            } else {
                s.postponed().clone()
            };
            let s = s.with_postponed(slean_rt::containers::PersistentArrayExt::empty());
            for (lhs, rhs, ctx) in wb.postponed {
                let ctx = ctx.map_or_else(|| ctx_q.clone(), |(l, r)| def_eq_ctx(&l, &r));
                ps = ps.push(PostponedEntry::mk(r.clone(), lhs, rhs, ctx));
            }
            s.with_postponed(ps)
        });
    }
    advance(m, wb.numbers);
}

/// Meta's numbers past those the engine took: the names of its variables and metavariables (`mkFreshFVarId`,
/// `mkFreshExprMVar`), which Lean keeps taken whatever the answer (`Core.restore`), and the metavariables' own, those of any
/// that a failed `checkpointDefEq` put back aside.
fn advance(m: &mut MetaM<'_>, to: Numbers) {
    use crate::meta::basic::MetaOps as _;
    if to.names > current_ngen(m).1 {
        m.inner_mut().state().update(|s| {
            let g = s.ngen().clone().with_idx((&to.names).into());
            s.with_ngen(g)
        });
    }
    let now = counters(&m.mctx());
    if to.mvars.mvars > now.mvars || to.mvars.levels > now.levels {
        m.modify_mctx(|mctx| counted_to(mctx, to.mvars));
    }
}

thread_local! {
    /// What the last question wrote into Meta's state however it ended ([`Want::Aux`]).
    static NATIVE_WRITTEN: Cell<Option<Box<WriteBack>>> = const { Cell::new(None) };
}

/// Leaves what the question on `chk` wrote into Meta's state for [`settle`], whatever it answered.
fn leave_written(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Result<(), &'static str> {
    NATIVE_WRITTEN.set(Some(Box::new(write_back(chk, Some(&[]))?)));
    Ok(())
}

/// [`write_back`] where the question on `chk` has anything to write.
fn written(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    reach: &[ExprId],
) -> Result<Option<WriteBack>, &'static str> {
    let a = &chk.ctx.arena;
    let nothing = a.engine_assigned().is_empty()
        && a.engine_assigned_levels().is_empty()
        && a.num_postponed() == 0
        && a.created_mvars().next().is_none()
        && a.created_lmvars().next().is_none()
        && a.engine_instance_typed().next().is_none();
    if nothing {
        return Ok(None);
    }
    write_back(chk, Some(reach)).map(Some)
}

/// What a native `true` writes into Meta's state ([`WriteBack`]), or why it cannot be written: a term the encoding cannot
/// express.
///
/// With `reach` (the terms the caller writes besides), a metavariable the engine made under a binder that it opened is left out
/// when nothing written reaches it: not those terms, not the types and values of the metavariables written nor what their
/// assignments wait for (`delayedAssign`), not the instance-typed set. Lean keeps its declaration, which nothing names (Step 4
/// keeps no exact `_uniq` parity); its name stays taken (the generator is written as it is).
fn write_back(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    reach: Option<&[ExprId]>,
) -> Result<WriteBack, &'static str> {
    use lean_types::lean::expr::MVarIdApi as _;
    use lean_types::lean::metavar_context::MetavarKind as K;
    let mut memo = FxHashMap::default();
    let left_out = reach.map_or_else(Default::default, |roots| out_of_reach(chk, roots));
    // (Not one that a call into Lean declared there already: the native `simp`'s closures.)
    let declared = |m: ExprId| chk.ctx.mvar_ids.iter().any(|(t, _)| *t == m);
    let created = (chk.ctx.arena.created_mvars())
        .filter(|d| !left_out.contains(&d.term) && !declared(d.term))
        .cloned()
        .collect::<Vec<_>>();
    let mut mvars = Vec::with_capacity(created.len());
    let mut delayed_assigns = Vec::new();
    let made = chk.ctx.arena.created_mvar_indices().iter();
    let index: FxHashMap<ExprId, lean_obj::Nat> = match created.is_empty() {
        true => FxHashMap::default(),
        false => made.map(|x| (x.term, (&x.index).into())).collect(),
    };
    for d in created {
        let lctx = (chk.ctx.lean_lctx(&d.lctx))
            .or_else(|| lean_context(chk, &d.lctx, false).map(|at| (at.lctx, at.insts)));
        let Some((lctx, insts)) = lctx else {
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
        if let Some(da) = chk.ctx.arena.delayed(d.term) {
            let (fvars, pending) = encode_delayed(chk, da, |x| encode(chk, x, &mut memo))?;
            delayed_assigns.push((new_id.clone(), fvars, pending));
        }
        let user_name = chk.ctx.name_obj(&chk.st, d.user_name);
        let (index, scope) = (index[&d.term].clone(), (&d.num_scope_args).into());
        mvars.push((index, new_id, user_name, ty, kind, scope, lctx, insts));
    }
    let chk = &*chk;
    let a = &chk.ctx.arena;
    let mut lmvars = Vec::new();
    for d in a.created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            return Err("a universe metavariable that is not one");
        };
        let mut made = a.created_level_indices().iter().rev();
        let (_, index) = made.find(|(l, _)| *l == d.level).expect("a number");
        let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
        lmvars.push((index.into(), id));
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
        let v = arena_codec::encode_value(chk, m, v, &mut memo)
            .ok_or("a value the encoding cannot express")?;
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
        waiting_lost: a.waiting_lost,
        numbers: Numbers::of(a),
    })
}

/// Lean's `KVMap` for an arena `MData` id: the object its reader keeps (`DataValue::Kept`), or the entries.
fn encode_mdata(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: slean_term::MDataId,
) -> Option<lean_types::lean::data::kv_map::KVMap> {
    use lean_types::lean::data::kv_map::{
        DataValue as LDV, DataValueApi as _, KVMap as LKV, KVMapApi as _,
    };
    if let Some(kv) = lean_kv(chk, m) {
        return Some(kv);
    }
    let kv = chk.st.mdata(m);
    let mut entries = Vec::with_capacity(kv.0.len());
    for &(n, ref dv) in &kv.0 {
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
                LDV::of_nat(chk.st.nat(*id).into())
            }
            slean_term::DataValue::Int { .. }
            | slean_term::DataValue::Syntax(_)
            | slean_term::DataValue::Kept(..) => return None,
        };
        entries.push(lean_types::Prod::new(chk.ctx.name_obj(&chk.st, n), ldv));
    }
    Some(LKV::mk(lean_types::List::from_vec(entries)))
}

/// The delayed assignment `da` as Lean's: the variables it abstracts, and the metavariable it waits for.
fn encode_delayed(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    da: &slean_meta_arena::DelayedAssign,
    on_lean: impl FnMut(ExprId) -> Option<Expr>,
) -> Result<(Vec<Expr>, lean_types::lean::expr::MVarId), &'static str> {
    let fvars = (da.fvars.iter().copied())
        .map(on_lean)
        .collect::<Option<Vec<_>>>()
        .ok_or("a delayed assignment fvar the encoding cannot express")?;
    let TExprView::MVar(n) = chk.st.expr_view(da.pending) else {
        return Err("a delayed assignment pending metavariable that is not one");
    };
    let pending = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
    Ok((fvars, pending))
}

/// `assignDelayedMVar id fvars pending` in `mctx`.
fn assign_delayed(
    mctx: lean_types::lean::metavar_context::MetavarContext,
    id: lean_types::lean::expr::MVarId,
    fvars: Vec<Expr>,
    pending: lean_types::lean::expr::MVarId,
) -> lean_types::lean::metavar_context::MetavarContext {
    use lean_types::lean::metavar_context::{
        DelayedMetavarAssignment, DelayedMetavarAssignmentApi as _, MetavarContextApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    let da = DelayedMetavarAssignment::mk(lean_obj::LArray::from_vec(fvars), pending);
    mctx.update_d_assignment(|d| d.insert(id, da))
}

/// The metavariables made under binders of the engine's that nothing written names ([`write_back`]).
fn out_of_reach(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    roots: &[ExprId],
) -> FxHashSet<ExprId> {
    let a = &chk.ctx.arena;
    let own = |k: &u32| k & slean_meta_arena::LOCAL_FVAR != 0;
    let under = |d: &&slean_meta_arena::MVarDecl| d.lctx.iter().any(own);
    let mut out: FxHashSet<ExprId> = a.created_mvars().filter(under).map(|d| d.term).collect();
    if out.is_empty() {
        return out;
    }
    // What Lean has of the metavariable `m`: its type, the engine's binders in its local context, its value, and what its
    // assignment waits for.
    let of = |m: ExprId| {
        let mut has = Vec::new();
        if let Some(d) = a.decl(m) {
            has.push(d.ty);
            for k in d.lctx.iter().filter(|k| own(k)) {
                let binder = &chk.lctx[(k & !slean_meta_arena::LOCAL_FVAR) as usize];
                has.push(binder.ty);
                has.extend(binder.value);
            }
        }
        has.extend(a.value(m));
        has.extend(a.delayed(m).map(|da| da.pending));
        has
    };
    let written = a.created_mvars().map(|d| d.term);
    let written = written.chain(a.engine_assigned().iter().copied());
    let mut from = roots.to_vec();
    from.extend(written.filter(|m| !out.contains(m)).flat_map(of));
    from.extend(a.engine_instance_typed());
    let mut walk: Walk = Walk::over(&from);
    while let Some(x) = walk.next(&chk.st, |_, n| n.has_expr_mvar()) {
        if out.remove(&x) {
            of(x).into_iter().for_each(|e| walk.also(e));
        }
    }
    out
}

/// Meta's name generator (`Core.State.ngen`): its prefix and next index.
fn current_ngen(m: &MetaM<'_>) -> (Name, Natural) {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    m.inner().with_state(|s| {
        let g = s.as_obj().ctor().expect("Core.State").field(2).clone();
        let g = NameGenerator::from_obj(g);
        (g.name_prefix().clone(), g.idx().into())
    })
}

/// The Meta context of the question `m` is at (its configuration, options and environment).
/// What the engine reads of Meta's options.
#[derive(Clone, Copy)]
struct OptionValues {
    /// `maxSynthPendingDepth`, or the largest `u32` for one past it.
    max_synth_pending_depth: u32,
    flags: slean_meta_arena::Flags,
    /// `smartUnfolding`
    smart_unfolding: bool,
    /// `exponentiation.threshold`, or the largest `u64` for one past it.
    exponent_threshold: u64,
    /// `shiftLeft.threshold`, or the largest `u64` for one past it.
    shift_left_threshold: u64,
}

/// [`OptionValues`], each read counted ([`slean_meta_arena::ctx::UnkeyedReads::options`]): Meta's
/// caches are not keyed by them.
struct CountedOptions {
    values: OptionValues,
    reads: Cell<u64>,
}

impl CountedOptions {
    fn new(values: OptionValues) -> CountedOptions {
        CountedOptions {
            values,
            reads: Cell::new(0),
        }
    }

    fn read(&self) -> OptionValues {
        self.reads.set(self.reads.get() + 1);
        self.values
    }
}

/// `maxSynthPendingDepth.get opts`.
fn max_synth_pending_depth(opts: &Options) -> lean_obj::Nat {
    crate::data::data::options::get(opts, crate::meta::imports::max_synth_pending_depth_option())
}

/// `exponentiation.threshold.get opts`.
fn exponent_threshold(opts: &Options) -> lean_obj::Nat {
    crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::safe_exponentiation::THRESHOLD.get(),
    )
}

/// `shiftLeft.threshold.get opts`.
fn shift_left_threshold(opts: &Options) -> lean_obj::Nat {
    crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::safe_exponentiation::SHIFT_LEFT_THRESHOLD.get(),
    )
}

/// A number `checkExponent` or `checkShiftLeft` (src/Lean/Util/SafeExponentiation.lean) refused in a native question
/// with a warning, logged once the question is over.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Refused {
    /// An exponent.
    Exponent(slean_term::Natural),
    /// The number of bits another number than 0 was to be shifted by.
    Shift(slean_term::Natural),
}

impl Refused {
    /// The check asked again on Lean's state: it logs its warning where the log has none of its kind.
    fn warn(&self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        use crate::env::safe_exponentiation as safe;
        let within = match self {
            Refused::Exponent(n) => safe::check_exponent(m.inner_mut(), n.into(), true)?,
            Refused::Shift(n) => {
                safe::check_shift_left(m.inner_mut(), &lean_obj::Nat::small(1), n.into(), true)?
            }
        };
        debug_assert!(!within, "refused natively");
        Ok(())
    }
}

impl MetaCtx<'_> {
    /// Notes a refused number, unless the question has met one of its kind.
    fn refuse(&self, n: Refused) {
        let mut refused = self.refused.borrow_mut();
        let kind = std::mem::discriminant(&n);
        if !refused.iter().any(|r| std::mem::discriminant(r) == kind) {
            refused.push(n);
        }
    }
}

/// A priority as the engine holds it.
pub(crate) fn priority(n: &lean_obj::Nat) -> slean_meta_arena::Priority {
    use slean_meta_arena::Priority;
    match n.to_u64() {
        Some(p) => Priority::Word(p),
        None => Priority::Big(Box::new(n.into())),
    }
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
        let v = OptionValues {
            max_synth_pending_depth: max_synth_pending_depth(opts).saturating_u32(),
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
            smart_unfolding: b & 0x080 != 0,
            exponent_threshold: exponent_threshold(opts).saturating_u64(),
            shift_left_threshold: shift_left_threshold(opts).saturating_u64(),
        };
        *l.borrow_mut() = Some((opts.as_obj().clone(), v));
        v
    })
}

/// Meta's current `Config` (the context's own fields aside), read again only when the configuration object changes.
fn config_values(m: &MetaM<'_>) -> slean_meta_arena::Config {
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static LAST: RefCell<Option<(Obj, slean_meta_arena::Config)>> = const { RefCell::new(None) };
    }
    let cfg = m.context().keyed_config().config();
    LAST.with_fresh(|l| {
        if let Some((o, v)) = &*l.borrow()
            && o.addr() == cfg.as_obj().addr()
        {
            return *v;
        }
        let v = arena_config_fields(&cfg);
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
        string_lit_to_ctor: cfg.string_lit_to_ctor(),
        fo_approx: cfg.fo_approx(),
        ctx_approx: cfg.ctx_approx(),
        const_approx: cfg.const_approx(),
        quasi_pattern_approx: cfg.quasi_pattern_approx(),
        is_def_eq_stuck_ex: cfg.is_def_eq_stuck_ex(),
        unification_hints: cfg.unification_hints(),
        offset_cnstrs: cfg.offset_cnstrs(),
        config_univ_approx: cfg.univ_approx(),
        // The context's own fields ([`new_meta_ctx`]).
        in_type_class_resolution: Default::default(),
        univ_approx: Default::default(),
        synth_pending_depth: Default::default(),
        max_synth_pending_depth: Default::default(),
    }
}

fn new_meta_ctx<'a>(
    m: &MetaM<'_>,
    dec: &'a mut Dec,
    arena: &'a mut slean_meta_arena::MCtx,
    shared: &'a Shared,
) -> Box<MetaCtx<'a>> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let opts = option_values_of(&m.inner().options());
    let mut acfg = config_values(m);
    acfg.in_type_class_resolution = m.context().in_type_class_resolution().into();
    acfg.univ_approx = m.context().univ_approx().into();
    let pending = m.context().synth_pending_depth();
    let pending = Depth::of(pending, opts.max_synth_pending_depth, || {
        max_synth_pending_depth(&m.inner().options())
    });
    acfg.synth_pending_depth = pending.here.into();
    acfg.max_synth_pending_depth = pending.limit.into();
    let (init_heartbeats, max_heartbeats) = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let cold = m.inner().ctx().to_cold();
        (
            cold.init_heartbeats().saturating_u64(),
            cold.max_heartbeats().saturating_u64(),
        )
    };
    let cancel_tk = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.inner().ctx().to_cold().cancel_tk_q().get().cloned()
    };
    let env = m.with_env_ref(|e| e.clone());
    shared.look_in(&env);
    Box::new(MetaCtx {
        dec,
        init_heartbeats,
        max_heartbeats,
        cancel_tk,
        steps: slean_rt::wanted::Steps::new(),
        lookup: &shared.lookup,
        env,
        arena,
        mvar_ids: Vec::new(),
        homes: vec![HomeContext::new(
            m.lctx().clone(),
            m.local_instances().clone(),
            0,
        )],
        homes_at: FxHashMap::default(),
        rules: slean_meta_arena::Rules::of(&acfg),
        acfg,
        opts: CountedOptions::new(opts),
        unfolds_asked: Cell::new(0),
        hints: None,
        lctx: m.lctx().clone(),
        native_locals: Default::default(),
        macro_scopes: 0,
        options: m.inner().options().as_obj().clone(),
        session_kept: false,
        last_env: None,
        deps: RefCell::default(),
        imported: &shared.imported,
        tables: None,
        zeta_delta_set: m.context().zeta_delta_set().clone(),
        zeta_fvars: RefCell::new(FxHashMap::default()),
        synth: None,
        synth_seed: None,
        simp: None,
        ignore_transparency: false,
        meta_tiers: None,
        unfold_axioms: RefCell::new(Vec::new()),
        traced: Default::default(),
        trace: Vec::new(),
        shown_exceptions: Vec::new(),
        undeclared_met: 0,
        diag_on: m.inner().is_diagnostics_enabled(),
        diag_instances: RefCell::new(Vec::new()),
        diag_synth_pending: RefCell::new(Vec::new()),
        track_zeta_delta: m.context().track_zeta_delta(),
        cache_infer_type: m.context().cache_infer_type(),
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
        ended_by: Cell::new(None),
        search_error: None,
        refused: RefCell::new(Vec::new()),
        rec_depth: Depth::of_recursion(m.inner().ctx()),
        pending,
        synth_memo: None,
    })
}

/// Asks the native engine `want` about `input`, metavariables read from `mctx` (the context before the call) when
/// given: its answer.
fn shadow_at(
    m: &MetaM<'_>,
    class: Class,
    input: &Expr,
    want: Want<'_>,
    mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    ngen: Option<(Name, Natural)>,
) -> Promotion {
    use lean_types::lean::meta::basic::ContextApi as _;
    // A custom `canUnfold?` predicate is a Lean closure in `MetaM`: the checker cannot ask it.
    let custom = m.context().custom_can_unfold_predicate_q().get().is_some();
    // A question is counted and reported only when asked (`defeq-native-stats`): a native run
    // writes nothing of its own on standard error.
    let quiet = !native_stats_on();
    let kenv = m.with_env_ref(kernel_env);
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
    let mut left = None;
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
            bytes: _,
            dec,
            session,
            shared,
            kept: known,
            synth_memo,
            meta_locals,
            spare_mctx,
        } = &mut *persist;
        let shared = &*shared;
        let mut ctx = new_meta_ctx(m, dec, spare_mctx, shared);
        ctx.meta_tiers = Some(meta_tiers::MetaTiers::of(m));
        ctx.traced = traced::asked(m);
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
                        slean_base::eprintln!(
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
                opts: synth_shadow::synth_options(&m.inner().options()),
                lean: None,
                lazy_lean: Some(synth_shadow::LazyLeanTiers::of(m)),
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
                was_kept = kept;
                if !kept {
                    chk.ctx.dec.reset(lctx.clone());
                    *session = None;
                    shared.forget();
                    *known = Default::default();
                    *synth_memo = None;
                }
                chk.ctx.synth_memo = synth_memo.take();
                let out = shadow_question(
                    chk,
                    (shared, session, known),
                    class,
                    input,
                    want,
                    (&lctx, &local_insts),
                    &mctx,
                    ngen,
                    timed,
                );
                // A question that needed no session leaves the last one's as it was.
                if chk.ctx.tables.is_some() {
                    *session = Some((chk.take_session(), session_env(&mut chk.ctx)));
                    keep_facts(chk, known);
                }
                lean_out = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.take());
                meta_out = meta_tiers::MetaTiers::leave(chk);
                *synth_memo = chk.ctx.synth_memo.take();
                session_kept = chk.ctx.session_kept;
                left = arena_left(chk);
                t_exit = timed.then(std::time::Instant::now);
                out
            },
        );
        drop((_locals_guard, fallback));
        put_persist(persist, left);
        out
    };
    // The native answer stands for Meta's (or its search ends stuck, keeping what it cached): the
    // entries its resolutions' nested queries made go to Meta's cache, as Meta's own would.
    if let Some(l) = lean_out
        && !l.is_empty_output()
    {
        l.keep();
    }
    // So do the entries its inferences leave in Meta's own caches.
    if let Some(t) = meta_out {
        t.keep();
    }
    let exit_ns = t_exit.map_or(0, |t| t.elapsed().as_nanos() as u64);
    // Questions are counted only when asked (`SLEAN_DEBUG=defeq-native-stats`).
    if quiet {
        return outcome.promotion;
    }
    let kind = match &outcome.promotion {
        Promotion::Answer(..)
        | Promotion::Rewritten(_)
        | Promotion::Term(_)
        | Promotion::Abstracted(_)
        | Promotion::Asked(_)
        | Promotion::Throws(_)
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
    record_question(class, was_kept);
    with_stats(|all| {
        let s = &mut all[class as usize];
        s.promoted[kind] += 1;
        s.decode_ns += outcome.decode_ns;
        s.native_ns += outcome.native_ns;
        s.enter_ns += enter_ns;
        s.exit_ns += exit_ns;
        s.sessions_kept += session_kept as u64;
    });
    outcome.promotion
}

/// What the question knows from the start: what lasts of the last one's facts ([`KeptFacts`]), where the terms and
/// Meta's environment are the same. Inside [`rerun_with_diagnostics`], an environment whose kernel environments
/// read the same ([`same_kernel_reads`]) is the same; elsewhere under `diagnostics` only Meta's caches outlive a
/// question (spec 027 FR43).
fn take_facts(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, kept: &mut KeptFacts) {
    let rerun = DIAGNOSTICS_RERUN.with(Cell::get);
    let holds = |at: &SessionEnv| at.holds_in(&chk.ctx.env, rerun);
    if (rerun || !chk.ctx.diag_on) && kept.at.as_deref().is_some_and(holds) {
        chk.repeats_run = rerun;
        if chk.ctx.diag_on {
            kept.facts.forget_whnf_core();
        }
    } else {
        kept.facts.clear();
    }
    chk.swap_facts(&mut kept.facts);
}

/// What the question knows at its end, for the next one.
fn keep_facts(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, kept: &mut KeptFacts) {
    chk.swap_facts(&mut kept.facts);
    kept.facts.end_question();
    kept.at = Some(session_env(&mut chk.ctx));
}

/// What a thread's questions on one overlay share ([`Persist`]). A question borrows it and fills it in
/// place: moved into each question's context and out of it again, with the context's own tables made
/// and dropped, it was most of what a question copied (spec 027 FR39).
#[derive(Default)]
pub(super) struct Shared {
    imported: RefCell<ImportedMemo>,
    /// The session's ([`GlueSession`]).
    tables: SessionTables,
    /// The session of the last question that saw this file's constants from the other side
    /// ([`same_side`]).
    other_side: RefCell<Option<GlueSession>>,
    /// Where the question's loader finds a constant ([`MetaCtx::constants`]).
    lookup: RefCell<Option<lean_types::lean::environment::LeanEnvironment>>,
}

impl Shared {
    /// The question's loader finds constants in `env`.
    fn look_in(&self, env: &lean_types::lean::environment::LeanEnvironment) {
        let mut at = self.lookup.borrow_mut();
        if !(at.as_ref()).is_some_and(|at| at.as_obj().ptr_eq(env.as_obj())) {
            *at = Some(crate::env::environment::set_recording_deps(
                env.clone(),
                false,
            ));
        }
    }

    /// Forgets what holds on the overlay it was found on alone.
    pub(super) fn forget(&self) {
        self.imported.take();
        self.tables.take();
        self.other_side.take();
    }
}

/// What the checker and the context loaded in one question that the next one may keep while the
/// arena and Meta's environment stay the same: the constants the loader decoded, the names of
/// the checker's constants. What it knows of reductions is kept apart ([`KeptFacts`]).
#[derive(Default)]
struct SessionTables {
    /// The checker's constant names as Lean's.
    names: RefCell<FxHashMap<NameId, Name>>,
    /// Whether a constant unfolds (`canUnfold`) by transparency and matcher reduction, for the
    /// session.
    unfold: RefCell<FxHashMap<(u8, bool, NameId), UnfoldCached>>,
    /// What reduction asks of a constant's environment entries, for the session
    /// ([`const_facts`]).
    facts: RefCell<FxHashMap<NameId, std::rc::Rc<ConstFacts>>>,
    /// What this file can say of imported constants too, for the session ([`said`]).
    said: RefCell<FxHashMap<NameId, std::rc::Rc<Said>>>,
    /// `_sunfold` bodies at universe levels, decoded ([`MetaCtx`]'s `delta`).
    sunfold_values: RefCell<FxHashMap<(NameId, slean_term::LevelsId), ExprId>>,
    /// Lean's names by object (kept alive: the address is the key), as the checker's names.
    name_ids: RefCell<FxHashMap<usize, (Obj, NameId)>>,
    /// This file's constants the session loaded, with the objects they were decoded from
    /// ([`continue_session`]).
    session_locals: RefCell<FxHashMap<NameId, Obj>>,
    /// Whether a constant is a class (`isClass`), for the session.
    classes: RefCell<FxHashMap<NameId, bool>>,
    /// Matchers' types and values at universe levels (`(c, us, unfold_dite)`, [`reduce_matcher`]).
    matchers: RefCell<FxHashMap<(NameId, slean_term::LevelsId, bool), ExprId>>,
}

impl SessionTables {
    /// What they hold, taken out.
    fn take(&self) -> SessionTables {
        SessionTables {
            names: self.names.take().into(),
            matchers: self.matchers.take().into(),
            classes: self.classes.take().into(),
            unfold: self.unfold.take().into(),
            facts: self.facts.take().into(),
            said: self.said.take().into(),
            sunfold_values: self.sunfold_values.take().into(),
            session_locals: self.session_locals.take().into(),
            name_ids: self.name_ids.take().into(),
        }
    }

    /// `t` in their place.
    fn put(&self, t: SessionTables) {
        self.names.swap(&t.names);
        self.matchers.swap(&t.matchers);
        self.classes.swap(&t.classes);
        self.unfold.swap(&t.unfold);
        self.facts.swap(&t.facts);
        self.said.swap(&t.said);
        self.sunfold_values.swap(&t.sunfold_values);
        self.session_locals.swap(&t.session_locals);
        self.name_ids.swap(&t.name_ids);
    }
}

/// The environment a session or kept facts hold in, and whose reads they were found with
/// ([`slean_record::reader`]).
struct SessionEnv {
    env: Obj,
    base: Obj,
    async_consts_map: Obj,
    local_realization_ctx_map: Obj,
    all_realizations: Obj,
    is_exporting: bool,
    reader: u64,
}

impl SessionEnv {
    /// Whether what was found here by reading constants holds in `env`: they're the same objects there, and the reads
    /// are the same command's where they are recorded. `rerun`: only the kernel's diagnostics may differ.
    fn holds_in(&self, env: &lean_types::lean::environment::LeanEnvironment, rerun: bool) -> bool {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        let same_constants =
            || self.base.ptr_eq(env.base().as_obj()) || rerun && same_kernel_reads(&self.base, env);
        self.reader == slean_record::reader()
            && (self.env.ptr_eq(env.as_obj()) || same_constants() && self.same_realizations(env))
    }

    /// Whether `env` has the realizations and asynchronous constants of this one, its own objects.
    fn same_realizations(&self, env: &lean_types::lean::environment::LeanEnvironment) -> bool {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        self.async_consts_map
            .ptr_eq(env.async_consts_map().as_obj())
            && self
                .local_realization_ctx_map
                .ptr_eq(env.local_realization_ctx_map().as_obj())
            && self
                .all_realizations
                .ptr_eq(env.all_realizations().as_obj())
    }
}

/// The environment the question is in, for the next question: the last one's record where it's the
/// same, whose counts other threads change too, so that asking costs none.
fn session_env(ctx: &mut MetaCtx<'_>) -> std::rc::Rc<SessionEnv> {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let reader = slean_record::reader();
    let env = &ctx.env;
    match &ctx.last_env {
        Some(at) if at.reader == reader && at.env.ptr_eq(env.as_obj()) => at.clone(),
        _ => {
            let at = std::rc::Rc::new(SessionEnv {
                env: env.as_obj().clone(),
                base: env.base().as_obj().clone(),
                async_consts_map: env.async_consts_map().as_obj().clone(),
                local_realization_ctx_map: env.local_realization_ctx_map().as_obj().clone(),
                all_realizations: env.all_realizations().as_obj().clone(),
                is_exporting: env.is_exporting(),
                reader,
            });
            ctx.last_env = Some(at.clone());
            at
        }
    }
}

/// What a question's checker loaded, for the next question, and where that and the thread's
/// [`SessionTables`] hold.
type LeftSession = (slean_meta_arena::Session, std::rc::Rc<SessionEnv>);

/// A session put aside: its tables ([`SessionTables`]), what the checker loaded, and where both hold.
struct GlueSession {
    kernel: slean_meta_arena::Session,
    tables: SessionTables,
    at: std::rc::Rc<SessionEnv>,
}

/// What a session finds in the environment the question is in ([`enter_session`]).
enum Entered {
    /// Its own environment's parts.
    Same,
    /// Another's: what it knew of attributes is forgotten, and the constants that aren't the same there.
    Other,
    /// Another's, which shows the constants from the other side: the session doesn't hold there.
    OtherSide,
}

impl GlueSession {
    /// The question's session, taken from the checker and the context.
    fn take(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> GlueSession {
        GlueSession {
            tables: chk.ctx.tables().take(),
            at: session_env(&mut chk.ctx),
            kernel: chk.take_session(),
        }
    }

    /// Continues the session on the question's checker.
    fn put(self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
        chk.put_session(self.kernel);
        chk.ctx.tables().put(self.tables);
    }
}

/// Takes the question's session, found in the environment `at`, into the one the question is in. In
/// another than its own, what it decoded holds for each of this file's constants that is the same
/// object there. One that was declared again, as after backtracking, is another, and one that a task
/// has yet to add (a theorem's proof on a thread of its own declares it) isn't waited for: the session
/// forgets both and loads them again when a question asks. Attributes (reducibility, classes) are asked
/// again.
fn enter_session(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, at: &SessionEnv) -> Entered {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = &chk.ctx.env;
    if at.env.ptr_eq(env.as_obj()) {
        return Entered::Same;
    }
    // `Environment.setExporting` changes `find` / `can_unfold` visibility for both local and
    // imported `module` constants (`base.public` vs `base.private`): never reuse `kernel`
    // across an exporting flip.
    if at.is_exporting != env.is_exporting() {
        return Entered::OtherSide;
    }
    if at.base.ptr_eq(env.base().as_obj()) && at.same_realizations(env) {
        return Entered::Same;
    }
    // Each constant's name from the session's own names when it has it: rebuilding each name
    // for each constant was a fifth of this check.
    let t = chk.ctx.tables();
    let names = t.names.borrow();
    let mut gone = slean_meta_arena::FxHashSet::default();
    t.session_locals.borrow_mut().retain(|&n, o| {
        // The constant's own name, else the session's name for its id: an id of the
        // session's overlay may be one this checker's overlay does not hold (a new session
        // drops the overlay's ids).
        let name = match names.get(&n) {
            Some(name) => name.clone(),
            None => {
                use lean_types::lean::declaration::ConstantValApi as _;
                let c = <lean_types::lean::declaration::ConstantInfo as Value>::cast_ref(o);
                crate::env::environment::constant_val_ref(c).name().clone()
            }
        };
        let same = crate::env::environment::holds_now(env, &name, o);
        if !same {
            gone.insert(n);
        }
        same
    });
    drop(names);
    if !gone.is_empty() {
        chk.forget_consts(&gone);
    }
    chk.forget_missing();
    t.unfold.take();
    t.classes.take();
    t.facts.take();
    t.said.take();
    t.sunfold_values.take();
    t.matchers.take();
    Entered::Other
}

/// `k` run where `realizeValue` runs its action, for a constant of realization context `rc`
/// (`local`: this file's): with a fresh `Core.Context` and `Meta.Context` (at depth 0, Lean's default
/// configuration and no custom `canUnfold?` predicate) on the context's environment and options. What the
/// question decoded and found in its own is put aside; what `k` does is kept for the next one's.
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
    let lookup = chk.ctx.lookup.replace(Some(env.clone()));
    let session = GlueSession::take(chk);
    let mut facts = Box::<slean_meta_arena::Facts>::default();
    chk.swap_facts(&mut facts);
    let config = chk.ctx.config();
    let zeta_track = chk.zeta_track.take();
    let beats = slean_leanobj::abi::heartbeats();
    let hidden = chk.ctx.unfold_axioms.borrow().len();
    macro_rules! aside {
        ($($field:ident = $value:expr,)*) => {{
            $(let $field = std::mem::replace(&mut chk.ctx.$field, $value);)*
            chk.ctx.set_config(slean_meta_arena::Config {
                in_type_class_resolution: false.into(),
                univ_approx: false.into(),
                synth_pending_depth: 0.into(),
                max_synth_pending_depth: opts.max_synth_pending_depth.into(),
                ..config.with_meta_defaults()
            });
            let locals = slean_kernel_lean::nbe_bridge::swap_meta_locals(Vec::new());
            let kept = chk.ctx.imported.borrow_mut().realizations[local as usize].take();
            let (prev, known) = kept.unzip();
            let prev = prev.map(|p| {
                chk.ctx.tables().put(p.tables);
                (p.kernel, p.at)
            });
            let kept = continue_session(chk, prev);
            let mut known = known.filter(|_| kept).unwrap_or_default();
            take_facts(chk, &mut known);
            let r = chk.with_own_depth(crate::meta::realize::MAX_REC_DEPTH, k);
            let own = GlueSession::take(chk);
            let loaded = slean_kernel_lean::nbe_bridge::swap_meta_locals(locals);
            own.tables.session_locals.borrow_mut().extend(loaded);
            keep_facts(chk, &mut known);
            let kept = (own, known);
            chk.ctx.imported.borrow_mut().realizations[local as usize] = Some(kept);
            $(chk.ctx.$field = $field;)*
            r
        }};
    }
    let r = aside! {
        options = rc.opts().as_obj().clone(),
        opts = CountedOptions::new(opts),
        unfolds_asked = Cell::new(0),
        custom_can_unfold = None,
        hints = Some(crate::meta::unification_hint::recorded_hints_tree(&env)),
        meta_tiers = None,
        traced = Default::default(),
        trace = Vec::new(),
        diag_on = false,
        track_zeta_delta = false,
        cache_infer_type = true,
        max_heartbeats = 0,
        // (`with_own_depth` begins at 0 there.)
        rec_depth = Depth::default(),
        pending = Depth::default(),
        deps = RefCell::default(),
        env = env,
    };
    chk.ctx.set_config(config);
    chk.ctx.unfold_axioms.borrow_mut().truncate(hidden);
    slean_leanobj::abi::set_heartbeats(beats);
    chk.zeta_track = zeta_track;
    chk.swap_facts(&mut facts);
    session.put(chk);
    chk.ctx.lookup.replace(lookup);
    r
}

/// The session that the question on `chk` goes on with, `last` or the one from the same side as its own environment
/// (`Environment.setExporting`): what a module's constants show, their bodies and which are there, differs between
/// the two, and an elaboration goes back and forth. Both are kept, the other's tables put aside.
fn same_side(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    shared: &Shared,
    last: Option<LeftSession>,
) -> Option<LeftSession> {
    let (kernel, at) = last?;
    if at.is_exporting == chk.ctx.env.is_exporting() {
        return Some((kernel, at));
    }
    let loaded = slean_kernel_lean::nbe_bridge::take_meta_locals();
    shared.tables.session_locals.borrow_mut().extend(loaded);
    let left = GlueSession {
        kernel,
        tables: shared.tables.take(),
        at,
    };
    let other = shared.other_side.replace(Some(left))?;
    shared.tables.put(other.tables);
    Some((other.kernel, other.at))
}

/// Continues the previous question's session on `chk` (what its checker loaded; its tables are the
/// thread's). `false`: none, from the environment's other side, or another command's, whose reads the current
/// one's recording does not have (spec 031 FR88).
fn continue_session(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    session: Option<LeftSession>,
) -> bool {
    let loaded = slean_kernel_lean::nbe_bridge::take_meta_locals();
    if let Some((kernel, at)) = session
        && at.reader == slean_record::reader()
    {
        chk.ctx.tables().session_locals.borrow_mut().extend(loaded);
        chk.put_session(kernel);
        let entered = enter_session(chk, &at);
        chk.ctx.last_env = Some(at);
        if !matches!(entered, Entered::OtherSide) {
            return true;
        }
    }
    chk.take_session();
    chk.ctx.tables().take();
    false
}

/// The question goes on in the environment `env`, which code of Lean's it called left: what that
/// may have changed is asked again, a constant's declaration or its attributes, and what the
/// reductions found with them. (Nothing, where `env` is no other one to the engine: its type class
/// cache differs, say.)
fn enter_env(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    env: lean_types::lean::environment::LeanEnvironment,
) {
    let at = session_env(&mut chk.ctx);
    let loaded = slean_kernel_lean::nbe_bridge::take_meta_locals();
    chk.ctx.tables().session_locals.borrow_mut().extend(loaded);
    chk.ctx.env = env;
    let entered = enter_session(chk, &at);
    if matches!(entered, Entered::OtherSide) {
        chk.take_session();
        let had = chk.ctx.tables().take();
        chk.ctx.tables().put(SessionTables {
            names: had.names,
            name_ids: had.name_ids,
            ..Default::default()
        });
    }
    if !matches!(entered, Entered::Same) {
        chk.clear_facts();
        if chk.ctx.hints.is_some() {
            chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
        }
    }
}

/// Nanoseconds of the questions' setup by step (all threads): begin, decoding the inputs, collect,
/// hints, local contexts and declarations, lending and the rest, the starting context.
static SETUP_NS: [std::sync::atomic::AtomicU64; 7] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 7];

/// The most bytes of a thread's arena ([`arena_left`]) that the next declaration starts on.
const ARENA_KEPT: usize = 16 << 20;
/// The overlay's size past which the arena starts over (its terms are never freed otherwise).
const ARENA_EXPRS_MAX: usize = 4 << 20;
/// The number of decoded roots kept alive past which the arena starts over.
const ARENA_ROOTS_MAX: usize = 1 << 20;

/// About the bytes of the arena a question leaves, its terms and the records of what was decoded there, or
/// `None` when it is too large for another question.
fn arena_left(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<usize> {
    let more =
        chk.st.num_local_exprs() <= ARENA_EXPRS_MAX && chk.ctx.dec.roots.len() <= ARENA_ROOTS_MAX;
    more.then(|| chk.st.local_bytes() + chk.ctx.dec.bytes())
}

/// The shadow's arena between questions on one thread: the checker's overlay and the decoder's
/// records of what it decoded there.
pub struct Persist {
    arena: slean_kernel_lean::nbe_bridge::MetaArena,
    /// The arena's bytes after the last question ([`arena_left`]).
    bytes: usize,
    dec: Dec,
    session: Option<LeftSession>,
    shared: Shared,
    /// What the last question knew.
    kept: KeptFacts,
    /// Decoded instance-tree memo tied strictly to this `Persist`'s `arena` overlay.
    synth_memo: Option<synth_shadow::SynthMemo>,
    /// Overlay-local constants loaded into this `Persist`'s `arena` (`nbe_bridge::META_LOCALS`),
    /// swapped into the thread-local only while this `Persist` is active so nested overlays on
    /// the same thread never cross-contaminate [`SessionTables::session_locals`]' `NameId`s.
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

/// What a question knew that lasts ([`slean_meta_arena::Facts`]), for the next questions on the same terms while
/// Meta's environment is the same object: a closed term reduces the same way then, as Meta's own caches (`whnf`,
/// `inferType`, `defEqPerm`) assume across its calls, and none of these facts read an option.
#[derive(Default)]
struct KeptFacts {
    /// Where they were found.
    at: Option<std::rc::Rc<SessionEnv>>,
    facts: Box<slean_meta_arena::Facts>,
}

thread_local! {
    /// Whether this thread's questions are `mkUnfoldAxiomsNote`'s check again
    /// ([`rerun_with_diagnostics`]).
    static DIAGNOSTICS_RERUN: Cell<bool> = const { Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { depth: cell(DEPTH), rerun: cell(DIAGNOSTICS_RERUN), effects: none(NATIVE_EFFECTS), deps: copied(NATIVE_DEPS), written: empty(NATIVE_WRITTEN) }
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
                bytes: 0,
                dec: dec_seal::persist_new_dec(lctx.clone()),
                session: None,
                shared: Shared::default(),
                kept: KeptFacts::default(),
                synth_memo: None,
                meta_locals: Vec::new(),
                spare_mctx: slean_meta_arena::MCtx::default(),
            })
        })
}

/// Returns a warm [`Persist`] slot to this thread's pool (at most 2 kept), unless its arena is too large
/// ([`arena_left`]).
pub fn put_persist(mut persist: Box<Persist>, left: Option<usize>) {
    let Some(bytes) = left else {
        return;
    };
    persist.bytes = bytes;
    let _ = PERSIST.with(|p| {
        p.fresh().try_borrow_mut().map(|mut g| {
            if g.len() < 2 {
                g.push(persist);
            }
        })
    });
}

/// Called when this thread has elaborated a declaration (a command, or a theorem's proof on a thread
/// of its own): its large arenas go, and what it grew the thread's heap by is given back (spec 010
/// FR31). An arena's terms are freed only with it, and most of a large one's are what single questions
/// evaluated (`by decide`: 550,000 terms, 40 MiB, for thirty determinants), which the next declaration
/// doesn't read. The same declaration's next question may.
pub fn declaration_done() {
    let _ = PERSIST
        .with(|p| (p.fresh().try_borrow_mut()).map(|mut g| g.retain(|x| x.bytes <= ARENA_KEPT)));
    slean_rt::alloc::after_declaration();
}

/// How many warm [`Persist`] slots this thread keeps for the bound session.
pub fn warm_persists() -> usize {
    PERSIST
        .try_with(|p| p.fresh().try_borrow().map_or(0, |g| g.len()))
        .unwrap_or(0)
}

/// One question on the checker, decoded and run natively.
#[allow(clippy::too_many_arguments)]
fn shadow_question<'t>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'t>>,
    (shared, session, known): (&'t Shared, &mut Option<LeftSession>, &mut KeptFacts),
    class: Class,
    input: &Expr,
    want: Want<'_>,
    (lctx, local_insts): (&lean_types::lean::local_context::LocalContext, &[Expr]),
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    ngen: Option<(Name, Natural)>,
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
    lap(0, &mut t);
    let other = match &want {
        Want::NativeTerm(_, NativeArg::Value(v)) => v,
        Want::Native(out)
        | Want::Aux(out)
        | Want::Rewrite(out, ..)
        | Want::NativeTerm(out, _)
        | Want::KAbstract(out, _) => out,
        Want::Ask(inputs, _) => inputs[0],
    };
    let id = chk.ctx.dec.expr(&mut chk.st, input.as_obj());
    let rid = match &want {
        Want::NativeTerm(_, arg) if !matches!(arg, NativeArg::Value(_)) => id,
        Want::Ask(..) => id,
        _ => chk.ctx.dec.expr(&mut chk.st, other.as_obj()),
    };
    let terms: Vec<ExprId> = match &want {
        Want::Ask(inputs, _) => {
            let rest = inputs[1..].iter();
            let rest = rest.map(|e| chk.ctx.dec.expr(&mut chk.st, e.as_obj()));
            std::iter::once(id).chain(rest).collect()
        }
        _ => Vec::new(),
    };
    if matches!(want, Want::Native(_) | Want::Aux(_)) {
        chk.ctx.dec.asked.get_mut().are_two_sides();
    }
    lap(1, &mut t);
    // Fast path: hash-consing already proved `input` and `other` are structurally identical,
    // so `isDefEq` is unconditionally `true` with no assignments — skip `dec.collect` and
    // context setup entirely.
    if id == rid && matches!(want, Want::Native(_) | Want::Aux(_)) && !chk.ctx.traced.any() {
        return Outcome {
            decode_ns: t0.map_or(0, |s| s.elapsed().as_nanos() as u64),
            native_ns: 0,
            promotion: Promotion::Answer(true, None),
        };
    }
    // The previous question's session continues ([`continue_session`]), and what it knew.
    chk.ctx.tables = Some(&shared.tables);
    let last = same_side(chk, shared, session.take());
    chk.ctx.session_kept = continue_session(chk, last);
    take_facts(chk, known);
    let mvar_free_whnf = matches!(want, Want::NativeTerm(..))
        && chk.ctx.custom_can_unfold.is_none()
        && !chk.st.expr(id).has_mvar()
        && !chk.st.expr(id).has_fvar();
    // `Want::Rewrite` still decodes local-instance fvar ordinals (their declarations stay lazy).
    for li in local_insts {
        chk.ctx.dec.expr(&mut chk.st, li.as_obj());
    }
    lap(2, &mut t);
    // The unification hints' heads, as the checker's names (skipped for mvar-free whnf).
    if !mvar_free_whnf {
        chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
    }
    lap(3, &mut t);
    // The question's local context: a new metavariable's at its position.
    let base_lctx = if mvar_free_whnf {
        Default::default()
    } else {
        chk.ctx.question_lctx(&mut chk.st)
    };
    // The metavariables that decoding registered already, declared as the others are when they're met.
    let (_, ids) = chk.ctx.take_mvar_decls(&mut chk.st);
    lap(4, &mut t);
    chk.ctx.dec.sync_fvar_decls_len();
    // The context's depths, and the numbers of its next metavariables (`?m.<i>`, `?u.<i>` in a trace).
    let (depths, first) = {
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        let depths = (mctx.depth().into(), mctx.level_assign_depth().into());
        (depths, counters(&mctx))
    };
    // Meta's name generator before the call: the engine takes names where Meta does.
    let ngen = ngen.map(|(prefix, idx)| slean_meta_arena::NameGen {
        prefix: chk.ctx.dec.ngen_prefix_id(&mut chk.st, prefix.as_obj()),
        idx,
    });
    lap(5, &mut t);
    chk.ctx
        .arena
        .reset_for_question(depths, first, base_lctx, ngen);
    chk.ctx.note_unread_assignments();
    lap(6, &mut t);
    if matches!(want, Want::Aux(_)) || class == Class::CheckedAssign {
        // (Any other question empties the caches before it asks one.)
        let had = chk.ctx.meta_tiers.as_ref().map(|t| t.def_eq_had);
        def_eq_answers::begin(chk, had.unwrap_or_default());
    }
    chk.ctx.mvar_ids = ids;
    let decode_ns = t0.map_or(0, |t| t.elapsed().as_nanos() as u64);
    let t1 = std::time::Instant::now();
    if let Want::KAbstract(_, occs) = want {
        let prev = begin_native(chk);
        let res = slean_meta_arena::rewrite::kabstract(chk, id, rid, occs);
        finish_native(chk, prev);
        // not a Lean exception: the native engine's.
        let promotion = match res {
            Ok(r) => match write_back(chk, Some(&[r])) {
                Ok(wb) => match encode_made_of(chk, input, false, r, &mut Default::default()) {
                    Some(x) => Promotion::Abstracted(Box::new((wb, x))),
                    None => Promotion::Fallback("a term the encoding cannot express".into()),
                },
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    if let Want::Rewrite(asked, cfg, symm) = want {
        let prev = begin_native(chk);
        let res = slean_meta_arena::rewrite::rewrite(chk, id, rid, symm, cfg);
        finish_native(chk, prev);
        // not a Lean exception: the native engine's.
        let promotion = match res {
            Ok(r) => match rewritten(chk, asked, r) {
                Ok(wr) => Promotion::Rewritten(Box::new(wr)),
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    let done = |promotion| Outcome {
        decode_ns,
        native_ns: if timed {
            t1.elapsed().as_nanos() as u64
        } else {
            0
        },
        promotion,
    };
    if let Want::Ask(_, run) = want {
        return done(match run(chk, &terms) {
            Ok(wb) => Promotion::Asked(wb.map(Box::new)),
            Err(NoAnswer::Stop(e)) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            // not a Lean exception: the native engine's.
            Err(NoAnswer::Stop(e)) => engine_error(chk, &e),
            Err(NoAnswer::Untold(why)) => Promotion::Fallback(why.to_string()),
        });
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
            Class::SynthPending => <MetaCtx as slean_meta_arena::ArenaCtx>::synth_pending(chk, id)
                .map(|b| Err(b as u8)),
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
            Class::ReduceRecMatcher => {
                slean_meta_arena::simp::reduce_rec_matcher(chk, id).map(some)
            }
            Class::ReduceMatcher => reduce_matcher_question(chk, id),
            Class::ReduceProj => chk.reduce_proj(id).map(some),
            Class::CheckedAssign => {
                slean_meta_arena::checked_assign(chk, id, rid).map(|b| Err(b as u8))
            }
            Class::UnfoldProjInst => match chk.st.expr_view(chk.st.app_head(id)) {
                TExprView::Const(c, _) => unfold_proj_inst(chk, id, c).map(some),
                _ => Ok(Err(0)),
            },
            // `whnfImp`'s and `inferTypeImp`'s own `withIncRecDepth` ran before the question: the
            // engine's outermost frame is that one.
            Class::Whnf => {
                chk.rec_depth = chk.rec_depth.saturating_sub(1);
                chk.whnf(id).map(|r| Ok((0, r)))
            }
            Class::Infer => {
                chk.rec_depth = chk.rec_depth.saturating_sub(1);
                slean_meta_arena::infer::infer_type(chk, id).map(|r| Ok((0, r)))
            }
            _ => chk.whnf_core(id).map(|r| Ok((0, r))),
        };
        finish_native(chk, prev);
        let promotion = match res {
            Ok(Err(b)) => match written(chk, &[]) {
                Ok(wb) => Promotion::Truth(b, wb),
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            Ok(Ok((tag, out_id))) => match written(chk, &[out_id]) {
                // A type is never its term's `None` ("unchanged").
                Ok(wb) if out_id == id && !class.infer_family() => {
                    Promotion::Term(Box::new((wb, None, tag)))
                }
                Ok(wb) => match encode(chk, out_id, &mut FxHashMap::default()) {
                    Some(expr) => Promotion::Term(Box::new((wb, Some(expr), tag))),
                    None => Promotion::Fallback("whnf: a term the encoding cannot express".into()),
                },
                Err(why) => Promotion::Fallback(why.to_string()),
            },
            // not a Lean exception: the native engine's.
            Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
            Err(e) => engine_error(chk, &e),
        };
        return Outcome {
            decode_ns,
            native_ns: if timed {
                t1.elapsed().as_nanos() as u64
            } else {
                0
            },
            promotion,
        };
    }
    // `Want::Native`: the native engine answers for Meta, its effects written back on `true`; those of
    // `Want::Aux` always.
    let aux = matches!(want, Want::Aux(_));
    let prev = begin_native(chk);
    let res = if aux {
        slean_meta_arena::defeq::is_expr_def_eq_aux(chk, id, rid)
    } else {
        slean_meta_arena::defeq::is_def_eq_question(chk, id, rid)
    };
    finish_native(chk, prev);
    // not a Lean exception: the native engine's.
    let promotion = match res {
        Ok(_) | Err(_) if aux && let Err(why) = leave_written(chk) => {
            Promotion::Fallback(why.to_string())
        }
        Ok(r) if aux => Promotion::Answer(r, None),
        Ok(false) => Promotion::Answer(false, None),
        Ok(true) => match write_back(chk, Some(&[])) {
            Ok(wb) => Promotion::Answer(true, Some(wb)),
            Err(why) => Promotion::Fallback(why.to_string()),
        },
        Err(e) if slean_meta_arena::is_stuck(&e) => Promotion::Stuck,
        Err(e) => engine_error(chk, &e),
    };
    Outcome {
        decode_ns,
        native_ns: if timed {
            t1.elapsed().as_nanos() as u64
        } else {
            0
        },
        promotion,
    }
}

/// Counts a question in the class's statistics, one run on the arena kept from an earlier one when `kept`.
fn record_question(class: Class, kept: bool) {
    with_stats(|all| {
        let s = &mut all[class as usize];
        s.questions += 1;
        s.kept += kept as u64;
        let now = std::time::Instant::now();
        if s.last.is_none_or(|t| now.duration_since(t).as_secs() >= 10) {
            s.last = Some(now);
            report(s);
        }
    });
}

/// The engine's answer, and what decoding the question and running the engine took.
struct Outcome {
    decode_ns: u64,
    native_ns: u64,
    promotion: Promotion,
}

/// Decoding into a checker's overlay: Lean's terms by address, free variables as foreign ones
/// numbered in order. What it records is kept between questions on one overlay (the terms it
/// decoded keep their ids there); what a question's context says (declarations of
/// metavariables, values, depths) is read per question ([`Dec::collect`]).
struct Dec {
    lctx: lean_types::lean::local_context::LocalContext,
    /// The terms decoded since [`Dec::begin`] (objects no earlier question decoded), and the most
    /// [`Dec::expr_within`] may decode: past it the question is left to Meta (a big input built
    /// afresh can cost as much to decode as Meta's answer).
    pub(crate) fresh: usize,
    fresh_limit: usize,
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
    /// The decoded metavariables (universe metavariables) by name: their ids in Meta.
    mvar_ids: FxHashMap<NameId, lean_types::lean::expr::MVarId>,
    lmvar_ids: FxHashMap<NameId, lean_types::lean::level::LevelMVarId>,
    /// Local contexts (by address): their free variables in order and lazy scope set.
    lctx_lists: FxHashMap<usize, (Obj, slean_meta_arena::Lctx)>,
    /// Memoized `PersistentArrayNode` subtrees of `LocalContext.decls` (by node address): turns
    /// sequential `do`-block `LocalContext` extensions from O(n) per statement into O(log_32 n).
    lctx_nodes: FxHashMap<usize, (Obj, std::rc::Rc<[u32]>)>,
    /// Memoized `LocalDecl` object address -> decoded fvar ordinal (avoids `fvar_ordinal`'s work on
    /// unchanged `tail` elements across `do`-block statements).
    decl_ordinals: FxHashMap<usize, (Obj, u32)>,
    /// The objects decoded, kept alive: the records above are by address.
    roots: Vec<Obj>,
    /// Universe parameters replaced while decoding (a definition's value at its levels).
    lsubst: Vec<(Name, LevelId)>,
    /// The question's metavariable context: a metavariable is decoded as itself; its
    /// declaration ([`MVarInfo`], [`slean_meta_arena::LMVarDecl`]) and its value, when assigned, are read by
    /// [`Dec::collect`] into [`Dec::eassigned`] ([`Dec::lassigned`]): Meta instantiates where
    /// it does, and so does the engine.
    mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    mvars: Vec<MVarInfo>,
    lmvars: Vec<slean_meta_arena::LMVarDecl>,
    eassigned: FxHashMap<ExprId, ExprId>,
    lassigned: FxHashMap<LevelId, LevelId>,
    /// The object each term was last met as: what an answer hands back for it. Two equal terms can be
    /// two objects, and Lean hands back the one its question holds, whose address `Sym` and `grind`
    /// compare. Only the outermost known object of a term is met again, not the ones inside it: for a term that was met as
    /// two ([`Dec::twice`]) the question's own is looked for (`arena_codec::Asked`).
    /// Local overlay ids (`LOCAL_BIT`) live in the dense `rev_local` vec to avoid per-node hashing.
    rev: FxHashMap<ExprId, Obj>,
    rev_local: Vec<Option<Obj>>,
    /// The terms that were met as more than one object.
    twice: IdSet,
    /// What the question is about.
    asked: RefCell<arena_codec::Asked>,
    /// The terms [`Dec::collect`] visited for the question ([`Seen`]).
    seen: Seen,
    /// The question's free variables whose declarations' metavariables [`Dec::collect`]
    /// registered: the only ones the engine may read the declaration of
    /// ([`MetaCtx::foreign_local_decl`]).
    pub(crate) collected_fvars: CollectedFVars,
    /// The question's delayed-assigned metavariables.
    delayed: FxHashSet<ExprId>,
    /// Decoded delayed metavariable assignments (`dAssignment`).
    pub(super) delayed_assigns: FxHashMap<ExprId, slean_meta_arena::DelayedAssign>,
    /// The universe levels [`Dec::collect_level`] visited for the question.
    seen_levels: Seen<LevelId>,
    /// [`Dec::collect_level`]'s stack, kept for the next call.
    level_stack: Vec<LevelId>,
    collect_stack: Vec<ExprId>,
    /// What each free variable's declaration reaches, transitively through the declarations of
    /// the variables it names: its metavariables and universe-metavariable levels, by the
    /// variable's ordinal ([`Dec::fvar_closure`]). Kept across questions and local contexts:
    /// one is checked against the declarations it was computed from, at most once a question
    /// (a `do` block's every `let` makes a new local context whose earlier declarations are the
    /// same objects).
    fvar_closures: Vec<Option<std::rc::Rc<FVarClosure>>>,
    /// The local context ([`Dec::lctx_epoch`]) under which each closure was last computed or
    /// checked: the same context object has the same declarations.
    closure_checked: Vec<u32>,
    /// The number of the local context the declarations are read in: a new one whenever a
    /// question's is another object than the one before, or the engine works in another
    /// ([`Dec::enter`]).
    lctx_epoch: u32,
    /// The last number given to `lctx_epoch`.
    last_lctx_epoch: u32,
    /// How often a variable's declaration was read from another object than the one before.
    ///
    /// Also how many times those counters began again, whose numbers don't say then what they said.
    decl_changes: u64,
    /// The closures computed so far ([`FVarClosure::version`]).
    closure_versions: u64,
    /// Universe metavariables' depths and values read from the question's metavariable context,
    /// by name, for the `lDecls` and `lAssignment` map objects they were read from: the same
    /// maps answer the same.
    ldepths: (Option<Obj>, FxHashMap<NameId, Option<Natural>>),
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
    decoded_mvar_decls: FxHashMap<usize, (Obj, ExprId, NameId, u8, Natural, Natural)>,
    /// Skip eager `fvar_closure` inside [`Dec::collect`] (`MetaCtx::foreign_local_decl` decodes
    /// demanded free variables lazily on demand).
    pub(super) lazy_fvars: bool,
    /// Cached `unificationHintExtension` tree keyed by `env.base()` object pointer (`ptr_eq`).
    hints_cache: Option<(
        Obj,
        lean_types::lean::meta::discr_tree::types::DiscrTree<Name>,
    )>,
    /// 1-entry fast path for consecutive `lctx_list` lookups on the exact same `LocalContext`.
    last_lctx_list: Option<(Obj, slean_meta_arena::Lctx)>,
    /// 1-entry fast path for `NameGen.prefix` (`ngen.name_prefix()`) across consecutive questions.
    last_ngen_prefix: Option<(Obj, NameId)>,
    /// The metadata map objects numbered by [`Dec::kv_slot`], by address and in slot order.
    kv_slots: FxHashMap<usize, u64>,
    kv_objs: Vec<Obj>,
}

impl Dec {
    /// About the bytes of its records that grow with the terms it decoded and the engine made.
    fn bytes(&self) -> usize {
        self.names.capacity() * 25
            + self.levels.capacity() * 25
            + self.exprs.capacity() * 17
            + self.roots.capacity() * 8
            + self.rev.capacity() * 17
            + self.rev_local.capacity() * 8
            + self.twice.bytes()
    }
}

/// What [`Dec`] found of a local context's declarations ([`Dec::enter`]): the numbers of
/// [`Dec::collected_fvars`] and [`Dec::lctx_epoch`], and [`Dec::decl_changes`] then.
#[derive(Clone, Copy)]
struct LctxMarks {
    collected: u32,
    checked: u32,
    changes: u64,
}

/// O(1) generation-stamped set of foreign free-variable ordinals collected for one question.
#[derive(Default)]
pub(crate) struct CollectedFVars {
    epoch: u32,
    /// The last number given to `epoch`, which goes back with [`Dec::enter`].
    last: u32,
    marks: Vec<u32>,
    /// Per question, whether a declared variable is a `let`: `epoch << 1` with it.
    decl_marks: Vec<u32>,
}

impl CollectedFVars {
    /// A number for the next question, and whether the numbers began again with it, every mark gone.
    #[inline]
    pub(crate) fn next_question(&mut self) -> bool {
        self.last += 1;
        // (a mark has one bit less for it)
        let again = self.last > u32::MAX >> 1;
        if again {
            self.marks.fill(0);
            self.decl_marks.fill(0);
            self.last = 1;
        }
        self.epoch = self.last;
        again
    }
    #[inline]
    pub(crate) fn contains(&self, k: u32) -> bool {
        self.marks.get(k as usize).copied() == Some(self.epoch)
    }
    #[inline]
    fn declared_as(&self, k: u32) -> Option<Declared> {
        let v = self.decl_marks.get(k as usize).copied().unwrap_or(0);
        (v >> 1 == self.epoch).then_some(if v & 1 == 0 {
            Declared::Other
        } else {
            Declared::Let
        })
    }
    #[inline]
    fn set_declared_as(&mut self, k: u32, d: Declared) {
        let i = k as usize;
        if self.decl_marks.len() <= i {
            self.decl_marks.resize(i + 1, 0);
        }
        self.decl_marks[i] = (self.epoch << 1) | u32::from(d == Declared::Let);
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

/// Some terms, for as long as the arena lasts: the overlay's as bits, the store's in a set.
#[derive(Default)]
struct IdSet {
    local: Vec<u64>,
    store: FxHashSet<ExprId>,
}

impl IdSet {
    fn insert(&mut self, e: ExprId) {
        if !e.is_local() {
            self.store.insert(e);
            return;
        }
        let i = e.index();
        if i / 64 >= self.local.len() {
            self.local.resize(i / 64 + 1, 0);
        }
        self.local[i / 64] |= 1 << (i % 64);
    }

    #[inline]
    fn contains(&self, e: ExprId) -> bool {
        if !e.is_local() {
            return self.store.contains(&e);
        }
        let i = e.index();
        (self.local.get(i / 64)).is_some_and(|bits| bits & (1 << (i % 64)) != 0)
    }

    fn bytes(&self) -> usize {
        self.local.capacity() * 8 + self.store.capacity() * 5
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
    decl: lean_types::lean::metavar_context::MetavarDecl,
    id: lean_types::lean::expr::MVarId,
    /// `MetavarKind` (0 natural, 1 synthetic, 2 syntheticOpaque), `depth`, `numScopeArgs`,
    /// `isInstanceTyped`.
    kind: u8,
    depth: Natural,
    num_scope_args: Natural,
    instance_typed: bool,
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
    fn new_sealed(
        lctx: lean_types::lean::local_context::LocalContext,
        _seal: dec_seal::PersistOnly,
    ) -> Self {
        Dec {
            lctx,
            fresh: 0,
            fresh_limit: usize::MAX,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            fvars: FxHashMap::default(),
            fvar_names: FxHashMap::default(),
            fvar_objs: Vec::new(),
            fvar_decls: Vec::new(),
            fvar_decl_objs: Vec::new(),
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
            twice: IdSet::default(),
            asked: Default::default(),
            seen: Seen::default(),
            collected_fvars: CollectedFVars::default(),
            delayed: FxHashSet::default(),
            delayed_assigns: FxHashMap::default(),
            seen_levels: Seen::default(),
            level_stack: Vec::new(),
            collect_stack: Vec::new(),
            fvar_closures: Vec::new(),
            closure_checked: Vec::new(),
            lctx_epoch: 1,
            last_lctx_epoch: 1,
            decl_changes: 0,
            closure_versions: 0,
            ldepths: (None, FxHashMap::default()),
            lvalues: (None, FxHashMap::default()),
            d_assign_empty: (None, true),
            e_assign_empty: (None, true),
            l_assign_empty: (None, true),
            inst_typed_empty: (None, true),
            decoded_mvar_decls: FxHashMap::default(),
            lazy_fvars: false,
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
    ) -> ExprId {
        let saved_exprs = std::mem::take(&mut self.exprs);
        let saved_levels = std::mem::take(&mut self.levels);
        let saved_lsubst = std::mem::replace(&mut self.lsubst, lsubst);
        let res = self.expr(st, root);
        self.lsubst = saved_lsubst;
        self.levels = saved_levels;
        self.exprs = saved_exprs;
        res
    }

    fn next_lctx_epoch(&mut self) {
        self.last_lctx_epoch = self.last_lctx_epoch.wrapping_add(1);
        if self.last_lctx_epoch == 0 {
            self.closure_checked.fill(0);
            self.last_lctx_epoch = 1;
            self.decl_changes += 1;
        }
        self.lctx_epoch = self.last_lctx_epoch;
    }

    /// None of the variables' declarations is collected any more.
    fn collect_anew(&mut self) {
        if self.collected_fvars.next_question() {
            self.decl_changes += 1;
        }
    }

    /// What was found of the declarations of the local context they are read in, to come back to.
    fn marks(&self) -> LctxMarks {
        LctxMarks {
            collected: self.collected_fvars.epoch,
            checked: self.lctx_epoch,
            changes: self.decl_changes,
        }
    }

    /// Reads the declarations in `lctx` from here. What an earlier time there found (`marks`) holds
    /// unless a declaration was read from another object since: one a variable is kept.
    fn enter(
        &mut self,
        lctx: lean_types::lean::local_context::LocalContext,
        marks: Option<LctxMarks>,
    ) {
        self.lctx = lctx;
        match marks {
            Some(m) if m.changes == self.decl_changes => {
                self.collected_fvars.epoch = m.collected;
                self.lctx_epoch = m.checked;
            }
            _ => {
                self.collect_anew();
                self.next_lctx_epoch();
            }
        }
    }

    /// A new question: its local context and metavariable context.
    fn begin(
        &mut self,
        lctx: lean_types::lean::local_context::LocalContext,
        mctx: Option<lean_types::lean::metavar_context::MetavarContext>,
    ) {
        self.fresh = 0;
        self.asked.get_mut().next_question();
        if !lctx.as_obj().ptr_eq(self.lctx.as_obj()) {
            self.next_lctx_epoch();
        }
        self.lctx = lctx;
        self.read_mctx(mctx);
        self.mvars.clear();
        self.lmvars.clear();
        self.eassigned.clear();
        self.lassigned.clear();
        self.seen.next_question();
        self.seen_levels.next_question();
        self.collect_anew();
        self.delayed.clear();
        self.delayed_assigns.clear();
    }

    /// `mctx` is the metavariable context to read from here on.
    fn read_mctx(&mut self, mctx: Option<lean_types::lean::metavar_context::MetavarContext>) {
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
    }

    /// `f`, which leaves the free variables that it meets to be read once the engine asks for their declarations
    /// ([`MetaCtx::foreign_local_decl`]).
    fn on_demand<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.lazy_fvars, true);
        let r = f(self);
        self.lazy_fvars = before;
        r
    }

    /// Registers for the question what the decoded terms `roots` mention, reading the question's
    /// contexts: each metavariable's declaration and value, each universe metavariable's depth
    /// and value, each free variable's declaration (decoded once).
    fn collect(&mut self, st: &mut Local<'_>, roots: &[ExprId]) {
        let mut stack = std::mem::take(&mut self.collect_stack);
        stack.clear();
        stack.extend_from_slice(roots);
        while let Some(e) = stack.pop() {
            let n = st.expr(e);
            if !(n.has_mvar() || n.has_fvar()) || !self.seen.insert(e) {
                continue;
            }
            match st.expr_view(e) {
                TExprView::MVar(n) => self.register_mvar(st, e, n, &mut stack),
                TExprView::FVar(FVarId(k)) if k & FOREIGN_FVAR != 0 => {
                    if self.lazy_fvars {
                        continue;
                    }
                    let j = k & !FOREIGN_FVAR;
                    if self.collected_fvars.contains(j) {
                        continue;
                    }
                    self.ensure_fvar_closure(st, j as usize);
                    let Some(c) = self.fvar_closures.get(j as usize).and_then(|o| o.as_ref())
                    else {
                        self.collected_fvars.insert_slice(&[j]);
                        continue;
                    };
                    stack.extend(c.mvars.iter().copied());
                    self.collected_fvars.insert_slice(&c.fvars);
                    if !c.levels.is_empty() {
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
    }

    /// Decodes and registers ONLY demanded foreign free variable `j` itself (no recursive
    /// `fvar_closure`): child free variables mentioned in `d.ty`/`d.value` stay lazy until
    /// `MetaCtx::foreign_local_decl` is called on them.
    fn collect_one_fvar(&mut self, st: &mut Local<'_>, j: u32) {
        if self.collected_fvars.contains(j) {
            return;
        }
        let d = self.fvar_decl(st, j as usize);
        self.collected_fvars.insert_slice(&[j]);
        let Some(d) = d else {
            return;
        };
        for e in [d.value, Some(d.ty)].into_iter().flatten() {
            if st.expr(e).has_mvar() {
                self.collect(st, &[e]);
            }
        }
    }

    /// Ensures `self.fvar_closures[k]` is computed and valid for `self.lctx_epoch`, returning its
    /// version with zero `Rc::clone` on cache hits and O(1) `PersistentArray::get` validation.
    fn ensure_fvar_closure(&mut self, st: &mut Local<'_>, k: usize) -> u64 {
        let question = self.lctx_epoch;
        if let Some(Some(c)) = self.fvar_closures.get(k) {
            let expected_decl = c.decl;
            let cached_decl_matches = self
                .fvar_decl_objs
                .get(k)
                .and_then(|o| o.as_ref())
                .is_some_and(|o| o.addr() == expected_decl);
            if cached_decl_matches && self.closure_checked[k] == question {
                return c.version;
            }
            let decl_index = c.decl_index;
            let version = c.version;
            if cached_decl_matches && self.decl_addr_matches(k, expected_decl, decl_index) {
                let n_children = c.children.len();
                if n_children == 0 {
                    self.closure_checked[k] = question;
                    return version;
                }
                let c = c.clone();
                if c.children
                    .iter()
                    .all(|&(j, v)| self.ensure_fvar_closure(st, j as usize) == v)
                {
                    self.closure_checked[k] = question;
                    return version;
                }
            }
        }
        self.fvar_closure(st, k).version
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
    fn fvar_closure(&mut self, st: &mut Local<'_>, k: usize) -> std::rc::Rc<FVarClosure> {
        let question = self.lctx_epoch;
        if let Some(Some(c)) = self.fvar_closures.get(k) {
            let cached_decl_matches = self
                .fvar_decl_objs
                .get(k)
                .and_then(|o| o.as_ref())
                .is_some_and(|o| o.addr() == c.decl);
            if cached_decl_matches && self.closure_checked[k] == question {
                return c.clone();
            }
            let c = c.clone();
            if cached_decl_matches
                && self.decl_addr_matches(k, c.decl, c.decl_index)
                && c.children
                    .iter()
                    .all(|&(j, v)| self.ensure_fvar_closure(st, j as usize) == v)
            {
                self.closure_checked[k] = question;
                return c;
            }
        }
        let Some(d) = self.fvar_decl(st, k) else {
            // A variable no context of the question declares, as one `clear` took away.
            return std::rc::Rc::new(FVarClosure {
                decl: 0,
                decl_index: None,
                version: 0,
                mvars: Vec::new(),
                levels: Vec::new(),
                fvars: vec![k as u32],
                children: Vec::new(),
            });
        };
        let decl_obj = self.fvar_decl_objs[k].as_ref().expect("its declaration's");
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
            return c;
        }
        let mut mvars = Vec::new();
        let mut levels = Vec::new();
        let mut fvars = vec![k as u32];
        let mut children = Vec::new();
        let roots: Vec<ExprId> = std::iter::once(d.ty).chain(d.value).collect();
        let mut walk: Walk = Walk::over(&roots);
        while let Some(e) = walk.next(&*st, |_, n| n.has_mvar() || n.has_fvar()) {
            match st.expr_view(e) {
                TExprView::MVar(_) => mvars.push(e),
                TExprView::FVar(FVarId(k2)) if k2 & FOREIGN_FVAR != 0 => {
                    let j = k2 & !FOREIGN_FVAR;
                    let c = self.fvar_closure(st, j as usize);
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
                _ => {}
            }
        }
        // (each once; what is asked is whether one of them is assigned)
        // order: the numbers themselves, each once
        mvars.sort_unstable_by_key(|m| m.any_order());
        mvars.dedup();
        // order: the numbers themselves, each once
        levels.sort_unstable_by_key(|l| l.any_order());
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
        c
    }

    /// The address of the declaration object [`Dec::fvar_decl`] reads for free variable `k`
    /// now.
    fn decl_addr(&self, k: usize) -> Option<usize> {
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(self.fvar_objs.get(k)?);
        let d = self.lctx.fvar_id_to_decl().find(id)?;
        Some(d.as_obj().addr())
    }

    /// The metavariable `e` (named `n`): its declaration and value in the question's context.
    /// A delayed-assigned metavariable gets no declaration: the engine declines at it
    /// (`expandDelayedAssigned?`).
    fn register_mvar(&mut self, st: &mut Local<'_>, e: ExprId, n: NameId, stack: &mut Vec<ExprId>) {
        let (Some(mctx), Some(id)) = (self.mctx.clone(), self.mvar_ids.get(&n).cloned()) else {
            return;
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
                    return;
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
            return;
        };
        let info = self.mvar_info(st, e, id.clone(), d.clone(), &mctx);
        stack.push(info.ty);
        self.mvars.push(info);
        if !self.e_assign_empty.1
            && let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(&mctx, &id)
        {
            let vid = self.expr(st, v.as_obj());
            self.eassigned.insert(e, vid);
            stack.push(vid);
        }
    }

    /// The metavariable `term`, `id` in Lean, declared `d` in `mctx`: what its declaration says read
    /// once an object, and the free variables of its local context registered.
    fn mvar_info(
        &mut self,
        st: &mut Local<'_>,
        term: ExprId,
        id: lean_types::lean::expr::MVarId,
        d: lean_types::lean::metavar_context::MetavarDecl,
        mctx: &lean_types::lean::metavar_context::MetavarContext,
    ) -> MVarInfo {
        use lean_types::lean::metavar_context::{MetavarContextApi as _, MetavarDeclApi as _};
        let d_addr = d.as_obj().addr();
        let known = self.decoded_mvar_decls.get(&d_addr);
        let known = known
            .map(|(_, ty, un, kind, depth, nsa)| (*ty, *un, *kind, depth.clone(), nsa.clone()));
        if known.is_some() {
            self.asked.get_mut().read(d.r#type().as_obj());
        }
        let (ty, user_name, kind, depth, num_scope_args) = known.unwrap_or_else(|| {
            if !d.lctx().as_obj().ptr_eq(self.lctx.as_obj()) {
                let _ = self.lctx_list(st, d.lctx());
            }
            let ty = self.expr(st, d.r#type().as_obj());
            let un = self.name(st, d.user_name().as_obj());
            let kind = d.kind() as u8;
            let depth = Natural::from(d.depth());
            let nsa = Natural::from(d.num_scope_args());
            if self.decoded_mvar_decls.len() >= 4096 {
                self.decoded_mvar_decls.clear();
            }
            let kept = (d.as_obj().clone(), ty, un, kind, depth.clone(), nsa.clone());
            self.decoded_mvar_decls.insert(d_addr, kept);
            (ty, un, kind, depth, nsa)
        });
        let instance_typed = !self.inst_typed_empty.1 && mctx.instance_typed_m_vars().contains(&id);
        MVarInfo {
            term,
            ty,
            user_name,
            decl: d,
            id,
            kind,
            depth,
            num_scope_args,
            instance_typed,
        }
    }

    /// What the question's metavariable context has of the universe metavariable `n`: its depth, `None` where it isn't
    /// declared there, and its value. `None` for one that no term of the question's has.
    fn level_mvar_state(
        &mut self,
        st: &mut Local<'_>,
        n: NameId,
    ) -> Option<(Option<Natural>, Option<LevelId>)> {
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let (mctx, id) = (self.mctx.clone()?, self.lmvar_ids.get(&n)?.clone());
        let decls = mctx.l_decls().as_obj();
        if !self.ldepths.0.as_ref().is_some_and(|o| o.ptr_eq(decls)) {
            self.ldepths.0 = Some(decls.clone());
            self.ldepths.1.clear();
        }
        let depth = self.ldepths.1.entry(n).or_insert_with(|| {
            let depth = crate::data::vocab::metavar_context::find_level_depth_q(&mctx, &id);
            depth.get().map(Natural::from)
        });
        let depth = depth.clone();
        if self.l_assign_empty.1 {
            return Some((depth, None));
        }
        let values = mctx.l_assignment().as_obj();
        if !self.lvalues.0.as_ref().is_some_and(|o| o.ptr_eq(values)) {
            self.lvalues.0 = Some(values.clone());
            self.lvalues.1.clear();
        }
        if let Some(&value) = self.lvalues.1.get(&n) {
            return Some((depth, value));
        }
        let value = mctx.l_assignment().find(&id).cloned().map(|v| {
            self.roots.push(v.as_obj().clone());
            self.level(st, &v)
        });
        self.lvalues.1.insert(n, value);
        Some((depth, value))
    }

    /// The universe metavariables of `l`: their depths and values in the question's context.
    fn collect_level(&mut self, st: &mut Local<'_>, l: LevelId) {
        let mut stack = std::mem::take(&mut self.level_stack);
        stack.clear();
        stack.push(l);
        while let Some(l) = stack.pop() {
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
                    let Some((depth, value)) = self.level_mvar_state(st, n) else {
                        continue;
                    };
                    let decl = slean_meta_arena::LMVarDecl { level: l, depth };
                    self.lmvars.push(decl);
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

    /// The number of the variable `d` declares, looked up once an object.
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

    /// The local context `lctx`, the question's own: its free variables numbered as decoded ones, using
    /// structural `PersistentArrayNode` sharing so sequential `do`-block extensions are O(log_32 n).
    fn lctx_list(
        &mut self,
        st: &mut Local<'_>,
        lctx: &lean_types::lean::local_context::LocalContext,
    ) -> slean_meta_arena::Lctx {
        if let Some((o, l)) = &self.last_lctx_list
            && o.ptr_eq(lctx.as_obj())
        {
            return l.clone();
        }
        if let Some((_, l)) = self.lctx_lists.get(&lctx.as_obj().addr()) {
            let l = l.clone();
            self.last_lctx_list = Some((lctx.as_obj().clone(), l.clone()));
            return l;
        }
        use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
        let ds = lctx.decls();
        let root_ords = self.lctx_node_ordinals(st, ds.root());
        let tail = ds.tail();
        let codes: std::rc::Rc<[u32]> = if tail.is_empty() {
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
        let l = slean_meta_arena::Lctx::new(codes, slean_meta_arena::Home::QUESTION);
        if self.lctx_lists.len() >= 2048 {
            self.lctx_lists.clear();
        }
        self.lctx_lists
            .insert(lctx.as_obj().addr(), (lctx.as_obj().clone(), l.clone()));
        self.last_lctx_list = Some((lctx.as_obj().clone(), l.clone()));
        l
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
        store_name(st, <Name as Value>::cast_ref(n), &mut self.names)
    }

    /// `o` is Lean's object for the term `id`, which has none of the engine's own variables.
    #[inline]
    pub(super) fn record_rev(&mut self, id: ExprId, o: &Obj) {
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
            let slot = &mut self.rev_local[idx];
            if !slot.as_ref().is_some_and(|p| p.ptr_eq(o)) {
                let before = slot.replace(o.clone());
                self.is_another(id, before);
            }
        } else {
            let before = self.rev.insert(id, o.clone());
            self.is_another(id, before.filter(|p| !p.ptr_eq(o)));
        }
    }

    /// The term `id` was the object `before` until now, and is another one.
    fn is_another(&mut self, id: ExprId, before: Option<Obj>) {
        if let Some(before) = before {
            self.twice.insert(id);
            self.asked.get_mut().is_last_no_more(id, &before);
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
                let kept = DataValue::Kept(slean_term::Keeper::Question, self.kv_slot(data_0));
                KVMap(vec![(NameId::ANONYMOUS, kept)])
            }
        };
        st.intern_mdata(kv)
    }

    /// The object term `e` was last met as, if the decoder met it.
    #[inline]
    pub(crate) fn original(&self, e: ExprId) -> Option<&Expr> {
        let raw = e.raw();
        let o = if raw & slean_term::LOCAL_BIT != 0 {
            let local = (raw & !slean_term::LOCAL_BIT) as usize;
            self.rev_local.get(local).and_then(|o| o.as_ref())
        } else {
            self.rev.get(&e)
        };
        o.map(<Expr as Value>::cast_ref)
    }

    /// The number of the metadata map object `kv` (`DataValue::Kept`), the object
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
                let k = Vars::Foreign.nth(self.fvar_objs.len()).0 & !FOREIGN_FVAR;
                self.fvar_objs.push(fv.clone());
                self.fvar_names.insert(n, k);
                k
            }
        };
        self.fvars.insert(fv.addr(), k);
        k
    }

    /// The declaration of free variable `k` in the local context they are read in: decoded when it is
    /// another object than the one decoded before (`None` when the context lacks the variable).
    fn fvar_decl(&mut self, st: &mut Local<'_>, k: usize) -> Option<LocalDecl> {
        let fv = self.fvar_objs.get(k)?.clone();
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(&fv);
        let d = self.lctx.fvar_id_to_decl().find(id).cloned()?;
        if self.fvar_decls.len() <= k {
            self.fvar_decls.resize(k + 1, None);
        }
        if self.fvar_decl_objs.len() <= k {
            self.fvar_decl_objs.resize(k + 1, None);
        }
        if let (Some(old), Some(o)) = (self.fvar_decls[k], &self.fvar_decl_objs[k])
            && o.ptr_eq(d.as_obj())
        {
            self.asked.get_mut().read_decl(&d);
            return Some(old);
        }
        self.decl_changes += u64::from(self.fvar_decls[k].is_some());
        // Kept: its user name is recorded by address.
        self.roots.push(d.as_obj().clone());
        let decl = self.decode_local_decl(st, &d);
        self.fvar_decls[k] = Some(decl);
        self.fvar_decl_objs[k] = Some(d.as_obj().clone());
        if k < self.fvar_closures.len() {
            self.fvar_closures[k] = None;
            self.closure_checked[k] = 0;
        }
        Some(decl)
    }

    /// The declaration `d` as the engine's.
    fn decode_local_decl(
        &mut self,
        st: &mut Local<'_>,
        d: &lean_types::lean::local_context::LocalDecl,
    ) -> LocalDecl {
        match d.view() {
            LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                ..
            } => LocalDecl {
                name: self.name(st, user_name.as_obj()),
                ty: self.expr(st, r#type.as_obj()),
                value: None,
                bi: slean_leanobj::form::binder_info(bi),
            },
            // A `have` has a value nothing in Meta sees (`LocalDecl.value?`, `whnfEasyCases`): it is
            // a variable without one, as the engine's own are ([`slean_meta_arena::synth::with_let_decl`]).
            LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                nondep,
                ..
            } => LocalDecl {
                name: self.name(st, user_name.as_obj()),
                ty: self.expr(st, r#type.as_obj()),
                value: match nondep {
                    true => None,
                    false => Some(self.expr(st, value.as_obj())),
                },
                bi: TBinderInfo::Default,
            },
        }
    }
}

#[path = "arena_codec.rs"]
mod arena_codec;
use arena_codec::{decode_with, encode, encode_level, encode_made_of, encode_trace_expr};

#[path = "synth_shadow.rs"]
pub(crate) mod synth_shadow;

#[path = "traced.rs"]
pub(crate) mod traced;

#[path = "meta_tiers.rs"]
pub(crate) mod meta_tiers;

#[path = "def_eq_answers.rs"]
mod def_eq_answers;

#[path = "simp_native.rs"]
pub(crate) mod simp_native;

/// `getUnfoldableConst? c` or `getConstInfo c` for a constant the environment's current view lacks:
/// Lean's `Unknown constant`.
fn unknown_constant<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    c: NameId,
) -> slean_meta_arena::R<T> {
    let failure = slean_meta_arena::Throw::UnknownConstant(c);
    slean_meta_arena::error::throw(chk, failure)
}

/// The compiled entries of Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean` that answer natively.
pub mod exports {
    use super::*;
    use crate::meta::imports::MetaResult;

    /// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`, spec 027 FR20).
    #[lean_obj::lean_export("Lean.Meta.isExprDefEqAuxImpl", symbol = "lean_is_expr_def_eq", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_def_eq_native(m, super::DefEq::Aux, t, s)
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
