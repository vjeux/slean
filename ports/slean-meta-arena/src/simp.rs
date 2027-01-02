//! Port of `src/Lean/Meta/Tactic/Simp/{Main,Rewrite,Types}.lean` (Lean v4.36.0, Copyright Microsoft Corporation,
//! Apache 2.0) on slean-term's arena: Step 4a's native `simp` (spec 027 FR27).
//!
//! The engine runs one `Simp.main` call on the question's terms: the simplification loop
//! (`simpLoop`: the cache, `maxSteps`, `pre`, `reduceStep`, `simpStep`, `post`), the default
//! congruence (`congrDefault`: `simpAppUsingCongr`), rewriting with the context's simp theorems
//! (`rewrite?`: `getMatchWithExtra` on Lean's discrimination trees, each candidate's telescope of
//! fresh metavariables, `isDefEq` with its left-hand side, `synthesizeArgs`) and the proofs Lean
//! builds (`mkEqTrans`, `mkCongrArg`, `mkCongrFun`, `mkCongr`, `congrArg`/`congrFun`/`congr`
//! prefixes). What it does not model it declines (the Obj engine then runs the whole call):
//! non-default methods, simprocs whose index matches, `@[congr]` theorems, automatically
//! generated congruence theorems, binders, `let`, projections, matchers, dischargers, `decide`,
//! `arith` and `ground`.

use crate::Checker;
use crate::R;
use crate::ac_lt::{ReduceMode, ac_lt};
use crate::app_builder::{
    self, arrow_q, eq_q, mk_app_m, mk_congr, mk_congr_arg, mk_congr_fun, mk_eq, mk_eq_nd_rec,
    mk_eq_refl, mk_eq_trans, mk_iff_of_eq, mk_of_eq_true,
};
use crate::congr_theorems::{CongrArgKind, CongrTheorem, congr_simp_kinds, mk_congr_simp_core};
use crate::mk_binding::{Binding, Var, mk_binding, mk_forall_fvars, mk_lambda_fvars};
use crate::rewrite::has_binder_name_hint;
use crate::synth::SynthHost;
use crate::terms::{is_app_of, is_app_of_arity, is_raw_nat_lit, mk_const, name};
use crate::trace::{self, Class, Piece};
use crate::typing::{get_level, is_proof};
use crate::{ArenaCtx, Config, Transparency, decline, inst};
use slean_base::hash::table::FxHashMap;
use slean_base::name;
use slean_base::names::NameLit;
use slean_base::number::Cut;
use slean_kernel::walk::{self, Walk};
use slean_term::{ExprId, ExprView, LevelId, NameId, Natural, Terms as _, TermsMut as _};

/// `Simp.Config`'s fields (`src/Init/MetaTypes.lean`).
#[derive(Clone, Debug)]
pub struct SimpConfig {
    /// `maxSteps`
    pub max_steps: Natural,
    /// `Simp.Context.maxDischargeDepth`: the configuration's in 32 bits (`UInt32.ofNatClamp`).
    pub max_discharge_depth: u32,
    /// `contextual`
    pub contextual: bool,
    /// `memoize`
    pub memoize: bool,
    /// `singlePass`
    pub single_pass: bool,
    /// `zeta`
    pub zeta: bool,
    /// `beta`
    pub beta: bool,
    /// `eta`
    pub eta: bool,
    /// `iota`
    pub iota: bool,
    /// `proj`
    pub proj: bool,
    /// `decide`
    pub decide: bool,
    /// `arith`
    pub arith: bool,
    /// `autoUnfold`
    pub auto_unfold: bool,
    /// `dsimp`
    pub dsimp: bool,
    /// `ground`
    pub ground: bool,
    /// `unfoldPartialApp`
    pub unfold_partial_app: bool,
    /// `zetaDelta`
    pub zeta_delta: bool,
    /// `index`
    pub index: bool,
    /// `implicitDefEqProofs`
    pub implicit_def_eq_proofs: bool,
    /// `zetaUnused`
    pub zeta_unused: bool,
    /// `zetaHave`
    pub zeta_have: bool,
    /// `letToHave`
    pub let_to_have: bool,
    /// `congrConsts`
    pub congr_consts: bool,
    /// `instances`
    pub instances: bool,
    /// `warnExponents`
    pub warn_exponents: bool,
}

/// A simp theorem the host gives (`SimpTheorem`), by its handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ThmRef(pub u32);

/// An `Origin`, by the host's handle (erased sets and `usedTheorems` are keyed by it), or with
/// [`LOCAL_ORIGIN`] set the engine's: a local hypothesis `simp +contextual` added (`.fvar x`,
/// [`Simp::local_origin_name`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OriginRef(pub u32);

/// The bit of an [`OriginRef`] the engine made: a local hypothesis's `.fvar` origin.
pub const LOCAL_ORIGIN: u32 = 1 << 31;

/// The theorem whose arguments `synthesizeArgs` looks for (`thmId`).
#[derive(Clone, Copy)]
enum ThmId {
    /// A simp theorem.
    Simp(OriginRef),
    /// A congruence theorem, `.decl n`.
    Decl(NameId),
}

/// `ppOrigin id`
fn says_origin(s: &Simp, id: ThmId) -> Piece {
    match id {
        ThmId::Decl(n) => Piece::ConstName(n),
        ThmId::Simp(o) => match s.local_origin_fvar(o) {
            Some(x) => Piece::Term(x),
            None => Piece::Origin(o),
        },
    }
}

/// `ppSimpTheorem thm`: `name ++ m!":{s.priority}" ++ perm`
fn says_theorem(s: &Simp, thm: &SimpThm) -> Piece {
    let priority = vec![Piece::Text(":"), Piece::Priority(thm.priority.clone())];
    Piece::Several(vec![
        says_origin(s, ThmId::Simp(thm.origin)),
        Piece::Several(priority),
        Piece::Interpolated(if thm.perm { ":perm" } else { "" }),
    ])
}

/// `mkCongrSimpForConst? n`'s theorem ([`SimpHost::simp_congr_simp_const`]).
pub struct CongrConst {
    /// `n.congr_simp`.
    pub thm: NameId,
    /// Its recorded argument kinds (`congrKindsExt`; none recorded, none).
    pub kinds: Vec<CongrArgKind>,
}

/// A Lean exception the engine throws where Lean's simp throws it ([`SimpHost::simp_throw`]).
#[derive(Clone, Copy, Debug)]
pub enum SimpThrow {
    /// `withIncRecDepth`'s `maxRecDepth` (a runtime exception).
    MaxRecDepth,
    /// ``throwError "`simp` failed: maximum number of steps exceeded"``
    MaxSteps,
    /// `checkSystem place`'s `throwMaxHeartbeat` (a runtime exception): the elaboration's
    /// `maxHeartbeats` reached at `place` (`simp`, `Lean.Meta.acLt`).
    MaxHeartbeats(&'static str),
}

/// `discharge?'`'s outcome (`DischargeResult`), which its trace node's message prints.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DischargeOutcome {
    Proved,
    NotProved,
    MaxDepth,
    FailedAssign,
}

/// (Whatever comes of it, Lean's node has the mark of a success.)
impl trace::Answered for DischargeOutcome {
    fn outcome(&self) -> trace::Outcome {
        trace::Outcome::Success
    }
}

/// A candidate of a discrimination tree: the host's theorem, or a local hypothesis's theorem the
/// engine added (its index among [`Simp`]'s).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimpCand {
    /// The host's theorem.
    Thm(ThmRef),
    /// The engine's local hypothesis theorem.
    Local(u32),
}

/// What the engine reads of a `SimpTheorem`.
#[derive(Clone, Debug)]
pub struct SimpThm {
    /// The theorem (its `proof` decoded when it is tried: [`SimpHost::simp_thm_proof`]).
    pub thm: ThmRef,
    /// `levelParams`
    pub level_params: Vec<NameId>,
    /// `priority`
    pub priority: crate::Priority,
    /// `perm`
    pub perm: bool,
    /// `rfl`
    pub rfl: bool,
    /// `backwardRfl` (v4.36's `[backward_defeq]` theorems)
    pub backward_rfl: bool,
    /// `origin`
    pub origin: OriginRef,
    /// The `proof` of a theorem made outside the context's sets (a local hypothesis's, a
    /// matcher's equation theorem): `thm` is then not the host's handle.
    pub proof: Option<ExprId>,
}

mod contextual;
mod have_telescope;
pub mod simproc;

/// Lean's side of a `simp` call: the context's simp theorems, unfolding sets, congruence
/// theorems and simprocs, the state's records.
pub trait SimpHost: SynthHost + crate::simp_arith::ArithHost {
    /// The number of `SimpTheorems` in the context's array (`ctx.simpTheorems`). Where it has none, the
    /// host still gives an empty one at 0, for the hypotheses a call adds ([`theorem_sets`]).
    fn simp_tree_count(chk: &mut Checker<'_, Self>) -> usize;

    /// `getMatchWithExtra` on tree `i`'s `post` (or `pre`) discrimination tree, at the simp index configuration: each
    /// candidate and its number of extra arguments, in Lean's order.
    fn simp_candidates(
        chk: &mut Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
    ) -> R<Vec<(SimpCand, u32)>>;

    /// `getMatchLiberal` on tree `i`'s `post` (or `pre`) discrimination tree (`index := false`), at the simp index
    /// configuration: the candidates, in Lean's order, and the number of `e`'s arguments.
    fn simp_candidates_liberal(
        chk: &mut Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
    ) -> R<(Vec<SimpCand>, u32)>;

    /// `SimpTheorems.addSimpTheorem`: the theorem of a hypothesis that `simp +contextual` adds, in the first set's `post`
    /// tree. It is the candidate [`SimpCand::Local`] with the number of those before it. Code of Lean's that runs under it
    /// has it in its `Simp.Context.simpTheorems`.
    fn simp_add_hyp(chk: &mut Checker<'_, Self>, hyp: Hyp);
    /// Only the first `n` that were added are left.
    fn simp_keep_hyps(chk: &mut Checker<'_, Self>, n: usize);

    /// `recordTheoremWithBadKeys thm` of the host's theorem `t`, under `diagnostics`.
    fn simp_record_bad_keys(chk: &mut Checker<'_, Self>, t: ThmRef);

    /// A candidate's data.
    fn simp_thm(chk: &mut Checker<'_, Self>, t: ThmRef) -> R<SimpThm>;
    /// The theorem's `proof`, decoded.
    fn simp_thm_proof(chk: &mut Checker<'_, Self>, t: ThmRef) -> R<ExprId>;
    /// Runs `f`, whose first `unfoldDefinition?` ignores the transparency
    /// (`unfoldDefinitionAny?`).
    fn with_ignore_transparency<T>(
        chk: &mut Checker<'_, Self>,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T;
    /// `backward.whnf.reducibleClassField`
    fn reducible_class_field(chk: &mut Checker<'_, Self>) -> bool;
    /// `withoutExporting f`: `f` sees what a `module` keeps to itself, also where others wouldn't.
    fn simp_without_exporting<T>(
        chk: &mut Checker<'_, Self>,
        f: impl FnOnce(&mut Checker<'_, Self>) -> R<T>,
    ) -> R<T>;
    /// `recordSimpTheorem (.decl n)`
    fn simp_record_decl(chk: &mut Checker<'_, Self>, n: NameId);
    /// `trySynthInstance ty` at the call's own local context: the instance, or none (a failure or
    /// a stuck search).
    fn simp_synth_instance(chk: &mut Checker<'_, Self>, ty: ExprId) -> R<Option<ExprId>>;
    /// What `Sym.synthInstanceMeta? ty` answers by its tables (Lean/Meta/Sym/SynthInstance.lean): core's instance of an operation or
    /// an algebraic structure of `Nat` or `Int`, or that there's none (`Prop` is no ring). Nothing where they don't have `ty`.
    fn simp_builtin_instance(chk: &mut Checker<'_, Self>, ty: ExprId) -> Option<Option<ExprId>>;
    /// `tactic.skipAssignedInstances`
    fn simp_skip_assigned_instances(chk: &mut Checker<'_, Self>) -> bool;
    /// `backward.defeqAttrib.useBackward`: `dsimp` rewrites with `[backward_defeq]` theorems too.
    fn simp_use_backward_defeq(chk: &mut Checker<'_, Self>) -> bool;
    /// `backward.dsimp.proofs`: `dsimp` goes into proofs.
    fn simp_dsimp_proofs(chk: &mut Checker<'_, Self>) -> bool;
    /// What `simp` made of a chain of `have`s and its proof: type checked under `debug.simp.check.have`.
    fn simp_check_have(chk: &mut Checker<'_, Self>, made: [ExprId; 2]) -> R<()>;
    /// `dsimp` passes over `thm`, which is no `rfl` theorem. Lean says so under `debug.tactic.simp.checkDefEqAttr` where
    /// it was one before the `[defeq]` attributes.
    fn simp_not_by_rfl(chk: &mut Checker<'_, Self>, thm: &SimpThm) -> R<()>;

    /// Whether tree `i`'s erased set holds `o`.
    fn simp_erased(chk: &mut Checker<'_, Self>, i: usize, o: OriginRef) -> bool;

    /// `ctx.isDeclToUnfold n`.
    fn simp_decl_to_unfold(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `thms.isLetDeclToUnfold x` (any tree's).
    fn simp_let_decl_to_unfold(chk: &mut Checker<'_, Self>, x: ExprId) -> bool;

    /// `(← getSimpCongrTheorems).get n`: the `@[congr]` theorems for `n`, in their order.
    fn simp_congr_theorems(chk: &mut Checker<'_, Self>, n: NameId) -> Vec<CongrThm>;

    /// `mkCongrSimpForConst? n`: `n.congr_simp`, made by its reserved name's action where the
    /// environment does not have it yet; `None` where that threw or did not make it
    /// (`mkCongrSimpCore?` answers).
    fn simp_congr_simp_const(chk: &mut Checker<'_, Self>, n: NameId) -> R<Option<CongrConst>>;

    /// The number of `Simprocs` in the context's array, none when the `simprocs` option is off.
    fn simproc_array_count(chk: &mut Checker<'_, Self>) -> usize;

    /// `getMatchWithExtra` on array element `j`'s `pre` (or `post`) discrimination tree (at the
    /// configuration the caller sets): each candidate, in Lean's order.
    fn simproc_candidates(
        chk: &mut Checker<'_, Self>,
        j: usize,
        pre: bool,
        e: ExprId,
    ) -> R<Vec<simproc::SimprocCand>>;

    /// `recordSimpTheorem (.decl declName post)`
    fn simp_record_simproc(chk: &mut Checker<'_, Self>, n: NameId, post: bool);

    /// `recordSimpTheorem o`
    fn simp_record(chk: &mut Checker<'_, Self>, o: OriginRef);

    /// `recordTriedSimpTheorem o`, under `diagnostics` ([`Simp::diag`]).
    fn simp_record_tried(chk: &mut Checker<'_, Self>, o: OriginRef);

    /// The Lean exception `what`, made and kept by the host, as [`crate::lean_exception`]'s error.
    fn simp_throw(chk: &mut Checker<'_, Self>, what: SimpThrow) -> Box<crate::Stop>;

    /// `simpGround e` (`ground := true`) run by Lean in the context `ctx`: its step (`seval`'s
    /// `simp`, the engine's again), its effects left in Lean's state. `None`: the term cannot be
    /// handed over (the call declines).
    fn simp_ground(chk: &mut Checker<'_, Self>, e: ExprId, ctx: CallCtx) -> R<Option<Step>>;

    /// `withDefault <| getEqnsFor? n`'s equation theorems, made where they are not yet, as
    /// `sevalGround` tries them (`.decl eqn`, the constant as its proof, `rfl` by `isRflTheorem`).
    fn simp_ground_eqns(chk: &mut Checker<'_, Self>, n: NameId) -> R<Option<Vec<SimpThm>>>;

    /// The number of `(← getConstInfo n).levelParams`, if there is an `n`: the whole constant's, for which a theorem's proof is waited for
    /// (spec 023 FR124: one that came to nothing has other universes than it stated).
    fn simp_universes_of_whole(chk: &mut Checker<'_, Self>, n: NameId) -> Option<usize>;

    /// `recordCongrTheorem n`, under `diagnostics` ([`Simp::diag`]).
    fn simp_record_congr(chk: &mut Checker<'_, Self>, n: NameId);

    /// `recordSimpTheorem (.fvar x)` for a `let` variable of the question's the call unfolds.
    fn simp_record_fvar(chk: &mut Checker<'_, Self>, x: ExprId);

    /// `(← Match.getEquationsFor n).eqnNames`, made where the splitter is not on this branch, each
    /// as `simpMatchCore` makes its theorem: `.decl eqn`, the constant as its proof,
    /// `rfl`/`backwardRfl` by `isRflTheorem`/`isBackwardRflTheorem`.
    fn simp_match_eqns(chk: &mut Checker<'_, Self>, n: NameId) -> R<Vec<SimpThm>>;

    /// The result that the cache of Lean's `Simp.State` has for `e` (`(← get).cache.find? e`), from the calls before this
    /// one that had that state, or from code of Lean's.
    fn simp_cached(chk: &mut Checker<'_, Self>, e: ExprId) -> Option<Res>;

    /// `withInDSimpWithCache f` on Lean's `Simp.State`: its `dsimpCache` is `f`'s to ask ([`SimpHost::dsimp_cached`]).
    fn with_dsimp_cache<T>(
        chk: &mut Checker<'_, Self>,
        f: impl FnOnce(&mut Checker<'_, Self>) -> R<T>,
    ) -> R<T>;

    /// The result that this `dsimpCache` has for `e`.
    fn dsimp_cached(chk: &mut Checker<'_, Self>, e: ExprId) -> Option<ExprId>;

    /// Files `found` in Lean's `Simp.State`, with `numSteps`, the theorems used since the last time and what `diagnostics` counted:
    /// code of Lean's finds there what the run has found and used before. For each of [`Found::before`] `withPreservedCache`
    /// begins there, too, and [`SimpHost::simp_preserved_end`] ends it.
    fn simp_tell(chk: &mut Checker<'_, Self>, s: &Simp, found: Found) -> R<()>;

    /// The `numSteps` of Lean's `Simp.State`.
    fn simp_steps(chk: &mut Checker<'_, Self>) -> Option<Natural>;

    /// The innermost `withPreservedCache` of Lean's `Simp.State` ends ([`SimpHost::simp_tell`]), where the run has added `added` since
    /// it told the last time.
    fn simp_preserved_end(chk: &mut Checker<'_, Self>, added: Found);

    /// The cache of Lean's `Simp.State`.
    type SavedCache;

    /// `withFreshCache`'s begin: that cache, with an empty one in its place.
    fn simp_cache_fresh(chk: &mut Checker<'_, Self>) -> Self::SavedCache;

    /// Its end.
    fn simp_cache_restore(chk: &mut Checker<'_, Self>, saved: Self::SavedCache);

    /// What [`SimpHost::simp_used_mark`] saves.
    type UsedMark;

    /// The state's `usedTheorems`: the engine's records and those Lean's code it ran made (a
    /// closure's, a nested call's), to be put back with [`SimpHost::simp_used_rollback`].
    fn simp_used_mark(chk: &mut Checker<'_, Self>) -> Self::UsedMark;

    /// `usedTheorems` as it was at `mark` (a discharger that failed records nothing, the code of
    /// Lean's it ran included: `discharge?'`'s `modify fun s => { s with usedTheorems }`).
    fn simp_used_rollback(chk: &mut Checker<'_, Self>, mark: Self::UsedMark);

    /// The `congrCache` entry that Lean's `Simp.State` has for `f`, as [`SimpHost::simp_cached`].
    fn simp_congr_cached(chk: &mut Checker<'_, Self>, f: ExprId) -> Option<Option<CongrTheorem>>;

    /// `smartUnfolding` and whether `n` has a `_sunfold` declaration.
    fn simp_smart_unfolding(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `isIrreducible n`: whether `n`'s reducibility status is `@[irreducible]`.
    fn simp_is_irreducible(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// The simproc `proc` run by Lean on `e` (`SimprocEntry.try` with its extra arguments removed) in the
    /// context `ctx`: its step, its effects left in Lean's state. `None`: the term or the step cannot be
    /// handed over (the call declines).
    fn simp_foreign_simproc(
        chk: &mut Checker<'_, Self>,
        proc: simproc::ProcRef,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Step>>;

    /// What `what` rewrites `e` to, with the proof: `Some(None)` where it does nothing, `None` where the term
    /// cannot be handed over.
    fn simp_ported(
        chk: &mut Checker<'_, Self>,
        what: simproc::Ported,
        e: ExprId,
    ) -> R<Option<Option<(ExprId, ExprId)>>>;

    /// `ctx.simpTheorems.isErased (.decl n)`: whether a theorem set of the call erases `n`.
    fn simp_decl_erased(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `hasSmartUnfoldingDecl env n`: whether `n` has a `_sunfold` declaration.
    fn simp_has_smart_unfolding_decl(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `withSimpMetaConfig <| reduceMatcher? e` run by Lean: `Some(Some(e'))` where it reduces
    /// (`.reduced e'`), `Some(None)` otherwise, `None` where it cannot be handed over (the call
    /// declines).
    fn simp_reduce_matcher(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<Option<ExprId>>>;

    /// `dischargeUsingAssumption? e`, then `dischargeEqnThmHypothesis? e` (Simp/Rewrite.lean), run
    /// by Lean on an equation theorem's hypothesis `e` in the context `ctx`: `Some(Some(proof))`,
    /// `Some(None)` where neither discharges it, `None` where it cannot be handed over (the call
    /// declines).
    fn simp_discharge_eqn_thm_hypothesis(
        chk: &mut Checker<'_, Self>,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Option<ExprId>>>;

    /// `Expr.resolveBinderNameHint e` (Lean/Meta/BinderNameHint.lean) run by Lean, whose fresh
    /// user names take its macro scopes: the term, its effects left in Lean's state. `None`: the
    /// term cannot be handed over (the call declines).
    fn simp_resolve_binder_name_hint(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<ExprId>>;

    /// `pre e` (`post e` when `post`) of methods that are not the default ones
    /// ([`Simp::custom_methods`]), run by Lean in the context `ctx`: its step, its effects left in
    /// Lean's state. `None`: the term or the step cannot be handed over (the call declines).
    fn simp_methods_step(
        chk: &mut Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Step>>;

    /// `dpre e` (`dpost e` when `post`) of such methods, likewise.
    fn simp_methods_dstep(
        chk: &mut Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<DStep>>;

    /// `discharge? e` of methods whose discharger is not `dischargeDefault?`
    /// ([`Simp::default_discharge`] off), likewise: the proof it found, if any.
    fn simp_methods_discharge(
        chk: &mut Checker<'_, Self>,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Option<ExprId>>>;

    /// `LocalDecl.isImplementationDetail` of the free variable `x`.
    fn is_implementation_detail_fvar(chk: &mut Checker<'_, Self>, x: ExprId) -> bool;
}

/// `Simp.Result`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Res {
    /// `expr`
    pub expr: ExprId,
    /// `proof?`
    pub proof: Option<ExprId>,
    /// `cache`
    pub cache: bool,
}

impl Res {
    pub(crate) fn of(e: ExprId) -> Res {
        Res {
            expr: e,
            proof: None,
            cache: true,
        }
    }
}

/// A theorem of a hypothesis that `simp +contextual` added ([`SimpHost::simp_add_hyp`]): `mkSimpTheoremCore`'s, without
/// what it is for every variable's.
pub struct Hyp {
    /// The hypothesis (`Origin.fvar`).
    pub x: ExprId,
    /// The theorem's `proof`.
    pub proof: ExprId,
    /// `perm`
    pub perm: bool,
    /// `keys`
    pub keys: Vec<crate::discr::ArenaKey>,
}

/// The `Simp.Context` a call into Lean sees where the engine has moved it: `parent?`
/// (`withParent`), `dischargeDepth` (`withIncDischargeDepth`) and `inDSimp` (`withInDSimp`), beside
/// the hypotheses' theorems, which the host has ([`SimpHost::simp_add_hyp`]).
#[derive(Clone, Debug)]
pub struct CallCtx {
    /// `parent?`
    pub parent: Option<ExprId>,
    /// `dischargeDepth`
    pub discharge_depth: u32,
    /// `inDSimp`
    pub in_dsimp: bool,
}

/// What a run has found that Lean's `Simp.State` doesn't have yet, each table's in the order in which it was found.
#[derive(Default)]
pub struct Found {
    /// `cache`
    pub cache: Vec<(ExprId, Res)>,
    /// How many of these there were when a discharger began that's running still, for each that Lean's `Simp.State` doesn't know
    /// of, the outermost first (`withPreservedCache`).
    pub before: Vec<usize>,
    /// `dsimpCache`
    pub dsimp: Vec<(ExprId, ExprId)>,
    /// `congrCache`
    pub congr: Vec<(ExprId, Option<std::rc::Rc<CongrTheorem>>)>,
}

impl Found {
    /// All terms in it.
    pub fn terms(&self) -> impl Iterator<Item = ExprId> {
        let cache = self
            .cache
            .iter()
            .flat_map(|(e, r)| [Some(*e), Some(r.expr), r.proof]);
        let dsimp = self.dsimp.iter().flat_map(|&(e, r)| [e, r]);
        let congr = self.congr.iter().flat_map(|(f, t)| {
            let t = t.as_ref();
            [Some(*f), t.map(|t| t.ty), t.map(|t| t.proof)]
        });
        cache.chain(congr).flatten().chain(dsimp)
    }

    /// Leaves the entries of whose terms `keep` says so.
    pub fn retain(&mut self, keep: impl Fn(&[ExprId]) -> bool) {
        self.cache
            .retain(|(e, r)| keep(&[*e, r.expr, r.proof.unwrap_or(*e)]));
        self.dsimp.retain(|&(e, r)| keep(&[e, r]));
        self.congr.retain(|(f, t)| {
            let terms = t.as_ref().map_or([*f; 3], |t| [*f, t.ty, t.proof]);
            keep(&terms)
        });
    }
}

/// `Simp.Step`: a pre or post step's answer (`.done` comes from simprocs and `simpUsingDecide`).
#[derive(Clone, Copy, Debug)]
pub enum Step {
    /// `.visit r`: `r`'s term simplified again.
    Visit(Res),
    /// `.done r`
    Done(Res),
    /// `.continue r?`: the next step on `r?`'s term.
    Continue(Option<Res>),
}

/// A `@[congr]` theorem (`SimpCongrTheorem`): its name and its hypotheses' positions among its
/// arguments.
#[derive(Clone, Debug)]
pub struct CongrThm {
    /// `theoremName`
    pub name: NameId,
    /// `hypothesesPos`
    pub hypotheses_pos: Vec<Cut>,
}

/// One `simp` call's state (`Simp.State`) and context.
pub struct Simp {
    /// The call's configuration.
    pub cfg: SimpConfig,
    /// `ctx.metaConfig` (`withSimpMetaConfig`).
    pub meta_cfg: Config,
    /// `ctx.indexConfig` (`withSimpIndexConfig`).
    pub index_cfg: Config,
    /// `Simp.State.cache`, `dsimpCache` and `congrCache` as far as Lean's `Simp.State` doesn't have them: what this run has found
    /// since code of Lean's ran last ([`Simp::tell`]). The rest is asked for there ([`SimpHost::simp_cached`]).
    cache: Cache,
    dsimp_cache: DsimpCache,
    /// With what was asked for since then, too, by the functions' keys ([`crate::eqv_key_of`]).
    congr_cache: FxHashMap<ExprId, Option<std::rc::Rc<CongrTheorem>>>,
    congr_new: Vec<(ExprId, Option<std::rc::Rc<CongrTheorem>>)>,
    /// `numSteps`
    pub num_steps: Natural,
    /// The caches the running `dsimp`s work on (`withInDSimpWithCache`), the innermost last.
    dsimp_work: Vec<DsimpCache>,
    /// The theorems of the local hypotheses `simp +contextual` added (`withNewLemmas`), in the order they were added; those
    /// of the binders the engine is under ([`SimpHost::simp_add_hyp`]).
    local_thms: Vec<SimpThm>,
    /// The index of each local origin's variable's name in Meta's generator (none for a variable
    /// that takes none), and the variable.
    local_origins: Vec<(Option<Natural>, ExprId)>,

    /// The methods' discharger is `dischargeDefault?` (another one is Lean's to run,
    /// [`SimpHost::simp_methods_discharge`]).
    pub default_discharge: bool,
    /// `Methods.wellBehavedDischarge`: without it, `withNewLemmas` starts a fresh cache.
    pub well_behaved_discharge: bool,
    /// The methods are not the default ones (`mkMethods`): their `pre`, `post`, `dpre` and
    /// `dpost` are Lean's to run ([`SimpHost::simp_methods_step`]).
    pub custom_methods: bool,
    /// `diagnostics`: the theorems tried and the congruence theorems tried are recorded
    /// (`recordTriedSimpTheorem`, `recordCongrTheorem`, [`SimpHost::simp_record_tried`]).
    pub diag: bool,
    /// The methods are `mkSEvalMethods`' (the ground evaluator `seval` runs): `pre` without
    /// `simpUsingDecide`, `post` ending with `sevalGround`, `dischargeGround`.
    pub seval: bool,
    /// `dischargeDepth`: the discharger calls this one is nested in (`withIncDischargeDepth`).
    discharge_depth: u32,
    /// `parent?`: the term whose arguments (`simpAppUsingCongr`) or body (`simpLambda`) are
    /// being simplified (`withParent`), which `simpArith` reads.
    parent: Option<ExprId>,
    /// `inDSimp` of the call's context (a call made where `withInDSimp` holds: Lean's simprocs
    /// then see `dsimp` mode throughout).
    in_dsimp_ctx: bool,
}

/// The terms that `simp` visited, each with its result.
#[derive(Default)]
struct Cache {
    /// By [`eqv_key`](crate::eqv_key_of) (an `SExprMap`: `BEq Expr` is `Expr.eqv`).
    results: FxHashMap<ExprId, Res>,
    /// In the order in which they were found.
    order: Vec<ExprId>,
    /// For each discharger that's running (`withPreservedCache`), the innermost last: how many entries there were when it began.
    /// `None` once it has begun on Lean's `Simp.State`, too, which has those then ([`Found::before`]).
    preserved: Vec<Option<usize>>,
}

impl Cache {
    fn insert<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId, r: Res) {
        if self.results.insert(crate::eqv_key_of(chk, e), r).is_none() {
            self.order.push(e);
        }
    }

    /// All entries, which go from here, and [`Found::before`].
    fn take<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> (Vec<(ExprId, Res)>, Vec<usize>) {
        let order = std::mem::take(&mut self.order).into_iter();
        let all = order.map(|e| {
            let r = self.results.remove(&crate::eqv_key_of(chk, e));
            (e, r.expect("an entry for each"))
        });
        let all = all.collect();
        let before = self.preserved.iter_mut().filter_map(Option::take);
        (all, before.collect())
    }

    /// `withPreservedCache`'s begin.
    fn preserve(&mut self) {
        self.preserved.push(Some(self.order.len()));
    }

    /// Its end: what was added goes, and is given back where it ends on Lean's `Simp.State`, too. (An entry is added once: it's
    /// looked for before a term is simplified.)
    fn restore<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> Option<Vec<(ExprId, Res)>> {
        let before = self.preserved.pop().expect("its begin");
        let added = self.order.split_off(before.unwrap_or(0)).into_iter();
        let added = added.map(|e| {
            let r = self.results.remove(&crate::eqv_key_of(chk, e));
            (e, r.expect("an entry for each"))
        });
        let added = added.collect();
        before.is_none().then_some(added)
    }
}

/// The terms that `dsimp` visited, each with its result.
#[derive(Default)]
struct DsimpCache {
    /// By the terms' keys ([`crate::structural_key_of`]).
    results: FxHashMap<ExprId, ExprId>,
    /// In the order in which they came.
    order: Vec<(ExprId, ExprId)>,
}

impl Simp {
    /// The context a call of the methods sees ([`CallCtx`]).
    fn call_ctx(&self, in_dsimp: bool) -> CallCtx {
        CallCtx {
            parent: self.parent,
            discharge_depth: self.discharge_depth,
            in_dsimp: in_dsimp || self.in_dsimp_ctx,
        }
    }

    /// What the run has found that Lean's `Simp.State` doesn't have: it's Lean's from here on.
    pub fn take_found<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> Found {
        let (cache, before) = self.cache.take(chk);
        self.congr_cache.clear();
        Found {
            cache,
            before,
            dsimp: std::mem::take(&mut self.dsimp_cache).order,
            congr: std::mem::take(&mut self.congr_new),
        }
    }

    /// Gives Lean's `Simp.State` what the run has found ([`SimpHost::simp_tell`]): code of Lean's may read it there, change it and
    /// take it away.
    pub fn tell<C: SimpHost>(&mut self, chk: &mut Checker<'_, C>) -> R<()> {
        let found = self.take_found(chk);
        C::simp_tell(chk, self, found)
    }

    /// The call's `Simp.Context` where its caller had moved it ([`CallCtx`]'s fields: a call
    /// Lean's code makes inside another, a discharger's own `simp` under `withIncDischargeDepth`):
    /// the run starts from its `dischargeDepth`, `parent?` and `inDSimp`.
    pub fn enter(&mut self, discharge_depth: u32, parent: Option<ExprId>, in_dsimp: bool) {
        self.discharge_depth = discharge_depth;
        self.parent = parent;
        self.in_dsimp_ctx = in_dsimp;
    }

    /// The index in Meta's name generator of the name of the variable whose theorem has the local
    /// origin `o` (`.fvar x`), when it has one.
    pub fn local_origin_name(&self, o: OriginRef) -> Option<&Natural> {
        let k = (o.0 & !LOCAL_ORIGIN) as usize;
        self.local_origins.get(k).and_then(|(n, _)| n.as_ref())
    }

    /// The variable whose theorem has the local origin `o` (`.fvar x`).
    fn local_origin_fvar(&self, o: OriginRef) -> Option<ExprId> {
        if o.0 & LOCAL_ORIGIN == 0 {
            return None;
        }
        let k = (o.0 & !LOCAL_ORIGIN) as usize;
        self.local_origins.get(k).map(|&(_, x)| x)
    }

    /// A call with `cfg`, its metavariable and index configurations, and the state's step count.
    pub fn new(
        cfg: SimpConfig,
        meta_cfg: Config,
        mut index_cfg: Config,
        num_steps: Natural,
    ) -> Simp {
        index_cfg.transparency = Transparency::Reducible;
        Simp {
            cfg,
            meta_cfg,
            index_cfg,
            cache: Cache::default(),
            dsimp_cache: DsimpCache::default(),
            congr_cache: FxHashMap::default(),
            congr_new: Vec::new(),
            num_steps,
            dsimp_work: Vec::new(),
            local_thms: Vec::new(),
            local_origins: Vec::new(),

            default_discharge: true,
            well_behaved_discharge: true,
            custom_methods: false,
            diag: false,
            seval: false,
            discharge_depth: 0,
            parent: None,
            in_dsimp_ctx: false,
        }
    }
}

/// `f`, which hands a term to code of Lean's in the `Simp.Context` where the engine has moved it. There's one `Simp.State`: that
/// code finds what the run has found so far, and the run goes on with what that code left, whatever it ends with.
fn with_lean<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    in_dsimp: bool,
    f: impl FnOnce(&mut Checker<'_, C>, CallCtx) -> R<T>,
) -> R<T> {
    s.tell(chk)?;
    let ctx = s.call_ctx(in_dsimp);
    let r = f(chk, ctx);
    if let Some(n) = C::simp_steps(chk) {
        s.num_steps = n;
    }
    r
}

/// Runs `f` with Meta's configuration `cfg`.
fn with_cfg<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    cfg: Config,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    C::with_config(chk, cfg, f)
}

/// `withSimpMetaConfig`
fn with_meta_cfg<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    with_cfg(chk, s.meta_cfg, f)
}

/// `simpLambda e`: `lambdaTelescopeDSimp` (each domain `dsimp`ed, then a variable for it:
/// `withLocalDecl`), the body simplified (`withNewLemmas`: with the default methods, whose
/// discharger is well behaved and without `contextual`, the same cache), `Result.addLambdas`.
fn simp_lambda<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    // `withParent e`
    let parent = s.parent.replace(e);
    let r = crate::synth::scoped(chk, |chk| {
        let mut xs = Vec::new();
        let mut t = e;
        while let ExprView::Lam(n, d, b, bi) = chk.st.expr_view(t) {
            chk.ctx.charge_heartbeats(crate::beats::SIMP_BINDER);
            let d = dsimp(chk, s, d)?;
            let x = open_binder(chk, n, d, bi)?;
            xs.push(x);
            t = chk.instantiate_body(b, x);
        }
        let r = with_new_lemmas(chk, s, &xs, |chk, s| simp(chk, s, t))?;
        add_lambdas(chk, r, &xs)
    });
    s.parent = parent;
    r
}

/// `simpForall e`'s dependent `∀` over a proposition `p₁` that simplifies to `p₂` (`h₁`):
/// `forall_prop_domain_congr p₁ p₂ q₁ q₂ h₁ h₂`, the body simplified at `h₁.substr a` for a new
/// `a : p₂` (`withLocalDecl`, `withNewLemmas`).
fn simp_forall_prop_domain<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    h1: ExprId,
    p2: ExprId,
) -> R<Res> {
    let ExprView::Pi(n, p1, b, bi) = chk.st.expr_view(e) else {
        unreachable!("a forall")
    };
    let q1 = chk.st.mk_lam(n, p1, b, bi);
    crate::synth::scoped(chk, |chk| {
        let a = open_binder(chk, n, p2, bi)?;
        with_new_lemmas(chk, s, &[a], |chk, s| {
            let prop = chk.st.mk_sort(LevelId::ZERO);
            let bv0 = chk.st.mk_bvar(0);
            let xn = name(chk, name!("x"));
            let motive = chk
                .st
                .mk_lam(xn, prop, bv0, slean_term::BinderInfo::Default);
            let one = chk.st.mk_succ(LevelId::ZERO);
            let substr = mk_const(chk, name!("Eq.substr"), &[one]);
            let h1_substr_a = chk.st.mk_apps(substr, &[prop, motive, p2, p1, h1, a]);
            let body = chk.instantiate_body(b, h1_substr_a);
            let rb = simp(chk, s, body)?;
            let pr = get_proof(chk, rb)?;
            let h2 = mk_lambda_fvars(chk, &[a], pr, false)?;
            let q2 = mk_lambda_fvars(chk, &[a], rb.expr, false)?;
            let result = mk_forall_fvars(chk, &[a], rb.expr)?;
            let k = mk_const(chk, name!("forall_prop_domain_congr"), &[]);
            let proof = chk.st.mk_apps(k, &[p1, p2, q1, q2, h1, h2]);
            Ok(Res {
                expr: result,
                proof: Some(proof),
                cache: true,
            })
        })
    })
}

/// `simpForall e` (Lean/Meta/Tactic/Simp/Main.lean), without `contextual`.
fn simp_forall<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    // `withParent e`
    let parent = s.parent.replace(e);
    let r = simp_forall_core(chk, s, e);
    s.parent = parent;
    r
}

fn simp_forall_core<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(e) else {
        unreachable!("a forall")
    };
    trace::line(chk, Class::SimpDebug, || {
        [Piece::Text("forall "), Piece::Term(e)]
    });
    // `e.isArrow`: the body has no loose bound variable.
    if chk.st.expr(b).loose_bvar_range() == 0 {
        // `simpArrow e`
        trace::line(chk, Class::SimpDebug, || {
            [Piece::Text("arrow "), Piece::Term(e)]
        });
        let rp = simp(chk, s, d)?;
        if C::traces(chk, Class::SimpDebug) {
            let of = |b: bool| Piece::Text(if b { "true" } else { "false" });
            let props = [
                crate::typing::is_prop(chk, d)?,
                crate::typing::is_prop(chk, b)?,
            ];
            let ([dp, bp], [d, b]) = (props.map(of), [d, b].map(Piece::Term));
            let texts = ["arrow [", "] ", " [", "] -> ", " [", "]"];
            let [arrow, a, l, to, m, end] = texts.map(Piece::Text);
            let contextual = of(s.cfg.contextual);
            trace::line(chk, Class::SimpDebug, || {
                [arrow, contextual, a, d, l, dp, to, b, m, bp, end]
            });
        }
        if s.cfg.contextual && crate::typing::is_prop(chk, d)? && crate::typing::is_prop(chk, b)? {
            trace::line(chk, Class::SimpDebug, || {
                let [arrow, to] = ["ctx arrow ", " -> "].map(Piece::Text);
                [arrow, Piece::Term(rp.expr), to, Piece::Term(b)]
            });
            return simp_arrow_contextual(chk, s, e, rp);
        }
        let rq = simp(chk, s, b)?;
        return mk_imp_congr(chk, e, rp, rq);
    }
    if !crate::typing::is_prop(chk, e)? {
        return Ok(Res::of(dsimp(chk, s, e)?));
    }
    if crate::typing::is_prop(chk, d)? {
        let rd = simp(chk, s, d)?;
        if let Some(h1) = crate::rules::domain_proof(chk, d, &rd) {
            return simp_forall_prop_domain(chk, s, e, h1, rd.expr);
        }
    }
    let d = dsimp(chk, s, d)?;
    // `withLocalDecl n bi domain fun x => withNewLemmas #[x] do …`
    crate::synth::scoped(chk, |chk| {
        let x = open_binder(chk, n, d, bi)?;
        with_new_lemmas(chk, s, &[x], |chk, s| {
            let body = chk.instantiate_body(b, x);
            let rb = simp(chk, s, body)?;
            let e_new = mk_forall_fvars(chk, &[x], rb.expr)?;
            match rb.proof {
                None => Ok(Res::of(e_new)),
                Some(h) => {
                    // `mkForallCongr (← mkLambdaFVars #[x] h)`: `mkAppM ``forall_congr #[…]`.
                    let l = mk_lambda_fvars(chk, &[x], h, false)?;
                    let p = step_app_m(chk, name!("forall_congr"), &[l])?;
                    Ok(Res {
                        expr: e_new,
                        proof: Some(p),
                        cache: true,
                    })
                }
            }
        })
    })
}

/// `simpArrow e` under `contextual` with propositions `p → q`: `q` simplified with a hypothesis
/// `h : p'` (`p`'s result; `withLocalDeclD`, `withNewLemmas #[h]`), the proof by
/// `implies_dep_congr_ctx` when the result mentions `h`, `implies_congr_ctx` otherwise (`mkAppM`
/// at default transparency).
fn simp_arrow_contextual<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    rp: Res,
) -> R<Res> {
    let ExprView::Pi(n, _, q, bi) = chk.st.expr_view(e) else {
        unreachable!("an arrow")
    };
    crate::synth::scoped(chk, |chk| {
        let h = open_binder(chk, n, rp.expr, slean_term::BinderInfo::Default)?;
        with_new_lemmas(chk, s, &[h], |chk, s| {
            let rq = simp(chk, s, q)?;
            let Some(hq) = rq.proof else {
                return mk_imp_congr(chk, e, rp, rq);
            };
            let hq = mk_lambda_fvars(chk, &[h], hq, false)?;
            let hp = get_proof(chk, rp)?;
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Default;
            if walk::has_fvar(&chk.st, rq.expr, h) {
                let expr = mk_forall_fvars(chk, &[h], rq.expr)?;
                let p = with_cfg(chk, cfg, |chk| {
                    step_app_m(chk, name!("implies_dep_congr_ctx"), &[hp, hq])
                })?;
                return Ok(Res {
                    expr,
                    proof: Some(p),
                    cache: true,
                });
            }
            // `e.updateForallE! rp.expr rq.expr`
            let expr = chk.st.mk_pi(n, rp.expr, rq.expr, bi);
            let p = with_cfg(chk, cfg, |chk| {
                step_app_m(chk, name!("implies_congr_ctx"), &[hp, hq])
            })?;
            Ok(Res {
                expr,
                proof: Some(p),
                cache: true,
            })
        })
    })
}

/// `mkImpCongr src r₁ r₂` (Lean/Meta/Tactic/Simp/Types.lean): `src.updateForallE! r₁.expr
/// r₂.expr`, and `Meta.mkImpCongr` (`mkAppM ``implies_congr`) of the proofs when either has one.
fn mk_imp_congr<C: SimpHost>(chk: &mut Checker<'_, C>, src: ExprId, r1: Res, r2: Res) -> R<Res> {
    let ExprView::Pi(n, _, _, bi) = chk.st.expr_view(src) else {
        unreachable!("an arrow")
    };
    let e = chk.st.mk_pi(n, r1.expr, r2.expr, bi);
    if r1.proof.is_none() && r2.proof.is_none() {
        return Ok(Res::of(e));
    }
    let h1 = get_proof(chk, r1)?;
    let h2 = get_proof(chk, r2)?;
    let p = step_app_m(chk, name!("implies_congr"), &[h1, h2])?;
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

/// `Result.getProof`: the proof, or `mkEqRefl r.expr`.
fn get_proof<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res) -> R<ExprId> {
    match r.proof {
        Some(p) => Ok(p),
        None => mk_eq_refl(chk, r.expr),
    }
}

/// `withNewLemmas xs f` without `contextual`: `f`, in a fresh cache (`withFreshCache`: the old
/// one back after) unless the discharger is well behaved.
fn with_new_lemmas<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    xs: &[ExprId],
    f: impl FnOnce(&mut Checker<'_, C>, &mut Simp) -> R<T>,
) -> R<T> {
    if s.cfg.contextual {
        // `withFreshCache`, each proof among `xs` added as a theorem (`addTheorem (.fvar x) x`),
        // `withSimpTheorems`.
        let saved = s.local_thms.len();
        let r = with_fresh_cache(chk, s, |chk, s| {
            add_local_theorems(chk, s, xs)?;
            f(chk, s)
        });
        s.local_thms.truncate(saved);
        C::simp_keep_hyps(chk, saved);
        return r;
    }
    if s.well_behaved_discharge {
        return f(chk, s);
    }
    with_fresh_cache(chk, s, f)
}

/// `withFreshCache f`: `f` with an empty cache, and the old one back after, the engine's and Lean's.
fn with_fresh_cache<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    f: impl FnOnce(&mut Checker<'_, C>, &mut Simp) -> R<T>,
) -> R<T> {
    let lean = C::simp_cache_fresh(chk);
    let cache = std::mem::take(&mut s.cache);
    let r = f(chk, s);
    s.cache = cache;
    C::simp_cache_restore(chk, lean);
    r
}

/// `withNewLemmas`' theorems: each of `xs` that is a proof (`isProof`).
fn add_local_theorems<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, xs: &[ExprId]) -> R<()> {
    for &x in xs {
        if is_proof(chk, x)? {
            contextual::add_theorems(chk, s, x)?;
        }
    }
    Ok(())
}

pub(crate) use crate::fresh_local;

/// `withLocalDecl n bi d`'s variable ([`fresh_local`]; `withNewFVar`'s `isClass?`), in the local
/// context of the metavariables made under it until the scope around ends ([`crate::synth::scoped`]).
fn open_binder<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    d: ExprId,
    bi: slean_term::BinderInfo,
) -> R<ExprId> {
    let x = fresh_local(chk, n, d, bi, None);
    crate::synth::open_variable(chk, x)?;
    Ok(x)
}

/// A step of `simp`'s proof by `mkAppM`, at what Lean's `simp` allocates for one.
fn step_app_m<C: SimpHost>(chk: &mut Checker<'_, C>, c: NameLit, xs: &[ExprId]) -> R<ExprId> {
    chk.ctx.charge_heartbeats(crate::beats::SIMP_APP_M);
    mk_app_m(chk, c, xs)
}

/// The same by `mkCongrFun`.
fn step_congr_fun<C: SimpHost>(chk: &mut Checker<'_, C>, h: ExprId, a: ExprId) -> R<ExprId> {
    chk.ctx.charge_heartbeats(crate::beats::SIMP_CONGR);
    mk_congr_fun(chk, h, a)
}

/// `Result.addLambdas r xs` (Types.lean): `mkLambdaFVars xs r.expr`, and the proof through
/// `funext` from the innermost variable out.
fn add_lambdas<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, xs: &[ExprId]) -> R<Res> {
    if xs.is_empty() {
        return Ok(r);
    }
    let e = mk_lambda_fvars(chk, xs, r.expr, false)?;
    let Some(h) = r.proof else {
        return Ok(Res::of(e));
    };
    let mut p = h;
    for &x in xs.iter().rev() {
        let l = mk_lambda_fvars(chk, &[x], p, false)?;
        // `mkFunExt`: `mkAppM ``funext #[h]`.
        p = step_app_m(chk, name!("funext"), &[l])?;
    }
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

// -------------------------------------------------------------------------------------------------
// Results (`src/Lean/Meta/Tactic/Simp/Types.lean`)

/// `mkEqTransOptProofResult h? cache r`
fn mk_eq_trans_opt<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    h: Option<ExprId>,
    cache: bool,
    r: Res,
) -> R<Res> {
    match (h, cache) {
        (None, true) => Ok(r),
        (None, false) => Ok(Res { cache: false, ..r }),
        (Some(p1), cache) => match r.proof {
            None => Ok(Res {
                proof: Some(p1),
                cache: cache && r.cache,
                ..r
            }),
            Some(p2) => {
                let p = mk_eq_trans(chk, p1, p2)?;
                Ok(Res {
                    proof: Some(p),
                    cache: cache && r.cache,
                    ..r
                })
            }
        },
    }
}

/// `Result.mkEqTrans r₁ r₂`
fn res_trans<C: SimpHost>(chk: &mut Checker<'_, C>, r1: Res, r2: Res) -> R<Res> {
    mk_eq_trans_opt(chk, r1.proof, r1.cache, r2)
}

/// `Result.addExtraArgs r extraArgs`
fn add_extra_args<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, extra: &[ExprId]) -> R<Res> {
    let e = chk.st.mk_apps(r.expr, extra);
    match r.proof {
        None => Ok(Res::of(e)),
        Some(mut p) => {
            for &x in extra {
                p = step_congr_fun(chk, p, x)?;
            }
            Ok(Res {
                expr: e,
                proof: Some(p),
                cache: true,
            })
        }
    }
}

/// `e.updateApp! f a`
fn update_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, f: ExprId, a: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::App(f0, a0) if f0 == f && a0 == a => e,
        _ => chk.st.mk_app(f, a),
    }
}

/// `mkCongrPrefix declName e`
fn mk_congr_prefix<C: SimpHost>(chk: &mut Checker<'_, C>, decl: NameLit, e: ExprId) -> R<ExprId> {
    chk.ctx
        .charge_heartbeats(crate::beats::SIMP_CONGR + crate::beats::CONGR);
    let ExprView::App(_, a) = chk.st.expr_view(e) else {
        return decline("simp: congruence prefix of a non-application");
    };
    let alpha = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, alpha)?;
    let beta_ = crate::infer::infer_type(chk, e)?;
    let v = get_level(chk, beta_)?;
    let k = mk_const(chk, decl, &[u, v]);
    Ok(chk.st.mk_apps(k, &[alpha, beta_]))
}

/// `mkCongrFun' e r a` (Types.lean, private)
fn mk_congr_fun_prime<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    r: Res,
    a: ExprId,
) -> R<Res> {
    let e2 = update_app(chk, e, r.expr, a);
    let Some(hf) = r.proof else {
        return Ok(Res::of(e2));
    };
    let alpha = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, alpha)?;
    let ety = crate::infer::infer_type(chk, e)?;
    let v = get_level(chk, ety)?;
    let ExprView::App(f, _) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let ft = crate::infer::infer_type(chk, f)?;
    let ft = crate::typing::default_whnf(chk, ft)?;
    let ExprView::Pi(x, _, bx, _) = chk.st.expr_view(ft) else {
        return decline("simp: congruence proof of a non-function");
    };
    let b = chk.st.mk_lam(x, alpha, bx, slean_term::BinderInfo::Default);
    let k = mk_const(chk, name!("congrFun"), &[u, v]);
    let p = chk.st.mk_apps(k, &[alpha, b, f, r.expr, hf, a]);
    Ok(Res {
        expr: e2,
        proof: Some(p),
        cache: true,
    })
}

/// `mkCongr' e r₁ r₂` (Types.lean, private)
fn mk_congr_prime<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, r1: Res, r2: Res) -> R<Res> {
    let e2 = update_app(chk, e, r1.expr, r2.expr);
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let p = match (r1.proof, r2.proof) {
        (None, None) => return Ok(Res::of(e2)),
        (Some(hf), None) => {
            let h = mk_congr_prefix(chk, name!("congrFun'"), e)?;
            chk.st.mk_apps(h, &[f, r1.expr, hf, r2.expr])
        }
        (None, Some(ha)) => {
            let h = mk_congr_prefix(chk, name!("congrArg"), e)?;
            chk.st.mk_apps(h, &[a, r2.expr, r1.expr, ha])
        }
        (Some(hf), Some(ha)) => {
            let h = mk_congr_prefix(chk, name!("congr"), e)?;
            chk.st.mk_apps(h, &[f, r1.expr, a, r2.expr, hf, ha])
        }
    };
    Ok(Res {
        expr: e2,
        proof: Some(p),
        cache: true,
    })
}

// -------------------------------------------------------------------------------------------------
// The loop (`src/Lean/Meta/Tactic/Simp/Main.lean`)

/// `simp e` (`simpImpl`): the entry point.
pub fn simp<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    chk.with_inc_rec_depth(|chk| {
        if is_proof(chk, e)? {
            return Ok(Res::of(e));
        }
        trace::line(chk, Class::SimpHeads, || [Piece::Head(e)]);
        simp_loop(chk, s, e)
    })
}

/// A `DSimproc`'s answer (`DStep`): done, visit the new term, or go on (with a new term).
#[derive(Clone, Copy)]
pub enum DStep {
    /// `.done e`
    Done(ExprId),
    /// `.visit e`
    Visit(ExprId),
    /// `.continue e?`
    Continue(Option<ExprId>),
}

/// `dandThen f g` at `e`: `g` after `f`'s `.continue`, on its term.
fn dand_then<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    first: DStep,
    e: ExprId,
    g: impl FnOnce(&mut Checker<'_, C>, &mut Simp, ExprId) -> R<DStep>,
) -> R<DStep> {
    match first {
        DStep::Continue(None) => g(chk, s, e),
        DStep::Continue(Some(e2)) => g(chk, s, e2),
        other => Ok(other),
    }
}

/// `preDefault s e` (`postDefault s e` under `is_post`) as a call's entry point (a tactic's methods
/// call it on a subterm): the default methods' step at `e` over the call's simprocs.
pub fn default_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    is_post: bool,
) -> R<Step> {
    // The step itself is the default one; what it recurses into (a simproc's `simp`, a
    // discharger) runs the call's methods, a tactic's own included (`getMethods`).
    if is_post {
        post_default(chk, s, e)
    } else {
        pre_default(chk, s, e)
    }
}

/// `dpreDefault s e` (`dpostDefault s e` under `is_post`) as a call's entry point (a tactic's
/// methods call it on a term): the default methods' `dsimp` step at `e` over the call's simprocs,
/// `drewritePre` (`drewritePost`) then the `dsimprocs`.
pub fn default_dstep<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    is_post: bool,
) -> R<DStep> {
    // As [`default_step`]: the call's methods answer what the step recurses into.
    dsimp_dpre_post_default(chk, s, e, is_post)
}

/// The built-in simproc `own` at `e`, called by its name.
pub fn simproc_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    own: simproc::OwnSimproc,
) -> R<Step> {
    let in_dsimp = s.in_dsimp_ctx;
    simproc::own_simproc(chk, s, own, e, in_dsimp)
}

/// [`simproc_step`] for a `DSimproc`.
pub fn dsimproc_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    own: simproc::OwnSimproc,
) -> R<DStep> {
    Ok(match simproc_step(chk, s, e, own)? {
        Step::Continue(r) => DStep::Continue(r.map(|r| r.expr)),
        Step::Visit(r) => DStep::Visit(r.expr),
        Step::Done(r) => DStep::Done(r.expr),
    })
}

/// `dischargeDefault? e` (`dischargeGround e` under `ground`) as a call's entry point (a tactic's
/// discharger, or methods, call it): the proof, if any.
pub fn discharge_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    ground: bool,
) -> R<Option<ExprId>> {
    if ground {
        discharge_ground(chk, s, e)
    } else {
        discharge_default(chk, s, e)
    }
}

/// `rewrite? e s erased tag rflOnly` as a call's entry point (a tactic's code rewriting with a
/// theorem tree of its own): [`rewrite`] over the host's extra tree ([`OWN_TREE`]), both its sides that
/// tree.
pub fn rewrite_extra<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    tag: &str,
    rfl_only: bool,
) -> R<Option<Res>> {
    rewrite(chk, s, e, OWN_TREE, false, tag, rfl_only)
}

/// The index of a step's own theorem tree, past every call's sets ([`rewrite_extra`]).
const OWN_TREE: usize = usize::MAX;

/// How many sets of theorems the call has: the context's, and a new one where it has none and a hypothesis
/// was added (`SimpTheoremsArray.addTheorem`). With none, nothing is looked up, and so no term reduced for
/// it.
fn theorem_sets<C: SimpHost>(chk: &mut Checker<'_, C>, s: &Simp) -> usize {
    let own = C::simp_tree_count(chk);
    if s.local_thms.is_empty() {
        own
    } else {
        own.max(1)
    }
}

/// `Simp.dsimp e` as a call's entry point (`dsimpMainCore`'s `dsimp e`): [`dsimp`]'s term, with no
/// proof.
pub fn dsimp_main<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    Ok(Res {
        expr: dsimp(chk, s, e)?,
        proof: None,
        cache: true,
    })
}

/// `dsimp e` (`dsimpImpl`, Lean/Meta/Tactic/Simp/Main.lean): `transformWithCache` over the
/// state's `dsimpCache` with `dsimp`'s `pre` and `post`, in `dsimp` mode (`withInDSimp`).
pub(crate) fn dsimp<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    if !s.cfg.dsimp {
        return Ok(e);
    }
    // `withInDSimpWithCache`: the transform works on the state's cache, which it takes (a `dsimp`
    // nested in this one starts from an empty one), and the state gets its final cache back.
    let work = std::mem::take(&mut s.dsimp_cache);
    s.dsimp_work.push(work);
    let r = C::with_dsimp_cache(chk, |chk| dsimp_visit(chk, s, e));
    let work = s.dsimp_work.pop().expect("pushed above");
    // (An exception passes `withInDSimpWithCache`, which doesn't put it back then.)
    if r.is_ok() {
        s.dsimp_cache = work;
    }
    r
}

/// `transformWithCache`'s `visit` (Lean/Meta/Transform.lean): the cache, `withIncRecDepth`,
/// `checkSystem`, `pre`, the term's parts (`skipInstances := !cfg.instances`), `post`.
fn dsimp_visit<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let key = crate::structural_key_of(chk, e);
    if let Some(&r) = s.dsimp_work.last().and_then(|c| c.results.get(&key)) {
        return Ok(r);
    }
    if let Some(r) = C::dsimp_cached(chk, e) {
        return Ok(r);
    }
    let r = chk.with_inc_rec_depth(|chk| {
        C::check_system_at(chk, crate::beats::DSIMP_TERM, "simp")?;
        match dsimp_pre(chk, s, e)? {
            DStep::Done(e2) => Ok(e2),
            DStep::Visit(e2) => dsimp_visit(chk, s, e2),
            DStep::Continue(e2) => {
                let e = e2.unwrap_or(e);
                chk.ctx.charge_heartbeats(crate::beats::DSIMP_GOES_ON);
                match chk.st.expr_view(e) {
                    ExprView::Pi(..) | ExprView::Lam(..) => dsimp_visit_binders(chk, s, e),
                    ExprView::Let(..) => dsimp_visit_let(chk, s, e),
                    ExprView::App(..) => {
                        let (f, args) = chk.spine(e);
                        chk.ctx
                            .charge_heartbeats(crate::beats::DSIMP_ARG * args.len() as u64);
                        let f2 = dsimp_visit(chk, s, f)?;
                        let infos = if s.cfg.instances {
                            None
                        } else {
                            Some(crate::funinfo::fun_info(chk, f2, args.len())?)
                        };
                        let mut args2 = Vec::with_capacity(args.len());
                        for (i, &a) in args.iter().enumerate() {
                            let inst = infos
                                .as_ref()
                                .and_then(|f| f.params.get(i))
                                .is_some_and(|p| p.info.is_instance);
                            args2.push(if inst { a } else { dsimp_visit(chk, s, a)? });
                        }
                        let e2 = chk.st.mk_apps(f2, &args2);
                        dsimp_visit_post(chk, s, e2)
                    }
                    // `e.updateMData! (← visit b)`, `e.updateProj! (← visit b)`
                    ExprView::MData(m, b) => {
                        let b2 = dsimp_visit(chk, s, b)?;
                        let e2 = if b2 == b { e } else { chk.st.mk_mdata(m, b2) };
                        dsimp_visit_post(chk, s, e2)
                    }
                    ExprView::Proj(n, i, b) => {
                        let b2 = dsimp_visit(chk, s, b)?;
                        let e2 = if b2 == b { e } else { chk.st.mk_proj(n, i, b2) };
                        dsimp_visit_post(chk, s, e2)
                    }
                    _ => dsimp_visit_post(chk, s, e),
                }
            }
        }
    })?;
    if let Some(c) = s.dsimp_work.last_mut() {
        c.results.insert(key, r);
        c.order.push((e, r));
    }
    Ok(r)
}

/// `visitForall`/`visitLambda`: each domain visited, then a variable of it (`withLocalDecl`:
/// `mkFreshFVarId`, and `withNewFVar`'s `isClass?`), then the body, abstracted again
/// (`mkForallFVars`/`mkLambdaFVars`) for `post`.
fn dsimp_visit_binders<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<ExprId> {
    let pi = matches!(chk.st.expr_view(e), ExprView::Pi(..));
    crate::synth::scoped(chk, |chk| {
        let mut t = e;
        let mut xs = Vec::new();
        loop {
            let (name, d, b, bi) = match chk.st.expr_view(t) {
                ExprView::Pi(n, d, b, bi) if pi => (n, d, b, bi),
                ExprView::Lam(n, d, b, bi) if !pi => (n, d, b, bi),
                _ => break,
            };
            chk.ctx.charge_heartbeats(crate::beats::DSIMP_BINDER);
            let d2 = dsimp_visit(chk, s, d)?;
            let x = fresh_local(chk, name, d2, bi, None);
            crate::synth::open_variable(chk, x)?;
            xs.push(x);
            t = chk.instantiate_body(b, x);
        }
        let body = dsimp_visit(chk, s, t)?;
        let e2 = match pi {
            true => mk_forall_fvars(chk, &xs, body)?,
            false => mk_lambda_fvars(chk, &xs, body, false)?,
        };
        // (`visitPost` under the binders still, whose variables a tactic's `dpost` finds in its local context.)
        dsimp_visit_post(chk, s, e2)
    })
}

/// `visitLet`: each `let`'s type and value visited, then its variable (`withLetDecl`:
/// `mkFreshFVarId`, and `withNewFVar`'s `isClass?`), then the body, abstracted again (`mkLetFVars
/// (usedLetOnly := cfg.zeta || cfg.zetaUnused) (generalizeNondepLet := false)`) for `post`. A
/// `have`'s variable is declared without its value, which `LocalDecl.value?` does not show for a
/// nondependent `let`.
fn dsimp_visit_let<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    crate::synth::scoped(chk, |chk| -> R<ExprId> {
        let mut t = e;
        let mut xs = Vec::new();
        let mut decls: Vec<Var> = Vec::new();
        while let ExprView::Let(name, ty, v, b, nondep) = chk.st.expr_view(t) {
            chk.ctx.charge_heartbeats(crate::beats::DSIMP_BINDER);
            let ty2 = dsimp_visit(chk, s, ty)?;
            let v2 = dsimp_visit(chk, s, v)?;
            let x = fresh_local(
                chk,
                name,
                ty2,
                slean_term::BinderInfo::Default,
                (!nondep).then_some(v2),
            );
            crate::synth::open_variable(chk, x)?;
            xs.push(x);
            decls.push(Var {
                name,
                ty: ty2,
                bi: slean_term::BinderInfo::Default,
                value: Some((v2, nondep)),
            });
            t = chk.instantiate_body(b, x);
        }
        let body = dsimp_visit(chk, s, t)?;
        // `mkLetFVars xs body (usedLetOnly := cfg.zeta || cfg.zetaUnused) (generalizeNondepLet := false)`
        let how = Binding {
            lambda: true,
            used_let_only: s.cfg.zeta || s.cfg.zeta_unused,
            eta_reduce: false,
            generalize_nondep_let: false,
        };
        let e2 = mk_binding(chk, &xs, &decls, body, how)?;
        dsimp_visit_post(chk, s, e2)
    })
}

/// `visitPost e`
fn dsimp_visit_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    match dsimp_post(chk, s, e)? {
        DStep::Done(e2) => Ok(e2),
        DStep::Visit(e2) => dsimp_visit(chk, s, e2),
        DStep::Continue(e2) => Ok(e2.unwrap_or(e)),
    }
}

/// `dpreDefault s >> doNotVisitOfNat >> doNotVisitOfScientific >> doNotVisitCharLit >>
/// doNotVisitProofs`
fn dsimp_pre<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<DStep> {
    let r = dsimp_dpre_post(chk, s, e, false)?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(chk, s, e, is_of_nat_nat_lit, name!("OfNat.ofNat"))
    })?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(
            chk,
            s,
            e,
            is_of_scientific_lit,
            name!("OfScientific.ofScientific"),
        )
    })?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(chk, s, e, is_char_lit, name!("Char.ofNat"))
    })?;
    dand_then(chk, s, r, e, |chk, _s, e| {
        // `doNotVisitProofs`
        Ok(if is_proof(chk, e)? && !C::simp_dsimp_proofs(chk) {
            DStep::Done(e)
        } else {
            DStep::Continue(Some(e))
        })
    })
}

/// `dpostDefault s >> dsimpReduce`
fn dsimp_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<DStep> {
    let r = dsimp_dpre_post(chk, s, e, true)?;
    dand_then(chk, s, r, e, |chk, s, e| {
        // `dsimpReduce`
        let mut e2 = reduce(chk, s, e)?;
        if matches!(chk.st.expr_view(e2), ExprView::FVar(_)) {
            e2 = reduce_fvar(chk, s, e2)?;
        }
        Ok(if !crate::defeq::eqv(chk, e2, e) {
            DStep::Visit(e2)
        } else {
            DStep::Done(e)
        })
    })
}

/// `dpre e` / `dpost e`: with the default methods `dpreDefault s` / `dpostDefault s`
/// (`drewritePre`/`drewritePost`, an `rfl` theorem's rewrite, `.visit`; then
/// `userPreDSimprocs`/`userPostDSimprocs`), other methods' run by Lean.
fn dsimp_dpre_post<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<DStep> {
    if s.custom_methods {
        let step = with_lean(chk, s, true, |chk, ctx| {
            C::simp_methods_dstep(chk, post, e, ctx)
        });
        return handed(step?, "simp: the methods' dpre or dpost");
    }
    dsimp_dpre_post_default(chk, s, e, post)
}

/// `dpreDefault s e` (`dpostDefault s e` under `post`): `drewritePre` (`drewritePost`), then the
/// `dsimprocs`.
fn dsimp_dpre_post_default<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<DStep> {
    let mut first = DStep::Continue(None);
    let tag = if post { "dpost" } else { "dpre" };
    for i in 0..theorem_sets(chk, s) {
        if let Some(r) = rewrite(chk, s, e, i, post, tag, true)? {
            first = DStep::Visit(r.expr);
            break;
        }
    }
    dand_then(chk, s, first, e, |chk, s, e| {
        simproc::user_dsimprocs(chk, s, e, post)
    })
}

/// `doNotVisit pred declName`: a literal is not visited (`dpost e`, `.done` when it continues),
/// unless its function is to unfold.
fn dsimp_do_not_visit<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    pred: fn(&mut Checker<'_, C>, ExprId) -> bool,
    decl: NameLit,
) -> R<DStep> {
    if !pred(chk, e) {
        return Ok(DStep::Continue(Some(e)));
    }
    let n = name(chk, decl);
    if C::simp_decl_to_unfold(chk, n) {
        return Ok(DStep::Continue(Some(e)));
    }
    Ok(match dsimp_dpre_post(chk, s, e, true)? {
        DStep::Continue(None) => DStep::Done(e),
        r => r,
    })
}

/// `cacheResult e cfg r`
fn cache_result<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId, r: Res) -> Res {
    if s.cfg.memoize && r.cache {
        s.cache.insert(chk, e, r);
    }
    r
}

/// `simpLoop e`
fn simp_loop<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    chk.with_inc_rec_depth(|chk| {
        if s.cfg.memoize {
            let k = crate::eqv_key_of(chk, e);
            if let Some(&r) = s.cache.results.get(&k) {
                return Ok(r);
            }
            if let Some(r) = C::simp_cached(chk, e) {
                return Ok(r);
            }
        }
        if s.num_steps > s.cfg.max_steps {
            return Err(C::simp_throw(chk, SimpThrow::MaxSteps));
        }
        C::check_system_at(chk, crate::beats::SIMP_TERM, "simp")?;
        s.num_steps = &s.num_steps + Natural::ONE;
        match pre(chk, s, e)? {
            Step::Done(r) => Ok(cache_result(chk, s, e, r)),
            Step::Visit(r) => {
                let r2 = simp_loop(chk, s, r.expr)?;
                let r = res_trans(chk, r, r2)?;
                Ok(cache_result(chk, s, e, r))
            }
            Step::Continue(None) => visit_pre_continue(chk, s, e, Res::of(e)),
            Step::Continue(Some(r)) => visit_pre_continue(chk, s, e, r),
        }
    })
}

/// `simpLoop.visitPreContinue`
fn visit_pre_continue<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    r: Res,
) -> R<Res> {
    let e_new = reduce_step(chk, s, r.expr)?;
    // `eNew != r.expr`: Lean's `==` on terms (`Expr.eqv`), binder names and infos aside.
    if !crate::defeq::eqv(chk, e_new, r.expr) {
        trace_change(chk, Class::SimpDebug, "reduceStep (pre) ", e, e_new);
        let r = Res { expr: e_new, ..r };
        let r2 = simp_loop(chk, s, r.expr)?;
        let r = res_trans(chk, r, r2)?;
        Ok(cache_result(chk, s, e, r))
    } else {
        let r2 = simp_step(chk, s, r.expr)?;
        let r = res_trans(chk, r, r2)?;
        visit_post(chk, s, e, r)
    }
}

/// `simpLoop.visitPost`
fn visit_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId, r: Res) -> R<Res> {
    match post(chk, s, r.expr)? {
        Step::Done(r2) => {
            let r = res_trans(chk, r, r2)?;
            Ok(cache_result(chk, s, e, r))
        }
        Step::Continue(None) => visit_post_continue(chk, s, e, r),
        Step::Visit(r2) | Step::Continue(Some(r2)) => {
            let r = res_trans(chk, r, r2)?;
            visit_post_continue(chk, s, e, r)
        }
    }
}

/// `simpLoop.visitPostContinue`
fn visit_post_continue<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    mut r: Res,
) -> R<Res> {
    if !(s.cfg.single_pass || crate::defeq::eqv(chk, e, r.expr)) {
        let r2 = simp_loop(chk, s, r.expr)?;
        r = res_trans(chk, r, r2)?;
    }
    Ok(cache_result(chk, s, e, r))
}

/// `simpStep e`
fn simp_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    match chk.st.expr_view(e) {
        ExprView::App(..) => simp_app(chk, s, e),
        ExprView::Const(..) => {
            let e2 = reduce(chk, s, e)?;
            Ok(Res::of(e2))
        }
        ExprView::Sort(_) | ExprView::Nat(_) | ExprView::Str(_) => Ok(Res::of(e)),
        ExprView::MVar(_) => Ok(Res::of(inst(chk, e))),
        ExprView::FVar(_) => {
            let e2 = reduce_fvar(chk, s, e)?;
            Ok(Res::of(e2))
        }
        ExprView::MData(m, x) => {
            // `let r ← simp e; return { r with expr := mkMData m r.expr }`
            let r = simp(chk, s, x)?;
            Ok(Res {
                expr: chk.st.mk_mdata(m, r.expr),
                ..r
            })
        }
        ExprView::Proj(..) => simp_proj(chk, s, e),
        ExprView::Lam(..) => simp_lambda(chk, s, e),
        ExprView::Pi(..) => simp_forall(chk, s, e),
        ExprView::Let(..) => simp_let(chk, s, e),
        ExprView::BVar(_) => crate::error::panics(
            chk,
            "PANIC at Lean.Meta.Simp.simpStep Lean.Meta.Tactic.Simp.Main:669:20: unreachable code has been reached",
        ),
    }
}

/// `letToHave e` ([`crate::let_to_have`]): `withoutExporting`, at `all`, in `withInferTypeConfig`, what it unfolds
/// noted afresh, on caches of its own (`withTrackingZetaDelta`).
fn let_to_have<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    use crate::let_to_have::{has_dep_let, let_to_have};
    let e = crate::inst(chk, e);
    if !has_dep_let(chk, e) {
        return Ok(e);
    }
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::All;
    let cfg = crate::defeq::infer_type_config(cfg);
    let around = chk.zeta_track.replace(Default::default());
    let r = C::simp_without_exporting(chk, |chk| {
        crate::with_fresh_cache(chk, |chk| with_cfg(chk, cfg, |chk| let_to_have(chk, e)))
    });
    chk.zeta_track = around;
    Ok(r?.0)
}

/// `simpLet e` (`reduceStep` left the `let`, so `zeta` or `zetaHave` is off): a `have` telescope
/// simplified at once (`simpHaveTelescope`); a dependent `let` made a `have` where it does not
/// depend on its value (`letToHave`, under `cfg.letToHave`), else only `dsimp`ed.
fn simp_let<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let says = |_: &mut Checker<'_, C>, _: &R<Res>| Ok([Piece::Text("let"), Piece::Indented(e)]);
    trace::node_after(chk, Class::SimpDebug, says, |chk| simp_let_core(chk, s, e))
}

fn simp_let_core<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let ExprView::Let(_, _, _, _, nondep) = chk.st.expr_view(e) else {
        unreachable!("a let")
    };
    if nondep {
        return have_telescope::simp_have_telescope(chk, s, e);
    }
    let e = if s.cfg.let_to_have {
        let e2 = let_to_have(chk, e)?;
        if let ExprView::Let(_, _, _, _, true) = chk.st.expr_view(e2) {
            trace::line(chk, Class::SimpDebug, || {
                [Piece::Text("letToHave ==>"), Piece::Indented(e2)]
            });
            return have_telescope::simp_have_telescope(chk, s, e2);
        }
        e2
    } else {
        e
    };
    Ok(Res::of(dsimp(chk, s, e)?))
}

/// `simpProj e`: `reduceProj?`, else the projection's structure simplified
/// ([`crate::rules::simp_proj_struct`]).
fn simp_proj<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let meta_cfg = s.meta_cfg;
    if let Some(r) = with_cfg(chk, meta_cfg, |chk| chk.reduce_proj(e))? {
        return Ok(Res::of(r));
    }
    crate::rules::simp_proj_struct(chk, s, e)
}

/// `simpProj`'s motive `fun s => e = s.i`, where the projection's type is free of the structure
/// (`withLocalDeclD `s`, `dependsOn`), else none. It is type correct there (`isTypeCorrect`): both
/// sides have the field's type, which mentions no structure.
pub(crate) fn proj_motive<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let ExprView::Proj(sn, i, st) = chk.st.expr_view(e) else {
        unreachable!("a projection")
    };
    let sty = crate::infer::infer_type(chk, st)?;
    crate::synth::scoped(chk, |chk| -> R<Option<ExprId>> {
        let n = name(chk, name!("s"));
        let x = open_binder(chk, n, sty, slean_term::BinderInfo::Default)?;
        let p = chk.st.mk_proj(sn, i, x);
        let pty = crate::infer::infer_type(chk, p)?;
        let pty = inst(chk, pty);
        let of_x = crate::assign::lctx_code(chk, x).expect("a variable");
        if crate::assign::depends_on(chk, &[pty], &[of_x]) {
            return Ok(None);
        }
        let eq = mk_eq(chk, e, p)?;
        let motive = mk_lambda_fvars(chk, &[x], eq, false)?;
        // (The check may unify the type of a metavariable in `e` with the one it is used at.)
        Ok(crate::check::is_type_correct(chk, motive)?.then_some(motive))
    })
}

/// `simp s` for the structure `s` of the projection `e`: `e` at the new structure
/// (`e.updateProj! r.expr`), and the proof `r.proof?` that it equals the old one.
pub(crate) fn simp_proj_arg<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<(ExprId, Option<ExprId>)> {
    let ExprView::Proj(sn, i, st) = chk.st.expr_view(e) else {
        unreachable!("a projection")
    };
    let r = simp(chk, s, st)?;
    let e_new = if r.expr == st {
        e
    } else {
        chk.st.mk_proj(sn, i, r.expr)
    };
    Ok((e_new, r.proof))
}

/// `e = e_new` by `Eq.ndrec` at the motive of [`proj_motive`], from `h` ([`simp_proj_arg`]).
pub(crate) fn proj_by_motive<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    e_new: ExprId,
    motive: ExprId,
    h: ExprId,
) -> R<Res> {
    let h1 = mk_eq_refl(chk, e)?;
    let proof = mk_eq_nd_rec(chk, motive, h1, h)?;
    Ok(Res {
        expr: e_new,
        proof: Some(proof),
        cache: true,
    })
}

/// `reduceFVar cfg thms e`
fn reduce_fvar<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let decl = crate::infer::fvar_decl(chk, e)?;
    let to_unfold = C::simp_let_decl_to_unfold(chk, e);
    let impl_detail = C::is_implementation_detail_fvar(chk, e);
    if s.cfg.zeta_delta || to_unfold || impl_detail {
        // `recordSimpTheorem (.fvar localDecl.fvarId)`
        if !s.cfg.zeta_delta && to_unfold {
            C::simp_record_fvar(chk, e);
        }
        // (`LocalDecl.value? (allowNondep := false)`: a `have` has none.)
        match decl.value {
            Some(v) => Ok(v),
            None => Ok(e),
        }
    } else {
        Ok(e)
    }
}

/// `simpApp e`
fn simp_app<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    if is_of_nat_nat_lit(chk, e) || is_of_scientific_lit(chk, e) || is_char_lit(chk, e) {
        return Ok(Res::of(e));
    }
    let args = slean_term::form::Form::head(&chk.st, e).1 as u64;
    chk.ctx
        .charge_heartbeats(crate::beats::SIMP_APP + crate::beats::SIMP_APP_ARG * args);
    congr(chk, s, e)
}

/// `isOfNatNatLit e`
fn is_of_nat_nat_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let (f, a) = chk.spine(e);
    let ExprView::Const(k, _) = chk.st.expr_view(f) else {
        return false;
    };
    k == name(chk, name!("OfNat.ofNat")) && a.len() >= 3 && is_raw_nat_lit(chk, a[1])
}

/// `isOfScientificLit e`
fn is_of_scientific_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !is_app_of_arity(chk, e, name!("OfScientific.ofScientific"), 5) {
        return false;
    }
    let (_, a) = chk.spine(e);
    is_raw_nat_lit(chk, a[4]) && is_raw_nat_lit(chk, a[2])
}

/// `isCharLit e`
fn is_char_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !is_app_of_arity(chk, e, name!("Char.ofNat"), 1) {
        return false;
    }
    let (_, a) = chk.spine(e);
    is_raw_nat_lit(chk, a[0])
}

/// `congr e`
fn congr<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let f = chk.st.app_head(e);
    if let ExprView::Const(c, _) = chk.st.expr_view(f) {
        for thm in C::simp_congr_theorems(chk, c) {
            if let Some(r) = try_simp_congr_theorem(chk, s, &thm, e)? {
                return Ok(r);
            }
        }
    }
    congr_default(chk, s, e)
}

/// `trySimpCongrTheorem? c e` (Lean/Meta/Tactic/Simp/Main.lean): under `withNewMCtxDepth` and
/// `withParent e`, the theorem's left-hand side unified with `e` (its extra arguments apart), each
/// hypothesis processed, the arguments synthesized, `congrArgs` of the extra arguments.
fn try_simp_congr_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    c: &CongrThm,
    e: ExprId,
) -> R<Option<Res>> {
    if s.diag {
        C::simp_record_congr(chk, c.name);
    }
    let parent = s.parent.replace(e);
    let r = crate::with_new_mctx_depth(chk, |chk| {
        trace::line(chk, Class::SimpDebugCongr, || {
            [Piece::Name(c.name), Piece::Text(", "), Piece::Term(e)]
        });
        // `mkConstWithFreshMVarLevels c.theoremName`
        let Some(n) = C::simp_universes_of_whole(chk, c.name) else {
            return crate::error::throw(chk, crate::Throw::UnknownConstant(c.name));
        };
        let us: Vec<LevelId> = (0..n)
            .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
            .collect();
        let ls = chk.st.intern_levels(&us);
        let thm = chk.st.mk_const(c.name, ls);
        let thm_ty = crate::infer::infer_type(chk, thm)?;
        // `thmType.hasBinderNameHint`: each hypothesis's type is resolved before it is processed.
        let hint = has_binder_name_hint(chk, thm_ty);
        let (xs, bis, ty) = forall_meta_telescope_reducing(chk, thm_ty)?;
        let hypotheses = c.hypotheses_pos.iter().map(|p| p.of(&xs).copied());
        let Some(hypotheses) = hypotheses.collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        let is_iff = is_app_of(chk, ty, name!("Iff"));
        let lhs = left_side(chk, ty);
        let rhs = app_arg(chk, ty);
        let num_args = chk.st.app_num_args(lhs);
        let (ef, eargs) = chk.spine(e);
        let (e1, extra) = if eargs.len() > num_args {
            (
                chk.st.mk_apps(ef, &eargs[..num_args]),
                eargs[num_args..].to_vec(),
            )
        } else {
            (e, Vec::new())
        };
        if !with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, lhs, e1))? {
            return Ok(None);
        }
        let mut modified = false;
        for h in hypotheses {
            let h_ty = crate::infer::infer_type(chk, h)?;
            let h_ty = inst(chk, h_ty);
            // `hType.resolveBinderNameHint`
            let h_ty = if hint {
                handed(
                    C::simp_resolve_binder_name_hint(chk, h_ty)?,
                    "simp: a @[congr] theorem's binder name hint",
                )?
            } else {
                h_ty
            };
            // `try … catch _ => return none`: an exception the closures it ran threw too, but a
            // runtime one.
            let processed = match process_congr_hypothesis(chk, s, h, h_ty) {
                Err(e) if crate::caught(chk, &e) => None,
                r => r?,
            };
            match processed {
                Some(true) => modified = true,
                Some(false) => {}
                // `catch _ => return none`
                None => {
                    trace::line(chk, Class::SimpCongr, || {
                        let (what, failed) = ("processCongrHypothesis ", " failed ");
                        let [what, failed] = [what, failed].map(Piece::Text);
                        [what, Piece::Name(c.name), failed, Piece::Term(h_ty)]
                    });
                    return Ok(None);
                }
            }
        }
        if !modified {
            trace::line(chk, Class::SimpCongr, || {
                [Piece::Name(c.name), Piece::Text(" not modified")]
            });
            return Ok(None);
        }
        if !synthesize_args(chk, s, ThmId::Decl(c.name), &xs, &bis)? {
            trace::line(chk, Class::SimpCongr, || {
                [Piece::Name(c.name), Piece::Text(" synthesizeArgs failed")]
            });
            return Ok(None);
        }
        let e_new = inst(chk, rhs);
        let p = chk.st.mk_apps(thm, &xs);
        let mut proof = inst(chk, p);
        if is_iff {
            proof = step_app_m(chk, name!("propext"), &[proof])?;
        }
        if has_assignable_mvar(chk, proof)? || has_assignable_mvar(chk, e_new)? {
            trace::line(chk, Class::SimpCongr, || {
                [
                    Piece::Name(c.name),
                    Piece::Text(" has unassigned metavariables"),
                ]
            });
            return Ok(None);
        }
        let r = Res {
            expr: e_new,
            proof: Some(proof),
            cache: true,
        };
        congr_args(chk, s, r, &extra).map(Some)
    });
    s.parent = parent;
    r
}

/// `processCongrHypothesis h hType`: whether it made progress, `None` where Lean throws (the
/// theorem then does not apply: its caller catches it).
fn process_congr_hypothesis<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    h: ExprId,
    h_ty: ExprId,
) -> R<Option<bool>> {
    // `forallTelescopeReducing hType`
    crate::synth::telescope_reducing(chk, h_ty, false, |chk, xs, body| {
        with_new_lemmas(chk, s, xs, |chk, s| {
            let lhs = left_side(chk, body);
            let lhs = inst(chk, lhs);
            let r = simp(chk, s, lhs)?;
            let rhs = app_arg(chk, body);
            let (m, zs) = chk.spine(rhs);
            let val = mk_lambda_fvars(chk, &zs, r.expr, false)?;
            if !with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, m, val))? {
                return Ok(None);
            }
            let mut proof = get_proof(chk, r)?;
            if is_app_of(chk, body, name!("Iff")) {
                proof = mk_iff_of_eq(chk, proof)?;
            }
            let l = mk_lambda_fvars(chk, xs, proof, false)?;
            if !crate::defeq::is_def_eq(chk, h, l)? {
                return Ok(None);
            }
            Ok(Some(
                r.proof.is_some() || (!xs.is_empty() && !crate::defeq::eqv(chk, lhs, r.expr)),
            ))
        })
    })
}

/// `congrArgs r args` (Lean/Meta/Tactic/Simp/Types.lean)
fn congr_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    r: Res,
    args: &[ExprId],
) -> R<Res> {
    if args.is_empty() {
        return Ok(r);
    }
    let infos = crate::funinfo::full_fun_info(chk, r.expr, args.len())?;
    let mut r = r;
    for (i, &a) in args.iter().enumerate() {
        trace_app(chk, &infos, i, a);
        r = match infos.params.get(i) {
            Some(info) if info.info.is_instance && (!s.cfg.instances || s.cfg.ground) => {
                mk_congr_fun_res(chk, r, a)?
            }
            Some(info) if !info.has_fwd_deps => {
                let ra = simp(chk, s, a)?;
                mk_congr_res(chk, r, ra)?
            }
            _ => {
                if fn_type_is_arrow(chk, r.expr)? {
                    let ra = simp(chk, s, a)?;
                    mk_congr_res(chk, r, ra)?
                } else {
                    let a2 = dsimp(chk, s, a)?;
                    mk_congr_fun_res(chk, r, a2)?
                }
            }
        };
    }
    Ok(r)
}

/// `trace[Debug.Meta.Tactic.simp] "app [{i}] …"` of the argument `a`, where the function has such a parameter.
fn trace_app<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    infos: &crate::funinfo::FunInfo,
    i: usize,
    a: ExprId,
) {
    let Some(info) = infos.params.get(i) else {
        return;
    };
    trace::line(chk, Class::SimpDebug, || {
        let texts = ["app [", "] ", " ", " hasFwdDeps: "];
        let [app, at, of, deps] = texts.map(Piece::Text);
        let (i, n) = (
            Piece::Number(i.into()),
            Piece::Number(infos.params.len().into()),
        );
        let has = Piece::Text(if info.has_fwd_deps { "true" } else { "false" });
        [app, i, at, n, of, Piece::Term(a), deps, has]
    });
}

/// `mkCongrFun r a` (Types.lean)
fn mk_congr_fun_res<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, a: ExprId) -> R<Res> {
    let e = chk.st.mk_app(r.expr, a);
    match r.proof {
        None => Ok(Res::of(e)),
        Some(h) => Ok(Res {
            expr: e,
            proof: Some(step_congr_fun(chk, h, a)?),
            cache: true,
        }),
    }
}

/// `mkCongr r₁ r₂` (Types.lean)
fn mk_congr_res<C: SimpHost>(chk: &mut Checker<'_, C>, r1: Res, r2: Res) -> R<Res> {
    let e = chk.st.mk_app(r1.expr, r2.expr);
    let p = match (r1.proof, r2.proof) {
        (None, None) => return Ok(Res::of(e)),
        (Some(h), None) => step_congr_fun(chk, h, r2.expr)?,
        (None, Some(h)) => {
            chk.ctx.charge_heartbeats(crate::beats::SIMP_CONGR);
            mk_congr_arg(chk, r1.expr, h)?
        }
        (Some(h1), Some(h2)) => mk_congr(chk, h1, h2)?,
    };
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

/// `congrDefault e`
fn congr_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    if let Some(r) = try_auto_congr_theorem(chk, s, e)? {
        // `result.mkEqTrans (← visitFn result.expr)`
        let r2 = visit_fn(chk, s, r.expr)?;
        return res_trans(chk, r, r2);
    }
    // `withParent e <| simpAppUsingCongr e`
    let parent = s.parent.replace(e);
    let r = simp_app_using_congr(chk, s, e);
    s.parent = parent;
    r
}

/// `visitFn e` (Lean/Meta/Tactic/Simp/Main.lean): the head simplified, `congrFun` over the
/// arguments.
fn visit_fn<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let (f, args) = chk.spine(e);
    let f_new = simp(chk, s, f)?;
    if crate::defeq::eqv(chk, f_new.expr, f) {
        return Ok(Res::of(e));
    }
    let e_new = chk.st.mk_apps(f_new.expr, &args);
    let Some(mut proof) = f_new.proof else {
        return Ok(Res::of(e_new));
    };
    for &a in &args {
        proof = step_congr_fun(chk, proof, a)?;
    }
    Ok(Res {
        expr: e_new,
        proof: Some(proof),
        cache: true,
    })
}

/// `Simp.mkCongrSimp? f` (Lean/Meta/Tactic/Simp/Types.lean): `congrCache`'s, or made here and kept there.
fn mk_congr_simp<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    f: ExprId,
) -> R<Option<std::rc::Rc<CongrTheorem>>> {
    if let ExprView::Const(c, _) = chk.st.expr_view(f)
        && C::is_matcher(chk, c)
    {
        return Ok(None);
    }
    let key = crate::eqv_key_of(chk, f);
    if let Some(t) = s.congr_cache.get(&key) {
        return Ok(t.clone());
    }
    let t = match C::simp_congr_cached(chk, f) {
        Some(t) => t.map(std::rc::Rc::new),
        None => {
            let t = new_congr_simp(chk, s, f)?.map(std::rc::Rc::new);
            s.congr_new.push((f, t.clone()));
            t
        }
    };
    s.congr_cache.insert(key, t.clone());
    Ok(t)
}

/// `Simp.mkCongrSimp?.go?`: none where every argument is `fixed` or `eq`, since `congr`, `congrArg` and `congrFun` give a
/// shorter proof. With `congrConsts` a constant's `congr_simp` theorem, if its kinds are these.
fn new_congr_simp<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    f: ExprId,
) -> R<Option<CongrTheorem>> {
    let info = crate::funinfo::full_fun_info(chk, f, usize::MAX)?;
    let kinds = congr_simp_kinds(chk, f, &info)?;
    let simple = |k: &CongrArgKind| matches!(k, CongrArgKind::Fixed | CongrArgKind::Eq);
    if kinds.iter().all(simple) {
        return Ok(None);
    }
    if let ExprView::Const(c, us) = chk.st.expr_view(f)
        && s.cfg.congr_consts
        && let Some(of_const) = C::simp_congr_simp_const(chk, c)?
    {
        let proof = chk.st.mk_const(of_const.thm, us);
        let ty = crate::infer::infer_type(chk, proof)?;
        let same = of_const.kinds == kinds;
        trace::line(chk, Class::CongrThm, || {
            let what = match same {
                true => ["used global `", "`"],
                false => [
                    "argKind mismatch while generating congr_simp theorem for `",
                    "`",
                ],
            };
            let of = match same {
                true => Piece::Term(proof),
                false => Piece::Name(c),
            };
            let [before, after] = what.map(Piece::Text);
            [before, of, after]
        });
        if same {
            return Ok(Some(CongrTheorem { ty, proof, kinds }));
        }
    }
    mk_congr_simp_core(chk, f, &info, &kinds, true)
}

/// `tryAutoCongrTheorem? e` (Lean/Meta/Tactic/Simp/Types.lean), with `mkCongrSimp?`'s theorem.
fn try_auto_congr_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<Res>> {
    let (f, args) = chk.spine(e);
    let Some(thm) = mk_congr_simp(chk, s, f)? else {
        return Ok(None);
    };
    let (proof0, mut ty, kinds) = (thm.proof, thm.ty, &thm.kinds);
    if kinds.len() != args.len() {
        return Ok(None);
    }
    let infos = crate::funinfo::full_fun_info(chk, f, args.len())?;
    let (mut simplified, mut has_proof, mut has_cast) = (false, false, false);
    let mut args_new: Vec<ExprId> = Vec::with_capacity(args.len());
    let mut arg_results: Vec<Res> = Vec::new();
    for (i, (&a, &k)) in args.iter().zip(kinds).enumerate() {
        if s.cfg.ground && infos.params.get(i).is_some_and(|p| p.info.is_instance) {
            args_new.push(a);
            continue;
        }
        match k {
            CongrArgKind::Fixed => {
                let a2 = dsimp(chk, s, a)?;
                if !crate::defeq::eqv(chk, a, a2) {
                    simplified = true;
                }
                args_new.push(a2);
            }
            CongrArgKind::Cast => {
                has_cast = true;
                args_new.push(a);
            }
            CongrArgKind::SubsingletonInst => args_new.push(a),
            // (A program can put such a theorem into the cache.)
            CongrArgKind::HEq | CongrArgKind::FixedNoParam => C::report_panic(NO_KIND_TO_VISIT),
            CongrArgKind::Eq => {
                let r = simp(chk, s, a)?;
                if r.proof.is_some() {
                    has_proof = true;
                }
                if !crate::defeq::eqv(chk, a, r.expr) {
                    simplified = true;
                }
                args_new.push(r.expr);
                arg_results.push(r);
            }
        }
    }
    if !simplified {
        return Ok(Some(Res::of(e)));
    }
    if !has_proof && !has_cast {
        return Ok(Some(Res::of(chk.st.mk_apps(f, &args_new))));
    }
    let mut proof = proof0;
    let mut subst: Vec<ExprId> = Vec::new();
    let mut j = 0;
    for ((&a, &a_new), &k) in args.iter().zip(&args_new).zip(kinds) {
        proof = chk.st.mk_app(proof, a);
        ty = binding_body(chk, ty);
        match k {
            CongrArgKind::Fixed => subst.push(a_new),
            CongrArgKind::HEq | CongrArgKind::FixedNoParam => C::report_panic(NO_KIND_TO_PROVE),
            CongrArgKind::Cast => subst.push(a),
            CongrArgKind::SubsingletonInst => {
                subst.push(a);
                let d = binding_domain(chk, ty);
                let cls_new = chk.instantiate_rev(d, &subst);
                let at = crate::infer::infer_type(chk, a)?;
                let inst_new = if crate::defeq::is_def_eq(chk, at, cls_new)? {
                    a
                } else {
                    match C::simp_synth_instance(chk, cls_new)? {
                        Some(v) => v,
                        None => {
                            trace::line(chk, Class::SimpCongr, || {
                                let what = "failed to synthesize instance";
                                [Piece::Text(what), Piece::Indented(cls_new)]
                            });
                            return Ok(None);
                        }
                    }
                };
                proof = chk.st.mk_app(proof, inst_new);
                subst.push(inst_new);
                ty = binding_body(chk, ty);
            }
            CongrArgKind::Eq => {
                subst.push(a);
                // (Under `ground` an instance that has an equation has no result of its own.)
                let r = match arg_results.get(j) {
                    Some(&r) => r,
                    None => Res::of(C::out_of_bounds(chk)),
                };
                j += 1;
                let ap = get_proof_prime(chk, a, r)?;
                proof = chk.st.mk_apps(proof, &[r.expr, ap]);
                subst.push(r.expr);
                subst.push(ap);
                let t1 = binding_body(chk, ty);
                ty = binding_body(chk, t1);
            }
        }
    }
    let t = chk.instantiate_rev(ty, &subst);
    let Some((_, _, rhs)) = eq_q(chk, t) else {
        C::report_panic(NO_EQUATION);
        return Ok(None);
    };
    let rhs = if has_cast {
        remove_unnecessary_casts(chk, rhs)
    } else {
        rhs
    };
    Ok(Some(if has_proof {
        Res {
            expr: rhs,
            proof: Some(proof),
            cache: true,
        }
    } else {
        Res::of(rhs)
    }))
}

/// `Result.getProof' source r` (Types.lean): the proof, `Eq.refl r.expr` when the terms are
/// definitionally equal at the call's transparency, else that reflexivity under an `id` type hint
/// (`mkExpectedTypeHint`).
fn get_proof_prime<C: SimpHost>(chk: &mut Checker<'_, C>, source: ExprId, r: Res) -> R<ExprId> {
    if let Some(p) = r.proof {
        return Ok(p);
    }
    if crate::defeq::is_def_eq(chk, source, r.expr)? {
        return mk_eq_refl(chk, r.expr);
    }
    let refl = mk_eq_refl(chk, r.expr)?;
    let eq = mk_eq(chk, source, r.expr)?;
    // `mkExpectedTypeHint refl eq`: `@id eq refl`
    let v = get_level(chk, eq)?;
    let idn = name(chk, name!("id"));
    let ls = chk.st.intern_levels(&[v]);
    let idc = chk.st.mk_const(idn, ls);
    Ok(chk.st.mk_apps(idc, &[eq, refl]))
}

/// `removeUnnecessaryCasts e` (Types.lean): each argument that is `Eq.rec`/`Eq.ndrec` (six
/// arguments) of an `Eq.refl` proof replaced by its cast term, repeatedly.
fn remove_unnecessary_casts<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let (f, mut args) = chk.spine(e);
    let mut modified = false;
    for i in 0..args.len() {
        let mut a = args[i];
        while is_dummy_eq_rec(chk, a) {
            let (_, ra) = chk.spine(a);
            a = ra[3];
            modified = true;
        }
        args[i] = a;
    }
    if modified {
        chk.st.mk_apps(f, &args)
    } else {
        e
    }
}

/// `isDummyEqRec e`: `Eq.rec`/`Eq.ndrec` of six arguments whose last is an `Eq.refl` application.
fn is_dummy_eq_rec<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !(is_app_of_arity(chk, e, name!("Eq.rec"), 6)
        || is_app_of_arity(chk, e, name!("Eq.ndrec"), 6))
    {
        return false;
    }
    let ExprView::App(_, last) = chk.st.expr_view(e) else {
        return false;
    };
    is_app_of(chk, last, name!("Eq.refl"))
}

/// `simpAppUsingCongr e`
fn simp_app_using_congr<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let (f, args) = chk.spine(e);
    let infos = crate::funinfo::full_fun_info(chk, f, args.len())?;
    visit_app(chk, s, e, f, &infos, args.len())
}

/// `simpAppUsingCongr.visit e i`
fn visit_app<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    f0: ExprId,
    infos: &crate::funinfo::FunInfo,
    i: usize,
) -> R<Res> {
    if i == 0 {
        return simp(chk, s, f0);
    }
    C::check_system_at(chk, crate::beats::SIMP_ARG, "simp")?;
    let i = i - 1;
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let fr = visit_app(chk, s, f, f0, infos, i)?;
    trace_app(chk, infos, i, a);
    if let Some(info) = infos.params.get(i) {
        if info.info.is_instance && (!s.cfg.instances || s.cfg.ground) {
            mk_congr_fun_prime(chk, e, fr, a)
        } else if !info.has_fwd_deps {
            let ra = simp(chk, s, a)?;
            mk_congr_prime(chk, e, fr, ra)
        } else if fn_type_is_arrow(chk, f)? {
            let ra = simp(chk, s, a)?;
            mk_congr_prime(chk, e, fr, ra)
        } else {
            let a2 = dsimp(chk, s, a)?;
            mk_congr_fun_prime(chk, e, fr, a2)
        }
    } else if fn_type_is_arrow(chk, f)? {
        let ra = simp(chk, s, a)?;
        mk_congr_prime(chk, e, fr, ra)
    } else {
        let a2 = dsimp(chk, s, a)?;
        mk_congr_fun_prime(chk, e, fr, a2)
    }
}

/// `(← whnfD (← inferType f)).isArrow`
fn fn_type_is_arrow<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId) -> R<bool> {
    let ty = app_builder::infer(chk, f)?;
    Ok(match chk.st.expr_view(ty) {
        ExprView::Pi(_, _, b, _) => !chk.has_loose_bvar(b, 0),
        _ => false,
    })
}

/// `reduceProjFn? e` (Lean/Meta/Tactic/Simp/Main.lean)
fn reduce_proj_fn<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    meta_cfg: Config,
    e: ExprId,
) -> R<Option<ExprId>> {
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    let Some(pi) = C::projection_info(chk, c) else {
        return Ok(None);
    };
    // `reduceProjCont?`: `reduceProj?` on the unfolded term's head, its arguments put back.
    let cont = |chk: &mut Checker<'_, C>, e2: Option<ExprId>| -> R<Option<ExprId>> {
        let Some(e2) = e2 else {
            return Ok(None);
        };
        let (h, args) = chk.spine(e2);
        match with_cfg(chk, meta_cfg, |chk| chk.reduce_proj(h))? {
            Some(f) => Ok(Some(chk.st.mk_apps(f, &args))),
            None => Ok(None),
        }
    };
    if pi.from_class {
        if C::simp_decl_to_unfold(chk, c) {
            // The user asked to unfold it: `withReducibleAndInstances <| unfoldDefinition? e`,
            // recorded when it unfolds.
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Instances;
            let e2 = with_cfg(chk, cfg, |chk| crate::defeq::unfold_definition(chk, e))?;
            if e2.is_some() {
                C::simp_record_decl(chk, c);
            }
            return Ok(e2);
        }
        let (_, args) = chk.spine(e);
        let Some(&major) = pi.num_params.of(&args) else {
            return Ok(None);
        };
        if crate::ctor::constructor_app(chk, major)?.is_none() {
            return Ok(None);
        }
        // With `backward.whnf.reducibleClassField` the unfolding already reduced the projection.
        let e2 = unfold_definition_any(chk, e, c)?;
        if C::reducible_class_field(chk) {
            Ok(e2)
        } else {
            cont(chk, e2)
        }
    } else {
        let e2 = crate::defeq::unfold_definition(chk, e)?;
        cont(chk, e2)
    }
}

/// `reduceStep e`
fn reduce_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let f = chk.st.app_head(e);
    if let ExprView::MVar(_) = chk.st.expr_view(f) {
        return Ok(inst(chk, e));
    }
    let cfg = s.cfg.clone();
    let meta_cfg = s.meta_cfg;
    with_cfg(chk, meta_cfg, |chk| {
        if cfg.beta && crate::assign::is_head_beta_target_fn(chk, f) {
            // `f.betaRev e.getAppRevArgs`.
            let (f, args) = chk.spine(e);
            return Ok(crate::beta_rev(chk, f, &args, false));
        }
        if cfg.proj {
            if let Some(r) = chk.reduce_proj(e)? {
                return Ok(r);
            }
            if let Some(r) = reduce_proj_fn(chk, meta_cfg, e)? {
                return Ok(r);
            }
        }
        // `reduceRecMatcher? e`: a matcher's application, a recursor's or a quotient's on a
        // constructor, an auxiliary recursor (`casesOn`, ...) or `noConfusion` unfolded: Meta's
        // `whnfCore` reductions the kernel does not know.
        if cfg.iota
            && let Some(r) = reduce_rec_matcher(chk, e)?
        {
            return Ok(r);
        }
        // `zeta` (a `have` too under `zetaHave`): `expandLet b #[v]`; else under `zetaUnused`,
        // a body that does not use the variable: `consumeUnusedLet b`.
        if let ExprView::Let(_, _, v, b, nondep) = chk.st.expr_view(e) {
            if cfg.zeta && (!nondep || cfg.zeta_have) {
                return Ok(expand_let(chk, b, vec![v], cfg.zeta_have));
            }
            if cfg.zeta_unused && chk.st.expr(b).loose_bvar_range() == 0 {
                return Ok(consume_unused_let(chk, b));
            }
        }
        match unfold(chk, &cfg, e)? {
            Some(e2) => {
                let f = chk.st.app_head(e);
                trace::line(chk, Class::SimpRewrite, || {
                    let [what, of, to] = ["unfold ", ", ", " ==> "].map(Piece::Text);
                    [
                        what,
                        Piece::Const(f),
                        of,
                        Piece::Term(e),
                        to,
                        Piece::Term(e2),
                    ]
                });
                Ok(e2)
            }
            None => fold_raw_nat_lit(chk, e),
        }
    })
}

/// `reduceRecMatcher? e` (Lean/Meta/WHNF.lean): the metadata around `e` consumed, one step of an
/// application headed by a matcher, a recursor, `Quot`'s or an auxiliary definition.
pub fn reduce_rec_matcher<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let e = crate::offset::consume_mdata(chk, e);
    if !matches!(chk.st.expr_view(e), ExprView::App(..)) {
        return Ok(None);
    }
    C::reduce_app(chk, e, false)
}

/// `expandLet e vs zetaHave` (Lean/Meta/WHNF.lean): the `let`s (and `have`s under `zetaHave`) at
/// the head of `e` instantiated with their values, `vs` the outer ones'.
fn expand_let<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    mut e: ExprId,
    mut vs: Vec<ExprId>,
    zeta_have: bool,
) -> ExprId {
    loop {
        match chk.st.expr_view(e) {
            ExprView::Let(_, _, v, b, nondep) if !nondep || zeta_have => {
                let v = chk.instantiate_rev(v, &vs);
                vs.push(v);
                e = b;
            }
            _ => return chk.instantiate_rev(e, &vs),
        }
    }
}

/// `consumeUnusedLet e (consumeNondep := false)` (Lean/Meta/WHNF.lean): the `let`s at the head of
/// `e` whose bodies have no loose bound variable dropped (not `have`s).
fn consume_unused_let<C: SimpHost>(chk: &mut Checker<'_, C>, mut e: ExprId) -> ExprId {
    while let ExprView::Let(_, _, _, b, nondep) = chk.st.expr_view(e) {
        if chk.st.expr(b).loose_bvar_range() > 0 || nondep {
            break;
        }
        e = b;
    }
    e
}

/// `reduce e`
fn reduce<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    chk.with_inc_rec_depth(|chk| {
        let e2 = reduce_step(chk, s, e)?;
        if crate::defeq::eqv(chk, e2, e) {
            Ok(e2)
        } else {
            trace_change(chk, Class::SimpDebug, "reduce ", e, e2);
            reduce(chk, s, e2)
        }
    })
}

/// `foldRawNatLit e`: a raw literal as its `OfNat.ofNat` form (`toExpr n`: `mkNatLit n`), unless
/// `OfNat.ofNat` is to unfold (issue #788).
fn fold_raw_nat_lit<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    if let Some(n) = crate::simp_arith::raw_nat(chk, e) {
        let ofnat = name(chk, name!("OfNat.ofNat"));
        if !C::simp_decl_to_unfold(chk, ofnat) {
            return Ok(crate::offset::mk_nat_lit(chk, &n));
        }
    }
    Ok(e)
}

/// `unfold? e`
fn unfold<C: SimpHost>(chk: &mut Checker<'_, C>, cfg: &SimpConfig, e: ExprId) -> R<Option<ExprId>> {
    let (f, args) = chk.spine(e);
    let ExprView::Const(fname, _) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    if C::projection_info(chk, fname).is_some() {
        return Ok(None);
    }
    if cfg.auto_unfold {
        // `ctx.simpTheorems.isErased (.decl fName)`
        if C::simp_decl_erased(chk, fname) {
            return Ok(None);
        }
        let r = if C::simp_has_smart_unfolding_decl(chk, fname) {
            unfold_definition_any(chk, e, fname)?
        } else if is_match_def(chk, fname) {
            let Some(v) = unfold_definition_any(chk, e, fname)? else {
                return Ok(None);
            };
            handed(
                C::simp_reduce_matcher(chk, v)?,
                "simp: autoUnfold's reduceMatcher?",
            )?
        } else {
            None
        };
        if r.is_some() {
            // `recordSimpTheorem (.decl fName)`
            C::simp_record_decl(chk, fname);
        }
        return Ok(r);
    }
    if !C::simp_decl_to_unfold(chk, fname) {
        return Ok(None);
    }
    // `unfoldDeclToUnfold?`: a partial application is not unfolded (issue #2042) unless
    // `unfoldPartialApp` or smart unfolding.
    if !cfg.unfold_partial_app && !C::simp_smart_unfolding(chk, fname) {
        // `cinfo.value?`, its `getNumHeadLambdas` (through metadata).
        let Some(mut v) = chk.constant_value(fname) else {
            return Ok(None);
        };
        let mut arity = 0;
        loop {
            match chk.st.expr_view(v) {
                ExprView::Lam(_, _, b, _) => {
                    arity += 1;
                    v = b;
                }
                ExprView::MData(_, b) => v = b,
                _ => break,
            }
        }
        if arity > args.len() {
            return Ok(None);
        }
    }
    let r = unfold_definition_any(chk, e, fname)?;
    if r.is_some() {
        // `recordSimpTheorem (.decl fName)`
        C::simp_record_decl(chk, fname);
    }
    Ok(r)
}

/// `isMatchDef fName` (Simp/Main.lean): a definition whose value, past its `fun`s, is a matcher's
/// application.
fn is_match_def<C: SimpHost>(chk: &mut Checker<'_, C>, fname: NameId) -> bool {
    let Some(mut v) = chk.constant_value(fname) else {
        return false;
    };
    while let ExprView::Lam(_, _, b, _) = chk.st.expr_view(v) {
        v = b;
    }
    matches!(chk.st.expr_view(chk.st.app_head(v)), ExprView::Const(c, _) if C::is_matcher(chk, c))
}

/// `unfoldDefinitionAny? e` (Simp/Main.lean) of `e`, headed by the constant `fname`: whatever the
/// transparency, but an irreducible definition is never unfolded, which Mathlib's `irreducible_def`
/// relies on (its `foo_def` equation rewrites instead).
fn unfold_definition_any<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    fname: NameId,
) -> R<Option<ExprId>> {
    if C::simp_is_irreducible(chk, fname) {
        return Ok(None);
    }
    C::with_ignore_transparency(chk, |chk| crate::defeq::unfold_definition(chk, e))
}

/// `simpMatch e` (Rewrite.lean): with `iota`, `reduceRecMatcher?` at the meta configuration,
/// then a matcher's discriminants (`simpMatchDiscrs?`), then its equation theorems
/// (`simpMatchCore`) when the environment has them (`Match.getEquationsFor` would make them
/// otherwise: declined).
fn simp_match<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Option<Step>> {
    if !s.cfg.iota {
        return Ok(None);
    }
    if let Some(r) = with_cfg(chk, s.meta_cfg, |chk| reduce_rec_matcher(chk, e))? {
        return Ok(Some(Step::Visit(Res::of(r))));
    }
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    if !C::is_matcher(chk, c) {
        return Ok(None);
    }
    let (Some((prefix, ndiscrs)), Some(arity)) =
        (C::matcher_discrs(chk, c), C::matcher_arity(chk, c))
    else {
        return decline("simp: simpMatch without the matcher's information");
    };
    if let Some(r) = simp_match_discrs(chk, s, e, prefix, ndiscrs, arity)? {
        return Ok(Some(Step::Visit(r)));
    }
    Ok(simp_match_core(chk, s, e, c)?.map(Step::Visit))
}

/// `simpMatchCore matcherName e`: each equation theorem of the matcher `c` by `withReducible <|
/// tryTheorem? e thm` (extra arguments retried), the first that applies, those [`crate::rules`]
/// rules out passed over.
pub fn simp_match_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    c: NameId,
) -> R<Option<Res>> {
    let discrs = crate::rules::MatchDiscrs::of(chk, c, e)?;
    let eqns = C::simp_match_eqns(chk, c)?;
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    for thm in eqns {
        if discrs.rule_out(chk, &thm)? {
            continue;
        }
        if let Some(r) = with_cfg(chk, cfg, |chk| try_theorem(chk, s, e, &thm))? {
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `simpMatchDiscrs? info e`: the discriminants simplified (`simp` where no later argument
/// depends on them or the function is an arrow there, else `dsimp`), if one changed.
pub fn simp_match_discrs<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    prefix: Cut,
    ndiscrs: Cut,
    arity: Cut,
) -> R<Option<Res>> {
    let (head, all) = chk.spine(e);
    if arity > all.len() {
        return Ok(None);
    }
    let (first, args) = all.split_at(prefix.min(all.len()));
    // `e.stripArgsN n`
    let f = chk.st.mk_apps(head, first);
    let infos = crate::funinfo::full_fun_info(chk, f, args.len())?;
    let mut r = Res::of(f);
    let mut modified = false;
    for (i, &arg) in ndiscrs.take(args.iter().enumerate()) {
        let no_fwd = i < infos.params.len() && !infos.params[i].has_fwd_deps;
        let simp_it = no_fwd || {
            let t = app_builder::infer(chk, r.expr)?;
            arrow_q(chk, t).is_some()
        };
        if simp_it {
            let a2 = simp(chk, s, arg)?;
            if !crate::defeq::eqv(chk, a2.expr, arg) {
                modified = true;
            }
            r = mk_congr_res(chk, r, a2)?;
        } else {
            let a2 = dsimp(chk, s, arg)?;
            if !crate::defeq::eqv(chk, a2, arg) {
                modified = true;
            }
            r = mk_congr_fun_res(chk, r, a2)?;
        }
    }
    if !modified {
        return Ok(None);
    }
    for &a in ndiscrs.skip(args) {
        r = mk_congr_fun_res(chk, r, a)?;
    }
    Ok(Some(r))
}

/// `tryAutoCongrTheorem?`'s `unreachable!`s: a kind of argument that `mkCongrSimpCore?` never gives, where the arguments are
/// simplified and where the proof is made, and a congruence theorem that states no equation. Lean goes on after each.
const NO_KIND_TO_VISIT: &str = "PANIC at Lean.Meta.Simp.tryAutoCongrTheorem? Lean.Meta.Tactic.Simp.Types:843:11: unreachable code has been reached";
const NO_KIND_TO_PROVE: &str = "PANIC at Lean.Meta.Simp.tryAutoCongrTheorem? Lean.Meta.Tactic.Simp.Types:910:11: unreachable code has been reached";
const NO_EQUATION: &str = "PANIC at Lean.Meta.Simp.tryAutoCongrTheorem? Lean.Meta.Tactic.Simp.Types:911:61: unreachable code has been reached";

/// `e.appFn!`, and what Lean goes on with after its panic where `e` is no application.
fn app_fn<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::App(f, _) => f,
        _ => C::part_panic(chk, crate::Part::Fn),
    }
}

/// `e.appArg!`, as [`app_fn`].
fn app_arg<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::App(_, a) => a,
        _ => C::part_panic(chk, crate::Part::Arg),
    }
}

/// `e.bindingDomain!`, as [`app_fn`].
fn binding_domain<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, d, _, _) | ExprView::Lam(_, d, _, _) => d,
        _ => C::part_panic(chk, crate::Part::Domain),
    }
}

/// `e.bindingBody!`, as [`app_fn`].
fn binding_body<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, _, b, _) | ExprView::Lam(_, _, b, _) => b,
        _ => C::part_panic(chk, crate::Part::Body),
    }
}

/// `type.appFn!.appArg!`: the left side of a theorem's type. Lean doesn't look whether it's an equation.
fn left_side<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> ExprId {
    let f = app_fn(chk, ty);
    app_arg(chk, f)
}

/// The answer of a call into Lean, or a decline `why` where the call could not be made.
fn handed<T>(r: Option<T>, why: &'static str) -> R<T> {
    match r {
        Some(r) => Ok(r),
        None => decline(why),
    }
}

/// `pre e`: with the default methods `preDefault` (`rewritePre`, `simpMatch`, the simprocs and
/// `simpUsingDecide`), other methods' `pre` run by Lean.
fn pre<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if s.custom_methods {
        let step = with_lean(chk, s, false, |chk, ctx| {
            C::simp_methods_step(chk, false, e, ctx)
        });
        return handed(step?, "simp: the methods' pre");
    }
    pre_default(chk, s, e)
}

/// `preDefault s e` (`preSEval s e` under `seval`).
fn pre_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    // `rewritePre`
    for i in 0..theorem_sets(chk, s) {
        chk.ctx.called(crate::beats::SIMP_PRE);
        if let Some(r) = rewrite(chk, s, e, i, false, "pre", false)? {
            return Ok(Step::Visit(r));
        }
    }
    if let Some(step) = simp_match(chk, s, e)? {
        return Ok(step);
    }
    // `userPreSimprocs >> simpUsingDecide` (`preSEval`: `userPreSimprocs`).
    let step = simproc::user_simprocs(chk, s, e, false)?.unwrap_or(Step::Continue(None));
    if s.seval {
        return Ok(step);
    }
    and_then(chk, s, e, step, |chk, s, e| {
        simproc::simp_using_decide(chk, s, e)
    })
}

/// `f >> g` (`Simproc.andThen`) after `f`'s step at `e`: `g` on a `.continue`'s term, composed
/// with its result (`mkEqTransResultStep`); `f`'s `.done` or `.visit` stands.
fn and_then<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    step: Step,
    g: impl FnOnce(&mut Checker<'_, C>, &mut Simp, ExprId) -> R<Step>,
) -> R<Step> {
    match step {
        Step::Continue(None) => g(chk, s, e),
        Step::Continue(Some(r)) => {
            let step = g(chk, s, r.expr)?;
            mk_eq_trans_result_step(chk, r, step)
        }
        step => Ok(step),
    }
}

/// `post e`: with the default methods `postDefault` (`rewritePost`, the simprocs, `simpGround`,
/// `simpArith` and `simpUsingDecide`), other methods' `post` run by Lean.
fn post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if s.custom_methods {
        let step = with_lean(chk, s, false, |chk, ctx| {
            C::simp_methods_step(chk, true, e, ctx)
        });
        return handed(step?, "simp: the methods' post");
    }
    post_default(chk, s, e)
}

/// `postDefault s e` (`postSEval s e` under `seval`).
fn post_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    for i in 0..theorem_sets(chk, s) {
        chk.ctx.called(crate::beats::SIMP_POST);
        if let Some(r) = rewrite(chk, s, e, i, true, "post", false)? {
            return Ok(Step::Visit(r));
        }
    }
    // `userPostSimprocs >> simpGround >> simpArith >> simpUsingDecide` (`postSEval`:
    // `userPostSimprocs >> sevalGround`).
    let step = simproc::user_simprocs(chk, s, e, true)?.unwrap_or(Step::Continue(None));
    if s.seval {
        return and_then(chk, s, e, step, seval_ground);
    }
    let step = and_then(chk, s, e, step, simp_ground_step)?;
    let step = and_then(chk, s, e, step, simp_arith_step)?;
    and_then(chk, s, e, step, |chk, s, e| {
        simproc::simp_using_decide(chk, s, e)
    })
}

/// `simpGround e` as a step (`ground` off: `.continue`): Lean's, whose `seval` runs `simp` with
/// the `seval` methods and theorems, the engine's again.
fn simp_ground_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if !s.cfg.ground {
        return Ok(Step::Continue(None));
    }
    let step = with_lean(chk, s, false, |chk, ctx| C::simp_ground(chk, e, ctx));
    handed(step?, "simp: simpGround")
}

/// `sevalGround e`: a ground application of a constant neither erased nor a matcher, rewritten
/// by the first of its equation theorems that applies (`getEqnsFor?`), or, without any, unfolded
/// (its value at its levels, beta reduced with `useZeta`).
fn seval_ground<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if chk.st.expr(e).has_expr_mvar() || chk.st.expr(e).has_fvar() {
        return Ok(Step::Continue(None));
    }
    let (f, args) = chk.spine(e);
    let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    if C::simp_decl_erased(chk, c) || C::is_matcher(chk, c) {
        return Ok(Step::Continue(None));
    }
    if let Some(eqns) = C::simp_ground_eqns(chk, c)? {
        for thm in eqns {
            if let Some(r) = try_theorem(chk, s, e, &thm)? {
                trace_change(chk, Class::SimpGround, "unfolded, ", e, r.expr);
                return Ok(Step::Visit(r));
            }
        }
        return Ok(Step::Continue(None));
    }
    // `e.isConst`: a constant that takes arguments is not unfolded.
    if args.is_empty() {
        let t = crate::infer::infer_type(chk, e)?;
        let mut cfg = chk.ctx.config();
        cfg.transparency = Transparency::Default;
        let t = with_cfg(chk, cfg, |chk| chk.whnf(t))?;
        if matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
            return Ok(Step::Continue(None));
        }
    }
    // `info.hasValue && info.levelParams.length == lvls.length`
    let Some(info) = chk.find_or_load_const(c) else {
        return Ok(Step::Continue(None));
    };
    let lps = info.cval().level_params.clone();
    let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
    let Some(value) = chk.constant_value(c) else {
        return Ok(Step::Continue(None));
    };
    if lps.len() != us.len() {
        return Ok(Step::Continue(None));
    }
    let body = chk.instantiate_level_params(value, &lps, &us);
    let e2 = crate::beta_rev(chk, body, &args, true);
    trace_change(chk, Class::SimpGround, "delta, ", e, e2);
    Ok(Step::Visit(Res::of(e2)))
}

/// `dischargeGround e`: `e` simplified (`seval`'s `simp`); at `True`, `mkOfEqTrue` of its proof.
fn discharge_ground<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let r = simp(chk, s, e)?;
    // `r.expr.isTrue`
    let t = chk.cleanup_annotations(r.expr);
    let tru = name(chk, name!("True"));
    if !matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == tru) {
        return Ok(None);
    }
    chk.ctx.charge_heartbeats(crate::beats::SIMP_APP_M);
    let h = get_proof(chk, r)?;
    mk_of_eq_true(chk, h).map(Some)
}

/// `simpArith e` as a step (`arith` off: `.continue`).
fn simp_arith_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if !s.cfg.arith {
        return Ok(Step::Continue(None));
    }
    Ok(match crate::simp_arith::simp_arith(chk, e, s.parent)? {
        crate::simp_arith::Arith::None => Step::Continue(None),
        crate::simp_arith::Arith::Visit(expr, proof) => Step::Visit(Res {
            expr,
            proof: Some(proof),
            cache: true,
        }),
        crate::simp_arith::Arith::Uncached => Step::Continue(Some(Res {
            expr: e,
            proof: None,
            cache: false,
        })),
    })
}

/// `mkEqTransResultStep r s`
fn mk_eq_trans_result_step<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, s: Step) -> R<Step> {
    Ok(match s {
        Step::Done(r2) => Step::Done(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?),
        Step::Visit(r2) => Step::Visit(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?),
        Step::Continue(None) => Step::Continue(Some(r)),
        Step::Continue(Some(r2)) => {
            Step::Continue(Some(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?))
        }
    })
}

/// `trace[class] "{what}{e} => {e2}"`
fn trace_change<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    class: Class,
    what: &'static str,
    e: ExprId,
    e2: ExprId,
) {
    trace::line(chk, class, || {
        let [what, to] = [what, " => "].map(Piece::Text);
        [what, Piece::Term(e), to, Piece::Term(e2)]
    });
}

/// What `rewrite?` traces of a rewrite that it answers.
fn trace_rewritten<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    thm: &SimpThm,
    rfl_only: bool,
    e: ExprId,
    r: Res,
) {
    trace_change(chk, Class::SimpDebug, "rewrite result ", e, r.expr);
    if rfl_only && !thm.rfl && thm.backward_rfl {
        trace::line(chk, Class::SimpBackwardDefEq, || {
            let [used, to] = ["used `[backward_defeq]` theorem ", " to rewrite"].map(Piece::Text);
            let origin = says_origin(s, ThmId::Simp(thm.origin));
            [used, origin, to, Piece::Indented(e)]
        });
    }
}

/// That `rewrite?` has no theorem for `e`.
fn trace_no_theorems<C: SimpHost>(chk: &mut Checker<'_, C>, tag: &str, e: ExprId) {
    trace::line(chk, Class::SimpDebug, || {
        let [none, at] = ["no theorems found for ", "-rewriting "].map(Piece::Text);
        [none, Piece::Given(tag.into()), at, Piece::Term(e)]
    });
}

/// `rewrite? e thms.post (or .pre) thms.erased` with `index := true` (`rewriteUsingIndex?`).
fn rewrite<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    i: usize,
    post: bool,
    tag: &str,
    rfl_only: bool,
) -> R<Option<Res>> {
    if !s.cfg.index {
        return rewrite_no_index(chk, s, e, i, post, tag, rfl_only);
    }
    let index_cfg = s.index_cfg;
    let candidates = with_cfg(chk, index_cfg, |chk| C::simp_candidates(chk, i, post, e))?;
    if candidates.is_empty() {
        trace_no_theorems(chk, tag, e);
        return Ok(None);
    }
    let mut cands: Vec<(SimpThm, u32)> = Vec::with_capacity(candidates.len());
    for (t, k) in candidates {
        let thm = match t {
            SimpCand::Thm(t) => C::simp_thm(chk, t)?,
            SimpCand::Local(j) => s.local_thms[j as usize].clone(),
        };
        cands.push((thm, k));
    }
    // `insertionSort fun e₁ e₂ => e₁.1.priority > e₂.1.priority`
    slean_base::sort::insertion_sort(&mut cands, |a, b| a.0.priority > b.0.priority);
    for (thm, extra) in cands {
        C::check_system_at(chk, 0, "simp")?;
        // A local hypothesis's origin is a new variable, in no erased set.
        if thm.proof.is_none() && C::simp_erased(chk, i, thm.origin) {
            continue;
        }
        // `rflOnly`: only `rfl` theorems (and `[backward_defeq]` ones under `useBackward`).
        if rfl_only && !(thm.rfl || (thm.backward_rfl && C::simp_use_backward_defeq(chk))) {
            C::simp_not_by_rfl(chk, &thm)?;
            continue;
        }
        if let Some(r) = try_theorem_with_extra_args(chk, s, e, &thm, extra as usize)? {
            trace_rewritten(chk, s, &thm, rfl_only, e, r);
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `rewrite?`'s `rewriteNoIndex?` (`index := false`): each theorem under `e`'s root key
/// (`getMatchLiberal`), by priority, tried on `e` with the arguments it has past the theorem's
/// left-hand side as extra arguments; under `diagnostics`, the theorem that rewrites recorded
/// when the index would not have found it (`diagnoseWhenNoIndex`).
fn rewrite_no_index<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    i: usize,
    post: bool,
    tag: &str,
    rfl_only: bool,
) -> R<Option<Res>> {
    let index_cfg = s.index_cfg;
    let (candidates, num_args) = with_cfg(chk, index_cfg, |chk| {
        C::simp_candidates_liberal(chk, i, post, e)
    })?;
    if candidates.is_empty() {
        trace_no_theorems(chk, tag, e);
        return Ok(None);
    }
    let mut cands: Vec<(SimpThm, SimpCand)> = Vec::with_capacity(candidates.len());
    for c in candidates {
        let thm = match c {
            SimpCand::Thm(t) => C::simp_thm(chk, t)?,
            SimpCand::Local(j) => s.local_thms[j as usize].clone(),
        };
        cands.push((thm, c));
    }
    // `insertionSort fun e₁ e₂ => e₁.priority > e₂.priority`
    slean_base::sort::insertion_sort(&mut cands, |a, b| a.0.priority > b.0.priority);
    let use_backward = C::simp_use_backward_defeq(chk);
    for (thm, cand) in cands {
        C::check_system_at(chk, 0, "simp")?;
        if thm.proof.is_none() && C::simp_erased(chk, i, thm.origin) {
            continue;
        }
        if rfl_only && !(thm.rfl || (use_backward && thm.backward_rfl)) {
            continue;
        }
        let r = crate::with_new_mctx_depth(chk, |chk| {
            let val = thm_value(chk, &thm)?;
            let ty = crate::infer::infer_type(chk, val)?;
            let (xs, bis, ty) = forall_meta_telescope_reducing(chk, ty)?;
            let ty = inst(chk, ty);
            let ty = chk.whnf(ty)?;
            let lhs = left_side(chk, ty);
            // (That can be more than `e` has, where its `reduceDT` form had more.)
            let extra = (num_args as usize).saturating_sub(chk.st.app_num_args(lhs));
            try_theorem_core(chk, s, lhs, &xs, &bis, val, ty, e, &thm, extra)
        })?;
        let Some(r) = r else {
            continue;
        };
        trace_rewritten(chk, s, &thm, rfl_only, e, r);
        // `diagnoseWhenNoIndex thm`
        if s.diag {
            let indexed = with_cfg(chk, index_cfg, |chk| C::simp_candidates(chk, i, post, e))?;
            if !indexed.iter().any(|&(c, _)| c == cand) {
                match cand {
                    SimpCand::Thm(t) => C::simp_record_bad_keys(chk, t),
                    SimpCand::Local(_) => {
                        return decline("simp: a local hypothesis's theorem the index misses");
                    }
                }
            }
        }
        return Ok(Some(r));
    }
    Ok(None)
}

/// `SimpTheorem.getValue`
fn thm_value<C: SimpHost>(chk: &mut Checker<'_, C>, thm: &SimpThm) -> R<ExprId> {
    let proof = match thm.proof {
        Some(p) => p,
        None => C::simp_thm_proof(chk, thm.thm)?,
    };
    if let ExprView::Const(c, ls) = chk.st.expr_view(proof)
        && thm.level_params.is_empty()
    {
        let n = match chk.find_or_load_const(c) {
            Some(info) => info.cval().level_params.len(),
            // `getConstVal` throws: the environment a simproc left has no such constant.
            None => {
                let unknown = crate::Throw::UnknownConstant(c);
                return crate::error::throw(chk, unknown);
            }
        };
        if n == 0 {
            return Ok(proof);
        }
        let _ = ls;
        let us: Vec<LevelId> = (0..n)
            .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
            .collect();
        let ls = chk.st.intern_levels(&us);
        return Ok(chk.st.mk_const(c, ls));
    }
    if thm.level_params.is_empty() {
        return Ok(proof);
    }
    let us: Vec<LevelId> = thm
        .level_params
        .iter()
        .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
        .collect();
    Ok(chk.instantiate_level_params(proof, &thm.level_params, &us))
}

/// `forallMetaTelescopeReducing type`: a fresh metavariable per binder (synthetic for an
/// instance-implicit one) with its name, its binder infos and the body.
fn forall_meta_telescope_reducing<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
) -> R<(Vec<ExprId>, Vec<slean_term::BinderInfo>, ExprId)> {
    let mut xs = Vec::new();
    let mut bis = Vec::new();
    let mut t = ty;
    let mut j = 0;
    loop {
        if let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
            let d = chk.instantiate_rev(d, &xs[j..]);
            // `mkFreshExprMVar d k n`: an instance-implicit binder's is synthetic.
            let kind = if bi == slean_term::BinderInfo::InstImplicit {
                crate::MVarKind::Synthetic
            } else {
                crate::MVarKind::Natural
            };
            let scope = chk.current_lctx();
            let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                &mut chk.st,
                d,
                kind,
                scope,
                Natural::ZERO,
            );
            chk.ctx.mctx_mut().name_last_mvar(n);
            chk.ctx.charge_heartbeats(crate::beats::SIMP_MVAR);
            xs.push(m);
            bis.push(bi);
            t = b;
            continue;
        }
        let body = chk.instantiate_rev(t, &xs[j..]);
        let w = chk.whnf(body)?;
        if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
            j = xs.len();
            t = w;
            continue;
        }
        return Ok((xs, bis, body));
    }
}

/// `tryTheoremWithExtraArgs? e thm numExtraArgs`
fn try_theorem_with_extra_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    thm: &SimpThm,
    num_extra: usize,
) -> R<Option<Res>> {
    // `withNewMCtxDepth` (`incDepth`: universe metavariables of the outer depths read-only too).
    crate::with_new_mctx_depth(chk, |chk| {
        let t = instantiate_theorem(chk, thm)?;
        try_theorem_core(chk, s, t.lhs, &t.xs, &t.bis, t.val, t.ty, e, thm, num_extra)
    })
}

/// `tryTheorem? e thm` (Lean/Meta/Tactic/Simp/Rewrite.lean, for `simpMatchCore`):
/// `tryTheoremCore` with no extra argument, then, failing, with the arguments `e` has past the
/// left-hand side's, in the same deeper context (what the first attempt assigned stays).
pub fn try_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    thm: &SimpThm,
) -> R<Option<Res>> {
    crate::with_new_mctx_depth(chk, |chk| {
        let t = instantiate_theorem(chk, thm)?;
        if let Some(r) = try_theorem_core(chk, s, t.lhs, &t.xs, &t.bis, t.val, t.ty, e, thm, 0)? {
            return Ok(Some(r));
        }
        let (lhs_args, e_args) = (chk.st.app_num_args(t.lhs), chk.st.app_num_args(e));
        if e_args <= lhs_args {
            return Ok(None);
        }
        try_theorem_core(
            chk,
            s,
            t.lhs,
            &t.xs,
            &t.bis,
            t.val,
            t.ty,
            e,
            thm,
            e_args - lhs_args,
        )
    })
}

/// A simp theorem made ready for `tryTheoremCore`: its value (`thm.getValue`), its type's
/// `forallMetaTelescopeReducing` metavariables and binder infos, the equation (`whnf` of the
/// instantiated type) and its left-hand side.
struct ThmInst {
    val: ExprId,
    xs: Vec<ExprId>,
    bis: Vec<slean_term::BinderInfo>,
    ty: ExprId,
    lhs: ExprId,
}

/// [`ThmInst`] of `thm`, at the current (new) depth.
fn instantiate_theorem<C: SimpHost>(chk: &mut Checker<'_, C>, thm: &SimpThm) -> R<ThmInst> {
    let val = thm_value(chk, thm)?;
    let ty = crate::infer::infer_type(chk, val)?;
    let (xs, bis, ty) = forall_meta_telescope_reducing(chk, ty)?;
    let ty = inst(chk, ty);
    let ty = chk.whnf(ty)?;
    let lhs = left_side(chk, ty);
    Ok(ThmInst {
        val,
        xs,
        bis,
        ty,
        lhs,
    })
}

/// `tryTheoremCore lhs xs bis val type e thm numExtraArgs`
#[allow(clippy::too_many_arguments)]
fn try_theorem_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    lhs: ExprId,
    xs: &[ExprId],
    bis: &[slean_term::BinderInfo],
    val: ExprId,
    ty: ExprId,
    e: ExprId,
    thm: &SimpThm,
    num_extra: usize,
) -> R<Option<Res>> {
    if s.diag {
        C::simp_record_tried(chk, thm.origin);
    }
    let mut extra = Vec::with_capacity(num_extra);
    let mut e = e;
    for _ in 0..num_extra {
        extra.push(app_arg(chk, e));
        e = app_fn(chk, e);
    }
    extra.reverse();
    trace::line(chk, Class::SimpDebug, || {
        let [trying, to] = ["trying ", " to rewrite"].map(Piece::Text);
        [trying, says_theorem(s, thm), to, Piece::Indented(e)]
    });
    let unified = with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, lhs, e))?;
    if !unified {
        if !matches!(chk.st.expr_view(lhs), ExprView::MVar(_)) {
            trace::line(chk, Class::SimpUnify, || {
                let (failed, with) = (Piece::Text(", failed to unify"), Piece::Text("\nwith"));
                let [lhs, e] = [lhs, e].map(Piece::Indented);
                [says_theorem(s, thm), failed, lhs, with, e]
            });
        }
        return Ok(None);
    }
    if !synthesize_args(chk, s, ThmId::Simp(thm.origin), xs, bis)? {
        return Ok(None);
    }
    // `useImplicitDefEqProof thm`
    let use_implicit = (thm.rfl || (thm.backward_rfl && C::simp_use_backward_defeq(chk)))
        && s.cfg.implicit_def_eq_proofs;
    let proof = if use_implicit {
        None
    } else {
        let p = chk.st.mk_apps(val, xs);
        let p = inst(chk, p);
        if has_assignable_mvar(chk, p)? {
            trace::line(chk, Class::SimpRewrite, || {
                let why = Piece::Text(", has unassigned metavariables after unification");
                [says_theorem(s, thm), why]
            });
            return Ok(None);
        }
        Some(p)
    };
    let ty2 = inst(chk, ty);
    let rhs = app_arg(chk, ty2);
    let e_inst = inst(chk, e);
    if crate::defeq::eqv(chk, e_inst, rhs) {
        trace::line(chk, Class::SimpDebug, || {
            let why = "\nas the result is structurally equal to the original expression";
            let [not, of, to, why] = ["Not applying ", " with type", "\nto", why].map(Piece::Text);
            let [ty, e] = [ty, e].map(Piece::Indented);
            [not, says_theorem(s, thm), of, ty, to, e, why]
        });
        return Ok(None);
    }
    // `acLt rhs e .reduceSimpleOnly`: a permutation theorem rewrites only to a smaller term.
    if thm.perm && !ac_lt(chk, rhs, e, ReduceMode::ReduceSimpleOnly)? {
        trace::line(chk, Class::SimpRewrite, || {
            let [rejected, to] = [", perm rejected ", " ==> "].map(Piece::Text);
            [
                says_theorem(s, thm),
                rejected,
                Piece::Term(e),
                to,
                Piece::Term(rhs),
            ]
        });
        return Ok(None);
    }
    trace::line(chk, Class::SimpRewrite, || {
        let ([colon, to], [e, rhs]) = (
            [":", "\n==>"].map(Piece::Text),
            [e, rhs].map(Piece::Indented),
        );
        [says_theorem(s, thm), colon, e, to, rhs]
    });
    // `rhs.resolveBinderNameHint` where the theorem has a hint.
    let rhs = if has_binder_name_hint(chk, ty) {
        match C::simp_resolve_binder_name_hint(chk, rhs)? {
            Some(r) => r,
            None => return decline("simp: a binder name hint"),
        }
    } else {
        rhs
    };
    chk.ctx.charge_heartbeats(crate::beats::SIMP_REWRITE);
    C::simp_record(chk, thm.origin);
    let r = Res {
        expr: rhs,
        proof,
        cache: true,
    };
    // "resulting expression has unassigned metavariables": none (the theorem stays recorded).
    if has_assignable_mvar(chk, r.expr)? {
        trace::line(chk, Class::SimpRewrite, || {
            let why = Piece::Text(", resulting expression has unassigned metavariables");
            [says_theorem(s, thm), why]
        });
        return Ok(None);
    }
    add_extra_args(chk, r, &extra).map(Some)
}

/// `synthesizeArgs thmId bis xs`: instance arguments by the native resolution, propositions by the
/// default discharger (`discharge?'`).
fn synthesize_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    origin: ThmId,
    xs: &[ExprId],
    bis: &[slean_term::BinderInfo],
) -> R<bool> {
    let skip_assigned = C::simp_skip_assigned_instances(chk);
    for (&x, &bi) in xs.iter().zip(bis) {
        let ty = crate::infer::infer_type(chk, x)?;
        if !skip_assigned && bi == slean_term::BinderInfo::InstImplicit {
            if !synthesize_instance(chk, s, origin, x, ty)? {
                return Ok(false);
            }
        }
        let xv = inst(chk, x);
        if let ExprView::MVar(_) = chk.st.expr_view(xv) {
            // A hypothesis can be both an instance and a proposition: synthesis, then the
            // discharger.
            if crate::synth::is_class(chk, ty)?.is_some()
                && synthesize_instance(chk, s, origin, x, ty)?
            {
                continue;
            }
            if crate::typing::is_prop(chk, ty)? && !discharge_prime(chk, s, origin, x, ty)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `discharge?' thmId x type`: past `maxDischargeDepth` nothing; else the methods' `discharge?
/// type` (`dischargeDefault?`, another one run by Lean) one level deeper
/// (`withIncDischargeDepth`), the cache as it was after (`withPreservedCache`:
/// what the discharger cached is dropped), its proof assigned to `x` by `isDefEq`; a failure puts
/// `usedTheorems` back.
fn discharge_prime<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    origin: ThmId,
    x: ExprId,
    ty: ExprId,
) -> R<bool> {
    let id = says_origin(s, origin);
    let says = |chk: &mut Checker<'_, C>, r: &R<DischargeOutcome>| {
        use DischargeOutcome as D;
        let (mark, why) = match r {
            Ok(D::Proved) => ("✅️", ""),
            Ok(D::NotProved) | Err(_) => ("❌️", ""),
            Ok(D::MaxDepth) => ("❌️", " max depth"),
            Ok(D::FailedAssign) => ("❌️", " failed to assign proof"),
        };
        let [discharge, mark, why] = [" discharge ", mark, why].map(Piece::Text);
        let ex = match r {
            Ok(_) => Piece::Text(""),
            Err(stop) => Piece::ThrownIndented(C::keep_exception(chk, stop)),
        };
        Ok([id, discharge, mark, why, Piece::Indented(ty), ex])
    };
    let r = trace::node_after(chk, Class::SimpDischarge, says, |chk| {
        discharge_prime_core(chk, s, x, ty)
    })?;
    Ok(r == DischargeOutcome::Proved)
}

/// [`discharge_prime`]'s body.
fn discharge_prime_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    x: ExprId,
    ty: ExprId,
) -> R<DischargeOutcome> {
    if s.discharge_depth >= s.cfg.max_discharge_depth {
        return Ok(DischargeOutcome::MaxDepth);
    }
    chk.ctx.charge_heartbeats(crate::beats::SIMP_DISCHARGE);
    let used = C::simp_used_mark(chk);
    s.cache.preserve();
    s.discharge_depth += 1;
    // Another discharger (`simp (disch := tac)`, a tactic's own) is Lean's to run.
    let r = if s.seval {
        discharge_ground(chk, s, ty)
    } else if s.default_discharge {
        discharge_default(chk, s, ty)
    } else {
        with_lean(chk, s, false, |chk, ctx| {
            C::simp_methods_discharge(chk, ty, ctx)
        })
        .and_then(|r| handed(r, "simp: a custom discharger"))
    };
    s.discharge_depth -= 1;
    if let Some(cache) = s.cache.restore(chk) {
        let added = Found {
            cache,
            ..Found::default()
        };
        C::simp_preserved_end(chk, added);
    }
    match r? {
        Some(proof) => {
            if crate::defeq::is_def_eq(chk, x, proof)? {
                return Ok(DischargeOutcome::Proved);
            }
            C::simp_used_rollback(chk, used);
            Ok(DischargeOutcome::FailedAssign)
        }
        None => {
            C::simp_used_rollback(chk, used);
            Ok(DischargeOutcome::NotProved)
        }
    }
}

/// `isEqnThmHypothesis e`: `∀ …, False` whose domains are equations or dependent.
fn is_eqn_thm_hypothesis<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !matches!(chk.st.expr_view(e), ExprView::Pi(..)) {
        return false;
    }
    let mut t = e;
    while let ExprView::Pi(_, d, b, _) = chk.st.expr_view(t) {
        let ok = is_app_of_arity(chk, d, name!("Eq"), 3)
            || is_app_of_arity(chk, d, name!("HEq"), 4)
            || chk.has_loose_bvar(b, 0);
        if !ok {
            return false;
        }
        t = b;
    }
    // `e.isFalse`
    let t = chk.cleanup_annotations(t);
    let f = name(chk, name!("False"));
    matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == f)
}

/// `dischargeDefault? e`: an equation theorem's hypothesis by Lean (`dischargeUsingAssumption?`,
/// `dischargeEqnThmHypothesis?`); else `e` simplified, then `dischargeRfl` of the
/// result (declined under binders: its `forallTelescope` takes names) or, at `True`,
/// `mkOfEqTrue` of its proof.
fn discharge_default<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let e = chk.cleanup_annotations(e);
    if is_eqn_thm_hypothesis(chk, e) {
        let by_lean = with_lean(chk, s, false, |chk, ctx| {
            C::simp_discharge_eqn_thm_hypothesis(chk, e, ctx)
        });
        match by_lean? {
            Some(Some(p)) => return Ok(Some(p)),
            Some(None) => {}
            None => return decline("simp: discharging an equation theorem's hypothesis"),
        }
    }
    let r = simp(chk, s, e)?;
    if let Some(p) = discharge_rfl(chk, s, r.expr)? {
        let h = get_proof(chk, r)?;
        let mpr = mk_const(chk, name!("Eq.mpr"), &[LevelId::ZERO]);
        return Ok(Some(chk.st.mk_apps(mpr, &[e, r.expr, h, p])));
    }
    // `r.expr.isTrue`
    let t = chk.cleanup_annotations(r.expr);
    let tru = name(chk, name!("True"));
    if !matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == tru) {
        return Ok(None);
    }
    chk.ctx.charge_heartbeats(crate::beats::SIMP_APP_M);
    let h = get_proof(chk, r)?;
    mk_of_eq_true(chk, h).map(Some)
}

/// `dischargeRfl e`: under `e`'s `∀`s (`forallTelescope`), an equation with a metavariable at
/// the head of a side that `isDefEq` proves, by `rfl` abstracted over them (`mkLambdaFVars`).
pub fn discharge_rfl<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let meta_cfg = s.meta_cfg;
    crate::synth::scoped(chk, |chk| {
        // `forallTelescope`: a variable for each `∀` (`withLocalDecl`).
        let mut xs = Vec::new();
        let mut body = e;
        while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(body) {
            let x = open_binder(chk, n, d, bi)?;
            xs.push(x);
            body = chk.instantiate_body(b, x);
        }
        let xs = &xs[..];
        let Some((t, a, b)) = eq_q(chk, body) else {
            return Ok(None);
        };
        let mvar_head = |chk: &Checker<'_, C>, x: ExprId| {
            matches!(chk.st.expr_view(chk.st.app_head(x)), ExprView::MVar(_))
        };
        if !mvar_head(chk, a) && !mvar_head(chk, b) {
            return Ok(None);
        }
        if !with_cfg(chk, meta_cfg, |chk| crate::defeq::is_def_eq(chk, a, b))? {
            return Ok(None);
        }
        trace::line(chk, Class::SimpDischarge, || {
            [Piece::Text("Discharging with rfl: "), Piece::Term(body)]
        });
        let u = get_level(chk, t)?;
        let rfl = mk_const(chk, name!("rfl"), &[u]);
        let p = chk.st.mk_apps(rfl, &[t, a]);
        mk_lambda_fvars(chk, xs, p, false).map(Some)
    })
}

/// `synthesizeArgs.synthesizeInstance x type`: `trySynthInstance type`, then
/// `withReducibleAndInstances <| isDefEq x val`.
fn synthesize_instance<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    origin: ThmId,
    x: ExprId,
    ty: ExprId,
) -> R<bool> {
    chk.ctx.charge_heartbeats(crate::beats::SIMP_INSTANCE);
    let Some(val) = C::simp_synth_instance(chk, ty)? else {
        trace::line(chk, Class::SimpDischarge, || {
            let failed = Piece::Text(", failed to synthesize instance");
            [says_origin(s, origin), failed, Piece::Indented(ty)]
        });
        return Ok(false);
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    let ok = with_cfg(chk, cfg, |chk| crate::defeq::is_def_eq(chk, x, val))?;
    if !ok {
        trace::line(chk, Class::SimpDischarge, || {
            let failed = Piece::Text(", failed to assign instance");
            let (found, isnt) = ("\nsynthesized value", "\nis not definitionally equal to");
            let ([found, isnt], [ty, val, x]) = (
                [found, isnt].map(Piece::Text),
                [ty, val, x].map(Piece::Indented),
            );
            [says_origin(s, origin), failed, ty, found, val, isnt, x]
        });
    }
    Ok(ok)
}

/// `hasAssignableMVar e` (Lean/Meta/HasAssignableMVar.lean): a metavariable at the context's
/// depth (whatever its kind: a synthetic opaque one of an outer depth is
/// not, even under `assignSyntheticOpaque`), or an assignable universe metavariable.
pub(crate) fn has_assignable_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    if !chk.st.expr(e).has_mvar() {
        return Ok(false);
    }
    let mut walk: Walk = Walk::new(e);
    while let Some(x) = walk.next(&chk.st, |_, n| n.has_mvar()) {
        match chk.st.expr_view(x) {
            ExprView::App(..) | ExprView::Lam(..) | ExprView::Pi(..) | ExprView::Let(..) => {
                C::check_system_at(chk, 0, "hasAssignableMVar")?;
            }
            ExprView::MVar(_) => {
                if crate::is_at_depth(chk, x) {
                    return Ok(true);
                }
            }
            ExprView::Const(_, ls) => {
                let ls = chk.st.levels(ls).to_vec();
                if ls.iter().any(|&l| crate::level::has_assignable(chk, l)) {
                    return Ok(true);
                }
            }
            ExprView::Sort(l) => {
                if crate::level::has_assignable(chk, l) {
                    return Ok(true);
                }
            }
            _ => {}
        }
    }
    Ok(false)
}
