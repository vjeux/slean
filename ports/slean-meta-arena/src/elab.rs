//! Stage 4c native-arena term and application elaborator (`elabTerm` / `elabAppArgs`, ported from
//! Lean v4.36.0's `src/Lean/Elab/App.lean` and `src/Lean/Elab/BuiltinTerm.lean`; Copyright (c)
//! 2019-2024 Microsoft Corporation and Lean FRO, LLC, Apache 2.0).
//!
//! Elaborates an entire surface term tree end-to-end inside a single `Checker<'_, C>` session on
//! `slean-term`'s hash-consed `ExprId`s: implicit and instance-implicit metavariable insertion,
//! expected-type propagation, recursive argument elaboration, `isDefEq` type checking, `OfNat`
//! numeral elaboration, anonymous constructors, and native type class synthesis (`synth_instance`)
//! all stay in the flat Rust arena with zero `Obj` round-trips. Any feature outside the native
//! subset (coercions, macros, named arguments, `autoParam`/`optParam`, postponement, or errors)
//! rolls back the metavariable context cleanly and declines so the caller falls back cleanly.

use crate::{ArenaCtx, Checker, MVarKind, decline, defeq, infer, inst, level};
use slean_kernel::R;
use slean_term::decl::ConstantInfo;
use slean_term::{
    BinderInfo, ExprId, ExprView, LevelId, LevelView, NameId, NameView, StrId, Terms as _,
    TermsMut as _,
};

#[inline]
pub(crate) fn app_head<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    while let ExprView::App(f, _) = chk.st.expr_view(e) {
        e = f;
    }
    e
}

/// Sentinel `info_idx` indicating no `InfoTree` node is associated with an [`ElabTerm`].
pub const NO_INFO: u32 = u32::MAX;

/// Lowered surface universe level (`Lean.Elab.Level.elabLevel`, `src/Lean/Elab/Level.lean`).
#[derive(Clone, Debug)]
pub enum ElabLevel {
    /// Universe `0`.
    Zero,
    /// `u + 1`.
    Succ(Box<ElabLevel>),
    /// `max u v` (simplified via `mkLevelMax'`, right operand evaluated first to match `elabFold`).
    Max(Box<ElabLevel>, Box<ElabLevel>),
    /// `imax u v` (simplified via `mkLevelIMax'`, right operand evaluated first to match `elabFold`).
    IMax(Box<ElabLevel>, Box<ElabLevel>),
    /// Declared universe parameter `u`.
    Param(NameId),
    /// Universe hole `_` (allocates a fresh level metavariable in the arena `MCtx`).
    Hole,
}

/// A surface term lowered from Lean `Syntax` for end-to-end elaboration inside `slean-meta-arena`.
#[derive(Clone, Debug)]
pub enum ElabTerm {
    /// A resolved local free variable (`ExprId` of `ExprView::FVar` already in the arena).
    FVar {
        /// Arena expression id of the free variable.
        id: ExprId,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// A resolved unambiguous global constant (with optional explicit universe levels).
    Const {
        /// Interned constant name.
        name: NameId,
        /// Optional explicit universe levels (`f.{u, v}`); `None` mints fresh level mvars.
        levels: Option<Vec<ElabLevel>>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Dotted identifier notation `.field` / `.field.{u, v}` (`elabDotIdent` / `resolveDottedIdentFn`,
    /// `src/Lean/Elab/App.lean`): resolved against the expected resulting type's head constant.
    DotIdent {
        /// Atomic field name after `.` (macro scopes erased).
        field: NameId,
        /// Optional explicit universe levels (`.field.{u, v}`); `None` mints fresh level mvars.
        levels: Option<Vec<ElabLevel>>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Positional application `f a₁ … aₙ` (`explicit = true` for `@f a₁ … aₙ`).
    App {
        /// Head expression.
        f: Box<ElabTerm>,
        /// Positional explicit arguments, left to right.
        args: Vec<ElabTerm>,
        /// Whether `@` (explicit mode) is active on this application.
        explicit: bool,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Application with named arguments `f (x := e) … a₁ … aₙ`.
    AppNamed {
        /// Head expression.
        f: Box<ElabTerm>,
        /// Named arguments `(binder_name, arg_term)` in source order (unique binder names).
        named_args: Vec<(NameId, ElabTerm)>,
        /// Positional explicit arguments, left to right.
        args: Vec<ElabTerm>,
        /// Whether `@` (explicit mode) is active on this application.
        explicit: bool,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Natural number literal elaborated via `@OfNat.ofNat.{u} ty (nat_lit val) inst`.
    NatLit {
        /// Literal value (< 2^64).
        val: u64,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// String literal (`ExprView::Str`).
    StrLit {
        /// Interned string content.
        val: StrId,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Character literal `'c'` (`Char.ofNat <raw_nat>`).
    CharLit {
        /// Unicode scalar value of the character.
        val: u32,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Universe sort `Sort u` or `Type u` (`Sort (u + 1)`).
    Sort {
        /// Lowered universe level expression.
        level: ElabLevel,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Quoted name literal (`` `foo.bar ``), elaborated identically to `Lean.Name.toExprAux`.
    QuotedName {
        /// Interned name value.
        name: NameId,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Anonymous hole `_` (fresh natural metavariable).
    Hole {
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Anonymous synthetic hole `?_` (`elabSyntheticHole`: a fresh synthetic opaque
    /// metavariable, which `refine` makes a new goal).
    SyntheticHole {
        /// Caller-assigned syntax slot for `TermInfo` emission and the hole's error context.
        info_idx: u32,
    },
    /// Parenthesized or macro-expanded wrapper: preserves the outer syntax span for `TermInfo`
    /// (`plainTermGoal` / `interactiveTermGoals`).
    Paren {
        /// Inner expression.
        inner: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Type ascription `(term : ty)`.
    TypeAscription {
        /// Ascribed expression.
        term: Box<ElabTerm>,
        /// Expected type expression.
        ty: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Non-dependent arrow `domain → body`.
    Arrow {
        /// Domain type.
        domain: Box<ElabTerm>,
        /// Codomain type.
        body: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Anonymous constructor `⟨a₁, …, aₙ⟩` against a single-constructor inductive expected type.
    AnonymousCtor {
        /// Positional constructor arguments.
        args: Vec<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Flat structure instance `{ f₁ := e₁, …, fₙ := eₙ [: T] }` without `with` sources or `..`.
    StructInst {
        /// Supplied `(field_name, value_term)` pairs (unique field names).
        fields: Vec<(NameId, ElabTerm)>,
        /// Optional trailing `: T` type annotation inside the braces.
        explicit_ty: Option<Box<ElabTerm>>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Binary operator `binop% f lhs rhs` (homogeneous fast path; heterogeneous coercions decline).
    BinOp {
        /// Operator function (e.g., `HAdd.hAdd`, `HMul.hMul`).
        f: Box<ElabTerm>,
        /// Left operand.
        lhs: Box<ElabTerm>,
        /// Right operand.
        rhs: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Binary relation `binrel% f lhs rhs` (e.g., `=`, `<`, `≤`, `∈`, `==`): elaborates operands
    /// without the relation's expected type (`Prop`/`Bool`), unifies operand types best-effort,
    /// and applies `f` to `(lhs, rhs)` against `expected_ty`.
    BinRel {
        /// Relation function (e.g., `Eq`, `LT.lt`, `LE.le`, `Membership.mem`, `BEq.beq`).
        f: Box<ElabTerm>,
        /// Left operand.
        lhs: Box<ElabTerm>,
        /// Right operand.
        rhs: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// Unary operator `unop% f arg`.
    UnOp {
        /// Operator function (e.g., `Neg.neg`).
        f: Box<ElabTerm>,
        /// Operand.
        arg: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// A variable of a binder the session opened ([`crate::elab_binders`]), by its depth among
    /// the binders open (the outermost is 0).
    Bound {
        /// The binder's depth.
        idx: u32,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// `∀ b₁ … bₙ, body` or `(x : A) → body` ([`crate::elab_binders`]).
    Forall {
        /// The binders, left to right.
        binders: Vec<crate::elab_binders::FunBinder>,
        /// The body (a type).
        body: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// `fun b₁ … bₙ => body` ([`crate::elab_binders`]).
    Fun {
        /// The binders, left to right.
        binders: Vec<crate::elab_binders::FunBinder>,
        /// The body.
        body: Box<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// `let x [: ty] := val; body` (`nondep = false`) or `have x [: ty] := val; body`
    /// (`nondep = true`) ([`crate::elab_binders`]).
    Let {
        /// Bound variable name (`id.getId`).
        name: NameId,
        /// Optional type annotation (a hole when omitted).
        ty: Box<ElabTerm>,
        /// Value expression elaborated against `ty` outside the binding's scope.
        val: Box<ElabTerm>,
        /// Body expression elaborated under the binding.
        body: Box<ElabTerm>,
        /// `false` for `let`, `true` for `have` (nondependent).
        nondep: bool,
        /// Syntax slot of the binder identifier `id` (`addLocalVarInfo`, `isBinder := true`).
        ref_idx: u32,
        /// Syntax slot of the type (`typeStx`: a hole made at `id` when omitted), where Lean's
        /// error contexts for it go ([`ElabErrInfo::TypeLevels`]).
        ty_idx: u32,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
    /// An already elaborated argument (`Arg.expr`): dot notation's value. Its type is checked
    /// where it is used; it never propagates the expected type (`shouldPropagateExpectedTypeFor`).
    Expr {
        /// The elaborated expression.
        id: ExprId,
    },
    /// Dot notation `base.f₁.….fₙ a₁ … aₘ` (`elabAppLValsAux`, [`crate::elab_lval`]): the
    /// accesses applied to the elaborated `base` one by one, the last one to `args`.
    LVals {
        /// Whether its elaborator runs `universeConstraintsCheckpoint` ([`univ_checkpoint`]): an
        /// application's (`x.f a`) or `elabPipeProj`'s (`e |>.f`), not `elabProj`'s (`e.f`) nor an
        /// application head's (`elabAppFn`'s own).
        univ_checkpoint: bool,
        /// The head: a local or constant (its `TermInfo` gets the expected type, as
        /// `elabAppFnResolutions` gives it), or a term elaborated without expected type.
        base: Box<ElabTerm>,
        /// The accesses, left to right (at least one).
        lvals: Vec<crate::elab_lval::LValSel>,
        /// The final application's positional arguments.
        args: Vec<ElabTerm>,
        /// Caller-assigned syntax slot for `TermInfo` emission (`NO_INFO` when unused).
        info_idx: u32,
    },
}

/// One elaborated sub-expression recorded for optional `TermInfo` materialization on commit.
#[derive(Clone, Copy, Debug)]
pub struct ElabInfoRecord {
    /// Caller's syntax slot index (from [`ElabTerm`]'s `info_idx`).
    pub info_idx: u32,
    /// Enclosing parent record index in `ElabOut::infos`, or `u32::MAX` for a root `InfoTree`.
    pub parent: u32,
    /// Resulting elaborated expression in the arena (uninstantiated, matching Lean's `addTermInfo`).
    pub expr: ExprId,
    /// Expected type at this sub-expression, if any.
    pub expected_ty: Option<ExprId>,
    /// The innermost of the session's binders in scope ([`ElabOut::locals`]; [`NO_SCOPE`]: none):
    /// the record's local context is the session's with those binders in it.
    pub scope: u32,
    /// A binder's own `TermInfo` (`addLocalVarInfo`, `isBinder := true`).
    pub binder: bool,
    /// An identifier's or an application head's own `TermInfo`, which `elabAppFnId` records with
    /// `addTermInfo` and no elaborator (spec 027 FR37's shadow), inside the node of the term
    /// elaborated around it, if any.
    pub head: bool,
    /// Part of `elabAnonymousCtor`'s expansion of `⟨args⟩` into `Ctor args` (`withMacroExpansion`
    /// around `elabTerm`): with [`Self::head`], the constructor's own node; without, the
    /// application's `elabApp` node. The slot is the `⟨…⟩` syntax's; the syntax after is made on
    /// commit, as `elabAnonymousCtor` makes it.
    pub expansion: bool,
    /// A node Lean does not make (`binrel%` elaborated by `elabBinRelCore`'s default path, with
    /// no operator tree node): its children belong to its parent. With [`Self::head`], an
    /// operator's head: only its completion leaf (`resolveId?`).
    pub transparent: bool,
}

/// [`ElabInfoRecord::scope`] outside every binder of the session.
pub const NO_SCOPE: u32 = u32::MAX;

/// A binder the session opened (`fun x => …`): its free variable, the number its `FVarId` took
/// from the name generator (`mkFreshFVarId`), and the binder in scope when it was made.
#[derive(Clone, Copy, Debug)]
pub struct ElabLocal {
    /// The local's free variable in the arena.
    pub fvar: ExprId,
    /// The generator's index its name took.
    pub name_idx: u64,
    /// The enclosing binder ([`NO_SCOPE`]: none).
    pub parent: u32,
    /// For a `let`/`have` local, `Some((value, nondep))`; `None` for a `fun`/`∀` `cdecl`.
    pub value: Option<(ExprId, bool)>,
}

/// Pre-interned constant names used during native elaboration.
#[derive(Clone, Copy, Debug)]
pub struct ElabNames {
    /// `Nat`
    pub nat: NameId,
    /// `Char.ofNat`
    pub char_of_nat: NameId,
    /// `OfNat`
    pub of_nat: NameId,
    /// `OfNat.ofNat`
    pub of_nat_of_nat: NameId,
    /// `autoParam`
    pub auto_param: NameId,
    /// `optParam`
    pub opt_param: NameId,
    /// `outParam`
    pub out_param: NameId,
    /// `Lean.Internal.coeM`
    pub coe_m: NameId,
    /// `semiOutParam`
    pub semi_out_param: NameId,
    /// `a._@._internal._hyg.0` — Lean's exact arrow binder name (`addMacroScope `_internal `a 0`).
    pub arrow_binder: NameId,
}

impl ElabNames {
    /// Interns all well-known elaborator names into `st`.
    pub fn intern(st: &mut slean_term::Local<'_>) -> Self {
        let ab = st.mk_name_str(NameId::ANONYMOUS, "a");
        let ab = st.mk_name_str(ab, "_@");
        let ab = st.mk_name_str(ab, "_internal");
        let ab = st.mk_name_str(ab, "_hyg");
        let arrow_binder = st.mk_name_num(ab, 0);
        ElabNames {
            nat: st.mk_name_from_dotted("Nat"),
            char_of_nat: st.mk_name_from_dotted("Char.ofNat"),
            of_nat: st.mk_name_from_dotted("OfNat"),
            of_nat_of_nat: st.mk_name_from_dotted("OfNat.ofNat"),
            auto_param: st.mk_name_from_dotted("autoParam"),
            opt_param: st.mk_name_from_dotted("optParam"),
            out_param: st.mk_name_from_dotted("outParam"),
            coe_m: st.mk_name_from_dotted("Lean.Internal.coeM"),
            semi_out_param: st.mk_name_from_dotted("semiOutParam"),
            arrow_binder,
        }
    }
}

/// A metavariable's error context, which Lean's elaborator registers as it creates the
/// metavariable (`registerMVarErrorHoleInfo`) or finishes its application
/// (`registerMVarErrorImplicitArgInfo`, `ElabAppArgs.finalize`): what reports it if it stays
/// unassigned (`logUnassignedUsingErrorInfos`, `refine`'s natural holes). The caller registers
/// them in this order once the elaboration is committed.
#[derive(Clone, Copy, Debug)]
pub enum ElabErrInfo {
    /// A `_` or `?_` hole, at the hole's syntax slot.
    Hole {
        /// The hole's metavariable.
        mvar: ExprId,
        /// The hole's syntax slot.
        slot: u32,
    },
    /// An implicit argument of an application, at the application's syntax slot, with the
    /// application as it stood once its arguments were added.
    ImplicitArg {
        /// The argument's metavariable.
        mvar: ExprId,
        /// The application's syntax slot.
        slot: u32,
        /// The application.
        app: ExprId,
    },
    /// A metavariable added as an argument, with its parameter's name (`addNewArg`'s
    /// `registerMVarArgName`, which those reports name it by).
    ArgName {
        /// The argument's metavariable.
        mvar: ExprId,
        /// The parameter's binder name.
        name: NameId,
    },
    /// A binder's or a `let`'s type, with Lean's error contexts for it: `registerCustomErrorIfMVar`
    /// and `registerLevelMVarErrorExprInfo` (`registerFailedToInferBinderTypeInfo` in
    /// `elabFunBinderViews` and `elabBinderViews`; `elabLetDeclAux`), in the local context of the
    /// binders in scope.
    TypeLevels {
        /// The type, as `elabType` returned it.
        ty: ExprId,
        /// The binder's (`binderView.ref`) or the `let` type's syntax slot.
        slot: u32,
        /// The binders in scope ([`ElabOut::locals`]; [`NO_SCOPE`]: none).
        scope: u32,
        /// The binder's name (`binderView.id.getId`), or `None` for a `let`'s type.
        binder: Option<NameId>,
        /// A `have`'s type rather than a `let`'s.
        nondep: bool,
    },
    /// A literal's instance `mkInstMVar` could not synthesize yet, left pending at the literal's
    /// syntax slot (`registerSyntheticMVarWithCurrentRef mvarId (.typeClass none)`).
    PendingInst {
        /// The instance metavariable.
        mvar: ExprId,
        /// The literal's syntax slot.
        slot: u32,
    },
}

/// Output of [`elab_term`].
#[derive(Clone, Debug)]
pub struct ElabOut {
    /// The fully elaborated (and `inst`-normalized) arena expression.
    pub expr: ExprId,
    /// Recorded `(info_idx, expr, expected_ty)` entries (empty when `record_info` is `false`).
    pub infos: Vec<ElabInfoRecord>,
    /// The metavariables' error contexts, in the order Lean registers them.
    pub errs: Vec<ElabErrInfo>,
    /// Number of `_` holes elaborated at `[inst]` parameters via the `processInstImplicitArg`
    /// shortcut (which skips `elabTerm` and therefore consumes 0 macro scopes).
    pub skipped_hole_scopes: u32,
    /// The binders the session opened, in order ([`ElabInfoRecord::scope`] indexes them).
    pub locals: Vec<ElabLocal>,
}

/// Mutable per-session state threaded across [`elab_term_with_state`] and
/// [`elab_app_args_with_state`] (enabling multi-binder callers such as `elabBinders` /
/// `elabHeader` to share one `Checker` session and one `inst_mvars` / `TermInfo` log).
pub struct ElabState {
    names: ElabNames,
    record_info: bool,
    inst_mvars: Vec<ExprId>,
    inst_resolved: Vec<bool>,
    /// Whether the last search for each instance argument found no instance (Lean's
    /// `failed to synthesize`), not a stuck one.
    inst_failed: Vec<bool>,
    /// The instances left pending for Lean's `synthesizeSyntheticMVars`
    /// (`registerSyntheticMVarWithCurrentRef mvarId (.typeClass none)`, [`ElabErrInfo::PendingInst`])
    /// in the order Lean registers them: a literal's (`mkInstMVar`), dot notation's, and each
    /// application's own instance arguments its `synthesizeAppInstMVars` does not assign.
    pending: Vec<PendingInst>,
    /// The pending instances a synthesis pass here assigned (Lean's `synthesizeSyntheticMVars`
    /// drops them from its pending list): not registered for Lean.
    pending_done: crate::FxHashSet<ExprId>,
    /// Set while an operator tree's own operand (`binop%`/`unop%`, which `Op.toTree`'s `go`
    /// takes into the same tree) is elaborated: that operand's tree is its parent's.
    op_child: bool,
    /// The instances the operator tree being elaborated left pending itself (`ElabState::pending`
    /// places): its literal leaves' and its operator applications', which Lean's `toTree` does not
    /// have pending yet ([`synthesize_pending_not_owned`]).
    tree_owned: crate::FxHashSet<usize>,
    /// Where the innermost `withSynthesize`/`withSynthesizeLight` scope's pending instances start
    /// (`ElabState::pending` places): Lean's scope sets the outer ones aside, so its
    /// `synthesizeSyntheticMVars` calls see only those made inside it.
    scope_from: usize,
    infos: Vec<ElabInfoRecord>,
    info_stack: Vec<u32>,
    errs: Vec<ElabErrInfo>,
    skipped_hole_scopes: u32,
    locals: Vec<ElabLocal>,
    scope: u32,
    bound: Vec<ExprId>,
}

/// An instance left pending ([`ElabState::pending`]): its metavariable, and its place among the
/// session's instance arguments (`ElabState::inst_mvars`) when it is one (a literal's is not).
#[derive(Clone, Copy, Debug)]
struct PendingInst {
    mvar: ExprId,
    arg: Option<usize>,
}

/// Where [`ElabState::mark`] was: the binders opened since are closed by
/// [`ElabState::restore`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct BinderMark {
    scope: u32,
    bound: usize,
}

impl ElabState {
    /// Creates a new elaboration state with pre-interned well-known names.
    pub fn new(st: &mut slean_term::Local<'_>, record_info: bool) -> Self {
        ElabState {
            names: ElabNames::intern(st),
            record_info,
            inst_mvars: Vec::new(),
            inst_resolved: Vec::new(),
            inst_failed: Vec::new(),
            pending: Vec::new(),
            pending_done: crate::FxHashSet::default(),
            op_child: false,
            tree_owned: crate::FxHashSet::default(),
            scope_from: 0,
            infos: Vec::new(),
            info_stack: Vec::new(),
            errs: Vec::new(),
            skipped_hole_scopes: 0,
            locals: Vec::new(),
            scope: NO_SCOPE,
            bound: Vec::new(),
        }
    }

    /// Creates a new elaboration state reusing the host's cached [`ElabNames`] (`C::elab_names`).
    pub fn for_checker<C: ArenaCtx>(chk: &mut Checker<'_, C>, record_info: bool) -> Self {
        ElabState {
            names: C::elab_names(chk),
            record_info,
            inst_mvars: Vec::new(),
            inst_resolved: Vec::new(),
            inst_failed: Vec::new(),
            pending: Vec::new(),
            pending_done: crate::FxHashSet::default(),
            op_child: false,
            tree_owned: crate::FxHashSet::default(),
            scope_from: 0,
            infos: Vec::new(),
            info_stack: Vec::new(),
            errs: Vec::new(),
            skipped_hole_scopes: 0,
            locals: Vec::new(),
            scope: NO_SCOPE,
            bound: Vec::new(),
        }
    }

    /// The metavariables' error contexts, in the order Lean registers them, emptied. Only a
    /// metavariable still unassigned can be reported: the others' error contexts are never read
    /// (`logUnassignedUsingErrorInfos` skips an assigned one), and their metavariables need no
    /// declaring in Meta. A literal's pending instance is a problem `synthesizeSyntheticMVars`
    /// solves, not an error context: it stays while its value is still a metavariable, the one
    /// it is now. Unifying the literal into a metavariable of a smaller local context (a binder's
    /// type, from `b[i + 1]'h` in `∀ h, …`) assigns it one there (`checkAssignment`'s
    /// `mkAuxMVar`), which Lean's registered instance reaches through its assignment
    /// (`synthesizeInstMVarCore` unifies the instance found with it); dropped, that one was
    /// never synthesized (Init/Data/String/Decode.lean).
    pub fn take_errs<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> R<Vec<ElabErrInfo>> {
        let mut out = Vec::new();
        for err in std::mem::take(&mut self.errs) {
            match err {
                // Each error context and pending instance goes to Lean under its own metavariable,
                // assigned since or not, as Lean registered it: the engine's metavariables are
                // all declared there with their assignments (`write_back`). Lean's
                // `synthesizeSyntheticMVars` runs `synthesizeInstMVarCore` on a pending instance a
                // unification assigned since (an instance synthesized for its type, unified with
                // the value: `?n x` where closing a binder abstracted it, `elimMVarDeps`), and
                // `logUnassignedUsingErrorInfos` reports an error context whose value still has a
                // metavariable. A pending instance a synthesis pass here assigned is no longer in
                // Lean's list.
                ElabErrInfo::PendingInst { mvar, .. } if self.pending_done.contains(&mvar) => {}
                ElabErrInfo::ImplicitArg { mvar, slot, app } => {
                    out.push(ElabErrInfo::ImplicitArg {
                        mvar,
                        slot,
                        app: inst(chk, app),
                    });
                }
                other => out.push(other),
            }
        }
        Ok(out)
    }

    /// The instance metavariables the elaboration made, the literals' still pending included,
    /// emptied.
    pub fn take_inst_mvars(&mut self) -> Vec<ExprId> {
        self.inst_resolved.clear();
        self.inst_failed.clear();
        let mut all = std::mem::take(&mut self.inst_mvars);
        all.extend(
            std::mem::take(&mut self.pending)
                .into_iter()
                .filter(|p| p.arg.is_none())
                .map(|p| p.mvar),
        );
        all
    }

    /// The `_` holes taken as instance arguments ([`ElabOut::skipped_hole_scopes`]).
    pub fn skipped_hole_scopes(&self) -> u32 {
        self.skipped_hole_scopes
    }

    /// Consumes the state and returns all recorded `TermInfo` entries (keeping `expr`
    /// uninstantiated as Lean's `addTermInfo` does so hole hover finds `Term.hole`'s docstring).
    pub fn take_infos<C: ArenaCtx>(&mut self, _chk: &mut Checker<'_, C>) -> Vec<ElabInfoRecord> {
        self.info_stack.clear();
        std::mem::take(&mut self.infos)
    }

    /// The session's well-known names.
    pub(crate) fn names(&self) -> ElabNames {
        self.names
    }

    /// Queues the instance metavariable `m` for the session's synthesis passes: its place.
    pub(crate) fn push_inst_mvar(&mut self, m: ExprId) -> usize {
        self.inst_mvars.push(m);
        self.inst_resolved.push(false);
        self.inst_failed.push(false);
        self.inst_mvars.len() - 1
    }

    /// The instance metavariables queued so far (where [`synthesize_inst_mvars_fixpoint`] starts
    /// for those queued after).
    pub(crate) fn inst_mvar_count(&self) -> usize {
        self.inst_mvars.len()
    }

    /// The instances left pending so far (where [`synthesize_pending_insts`] starts for those left
    /// after).
    pub(crate) fn pending_count(&self) -> usize {
        self.pending.len()
    }

    /// Opens a `withSynthesize` scope ([`ElabState::scope_from`]): the enclosing scope's start, which
    /// [`ElabState::leave_synth_scope`] puts back.
    pub(crate) fn enter_synth_scope(&mut self) -> usize {
        std::mem::replace(&mut self.scope_from, self.pending.len())
    }

    /// Where the innermost `withSynthesize` scope's pending instances start.
    pub(crate) fn scope_from(&self) -> usize {
        self.scope_from
    }

    /// Closes the scope [`ElabState::enter_synth_scope`] opened: its pending instances join the
    /// enclosing scope's (Lean's `s.pendingMVars ++ pendingMVarsSaved`, the order kept).
    pub(crate) fn leave_synth_scope(&mut self, outer: usize) {
        self.scope_from = outer;
    }

    /// The instances left pending from `from` on are the current operator tree's own
    /// ([`ElabState::tree_owned`]).
    fn own_pending_from(&mut self, from: usize) {
        for k in from..self.pending.len() {
            self.tree_owned.insert(k);
        }
    }

    /// Whether `m` is an instance left pending for Lean ([`ElabState::pending`]) that no synthesis
    /// pass here has assigned.
    pub(crate) fn is_pending_inst(&self, m: ExprId) -> bool {
        !self.pending_done.contains(&m) && self.pending.iter().any(|p| p.mvar == m)
    }

    /// Records an error context Lean's elaborator registers ([`ElabErrInfo`]).
    pub(crate) fn push_err(&mut self, e: ElabErrInfo) {
        self.errs.push(e);
    }

    /// Lean's error contexts for the type `ty` of the binder `binder` (`None`: of a `let`, `have`
    /// when `nondep`) at `slot`, in the current scope ([`ElabErrInfo::TypeLevels`]).
    pub(crate) fn type_levels(
        &mut self,
        ty: ExprId,
        slot: u32,
        binder: Option<NameId>,
        nondep: bool,
    ) {
        let scope = self.scope;
        self.errs.push(ElabErrInfo::TypeLevels {
            ty,
            slot,
            scope,
            binder,
            nondep,
        });
    }

    #[inline]
    pub(crate) fn record(&mut self, info_idx: u32, expr: ExprId, expected_ty: Option<ExprId>) {
        if self.record_info && info_idx != NO_INFO {
            let parent = self.info_stack.last().copied().unwrap_or(u32::MAX);
            self.infos.push(ElabInfoRecord {
                info_idx,
                parent,
                expr,
                expected_ty,
                scope: self.scope,
                binder: false,
                head: false,
                expansion: false,
                transparent: false,
            });
        }
    }

    /// An operator's head identifier (`binop% f …`), which `resolveId?` resolves: its
    /// `CompletionInfo.id` only, which goes with the tree's next leaf (a
    /// [`ElabInfoRecord::head`] that is [`ElabInfoRecord::transparent`]).
    pub(crate) fn record_op_head(&mut self, info_idx: u32, expr: ExprId) {
        if self.record_info && info_idx != NO_INFO {
            let parent = self.info_stack.last().copied().unwrap_or(u32::MAX);
            self.infos.push(ElabInfoRecord {
                info_idx,
                parent,
                expr,
                expected_ty: None,
                scope: self.scope,
                binder: false,
                head: true,
                expansion: false,
                transparent: true,
            });
        }
    }

    /// An identifier's or an application head's own `TermInfo` ([`ElabInfoRecord::head`]): the
    /// constant or variable `expr`, under the application's expected type.
    #[inline]
    pub(crate) fn record_head(&mut self, info_idx: u32, expr: ExprId, expected_ty: Option<ExprId>) {
        if self.record_info && info_idx != NO_INFO {
            let parent = self.info_stack.last().copied().unwrap_or(u32::MAX);
            self.infos.push(ElabInfoRecord {
                info_idx,
                parent,
                expr,
                expected_ty,
                scope: self.scope,
                binder: false,
                head: true,
                expansion: false,
                transparent: false,
            });
        }
    }

    #[inline]
    fn enter_info(&mut self, info_idx: u32, expected_ty: Option<ExprId>) -> Option<usize> {
        if !self.record_info || info_idx == NO_INFO {
            return None;
        }
        let parent = self.info_stack.last().copied().unwrap_or(u32::MAX);
        let idx = self.infos.len();
        self.infos.push(ElabInfoRecord {
            info_idx,
            parent,
            expr: ExprId(0),
            expected_ty,
            scope: self.scope,
            binder: false,
            head: false,
            expansion: false,
            transparent: false,
        });
        self.info_stack.push(idx as u32);
        Some(idx)
    }

    /// The records from `mid` on moved before those from `start` to `mid` (parents renumbered):
    /// an operand elaborated after another but whose info comes first, as Lean records it.
    fn move_infos_before(&mut self, start: usize, mid: usize) {
        let end = self.infos.len();
        if !self.record_info || start >= mid || mid >= end {
            return;
        }
        let (a, b) = (mid - start, end - mid);
        let renumber = |i: u32| -> u32 {
            let i = i as usize;
            if i < start || i >= end {
                i as u32
            } else if i < mid {
                (i + b) as u32
            } else {
                (i - a) as u32
            }
        };
        for rec in &mut self.infos[start..] {
            if rec.parent != u32::MAX {
                rec.parent = renumber(rec.parent);
            }
        }
        self.infos[start..].rotate_left(a);
    }

    /// The innermost open node, `info_idx`'s, made [`ElabInfoRecord::transparent`].
    fn make_open_transparent(&mut self, info_idx: u32) {
        if let Some(&i) = self.info_stack.last() {
            let rec = &mut self.infos[i as usize];
            if rec.info_idx == info_idx {
                rec.transparent = true;
            }
        }
    }

    /// [`ElabInfoRecord::expansion`]'s application node, entered like [`Self::enter_info`].
    fn enter_expansion(&mut self, info_idx: u32, expected_ty: Option<ExprId>) -> Option<usize> {
        let slot = self.enter_info(info_idx, expected_ty);
        if let Some(i) = slot {
            self.infos[i].expansion = true;
        }
        slot
    }

    /// [`ElabInfoRecord::expansion`]'s constructor node.
    fn record_expansion_head(&mut self, info_idx: u32, ctor: ExprId, expected_ty: Option<ExprId>) {
        let at = self.infos.len();
        self.record_head(info_idx, ctor, expected_ty);
        if let Some(rec) = self.infos.get_mut(at) {
            rec.expansion = true;
        }
    }

    #[inline]
    fn leave_info(&mut self, slot: Option<usize>, res: &R<ExprId>) {
        if let Some(idx) = slot {
            self.info_stack.pop();
            if let Ok(e) = *res {
                self.infos[idx].expr = e;
            }
        }
    }

    /// A binder's `TermInfo` (`isBinder := true`), in the scope it opens.
    pub(crate) fn record_binder(&mut self, info_idx: u32, fvar: ExprId) {
        if self.record_info && info_idx != NO_INFO {
            let parent = self.info_stack.last().copied().unwrap_or(u32::MAX);
            self.infos.push(ElabInfoRecord {
                info_idx,
                parent,
                expr: fvar,
                expected_ty: None,
                scope: self.scope,
                binder: true,
                head: false,
                expansion: false,
                transparent: false,
            });
        }
    }

    /// Opens the binder `fvar`, whose name took `name_idx` from the generator: what follows is
    /// recorded in its scope, and [`ElabTerm::Bound`] names it by its depth.
    pub(crate) fn open_local(&mut self, fvar: ExprId, name_idx: u64) {
        self.locals.push(ElabLocal {
            fvar,
            name_idx,
            parent: self.scope,
            value: None,
        });
        self.scope = (self.locals.len() - 1) as u32;
        self.bound.push(fvar);
    }

    /// Opens a `let` (`nondep = false`) or `have` (`nondep = true`) local `fvar` with value `val`.
    pub(crate) fn open_local_let(
        &mut self,
        fvar: ExprId,
        name_idx: u64,
        val: ExprId,
        nondep: bool,
    ) {
        self.locals.push(ElabLocal {
            fvar,
            name_idx,
            parent: self.scope,
            value: Some((val, nondep)),
        });
        self.scope = (self.locals.len() - 1) as u32;
        self.bound.push(fvar);
    }

    /// The binders open now, to close those opened after with [`ElabState::restore`].
    pub(crate) fn mark(&self) -> BinderMark {
        BinderMark {
            scope: self.scope,
            bound: self.bound.len(),
        }
    }

    /// Closes the binders opened since `mark`.
    pub(crate) fn restore(&mut self, mark: BinderMark) {
        self.scope = mark.scope;
        self.bound.truncate(mark.bound);
    }

    /// The free variable of the open binder at depth `idx` (the outermost is 0).
    fn bound(&self, idx: u32) -> R<ExprId> {
        match self.bound.get(idx as usize) {
            Some(&x) => Ok(x),
            None => decline("a bound variable outside its binder"),
        }
    }
}

/// Elaborates `term` inside an existing [`ElabState`] and open `Checker` session (for callers such
/// as `elabBinders` / `elabHeader` that manage their own checkpoint/rollback across binders).
pub fn elab_term_with_state<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    term: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    elab_term_go(chk, es, term, expected_ty)
}

/// Elaborates an application of an already-elaborated arena head `f` (with optional precomputed
/// `f_type`) to positional `args` inside an existing [`ElabState`] and open `Checker` session;
/// `ref_slot` is the application's syntax slot (its implicit arguments' error context).
#[allow(clippy::too_many_arguments)]
pub fn elab_app_args_with_state<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: ExprId,
    f_type: Option<ExprId>,
    args: &[ElabTerm],
    expected_ty: Option<ExprId>,
    explicit: bool,
    ref_slot: u32,
) -> R<ExprId> {
    elab_app_args_core(
        chk,
        es,
        f,
        f_type,
        &[],
        args,
        expected_ty,
        explicit,
        ref_slot,
    )
}

/// Elaborates `term` against optional `expected_ty` completely inside `chk`'s native arena.
///
/// On any unsupported construct, coercion need, instance Lean fails to synthesize, or type error,
/// rolls back all metavariable assignments and newly created metavariables and returns a decline
/// error so the caller can fall back to the full elaborator cleanly. An instance whose search is
/// stuck stays pending, registered for Lean's next `synthesizeSyntheticMVars`.
pub fn elab_term<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    term: &ElabTerm,
    expected_ty: Option<ExprId>,
    record_info: bool,
) -> R<ElabOut> {
    let cp = chk.ctx.mctx().checkpoint();
    let created = chk.ctx.mctx().created_mark();
    let mut es = ElabState::for_checker(chk, record_info);
    let res = (|| {
        // The instances still pending are Lean's to synthesize, when its elaboration would
        // (`synthesizeSyntheticMVars`): what it does before may see them pending, as
        // `mkInstanceName`'s `mkForallFVars` does (`[TransOrd α]` counted as used by `compare`'s
        // pending `Ord ?α`: `instIsStrictCutCompare`, Std/Data/Internal/Cut.lean).
        let e = elab_term_go(chk, &mut es, term, expected_ty)?;
        // A universe constraint no assignment satisfies, left postponed, is one Lean's own
        // elaboration would not have made (Lean reports it only at the final `processPostponed`):
        // decline, so Lean elaborates the term (mathlib-flt's `Condensed/Discrete/Colimit.lean`
        // left `max (u+1) ?v =?= u`).
        let postponed = chk.ctx.mctx().engine_postponed().to_vec();
        for p in postponed {
            if crate::level::postponed_is_unsatisfiable(chk, p.lhs, p.rhs) {
                return decline(
                    "elab_term: a postponed universe constraint no assignment satisfies",
                );
            }
        }
        let errs = es.take_errs(chk)?;
        Ok(ElabOut {
            expr: e,
            infos: es.infos,
            errs,
            skipped_hole_scopes: es.skipped_hole_scopes,
            locals: es.locals,
        })
    })();
    if res.is_err() {
        chk.ctx.mctx_mut().rollback(cp);
        chk.ctx.mctx_mut().forget_created(created);
    }
    res
}

fn compound_info_idx(term: &ElabTerm) -> u32 {
    match term {
        ElabTerm::App { info_idx, .. }
        | ElabTerm::AppNamed { info_idx, .. }
        | ElabTerm::Paren { info_idx, .. }
        | ElabTerm::TypeAscription { info_idx, .. }
        | ElabTerm::Arrow { info_idx, .. }
        | ElabTerm::AnonymousCtor { info_idx, .. }
        | ElabTerm::StructInst { info_idx, .. }
        | ElabTerm::BinOp { info_idx, .. }
        | ElabTerm::BinRel { info_idx, .. }
        | ElabTerm::UnOp { info_idx, .. }
        | ElabTerm::Fun { info_idx, .. }
        | ElabTerm::Forall { info_idx, .. }
        | ElabTerm::Let { info_idx, .. }
        | ElabTerm::LVals { info_idx, .. } => *info_idx,
        _ => NO_INFO,
    }
}

/// `isPrivateName n` (Lean/PrivateName.lean): `_private` at the root of `n`.
fn is_private_name<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut n: NameId) -> bool {
    let header = C::static_name(chk, "_private");
    while n != header {
        n = match chk.st.name_view(n) {
            NameView::Str(p, _) | NameView::Num(p, _) => p,
            NameView::Anonymous => return false,
        };
    }
    true
}

/// Whether `term` blocks implicit lambda introduction (`Lean.Elab.Term.blockImplicitLambda`,
/// `src/Lean/Elab/Term/TermElabM.lean`).
#[inline]
fn blocks_implicit_lambda(term: &ElabTerm) -> bool {
    match term {
        ElabTerm::Paren { inner, .. } => blocks_implicit_lambda(inner),
        ElabTerm::App { explicit: true, .. }
        | ElabTerm::AppNamed { explicit: true, .. }
        | ElabTerm::Hole { .. }
        | ElabTerm::SyntheticHole { .. }
        | ElabTerm::TypeAscription { .. }
        | ElabTerm::Expr { .. } => true,
        ElabTerm::Fun { binders, .. } => binders
            .iter()
            .any(|b| matches!(b.bi, BinderInfo::Implicit | BinderInfo::InstImplicit)),
        _ => false,
    }
}

/// Whether `expected_ty` reduces to a `forall` whose binder triggers `useImplicitLambda`
/// (`BinderInfo::Implicit | BinderInfo::InstImplicit`, matching `TermElabM.lean:1779`).
#[inline]
fn expects_implicit_lambda<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    expected_ty: Option<ExprId>,
) -> R<bool> {
    let Some(et) = expected_ty else {
        return Ok(false);
    };
    let et = inst(chk, et);
    match chk.st.expr_view(et) {
        ExprView::Pi(_, _, _, bi) => {
            return Ok(matches!(
                bi,
                BinderInfo::Implicit | BinderInfo::InstImplicit
            ));
        }
        ExprView::Sort(_)
        | ExprView::BVar(_)
        | ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Lam(..) => return Ok(false),
        _ => {}
    }
    let w = chk.whnf(et)?;
    Ok(matches!(
        chk.st.expr_view(w),
        ExprView::Pi(_, _, _, bi) if matches!(bi, BinderInfo::Implicit | BinderInfo::InstImplicit)
    ))
}

/// `shouldPropagateExpectedTypeFor` (`src/Lean/Elab/App.lean:516-523`): do not propagate expected
/// type before an already-elaborated expression, `_` hole, or `?_` synthetic hole.
#[inline]
fn should_propagate_expected_type_for(arg: &ElabTerm) -> bool {
    !matches!(
        arg,
        ElabTerm::Expr { .. } | ElabTerm::Hole { .. } | ElabTerm::SyntheticHole { .. }
    )
}

/// `Lean.Meta.whnfForall e` (`src/Lean/Meta/Basic.lean:1050`): reduces `e` to WHNF and keeps
/// the reduct only when it is a `Pi`. Used by `elabAppArgs`'s `fTypeIsForall` (`App.lean:247`)
/// even when all explicit arguments are consumed, so trailing `{x}` / `[inst]` parameters behind
/// a `let`/`have` or type alias (e.g. `Equiv.algebra` in `TransferInstance.lean`) are applied.
#[inline]
fn whnf_forall<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    match chk.st.expr_view(e) {
        ExprView::Pi(..)
        | ExprView::Sort(_)
        | ExprView::BVar(_)
        | ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Lam(..) => return Ok(e),
        _ => {}
    }
    let w = chk.whnf(e)?;
    Ok(if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
        w
    } else {
        e
    })
}

pub(crate) fn elab_term_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    term: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    if !blocks_implicit_lambda(term) && expects_implicit_lambda(chk, expected_ty)? {
        return decline("elab_term: expected type opens implicit lambda");
    }
    let scope = es.enter_info(compound_info_idx(term), expected_ty);
    let mut res = elab_term_inner(chk, es, term, expected_ty);
    if res.is_ok() && runs_univ_checkpoint(term) {
        res = univ_checkpoint(chk).and(res);
    }
    es.leave_info(scope, &res);
    res
}

/// Whether Lean's elaborator of `term` runs [`univ_checkpoint`] at its end: an application
/// (`elabApp`; `@f` alone is `elabExplicit`'s, a name alone `elabIdent`'s), dot notation applied to
/// arguments (an application) or after `|>.` (`elabPipeProj`), `∀` and a dependent arrow
/// (`elabBinders`). (`let` and `have` run one before their bodies: `elab_let`.)
fn runs_univ_checkpoint(term: &ElabTerm) -> bool {
    match term {
        ElabTerm::App { args, .. } => !args.is_empty(),
        ElabTerm::LVals {
            univ_checkpoint, ..
        } => *univ_checkpoint,
        ElabTerm::AppNamed { .. } | ElabTerm::Forall { .. } => true,
        _ => false,
    }
}

/// `universeConstraintsCheckpoint` (Lean/Elab/Term/TermElabM.lean), at the end of `elabApp`,
/// `elabPipeProj` and `elabBindersEx`: the universe constraints postponed so far solved before what
/// follows is elaborated (`?u + 1 =?= imax (?a + 1) ?b` once `?b` is known and `?a` is not gives
/// `max v ?a`, where solving it after `?a := u` gives `max u v`), the stuck ones kept postponed; one
/// that fails is an error there (`exceptionOnFailure`).
pub(crate) fn univ_checkpoint<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> R<()> {
    if crate::level::process_postponed(chk, true)? {
        Ok(())
    } else {
        decline("elab: a universe constraint fails at a checkpoint")
    }
}

fn elab_term_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    term: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    match term {
        // An identifier elaborated as a term: `elabTermAux`'s node (`elabIdent`) around
        // `elabAppFnId`'s own (`addTermInfo`, no elaborator).
        ElabTerm::FVar { id, info_idx } => {
            let slot = es.enter_info(*info_idx, expected_ty);
            es.record_head(*info_idx, *id, expected_ty);
            let r = elab_app_args(chk, es, *id, &[], expected_ty, false, *info_idx);
            es.leave_info(slot, &r);
            r
        }
        ElabTerm::Const {
            name,
            levels,
            info_idx,
        } => {
            let f = elab_const_head_elab(chk, *name, levels.as_deref())?;
            let slot = es.enter_info(*info_idx, expected_ty);
            es.record_head(*info_idx, f, expected_ty);
            let r = elab_app_args(chk, es, f, &[], expected_ty, false, *info_idx);
            es.leave_info(slot, &r);
            r
        }
        ElabTerm::DotIdent {
            field,
            levels,
            info_idx,
        } => {
            let f = elab_dot_ident_head(chk, es, *field, levels.as_deref(), expected_ty)?;
            es.record(*info_idx, f, expected_ty);
            let e = elab_app_args(chk, es, f, &[], expected_ty, false, *info_idx)?;
            if e != f {
                es.record(*info_idx, e, expected_ty);
            }
            Ok(e)
        }
        ElabTerm::App {
            f,
            args,
            explicit,
            info_idx,
        } => {
            let f_expr = elab_app_head(chk, es, f, expected_ty)?;
            elab_app_args(chk, es, f_expr, args, expected_ty, *explicit, *info_idx)
        }
        ElabTerm::AppNamed {
            f,
            named_args,
            args,
            explicit,
            info_idx,
        } => {
            let f_expr = elab_app_head(chk, es, f, expected_ty)?;
            elab_app_args_core(
                chk,
                es,
                f_expr,
                None,
                named_args,
                args,
                expected_ty,
                *explicit,
                *info_idx,
            )
        }
        ElabTerm::NatLit { val, info_idx } => {
            let e = elab_nat_lit(chk, es, *val, expected_ty, *info_idx)?;
            es.record(*info_idx, e, expected_ty);
            Ok(e)
        }
        // `elabStrLit`, `elabCharLit`, `elabSort`/`elabProp`/`elabTypeStx` and `elabQuotedName`
        // return their term without consulting the expected type: what elaborated them checks it.
        ElabTerm::StrLit { val, info_idx } => {
            let e = chk.st.intern_expr(ExprView::Str(*val));
            es.record(*info_idx, e, expected_ty);
            Ok(e)
        }
        ElabTerm::CharLit { val, info_idx } => {
            let c_fn = chk
                .st
                .mk_const(es.names.char_of_nat, slean_term::LevelsId::EMPTY);
            let nat_lit = chk.st.intern_expr(ExprView::NatSmall(*val as u64));
            let e = chk.st.mk_app(c_fn, nat_lit);
            es.record(*info_idx, e, expected_ty);
            Ok(e)
        }
        ElabTerm::Sort { level, info_idx } => {
            let l = eval_elab_level(chk, level);
            let e = chk.st.mk_sort(l);
            es.record(*info_idx, e, expected_ty);
            Ok(e)
        }
        ElabTerm::QuotedName { name, info_idx } => {
            let e = name_to_expr(chk, *name)?;
            es.record(*info_idx, e, expected_ty);
            Ok(e)
        }
        ElabTerm::Hole { info_idx } => {
            let m = mk_hole(chk, es, MVarKind::Natural, *info_idx, expected_ty);
            Ok(m)
        }
        ElabTerm::SyntheticHole { info_idx } => {
            let m = mk_hole(chk, es, MVarKind::SyntheticOpaque, *info_idx, expected_ty);
            Ok(m)
        }
        ElabTerm::Paren { inner, .. } => elab_term_go(chk, es, inner, expected_ty),
        ElabTerm::TypeAscription { term, ty, .. } => {
            // `elabTypeAscription`: `withSynthesize (postpone := .yes) <| elabType type`, whose
            // default instances (`synthesizeUsingDefaultLoop`) the native elaborator does not
            // apply: one left pending there is declined.
            let outer_scope = es.enter_synth_scope();
            let ty_expr = crate::elab_binders::elab_type(chk, es, ty)?;
            synthesize_pending_insts(chk, es, es.scope_from, true)?;
            es.leave_synth_scope(outer_scope);
            // `ensureHasType type e`: the ascribed type, not the expected one.
            let e = elab_term_go(chk, es, term, Some(ty_expr))?;
            ensure_has_type(chk, e, Some(ty_expr))?;
            Ok(e)
        }
        ElabTerm::Arrow { domain, body, .. } => {
            // `elabArrow`: `elabType` on each side, each against its own `Sort ?u`; the expected
            // type is not consulted.
            let dom = crate::elab_binders::elab_type(chk, es, domain)?;
            let bod = crate::elab_binders::elab_type(chk, es, body)?;
            Ok(chk
                .st
                .mk_pi(es.names.arrow_binder, dom, bod, BinderInfo::Default))
        }
        ElabTerm::AnonymousCtor { args, info_idx } => {
            let Some(et) = expected_ty else {
                return decline("elab_anonymous_ctor: no expected type");
            };
            let et_i = inst(chk, et);
            let et_whnf = chk.whnf(et_i)?;
            let head = app_head(chk, et_whnf);
            let ExprView::Const(ind_name, _) = chk.st.expr_view(head) else {
                return decline("elab_anonymous_ctor: expected type head is not a constant");
            };
            let ctor_name = {
                let Some(ci) = chk.find_or_load_const(ind_name) else {
                    return decline("elab_anonymous_ctor: unknown inductive");
                };
                match &*ci {
                    ConstantInfo::Induct(iv) if iv.ctors.len() == 1 => iv.ctors[0],
                    _ => {
                        return decline(
                            "elab_anonymous_ctor: expected type is not a single-ctor inductive",
                        );
                    }
                }
            };
            // `isInaccessiblePrivateName ctor`, an error in a public scope or from another module:
            // Lean's elaborator decides.
            if is_private_name(chk, ctor_name) {
                return decline("elab_anonymous_ctor: a private constructor");
            }
            let ctor = elab_const_head(chk, ctor_name, None)?;
            // `withMacroExpansion stx (Ctor args) (elabTerm (Ctor args))`: the application's node
            // around the constructor's own.
            let slot = es.enter_expansion(*info_idx, Some(et));
            es.record_expansion_head(*info_idx, ctor, Some(et));
            let r = elab_app_args(chk, es, ctor, args, Some(et), false, *info_idx);
            es.leave_info(slot, &r);
            r
        }
        ElabTerm::StructInst {
            fields,
            explicit_ty,
            info_idx,
        } => {
            // `elabStructInst`: `withSynthesize (postpone := .yes) <| elabStructInstView ..`.
            let outer_scope = es.enter_synth_scope();
            let et = if let Some(ty_term) = explicit_ty {
                // `{ .. : T }` is `({ .. } : T)` (`expandStructInstExpectedType`): `elabType T`.
                let ty_expr = crate::elab_binders::elab_type(chk, es, ty_term)?;
                if let Some(outer_et) = expected_ty {
                    let outer_inst = inst(chk, outer_et);
                    let ty_inst = inst(chk, ty_expr);
                    if !defeq::is_def_eq(chk, outer_inst, ty_inst)? {
                        return decline("elab_struct_inst: explicit type annotation mismatch");
                    }
                }
                ty_expr
            } else {
                let Some(et) = expected_ty else {
                    return decline("elab_struct_inst: no expected type");
                };
                et
            };
            let et_i = inst(chk, et);
            let et_whnf = chk.whnf(et_i)?;
            let head = app_head(chk, et_whnf);
            let ExprView::Const(struct_name, _) = chk.st.expr_view(head) else {
                return decline("elab_struct_inst: expected type head is not a constant");
            };
            let Some((ctor_name, direct_fields)) = C::struct_direct_fields(chk, struct_name) else {
                return decline("elab_struct_inst: not a flat non-inherited structure");
            };
            if fields.len() != direct_fields.len() {
                return decline("elab_struct_inst: missing or extra fields");
            }
            // Reorder supplied fields to match the constructor's exact parameter order.
            let mut order: Vec<usize> = Vec::with_capacity(direct_fields.len());
            for &fname in &direct_fields {
                let Some(pos) = fields.iter().position(|(n, _)| *n == fname) else {
                    return decline("elab_struct_inst: required field not supplied");
                };
                order.push(pos);
            }
            let ctor = elab_const_head(chk, ctor_name, None)?;
            let e = elab_struct_ctor_args(chk, es, ctor, fields, &order, et, *info_idx)?;
            synthesize_pending_insts(chk, es, es.scope_from, false)?;
            es.leave_synth_scope(outer_scope);
            Ok(e)
        }
        ElabTerm::BinOp {
            f,
            lhs,
            rhs,
            info_idx,
        } => {
            // The tree's root, which opens the tree's own pending instances
            // ([`synthesize_pending_not_owned`]).
            let root = !std::mem::take(&mut es.op_child);
            let outer_owned = root.then(|| std::mem::take(&mut es.tree_owned));
            let f_expr = elab_op_head(chk, es, f)?;
            // `analyze`'s `(← instantiateMVars expectedType).cleanupAnnotations`.
            let unwrap_concrete =
                |chk: &mut Checker<'_, C>, es: &ElabState, ty: ExprId| -> Option<ExprId> {
                    let t = inst(chk, ty);
                    let t = cleanup_annotations(chk, &es.names, t);
                    (!chk.st.expr(t).has_mvar()).then_some(t)
                };
            let concrete_et = expected_ty.and_then(|et| unwrap_concrete(chk, es, et));
            let lhs_poly = is_binop_poly(lhs);
            let rhs_poly = is_binop_poly(rhs);
            let (lhs_e, rhs_e) = match (lhs_poly, rhs_poly) {
                (true, true) => {
                    let le = elab_op_operand(chk, es, lhs, concrete_et, true)?;
                    let re = elab_op_operand(chk, es, rhs, concrete_et, true)?;
                    (le, re)
                }
                // `analyze`'s maximal type, which the numeral takes (`applyCoe`): the expected
                // type when it is known (`nextMacroScope : MacroScope := firstFrontendMacroScope
                // + 1`'s numeral is a `MacroScope`, though `firstFrontendMacroScope` is a `Nat`),
                // otherwise the other operand's type, its annotations peeled.
                (false, true) => {
                    let le = elab_op_operand(chk, es, lhs, None, false)?;
                    let lt = infer::infer_type(chk, le)?;
                    let rhs_et = concrete_et.or_else(|| unwrap_concrete(chk, es, lt));
                    let re = elab_op_operand(chk, es, rhs, rhs_et, true)?;
                    (le, re)
                }
                (true, false) => {
                    let start = es.infos.len();
                    let re = elab_op_operand(chk, es, rhs, None, false)?;
                    let mid = es.infos.len();
                    let rt = infer::infer_type(chk, re)?;
                    let lhs_et = concrete_et.or_else(|| unwrap_concrete(chk, es, rt));
                    let le = elab_op_operand(chk, es, lhs, lhs_et, true)?;
                    // `toTree` elaborates the leaves left to right: the info of `lhs` first.
                    es.move_infos_before(start, mid);
                    (le, re)
                }
                (false, false) => {
                    let le = elab_op_operand(chk, es, lhs, None, false)?;
                    let re = elab_op_operand(chk, es, rhs, None, false)?;
                    (le, re)
                }
            };
            if root {
                synthesize_pending_not_owned(chk, es)?;
            }
            // Match `Lean.Elab.Term.Op.elabOp` (`extra.rs`): when the two operands do not share a
            // common type (e.g. `dir / "idx"` with `FilePath` and `String`, where `Div FilePath`
            // and `Coe String FilePath` coerce `"idx"` to `FilePath` before `HDiv FilePath String`),
            // or when `concrete_et` differs from the operands' type (e.g. `(a + b : Int)` over
            // `Nat` operands), decline so `extra.rs` runs `findMaxType` + `applyCoe` identically.
            let lt_raw = infer::infer_type(chk, lhs_e)?;
            let lt = inst(chk, lt_raw);
            let rt_raw = infer::infer_type(chk, rhs_e)?;
            let rt = inst(chk, rt_raw);
            // If either operand's type still has an unassigned metavariable (e.g. `fun bs a =>
            // a * bs` in `as.foldl (init := bs) ...`, `tests/elab/hmul2.lean:52`), decline instead
            // of equating `lt` and `rt`, which would spuriously assign `?α := Array α` before
            // later arguments constrain `?α` and heterogeneous `@[default_instance]` HMul runs.
            if chk.st.expr(lt).has_mvar() || chk.st.expr(rt).has_mvar() {
                return decline("binop: operand type contains metavariable");
            }
            let cp_op = chk.ctx.mctx().checkpoint();
            if !matches!(defeq::is_def_eq(chk, lt, rt), Ok(true)) {
                chk.ctx.mctx_mut().rollback(cp_op);
                return decline("binop: heterogeneous operand types");
            }
            if let Some(et) = concrete_et {
                let cp_et = chk.ctx.mctx().checkpoint();
                if !matches!(defeq::is_def_eq(chk, lt, et), Ok(true)) {
                    chk.ctx.mctx_mut().rollback(cp_et);
                    return decline("binop: expected type differs from operand type");
                }
            } else if let Some(et) = expected_ty {
                // `analyze` starts from the expected type when it is known, metavariables and
                // all, and compares the operands' types with it under `withNewMCtxDepth`.
                let t = inst(chk, et);
                let t = cleanup_annotations(chk, &es.names, t);
                if !is_unknown_type(chk, t) && t != lt {
                    return decline("binop: expected type Lean's analyze compares through hasCoe");
                }
            }
            let app_from = es.pending_count();
            let e =
                elab_app_pre_elab_args(chk, es, f_expr, &[lhs_e, rhs_e], expected_ty, *info_idx)?;
            es.own_pending_from(app_from);
            if let Some(outer) = outer_owned {
                es.tree_owned = outer;
            }
            Ok(e)
        }
        ElabTerm::BinRel {
            f,
            lhs,
            rhs,
            info_idx,
        } => {
            let f_expr = elab_op_head(chk, es, f)?;
            // `elabBinRelCore` runs under `withSynthesizeLight`: the instances its operands leave
            // pending (literals' and applications') are synthesized at its end.
            // `withSynthesizeLight`'s scope: the instances pending before it are set aside.
            let outer_scope = es.enter_synth_scope();
            let pending_from = es.scope_from;
            // `toTree lhs`, then `toTree rhs`, each ending with `synthesizeSyntheticMVars`
            // ([`synthesize_pending_not_owned`]): an operator side is in the relation's tree.
            let outer_owned = std::mem::take(&mut es.tree_owned);
            let le = elab_op_operand(chk, es, lhs, None, false)?;
            synthesize_pending_not_owned(chk, es)?;
            let re = elab_op_operand(chk, es, rhs, None, false)?;
            synthesize_pending_not_owned(chk, es)?;
            let lt_raw = infer::infer_type(chk, le)?;
            let lt = inst(chk, lt_raw);
            let rt_raw = infer::infer_type(chk, re)?;
            let rt = inst(chk, rt_raw);
            if !op_types_comparable(chk, &es.names, lt, rt) {
                return decline("binrel: operand types Lean's analyze compares through hasCoe");
            }
            // `analyze` finds no maximal type when both sides' types are unknown: the default
            // path applies the relation to the two sides with no operator tree node, against the
            // expected type (`elabAppArgs f … expectedType?`). Otherwise `toExprCore`'s `mkBinOp`
            // applies it with none (`expectedType? := none`), and nothing unifies the result with
            // the expected type.
            let default_path = is_unknown_type(chk, lt) && is_unknown_type(chk, rt);
            if default_path {
                es.make_open_transparent(*info_idx);
            }
            let app_et = if default_path { expected_ty } else { None };
            let e = elab_app_pre_elab_args(chk, es, f_expr, &[le, re], app_et, *info_idx)?;
            synthesize_pending_insts(chk, es, pending_from, true)?;
            es.tree_owned = outer_owned;
            es.leave_synth_scope(outer_scope);
            Ok(e)
        }
        ElabTerm::Expr { id } => Ok(*id),
        ElabTerm::Bound { idx, info_idx } => {
            let id = es.bound(*idx)?;
            elab_term_go(
                chk,
                es,
                &ElabTerm::FVar {
                    id,
                    info_idx: *info_idx,
                },
                expected_ty,
            )
        }
        ElabTerm::Fun { binders, body, .. } => {
            crate::elab_binders::elab_fun(chk, es, binders, body, expected_ty)
        }
        ElabTerm::Forall { binders, body, .. } => {
            crate::elab_binders::elab_forall(chk, es, binders, body)
        }
        ElabTerm::Let {
            name,
            ty,
            val,
            body,
            nondep,
            ref_idx,
            ty_idx,
            ..
        } => crate::elab_binders::elab_let(
            chk,
            es,
            *name,
            (ty, *ty_idx),
            val,
            body,
            *nondep,
            *ref_idx,
            expected_ty,
        ),
        ElabTerm::LVals {
            base,
            lvals,
            args,
            info_idx,
            ..
        } => {
            // `elabAppFnId`'s own node for the identifier's head, inside the term's
            // ([`compound_info_idx`]).
            let f = match &**base {
                ElabTerm::FVar {
                    id,
                    info_idx: b_info,
                } => {
                    es.record_head(*b_info, *id, expected_ty);
                    *id
                }
                ElabTerm::Const {
                    name,
                    levels,
                    info_idx: b_info,
                } => {
                    let c = elab_const_head_elab(chk, *name, levels.as_deref())?;
                    es.record_head(*b_info, c, expected_ty);
                    c
                }
                ElabTerm::Bound {
                    idx,
                    info_idx: b_info,
                } => {
                    let x = es.bound(*idx)?;
                    es.record_head(*b_info, x, expected_ty);
                    x
                }
                other => elab_term_go(chk, es, other, None)?,
            };
            crate::elab_lval::elab_lvals(chk, es, f, lvals, args, expected_ty, *info_idx)
        }
        ElabTerm::UnOp { f, arg, info_idx } => {
            // The tree's root ([`synthesize_pending_not_owned`]).
            let root = !std::mem::take(&mut es.op_child);
            let outer_owned = root.then(|| std::mem::take(&mut es.tree_owned));
            let f_expr = elab_op_head(chk, es, f)?;
            // `Op.elabOp` on `unop% f arg` (src/Lean/Elab/Extra.lean): the operand elaborated as a
            // leaf, without the expected type (`toTree`, the literals as `binop%`'s here, their
            // instances left pending: [`elab_binop_operand`]); `analyze` compares the expected type
            // with the operand's type under `withNewMCtxDepth`, through `hasCoe` when they differ
            // there ([`op_types_comparable`]); then `mkUnOp f leaf` elaborates the application with
            // no expected type, so `f`'s implicit arguments come from the operand's type, not from
            // the expected type, whose universes may be in another order (Mathlib's
            // `HomotopyCofiber`: `-𝟙 F` in `biprod.lift (𝟙 F) (-𝟙 F)`); finally
            // `ensureHasType expectedType? result`. An operand whose type the expected type does not
            // match takes `applyCoe`'s coercion: declined.
            // `analyze`'s `cleanupAnnotations` (an `@& Int` parameter's `mdata` peeled too).
            let et = expected_ty.map(|et| {
                let t = inst(chk, et);
                cleanup_annotations(chk, &es.names, t)
            });
            let concrete_et = et.filter(|t| !chk.st.expr(*t).has_mvar());
            let arg_e = if is_binop_poly(arg) {
                elab_op_operand(chk, es, arg, concrete_et, true)?
            } else {
                elab_op_operand(chk, es, arg, None, false)?
            };
            if root {
                synthesize_pending_not_owned(chk, es)?;
            }

            let at_raw = infer::infer_type(chk, arg_e)?;
            let at = inst(chk, at_raw);
            if chk.st.expr(at).has_expr_mvar() {
                return decline("unop: operand type contains metavariable");
            }
            if let Some(et) = et
                && !is_unknown_type(chk, et)
                && !op_types_comparable(chk, &es.names, et, at)
            {
                return decline("unop: expected type differs from operand type");
            }
            let app_from = es.pending_count();
            let e = elab_app_pre_elab_args(chk, es, f_expr, &[arg_e], expected_ty, *info_idx)?;
            es.own_pending_from(app_from);
            if let Some(outer) = outer_owned {
                es.tree_owned = outer;
            }
            Ok(e)
        }
    }
}

/// `elabAndAddNewArg`'s expected type for an argument: `fType`'s domain as it stands, taken
/// before the application loop instantiates `fType` (`raw_dom`), its `optParam`/`autoParam`
/// annotation peeled; `dom` (the normalized type's domain) when `fType` had to be normalized.
fn arg_expected_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &ElabState,
    raw_dom: Option<ExprId>,
    dom: ExprId,
) -> ExprId {
    match raw_dom {
        Some(d) => unwrap_opt_or_auto_param(chk, &es.names, d).0,
        None => dom,
    }
}

/// spec 027 FR28: an operand of `binop%` that the tree types (`et`: the other operand's type, or
/// the expected type). `Lean.Elab.Term.Op.toTree`'s `processLeaf` (`extra.rs`) elaborates every
/// leaf with no expected type, so a numeral `n` there is `@OfNat.ofNat ?α n ?inst` with `?inst`
/// left pending (`mkInstMVar` finds its type unknown), and `applyCoe`'s
/// `isDefEqGuarded maxType ?α` then assigns `?α` alone: the instance waits for Lean's next
/// `synthesizeSyntheticMVars`, and what looks at the term before that sees it. `mkInstanceName`
/// abstracts it over the instance's binders (`mkForallFVars`), so
/// `instance {p} [Fact p.Prime] : HasEnoughRootsOfUnity (ZMod p) (p - 1)` leaves `[Fact p.Prime]`
/// out of its name. A numeral (or a parenthesized one) is elaborated that way, then its type is
/// unified with `et`; any other operand is elaborated against `et`.
fn elab_binop_operand<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    t: &ElabTerm,
    et: Option<ExprId>,
) -> R<ExprId> {
    if !is_numeral_leaf(t) {
        return elab_term_go(chk, es, t, et);
    }
    let e = elab_term_go(chk, es, t, None)?;
    if let Some(et) = et {
        let ty_raw = infer::infer_type(chk, e)?;
        let ty = inst(chk, ty_raw);
        let cp = chk.ctx.mctx().checkpoint();
        if !matches!(defeq::is_def_eq(chk, et, ty), Ok(true)) {
            chk.ctx.mctx_mut().rollback(cp);
            return decline("binop: a numeral operand's type does not unify with the tree's");
        }
    }
    Ok(e)
}

/// Whether `t` is a numeral, possibly parenthesized (`processLeaf` elaborates `(n)` as `n`).
fn is_numeral_leaf(t: &ElabTerm) -> bool {
    match t {
        ElabTerm::NatLit { .. } => true,
        ElabTerm::Paren { inner, .. } => is_numeral_leaf(inner),
        _ => false,
    }
}

/// `isUnknown` of `Lean.Elab.Term.Op.analyze` (`extra.rs`): whether the type `t` (instantiated) is
/// headed by a metavariable, which `analyze` leaves out of the max type (no `hasCoe`).
fn is_unknown_type<C: ArenaCtx>(chk: &Checker<'_, C>, mut t: ExprId) -> bool {
    loop {
        match chk.st.expr_view(t) {
            ExprView::MVar(_) => return true,
            ExprView::App(f, _) => t = f,
            ExprView::Let(_, _, _, b, _) => t = b,
            ExprView::MData(_, e) => t = e,
            _ => return false,
        }
    }
}

/// spec 027 FR28: whether two types (instantiated) an operator's tree compares (`binrel%`'s
/// operands, or `unop%`'s operand and expected type) are comparable
/// the way `Lean.Elab.Term.Op.analyze` (`extra.rs`) finds them without asking `hasCoe`: the same
/// term, one of unknown type that unifies with the other ([`is_unknown_type`]), or
/// definitionally equal with no metavariable in either. Lean compares the operands'
/// types under `withNewMCtxDepth` (assigning none of the term's metavariables) and, when they
/// differ there, calls `hasCoe`, whose `coerceSimple?` expands the coercion it finds and records
/// that coercion's module as an extra module use (`expandCoe`), whether or not a coercion is then
/// inserted: `card o₁ ≤ card o₂` over `{o₁ o₂ : OrderType}`, whose types differ by universe
/// metavariables only, records `Init.Coe` (the identity `instCoeT`). When this is false the native
/// operator declines, so that Lean's elaborator runs `analyze`, `hasCoe` and `applyCoe`.
fn op_types_comparable<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    lt: ExprId,
    rt: ExprId,
) -> bool {
    if lt == rt {
        return true;
    }
    // An operand of unknown type (a numeral's `?α`) is left out of `analyze`'s comparison, and
    // `applyCoe` unifies it with the other's (`isDefEqGuarded maxType type`), no `hasCoe` asked:
    // unify the two here (a failure being where Lean coerces). The maximal type is the known
    // side's `withReducible whnf`: its metadata and `optParam` peeled (`den : Nat := 1`'s
    // `optParam Nat 1` gives the numeral of `den ≠ 0` the type `Nat`).
    let (l_unknown, r_unknown) = (is_unknown_type(chk, lt), is_unknown_type(chk, rt));
    let unknown = l_unknown || r_unknown;
    if !unknown && (chk.st.expr(lt).has_mvar() || chk.st.expr(rt).has_mvar()) {
        return false;
    }
    let (lt, rt) = match (l_unknown, r_unknown) {
        (true, false) => (lt, cleanup_annotations(chk, names, rt)),
        (false, true) => (cleanup_annotations(chk, names, lt), rt),
        _ => (lt, rt),
    };
    let cp = chk.ctx.mctx().checkpoint();
    let comparable = matches!(defeq::is_def_eq(chk, lt, rt), Ok(true));
    if !comparable {
        chk.ctx.mctx_mut().rollback(cp);
    }
    comparable
}

/// `Expr.cleanupAnnotations`: metadata and `optParam`/`autoParam`/`outParam` wrappers peeled,
/// as often as they nest.
fn cleanup_annotations<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    mut t: ExprId,
) -> ExprId {
    loop {
        let before = t;
        while let ExprView::MData(_, x) = chk.st.expr_view(t) {
            t = x;
        }
        t = unwrap_opt_or_auto_param(chk, names, t).0;
        if let ExprView::App(op, a) = chk.st.expr_view(t) {
            if matches!(chk.st.expr_view(op), ExprView::Const(n, _) if n == names.out_param) {
                t = a;
            }
        }
        if t == before {
            return t;
        }
    }
}

/// An operand of `binop%`/`unop%`: [`elab_binop_operand`] against `et` when `typed` (a numeral,
/// hole or operator the tree types), else elaborated with no expected type; an operator operand
/// marked as its tree's ([`ElabState::op_child`]).
fn elab_op_operand<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    t: &ElabTerm,
    et: Option<ExprId>,
    typed: bool,
) -> R<ExprId> {
    es.op_child = is_op_tree_node(t);
    let from = es.pending_count();
    let r = if typed {
        elab_binop_operand(chk, es, t, et)
    } else {
        elab_term_go(chk, es, t, None)
    };
    es.op_child = false;
    // A literal leaf's instance is the tree's own (an operator operand's own are noted where they
    // are made).
    if typed && !is_op_tree_node(t) {
        es.own_pending_from(from);
    }
    r
}

/// `Op.toTree`'s `resolveId? f`: the operator's head, with its `CompletionInfo.id` and no
/// `TermInfo` ([`ElabState::record_op_head`]).
fn elab_op_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: &ElabTerm,
) -> R<ExprId> {
    let e = match f {
        ElabTerm::FVar { id, .. } => *id,
        ElabTerm::Const { name, levels, .. } => {
            elab_const_head_elab(chk, *name, levels.as_deref())?
        }
        other => elab_term_go(chk, es, other, None)?,
    };
    if let ElabTerm::FVar { info_idx, .. } | ElabTerm::Const { info_idx, .. } = f {
        es.record_op_head(*info_idx, e);
    }
    Ok(e)
}

/// Whether `Op.toTree`'s `go` takes `t` into the tree it is in (`binop%`, `unop%`, parenthesized).
fn is_op_tree_node(t: &ElabTerm) -> bool {
    match t {
        ElabTerm::BinOp { .. } | ElabTerm::UnOp { .. } => true,
        ElabTerm::Paren { inner, .. } => is_op_tree_node(inner),
        _ => false,
    }
}

fn is_binop_poly(t: &ElabTerm) -> bool {
    match t {
        ElabTerm::NatLit { .. } | ElabTerm::Hole { .. } | ElabTerm::BinOp { .. } => true,
        ElabTerm::Paren { inner, .. } => is_binop_poly(inner),
        _ => false,
    }
}

/// Whether `f_type` has any remaining `optParam`/`autoParam` binder in its `Pi` telescope (which
/// Lean's `processExplicitArg` / `fTypeHasOptAutoParams` eta-expands when explicit args run out).
fn f_type_has_opt_auto_params<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    names: &ElabNames,
    mut ty: ExprId,
) -> bool {
    while let ExprView::Pi(_, dom, body, _) = chk.st.expr_view(ty) {
        if unwrap_opt_or_auto_param(chk, names, dom).1 {
            return true;
        }
        ty = body;
    }
    false
}

/// Builds `Lean.Name.toExprAux n` in the arena (`Lean.Name.mkStr1..8` for 1..=8 pure string
/// components, else `Lean.Name.str`/`Lean.Name.num`/`Lean.Name.anonymous`), declining if the
/// required `Lean.Name` constructors are not yet declared in the environment.
fn name_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: NameId) -> R<ExprId> {
    use slean_term::{LevelsId, NameView};
    // Check `isSimple n`: 1..=8 pure string components rooted at `Name.anonymous`.
    let mut parts: smallvec::SmallVec<[StrId; 8]> = smallvec::SmallVec::new();
    let mut cur = n;
    let simple = loop {
        match chk.st.name_view(cur) {
            NameView::Anonymous => break !parts.is_empty() && parts.len() <= 8,
            NameView::Str(pre, s) => {
                if parts.len() == 8 {
                    break false;
                }
                parts.push(s);
                cur = pre;
            }
            NameView::Num(..) => break false,
        }
    };
    if simple {
        const MK_STR: [&str; 8] = [
            "Lean.Name.mkStr1",
            "Lean.Name.mkStr2",
            "Lean.Name.mkStr3",
            "Lean.Name.mkStr4",
            "Lean.Name.mkStr5",
            "Lean.Name.mkStr6",
            "Lean.Name.mkStr7",
            "Lean.Name.mkStr8",
        ];
        let ctor_name = C::static_name(chk, MK_STR[parts.len() - 1]);
        if chk.find_or_load_const(ctor_name).is_none() {
            return decline("name_to_expr: Lean.Name.mkStrN not declared");
        }
        let mut e = chk.st.mk_const(ctor_name, LevelsId::EMPTY);
        for &s in parts.iter().rev() {
            let s_expr = chk.st.intern_expr(ExprView::Str(s));
            e = chk.st.mk_app(e, s_expr);
        }
        return Ok(e);
    }
    let nm_anon = C::static_name(chk, "Lean.Name.anonymous");
    let nm_str = C::static_name(chk, "Lean.Name.str");
    let nm_num = C::static_name(chk, "Lean.Name.num");
    if chk.find_or_load_const(nm_anon).is_none()
        || chk.find_or_load_const(nm_str).is_none()
        || chk.find_or_load_const(nm_num).is_none()
    {
        return decline("name_to_expr: Lean.Name constructors not declared");
    }
    let c_anon = chk.st.mk_const(nm_anon, LevelsId::EMPTY);
    let c_str = chk.st.mk_const(nm_str, LevelsId::EMPTY);
    let c_num = chk.st.mk_const(nm_num, LevelsId::EMPTY);
    fn go<C: ArenaCtx>(
        chk: &mut Checker<'_, C>,
        n: NameId,
        c_anon: ExprId,
        c_str: ExprId,
        c_num: ExprId,
    ) -> ExprId {
        match chk.st.name_view(n) {
            NameView::Anonymous => c_anon,
            NameView::Str(pre, s) => {
                let p = go(chk, pre, c_anon, c_str, c_num);
                let s_expr = chk.st.intern_expr(ExprView::Str(s));
                let f = chk.st.mk_app(c_str, p);
                chk.st.mk_app(f, s_expr)
            }
            NameView::Num(pre, k) => {
                let p = go(chk, pre, c_anon, c_str, c_num);
                let k_expr = chk.st.mk_nat_small(k);
                let f = chk.st.mk_app(c_num, p);
                chk.st.mk_app(f, k_expr)
            }
        }
    }
    Ok(go(chk, n, c_anon, c_str, c_num))
}

/// `elabHole` / `elabSyntheticHole`'s new hole: `mkFreshExprMVar expectedType? kind` (a fresh
/// type metavariable first when there is no expected type), then `registerMVarErrorHoleInfo`.
fn mk_hole<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    kind: MVarKind,
    info_idx: u32,
    expected_ty: Option<ExprId>,
) -> ExprId {
    let ty = match expected_ty {
        Some(et) => et,
        None => mk_fresh_type_mvar(chk),
    };
    let lctx = chk.ctx.mctx().current_lctx();
    let m = chk
        .ctx
        .mctx_mut()
        .mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, 0);
    es.errs.push(ElabErrInfo::Hole {
        mvar: m,
        slot: info_idx,
    });
    es.record(info_idx, m, expected_ty);
    m
}

/// Evaluates a lowered [`ElabLevel`] into the checker's arena, matching Lean's `elabLevel`
/// (`src/Lean/Elab/Level.lean`: `mkLevelMax'`, `mkLevelIMax'`, right-to-left fold order).
pub(crate) fn eval_elab_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: &ElabLevel) -> LevelId {
    match l {
        ElabLevel::Zero => LevelId::ZERO,
        ElabLevel::Succ(inner) => {
            let u = eval_elab_level(chk, inner);
            chk.st.mk_succ(u)
        }
        ElabLevel::Max(a, b) => {
            let v = eval_elab_level(chk, b);
            let u = eval_elab_level(chk, a);
            slean_kernel::mk_level_max_prime(&mut chk.st, u, v)
        }
        ElabLevel::IMax(a, b) => {
            let v = eval_elab_level(chk, b);
            let u = eval_elab_level(chk, a);
            if crate::level::is_never_zero(chk, v) {
                slean_kernel::mk_level_max_prime(&mut chk.st, u, v)
            } else if v == LevelId::ZERO || u == LevelId::ZERO {
                v
            } else if u == v {
                u
            } else {
                chk.st.mk_imax(u, v)
            }
        }
        ElabLevel::Param(name) => chk.st.mk_param(*name),
        ElabLevel::Hole => chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st),
    }
}

/// Evaluates lowered [`ElabLevel`] arguments (when present) and builds `Expr.const`.
pub(crate) fn elab_const_head_elab<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    name: NameId,
    levels: Option<&[ElabLevel]>,
) -> R<ExprId> {
    // `elabExplicitUnivs` is a `foldrM`: the last level is elaborated first, so the universe
    // metavariables of `c.{_, _, v}`'s holes are numbered right to left, which later decides
    // the order `Level.normalize` sorts them in (Mathlib's `PresheafedSpace.{_, _, v} C`).
    let evaled: Option<Vec<LevelId>> = levels.map(|ls| {
        let mut out: Vec<LevelId> = ls.iter().rev().map(|l| eval_elab_level(chk, l)).collect();
        out.reverse();
        out
    });
    elab_const_head(chk, name, evaled.as_deref())
}

/// Builds `Expr.const name ls`, minting fresh universe metavariables when `levels` is `None`.
pub(crate) fn elab_const_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    name: NameId,
    levels: Option<&[LevelId]>,
) -> R<ExprId> {
    let num_lparams = {
        let Some(ci) = chk.find_or_load_const(name) else {
            return decline("elab_const_head: constant not found in arena");
        };
        ci.cval().level_params.len()
    };
    let ls = match levels {
        Some(given) => {
            if given.len() != num_lparams {
                return decline("elab_const_head: universe level count mismatch");
            }
            chk.st.intern_levels(given)
        }
        None => {
            if num_lparams == 0 {
                chk.st.intern_levels(&[])
            } else {
                let mut fresh = Vec::with_capacity(num_lparams);
                for _ in 0..num_lparams {
                    let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
                    fresh.push(u);
                }
                // Match Lean's `Meta.mkFreshLevelMVars` (`Nat.foldM` consing onto `[]`).
                fresh.reverse();
                chk.st.intern_levels(&fresh)
            }
        }
    };
    Ok(chk.st.mk_const(name, ls))
}

/// `elabNumLit` in the arena: builds `@OfNat.ofNat.{u} ty (nat_lit val) inst_mvar` and queues
/// `inst_mvar` for native `synth_instance`.
fn elab_nat_lit<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    val: u64,
    expected_ty: Option<ExprId>,
    info_idx: u32,
) -> R<ExprId> {
    if chk.find_or_load_const(es.names.of_nat).is_none()
        || chk.find_or_load_const(es.names.of_nat_of_nat).is_none()
    {
        return decline("elab_nat_lit: OfNat not yet declared");
    }
    // `mkFreshTypeMVarFor expectedType?`: the literal's own synthetic type metavariable, unified
    // with the expected type (`discard <| isDefEq expectedType typeMVar`, which assigns an expected
    // `?α := ?t`).
    let ty = mk_fresh_type_mvar_kind(chk, MVarKind::Synthetic);
    if let Some(et) = expected_ty {
        defeq::is_def_eq(chk, et, ty)?;
    }
    let u = get_dec_level(chk, ty)?;
    // `getDecLevel` reads the level through level unification, which normalizes a `max`
    // (`Level.normalize` sorts its arguments: parameters by name, metavariables by their numbers;
    // Mathlib's `GrpCat.FilteredColimits.colimit_one_eq` has `OfNat.ofNat.{max v u}`): such a
    // literal stays on Lean's path.
    if level::has_max(chk, u) {
        return decline("elab_nat_lit: a universe `max` Meta's unifier normalizes");
    }
    let us = chk.st.intern_levels(&[u]);
    let lit = chk.st.mk_nat_small(val);
    let of_nat_c = chk.st.mk_const(es.names.of_nat, us);
    let inst_ty = chk.st.mk_apps(of_nat_c, &[ty, lit]);
    let lctx = chk.ctx.mctx().current_lctx();
    let inst_mvar = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
        &mut chk.st,
        inst_ty,
        MVarKind::Synthetic,
        lctx,
        0,
    );
    // `mkInstMVar`: `synthesizeInstMVarCore` at once, its metavariables and all
    // (`OfNat (?n → MyUnit) 1` has its instance); left pending
    // (`registerSyntheticMVarWithCurrentRef mvarId (.typeClass none)`) for Lean's next
    // `synthesizeSyntheticMVars` only when that search does not assign it, stuck on the type's
    // metavariables (`OfNat ?α 1`). Neither an enclosing application's end (its
    // `synthesizeAppInstMVars` takes only its own instance arguments) nor this term's end
    // synthesizes it: what elaborates on may abstract it over the context first, as `wlog`'s
    // revert does (Mathlib's `RiemannMapping`: the hypothesis it then depends on stays).
    // A search that fails (`.none`, not stuck: `OfNat (List ?α) 2`, whose only candidate
    // `Grind.Semiring.ofNat` fails whatever `?α` is) throws `failed to synthesize` there: in an
    // overloaded notation, that alternative fails.
    match synthesize_inst_core(chk, inst_mvar)? {
        InstOutcome::Resolved => {}
        InstOutcome::Failed => return decline("elab_nat_lit: no OfNat instance"),
        InstOutcome::Stuck => {
            es.pending.push(PendingInst {
                mvar: inst_mvar,
                arg: None,
            });
            es.errs.push(ElabErrInfo::PendingInst {
                mvar: inst_mvar,
                slot: info_idx,
            });
        }
    }
    let of_nat_fn = chk.st.mk_const(es.names.of_nat_of_nat, us);
    let r = chk.st.mk_apps(of_nat_fn, &[ty, lit, inst_mvar]);
    // `registerMVarErrorImplicitArgInfo mvar.mvarId! stx r`.
    es.errs.push(ElabErrInfo::ImplicitArg {
        mvar: inst_mvar,
        slot: info_idx,
        app: r,
    });
    Ok(r)
}

/// Mints a fresh natural metavariable of type `Sort ?u` (`mkFreshTypeMVar`).
fn mk_fresh_type_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> ExprId {
    mk_fresh_type_mvar_kind(chk, MVarKind::Natural)
}

/// `mkFreshTypeMVar kind`: `?t : Sort ?u`, the level metavariable made first.
fn mk_fresh_type_mvar_kind<C: ArenaCtx>(chk: &mut Checker<'_, C>, kind: MVarKind) -> ExprId {
    let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
    let sort_u = chk.st.mk_sort(u);
    let lctx = chk.ctx.mctx().current_lctx();
    chk.ctx
        .mctx_mut()
        .mk_fresh_expr_mvar_in(&mut chk.st, sort_u, kind, lctx, 0)
}

/// `Meta.getDecLevel`: infers `ty : Sort (u + 1)` and returns `u`.
fn get_dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    let sort_ty = infer::infer_type(chk, ty)?;
    let sort_ty = inst(chk, sort_ty);
    let sort_whnf = chk.whnf(sort_ty)?;
    let ExprView::Sort(lvl) = chk.st.expr_view(sort_whnf) else {
        return decline("get_dec_level: type does not have Sort type");
    };
    match level::dec_level(chk, lvl)? {
        Some(u) => Ok(u),
        None => decline("get_dec_level: level is not a successor (e.g. Prop)"),
    }
}

/// Verifies `infer_type(e)` reduces to a `Sort`.
pub(crate) fn ensure_is_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
    let ty = infer::infer_type(chk, e)?;
    let ty = inst(chk, ty);
    let ty = chk.whnf(ty)?;
    match chk.st.expr_view(ty) {
        ExprView::Sort(_) => Ok(()),
        _ => decline("ensure_is_type: not a Sort"),
    }
}

/// Checks Lean's `Expr.isProp e` (`e == Sort 0`, i.e. the sort `Prop` itself — matching
/// `Lean.Elab.Term.ElabAppArgs.propagateExpectedType` which disables propagation only when the
/// expected type is literally `Prop`, NOT when it is a proposition `p : Prop`).
fn is_prop_sort<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if let ExprView::Sort(l) = chk.st.expr_view(e) {
        let l = inst_level_of(chk, l);
        matches!(chk.st.level_view(l), LevelView::Zero)
    } else {
        false
    }
}

#[inline]
fn inst_level_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    crate::inst_level(chk, l)
}

/// Checks `infer_type(e) =?= expected_ty`, declining on mismatch (so Lean can try coercions or
/// report a full diagnostic).
pub(crate) fn ensure_has_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    expected_ty: Option<ExprId>,
) -> R<()> {
    let Some(et) = expected_ty else {
        return Ok(());
    };
    let e_ty = infer::infer_type(chk, e)?;
    if !defeq::is_def_eq(chk, e_ty, et)? {
        return decline("ensure_has_type: type mismatch or coercion");
    }
    Ok(())
}

/// Matches `Lean.Expr.consumeTypeAnnotations` (`app.rs:582`, `expr2.rs:482`): strips outer
/// `outParam α`, `semiOutParam α`, `optParam α default`, and `autoParam α tac` wrappers; returns
/// `(inner_dom, had_opt_or_auto)` so `outParam`/`semiOutParam` never leak into auto-implicit or
/// metavariable types (fixing `Init.Data.Iterators.Consumers.Monadic.Loop` ->
/// `Init.Data.Slice.InternalLemmas`).
fn unwrap_opt_or_auto_param<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    names: &ElabNames,
    mut dom: ExprId,
) -> (ExprId, bool) {
    let mut had_opt_or_auto = false;
    loop {
        let ExprView::App(f, a) = chk.st.expr_view(dom) else {
            return (dom, had_opt_or_auto);
        };
        match chk.st.expr_view(f) {
            ExprView::Const(c, _) if c == names.out_param || c == names.semi_out_param => {
                dom = a;
            }
            ExprView::App(head, ty_arg) => {
                if matches!(
                    chk.st.expr_view(head),
                    ExprView::Const(c, _) if c == names.opt_param || c == names.auto_param
                ) {
                    had_opt_or_auto = true;
                    dom = ty_arg;
                } else {
                    return (dom, had_opt_or_auto);
                }
            }
            _ => return (dom, had_opt_or_auto),
        }
    }
}

/// Resolves `.field` (`resolveDottedIdentFn`, `src/Lean/Elab/App.lean`) against `expected_ty`'s
/// resulting head constant, unfolding definitions up to 16 steps when needed.
fn elab_dot_ident_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &ElabState,
    field: NameId,
    levels: Option<&[ElabLevel]>,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let Some(et) = expected_ty else {
        return decline("dotIdent: no expected type");
    };
    let mut rt = inst(chk, et);
    for _ in 0..16 {
        // `whnfCoreUnfoldingAnnotations` + non-dependent `withForallBody`.
        loop {
            let (unwrapped, _) = unwrap_opt_or_auto_param(chk, &es.names, rt);
            let w = chk.whnf_core(unwrapped, false, false)?;
            rt = inst(chk, w);
            match chk.st.expr_view(rt) {
                ExprView::Pi(_, _, body, _) if !chk.has_loose_bvar(body, 0) => {
                    rt = body;
                }
                ExprView::Pi(..) => {
                    return decline("dotIdent: dependent forall expected type");
                }
                _ => break,
            }
        }
        let head = app_head(chk, rt);
        if let ExprView::Const(type_name, _) = chk.st.expr_view(head) {
            if let Some(resolved) = C::resolve_dot_ident(chk, type_name, field) {
                return elab_const_head_elab(chk, resolved, levels);
            }
        }
        match defeq::unfold_definition(chk, rt)? {
            Some(next) if next != rt => rt = inst(chk, next),
            _ => return decline("dotIdent: unresolved against expected type"),
        }
    }
    decline("dotIdent: unfold limit exceeded")
}

/// Native `ElabAppArgs`: inserts implicit / instance-implicit / strict-implicit metavariables,
/// propagates `expected_ty` before the first explicit argument, recursively elaborates every
/// explicit argument inside the same arena session, synthesizes queued instance metavariables
/// for this application, and checks `expected_ty`.
fn elab_app_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    match f {
        ElabTerm::FVar {
            id,
            info_idx: f_info,
        } => {
            es.record_head(*f_info, *id, expected_ty);
            Ok(*id)
        }
        ElabTerm::Const {
            name,
            levels,
            info_idx: f_info,
        } => {
            let c = elab_const_head_elab(chk, *name, levels.as_deref())?;
            es.record_head(*f_info, c, expected_ty);
            Ok(c)
        }
        ElabTerm::DotIdent {
            field,
            levels,
            info_idx: f_info,
        } => {
            let c = elab_dot_ident_head(chk, es, *field, levels.as_deref(), expected_ty)?;
            es.record_head(*f_info, c, expected_ty);
            Ok(c)
        }
        ElabTerm::Bound {
            idx,
            info_idx: f_info,
        } => {
            let x = es.bound(*idx)?;
            es.record_head(*f_info, x, expected_ty);
            Ok(x)
        }
        other => elab_term_go(chk, es, other, None),
    }
}

fn elab_struct_ctor_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    ctor: ExprId,
    fields: &[(NameId, ElabTerm)],
    order: &[usize],
    expected_ty: ExprId,
    ref_slot: u32,
) -> R<ExprId> {
    // Pass ordered field arguments by reference using `elab_app_args_ordered` (zero cloning of
    // `ElabTerm` trees): reuse `elab_app_args_core` directly when already in constructor order.
    let in_order = order.iter().enumerate().all(|(i, &p)| i == p);
    if in_order && order.is_empty() {
        return elab_app_args(chk, es, ctor, &[], Some(expected_ty), false, ref_slot);
    }
    let ordered: Vec<&ElabTerm> = order.iter().map(|&p| &fields[p].1).collect();
    elab_app_args_refs(chk, es, ctor, &ordered, expected_ty, ref_slot)
}

/// Elaborates a constructor application against `expected_ty` from borrowed argument references
/// (used by `ElabTerm::StructInst` so field terms can be reordered without cloning).
fn elab_app_args_refs<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut f: ExprId,
    args: &[&ElabTerm],
    expected_ty: ExprId,
    ref_slot: u32,
) -> R<ExprId> {
    let ft = infer::infer_type(chk, f)?;
    let mut f_type = inst(chk, ft);
    let mut own: Vec<usize> = Vec::new();
    let mut arg_idx = 0usize;
    let mut propagated = false;
    let cur_lctx = chk.ctx.mctx().current_lctx();
    let mut implicits = Vec::new();

    loop {
        // The domain as it stands, metavariables in place (an argument's expected type).
        let raw_dom = match chk.st.expr_view(f_type) {
            ExprView::Pi(_, d, _, _) => Some(d),
            _ => None,
        };
        f_type = inst(chk, f_type);
        if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
            f_type = whnf_forall(chk, f_type)?;
            if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                if arg_idx < args.len() {
                    try_synthesize_app_inst_mvars(chk, es, &own)?;
                    synthesize_pending_insts(chk, es, es.scope_from, false)?;
                    let ft_i = inst(chk, f_type);
                    f_type = chk.whnf(ft_i)?;
                    if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                        return decline("elab_struct_inst: non-function constructor type");
                    }
                } else {
                    break;
                }
            }
        }
        let ExprView::Pi(bname, dom, body, bi) = chk.st.expr_view(f_type) else {
            unreachable!("checked Pi above");
        };
        let (dom_unwrapped, is_opt_or_auto) = unwrap_opt_or_auto_param(chk, &es.names, dom);
        match bi {
            BinderInfo::Implicit => {
                if is_opt_or_auto {
                    return decline("elab_struct_inst: implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::InstImplicit => {
                if is_opt_or_auto {
                    return decline("elab_struct_inst: inst-implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Synthetic,
                    cur_lctx.clone(),
                    0,
                );
                own.push(es.push_inst_mvar(m));
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::StrictImplicit => {
                if arg_idx >= args.len() {
                    break;
                }
                if is_opt_or_auto {
                    return decline("elab_struct_inst: strict-implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::Default => {
                if arg_idx >= args.len() {
                    if is_opt_or_auto || f_type_has_opt_auto_params(chk, &es.names, f_type) {
                        return decline("elab_struct_inst: omitted autoParam/optParam");
                    }
                    break;
                }
                if !propagated && should_propagate_expected_type_for(args[arg_idx]) {
                    if propagate_expected_type(
                        chk,
                        es,
                        &own,
                        f_type,
                        args.len() - arg_idx,
                        &[],
                        0,
                        false,
                        expected_ty,
                    )? {
                        propagated = true;
                    }
                }
                let dom_inst = inst(chk, dom_unwrapped);
                let arg_et = arg_expected_type(chk, es, raw_dom, dom_unwrapped);
                let arg_expr = elab_term_go(chk, es, args[arg_idx], Some(arg_et))?;
                let arg_ty = infer::infer_type(chk, arg_expr)?;
                if !defeq::is_def_eq(chk, arg_ty, dom_inst)? {
                    return decline("elab_struct_inst: field type mismatch or coercion");
                }
                f = chk.st.mk_app(f, arg_expr);
                note_arg(chk, es, arg_expr, bname);
                f_type = crate::infer::instantiate_beta_rev_range(chk, body, 0, 1, &[arg_expr]);
                arg_idx += 1;
            }
        }
    }
    register_implicits(es, implicits, ref_slot, f);
    try_synthesize_app_inst_mvars(chk, es, &own)?;
    let e_ty = infer::infer_type(chk, f)?;
    let et_inst = inst(chk, expected_ty);
    if !defeq::is_def_eq(chk, et_inst, e_ty)? {
        return decline("elab_struct_inst: resulting type mismatch");
    }
    synthesize_app_inst_mvars(chk, es, &own, ref_slot, f)?;
    Ok(f)
}

pub(crate) fn elab_app_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: ExprId,
    args: &[ElabTerm],
    expected_ty: Option<ExprId>,
    explicit: bool,
    ref_slot: u32,
) -> R<ExprId> {
    elab_app_args_core(chk, es, f, None, &[], args, expected_ty, explicit, ref_slot)
}

/// `addNewArg argName arg`'s `registerMVarArgName` when `arg` is a metavariable.
fn note_arg<C: ArenaCtx>(chk: &Checker<'_, C>, es: &mut ElabState, arg: ExprId, name: NameId) {
    if matches!(chk.st.expr_view(arg), ExprView::MVar(_)) {
        es.errs.push(ElabErrInfo::ArgName { mvar: arg, name });
    }
}

/// `ElabAppArgs.finalize`'s first step: each implicit argument's error context, the application
/// as it stands ([`ElabErrInfo::ImplicitArg`]).
fn register_implicits(es: &mut ElabState, implicits: Vec<ExprId>, ref_slot: u32, app: ExprId) {
    for mvar in implicits {
        es.errs.push(ElabErrInfo::ImplicitArg {
            mvar,
            slot: ref_slot,
            app,
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn elab_app_args_core<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut f: ExprId,
    known_f_type: Option<ExprId>,
    named_args: &[(NameId, ElabTerm)],
    args: &[ElabTerm],
    expected_ty: Option<ExprId>,
    explicit: bool,
    ref_slot: u32,
) -> R<ExprId> {
    if named_args.len() > 64 {
        return decline("elab_app_args: > 64 named arguments");
    }
    let mut f_type = match known_f_type {
        Some(ft) => ft,
        None => infer::infer_type(chk, f)?,
    };
    f_type = inst(chk, f_type);
    if (!args.is_empty() || !named_args.is_empty())
        && matches!(chk.st.expr_view(f_type), ExprView::MVar(_))
    {
        return decline("elab_app_args: function type is unassigned metavariable");
    }

    let mut own: Vec<usize> = Vec::new();
    let mut arg_idx = 0usize;
    let mut used_named: u64 = 0;
    let mut remaining_named = named_args.len();
    let mut propagated = false;
    let cur_lctx = chk.ctx.mctx().current_lctx();
    let mut implicits = Vec::new();
    // `resultTypeOutParam?`: the implicit argument the result type is, when it is an output
    // parameter of a later instance argument.
    let mut result_out_param: Option<ExprId> = None;

    loop {
        // The domain as it stands, metavariables in place (a `fun` argument's expected type).
        let raw_dom = match chk.st.expr_view(f_type) {
            ExprView::Pi(_, d, _, _) => Some(d),
            _ => None,
        };
        f_type = inst(chk, f_type);
        if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
            f_type = whnf_forall(chk, f_type)?;
            if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                if arg_idx < args.len() || remaining_named > 0 {
                    // Normalize function type (synthesizing any pending instance mvars first so
                    // polymorphic heads like `HAdd.hAdd` / `CoeFun` expose their `Pi`).
                    try_synthesize_app_inst_mvars(chk, es, &own)?;
                    synthesize_pending_insts(chk, es, es.scope_from, false)?;
                    let ft_i = inst(chk, f_type);
                    f_type = chk.whnf(ft_i)?;
                    if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                        return decline(
                            "elab_app_args: non-function head with remaining arguments",
                        );
                    }
                } else {
                    break;
                }
            }
        }

        let ExprView::Pi(bname, dom, body, bi) = chk.st.expr_view(f_type) else {
            unreachable!("checked Pi above");
        };

        let (dom_unwrapped, is_opt_or_auto) = unwrap_opt_or_auto_param(chk, &es.names, dom);

        // Match Lean's `elabAppArgs.main` (`app.rs:1102`): check named arguments by binder name
        // before dispatching on `BinderInfo`.
        if remaining_named > 0 {
            if let Some(nidx) = named_args
                .iter()
                .enumerate()
                .position(|(i, (nm, _))| (used_named & (1u64 << i)) == 0 && *nm == bname)
            {
                let named_val = &named_args[nidx].1;
                if !propagated && should_propagate_expected_type_for(named_val) {
                    if let Some(et) = expected_ty {
                        if propagate_expected_type(
                            chk,
                            es,
                            &own,
                            f_type,
                            args.len() - arg_idx,
                            named_args,
                            used_named,
                            explicit,
                            et,
                        )? {
                            propagated = true;
                        }
                    }
                }
                used_named |= 1u64 << nidx;
                remaining_named -= 1;
                let dom_inst = inst(chk, dom_unwrapped);
                let arg_et = arg_expected_type(chk, es, raw_dom, dom_unwrapped);
                let arg_expr = elab_term_go(chk, es, named_val, Some(arg_et))?;
                let arg_ty = infer::infer_type(chk, arg_expr)?;
                if !defeq::is_def_eq(chk, arg_ty, dom_inst)? {
                    return decline("elab_app_args: named argument type mismatch or coercion");
                }
                f = chk.st.mk_app(f, arg_expr);
                note_arg(chk, es, arg_expr, bname);
                f_type = crate::infer::instantiate_beta_rev_range(chk, body, 0, 1, &[arg_expr]);
                continue;
            }
        }

        let effective_bi = if explicit { BinderInfo::Default } else { bi };

        match effective_bi {
            BinderInfo::Implicit => {
                if is_opt_or_auto {
                    return decline("elab_app_args: implicit autoParam/optParam");
                }
                if arg_idx == args.len()
                    && remaining_named == 0
                    && expected_type_has_implicit_pi(chk, expected_ty)?
                {
                    return decline("elab_app_args: higher-order implicit expected type");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                // `addImplicitArg`'s `isNextOutParamOfLocalInstanceAndResult`: the result type is
                // this argument, an output parameter of a later instance argument (`γ` of
                // `HShiftLeft.hShiftLeft`): the expected type is not propagated (it would assign
                // the output parameter before its instance, e.g. as `@& Nat`'s `mdata`).
                // `resultIsOutParamSupport`: once `Lean.Internal.coeM` is declared.
                if result_out_param.is_none()
                    && chk.find_or_load_const(es.names.coe_m).is_some()
                    && is_next_out_param_result(chk, &es.names, body)
                {
                    result_out_param = Some(m);
                    propagated = true;
                }
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::InstImplicit => {
                if is_opt_or_auto {
                    return decline("elab_app_args: inst-implicit autoParam/optParam");
                }
                if arg_idx == args.len()
                    && remaining_named == 0
                    && expected_type_has_implicit_pi(chk, expected_ty)?
                {
                    return decline("elab_app_args: higher-order inst-implicit expected type");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Synthetic,
                    cur_lctx.clone(),
                    0,
                );
                own.push(es.push_inst_mvar(m));
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::StrictImplicit => {
                if arg_idx >= args.len() && remaining_named == 0 {
                    break;
                }
                if is_opt_or_auto {
                    return decline("elab_app_args: strict-implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::Default => {
                if arg_idx >= args.len() {
                    if remaining_named > 0 {
                        return decline("elab_app_args: named argument needs eta-expansion");
                    }
                    if is_opt_or_auto
                        || (!explicit && f_type_has_opt_auto_params(chk, &es.names, f_type))
                    {
                        return decline("elab_app_args: omitted autoParam/optParam");
                    }
                    break;
                }
                // `shouldPropagateExpectedTypeFor`: never at an already-elaborated arg or hole.
                if !propagated && should_propagate_expected_type_for(&args[arg_idx]) {
                    if let Some(et) = expected_ty {
                        if propagate_expected_type(
                            chk,
                            es,
                            &own,
                            f_type,
                            args.len() - arg_idx,
                            named_args,
                            used_named,
                            explicit,
                            et,
                        )? {
                            propagated = true;
                        }
                    }
                }
                let dom_inst = inst(chk, dom_unwrapped);
                // Match Lean's `processInstImplicitArg` under `@` (`explicit = true`): a `_` hole
                // supplied for an `[inst]` parameter creates a synthetic instance metavariable and
                // queues it for type class synthesis (e.g. `@foo _ _ l a`).
                if explicit && bi == BinderInfo::InstImplicit {
                    if let ElabTerm::Hole { info_idx } = args[arg_idx] {
                        let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                            &mut chk.st,
                            dom_inst,
                            MVarKind::Synthetic,
                            cur_lctx.clone(),
                            0,
                        );
                        own.push(es.push_inst_mvar(m));
                        es.skipped_hole_scopes += 1;
                        // `processInstImplicitArg`'s `addTermInfo`: no elaborator.
                        es.record_head(info_idx, m, Some(dom_inst));
                        f = chk.st.mk_app(f, m);
                        note_arg(chk, es, m, bname);
                        f_type = chk.instantiate_body(body, m);
                        arg_idx += 1;
                        continue;
                    }
                }
                // `elabAndAddNewArg`: the argument's expected type is `fType`'s domain as it
                // stands. A `fun` unfolds it with its metavariables in place, so a function
                // assigned to one is beta-reduced by `instantiateMVars` once applied
                // (Lake's `recFetchMemoize`: `β (keyOf a)`, not `(fun a => β (keyOf a)) a`).
                let arg_et = arg_expected_type(chk, es, raw_dom, dom_unwrapped);
                let arg_expr = elab_term_go(chk, es, &args[arg_idx], Some(arg_et))?;
                let arg_ty = infer::infer_type(chk, arg_expr)?;
                if !defeq::is_def_eq(chk, arg_ty, dom_inst)? {
                    return decline("elab_app_args: argument type mismatch or coercion");
                }
                f = chk.st.mk_app(f, arg_expr);
                note_arg(chk, es, arg_expr, bname);
                f_type = crate::infer::instantiate_beta_rev_range(chk, body, 0, 1, &[arg_expr]);
                arg_idx += 1;
            }
        }
    }

    register_implicits(es, implicits, ref_slot, f);
    if remaining_named > 0 {
        return decline("elab_app_args: unused named argument");
    }
    // Match Lean's `elabAppArgs.finalize` (`src/Lean/Elab/App.lean:629, 648-657`): compute
    // `eType ← inferType e` (not unfolded `f_type`), synthesize ready instances before and after
    // `isDefEq expectedType eType`.
    let e_ty = infer::infer_type(chk, f)?;
    if let Some(om) = result_out_param {
        // `finalize` with `resultTypeOutParam?`: the instances synthesized, the result is not
        // unified with the expected type (the caller's `ensureHasType` is).
        synthesize_app_inst_mvars(chk, es, &own, ref_slot, f)?;
        let v = inst(chk, om);
        if matches!(chk.st.expr_view(v), ExprView::MVar(_)) {
            return decline("elab_app_args: output parameter result type not synthesized");
        }
        return Ok(f);
    }
    if let Some(et) = expected_ty {
        try_synthesize_app_inst_mvars(chk, es, &own)?;
        let e_ty = inst(chk, e_ty);
        let et_inst = inst(chk, et);
        if !defeq::is_def_eq(chk, et_inst, e_ty)? {
            return decline("elab_app_args: resulting type mismatch or coercion");
        }
    }
    synthesize_app_inst_mvars(chk, es, &own, ref_slot, f)?;

    Ok(f)
}

/// `isNextOutParamOfLocalInstanceAndResult` (`Lean.Elab.Term.ElabAppArgs`): `body`, the function
/// type under the implicit binder just taken (bound variable 0 there), ends in that binder
/// (`isResultType`), and a later instance binder's class takes it as an output parameter
/// (`isOutParamOfLocalInstance`).
fn is_next_out_param_result<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    body: ExprId,
) -> bool {
    let mut t = body;
    let mut depth = 0u32;
    let mut out_param = false;
    loop {
        match chk.st.expr_view(t) {
            ExprView::Pi(_, dom, b, bi) => {
                if bi == BinderInfo::InstImplicit && !out_param {
                    out_param = is_out_param_of(chk, names, dom, depth);
                }
                t = b;
                depth += 1;
            }
            ExprView::BVar(i) => return out_param && i == depth,
            _ => return false,
        }
    }
}

/// `isOutParamOf x 0 args cType` for an instance binder's type `C args`: bound variable `depth`
/// (the implicit binder, seen from that type) is an argument at one of `C`'s output parameters.
fn is_out_param_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    inst_ty: ExprId,
    depth: u32,
) -> bool {
    let mut args = Vec::new();
    let mut h = inst_ty;
    while let ExprView::App(f, a) = chk.st.expr_view(h) {
        args.push(a);
        h = f;
    }
    args.reverse();
    let ExprView::Const(c, _) = chk.st.expr_view(h) else {
        return false;
    };
    let Some(ci) = chk.find_or_load_const(c) else {
        return false;
    };
    let mut c_ty = ci.cval().ty;
    for a in args {
        let ExprView::Pi(_, d, b, _) = chk.st.expr_view(c_ty) else {
            return false;
        };
        let is_out = matches!(chk.st.expr_view(d), ExprView::App(op, _)
            if matches!(chk.st.expr_view(op), ExprView::Const(n, _) if n == names.out_param));
        if is_out && matches!(chk.st.expr_view(a), ExprView::BVar(i) if i == depth) {
            return true;
        }
        c_ty = b;
    }
    false
}

/// Applies `f` to already-elaborated positional arguments `pre_args` (used by `BinOp`), inserting
/// implicit and instance-implicit metavariables, checking each argument type via `isDefEq`, running
/// best-effort instance synthesis, and unifying with `expected_ty`.
fn elab_app_pre_elab_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut f: ExprId,
    pre_args: &[ExprId],
    expected_ty: Option<ExprId>,
    ref_slot: u32,
) -> R<ExprId> {
    let mut f_type = infer::infer_type(chk, f)?;
    f_type = inst(chk, f_type);
    if !pre_args.is_empty() && matches!(chk.st.expr_view(f_type), ExprView::MVar(_)) {
        return decline("elab_app_pre_elab_args: function type is unassigned metavariable");
    }

    let mut own: Vec<usize> = Vec::new();
    let mut arg_idx = 0usize;
    let cur_lctx = chk.ctx.mctx().current_lctx();
    let mut implicits = Vec::new();

    loop {
        f_type = inst(chk, f_type);
        if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
            f_type = whnf_forall(chk, f_type)?;
            if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                if arg_idx < pre_args.len() {
                    try_synthesize_app_inst_mvars(chk, es, &own)?;
                    synthesize_pending_insts(chk, es, es.scope_from, false)?;
                    let ft_i = inst(chk, f_type);
                    f_type = chk.whnf(ft_i)?;
                    if !matches!(chk.st.expr_view(f_type), ExprView::Pi(..)) {
                        return decline(
                            "elab_app_pre_elab_args: non-function head with remaining args",
                        );
                    }
                } else {
                    break;
                }
            }
        }
        let ExprView::Pi(bname, dom, body, bi) = chk.st.expr_view(f_type) else {
            unreachable!("checked Pi above");
        };
        let (dom_unwrapped, is_opt_or_auto) = unwrap_opt_or_auto_param(chk, &es.names, dom);
        match bi {
            BinderInfo::Implicit => {
                if is_opt_or_auto {
                    return decline("elab_app_pre_elab_args: implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::InstImplicit => {
                if is_opt_or_auto {
                    return decline("elab_app_pre_elab_args: inst-implicit autoParam/optParam");
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Synthetic,
                    cur_lctx.clone(),
                    0,
                );
                own.push(es.push_inst_mvar(m));
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::StrictImplicit => {
                if arg_idx >= pre_args.len() {
                    break;
                }
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    dom_unwrapped,
                    MVarKind::Natural,
                    cur_lctx.clone(),
                    0,
                );
                implicits.push(m);
                f = chk.st.mk_app(f, m);
                note_arg(chk, es, m, bname);
                f_type = chk.instantiate_body(body, m);
            }
            BinderInfo::Default => {
                if arg_idx >= pre_args.len() {
                    if is_opt_or_auto {
                        return decline("elab_app_pre_elab_args: omitted autoParam/optParam");
                    }
                    break;
                }
                let arg_expr = pre_args[arg_idx];
                let arg_ty = infer::infer_type(chk, arg_expr)?;
                let dom_inst = inst(chk, dom_unwrapped);
                if !defeq::is_def_eq(chk, arg_ty, dom_inst)? {
                    return decline("elab_app_pre_elab_args: arg type mismatch or coercion");
                }
                f = chk.st.mk_app(f, arg_expr);
                note_arg(chk, es, arg_expr, bname);
                f_type = crate::infer::instantiate_beta_rev_range(chk, body, 0, 1, &[arg_expr]);
                arg_idx += 1;
            }
        }
    }

    register_implicits(es, implicits, ref_slot, f);
    let e_ty = infer::infer_type(chk, f)?;
    if let Some(et) = expected_ty {
        try_synthesize_app_inst_mvars(chk, es, &own)?;
        let e_ty = inst(chk, e_ty);
        let et_inst = inst(chk, et);
        if !defeq::is_def_eq(chk, et_inst, e_ty)? {
            return decline("elab_app_pre_elab_args: resulting type mismatch or coercion");
        }
    }
    synthesize_app_inst_mvars(chk, es, &own, ref_slot, f)?;
    Ok(f)
}

/// Checks if `expected_ty` reduces to a `Pi` with a non-default (implicit/inst/strict) binder.
fn expected_type_has_implicit_pi<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    expected_ty: Option<ExprId>,
) -> R<bool> {
    let Some(et) = expected_ty else {
        return Ok(false);
    };
    let et_i = inst(chk, et);
    let et_whnf = chk.whnf(et_i)?;
    Ok(matches!(
        chk.st.expr_view(et_whnf),
        ExprView::Pi(_, _, _, bi) if bi != BinderInfo::Default
    ))
}

/// `propagateExpectedType` (`Lean.Elab.Term.ElabAppArgs.propagateExpectedType`): before the first
/// explicit argument, if `expected_ty` is not `Prop` and the application's resulting type after
/// `remaining_explicit` explicit arguments does not depend on un-elaborated bound arguments,
/// unifies `resulting_ty =?= expected_ty` (rolling back on failure so propagation is best-effort).
#[allow(clippy::too_many_arguments)]
fn propagate_expected_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    own: &[usize],
    mut f_type: ExprId,
    mut remaining_explicit: usize,
    named_args: &[(NameId, ElabTerm)],
    mut used_named: u64,
    explicit: bool,
    expected_ty: ExprId,
) -> R<bool> {
    let et = inst(chk, expected_ty);
    if is_prop_sort(chk, et) {
        return Ok(false);
    }
    let mut binders_crossed = 0u32;
    let mut remaining_named = named_args.len() - used_named.count_ones() as usize;
    loop {
        let f_type_view = if matches!(chk.st.expr_view(f_type), ExprView::Pi(..))
            || chk.st.expr(f_type).loose_bvar_range() > 0
        {
            f_type
        } else {
            whnf_forall(chk, f_type)?
        };
        let ExprView::Pi(bname, dom, body, bi) = chk.st.expr_view(f_type_view) else {
            break;
        };
        if remaining_named > 0 {
            if let Some(nidx) = named_args
                .iter()
                .enumerate()
                .position(|(i, (nm, _))| (used_named & (1u64 << i)) == 0 && *nm == bname)
            {
                used_named |= 1u64 << nidx;
                remaining_named -= 1;
                f_type = body;
                binders_crossed += 1;
                continue;
            }
        }
        let is_exp = explicit || bi == BinderInfo::Default;
        if is_exp {
            if remaining_explicit == 0 {
                let (_, is_opt_or_auto) = unwrap_opt_or_auto_param(chk, &es.names, dom);
                if !explicit
                    && (is_opt_or_auto || f_type_has_opt_auto_params(chk, &es.names, f_type_view))
                {
                    // `elab_app_args` always declines on omitted `optParam`/`autoParam` once all
                    // explicit args are consumed; declining here avoids elaborating those explicit
                    // args without expected-type propagation (which can blow up `whnf` heartbeats
                    // on unconstrained metavariables before reaching the decline).
                    return decline("elab_app_args: omitted autoParam/optParam");
                }
                break;
            }
            remaining_explicit -= 1;
            f_type = body;
            binders_crossed += 1;
        } else {
            // Trailing implicit/inst-implicit after all explicit args or between explicit args.
            if remaining_explicit == 0 && remaining_named == 0 && bi == BinderInfo::StrictImplicit {
                break;
            }
            f_type = body;
            binders_crossed += 1;
        }
    }
    if remaining_explicit != 0 || remaining_named != 0 {
        return Ok(false);
    }
    // Only propagate if `f_type` has no loose bound variables referring to the skipped binders.
    if binders_crossed > 0 && chk.st.expr(f_type).loose_bvar_range() > 0 {
        return Ok(false);
    }
    try_synthesize_app_inst_mvars(chk, es, own)?;
    let et = inst(chk, et);
    let f_type = inst(chk, f_type);
    let cp = chk.ctx.mctx().checkpoint();
    match defeq::is_def_eq(chk, et, f_type) {
        Ok(true) => Ok(true),
        _ => {
            chk.ctx.mctx_mut().rollback(cp);
            Ok(false)
        }
    }
}

/// What [`synthesize_inst_core`] made of an instance metavariable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum InstOutcome {
    /// Synthesized, and unified with the metavariable.
    Resolved,
    /// The search is stuck: tried again later.
    Stuck,
    /// No instance: Lean's `failed to synthesize`.
    Failed,
}

/// `synthesizeInstMVarCore` (Lean/Elab/Term/TermElabM.lean) on the instance metavariable `m`: an
/// instance is synthesized for its type and unified with it (`?m =?= val`, whose check of the two
/// types may postpone a universe constraint), or with its value when it has one already
/// (`oldVal =?= val`, which solves the metavariables inside the value): `propagateExpectedType`, an
/// argument's unification or closing a binder assigned it. Where they do not unify, Lean throws, or
/// tries again later when either waits on a pending metavariable: declined.
fn synthesize_inst_core<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<InstOutcome> {
    let val = match C::synth_inst_value(chk, m)? {
        crate::InstSynth::Found(val) => val,
        crate::InstSynth::Stuck => return Ok(InstOutcome::Stuck),
        crate::InstSynth::Failed => return Ok(InstOutcome::Failed),
    };
    let old_val = inst(chk, m);
    if !defeq::is_def_eq(chk, old_val, val)? {
        return decline(
            "synthesizeInstMVarCore: the instance does not unify with its metavariable",
        );
    }
    Ok(InstOutcome::Resolved)
}

/// [`synthesize_inst_core`] on the session's instance argument `es.inst_mvars[i]`, unless resolved:
/// whether it is now.
fn try_synthesize_inst_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    i: usize,
) -> R<bool> {
    if es.inst_resolved[i] {
        return Ok(false);
    }
    let m = es.inst_mvars[i];
    match synthesize_inst_core(chk, m)? {
        InstOutcome::Resolved => {
            es.inst_resolved[i] = true;
            es.pending_done.insert(m);
            Ok(true)
        }
        outcome => {
            es.inst_failed[i] = outcome == InstOutcome::Failed;
            Ok(false)
        }
    }
}

/// Each of the session's instance arguments from `from` on tried once ([`try_synthesize_inst_at`]):
/// whether one was resolved.
fn try_synthesize_inst_mvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    from: usize,
) -> R<bool> {
    let mut progress = false;
    let mut i = from;
    while i < es.inst_mvars.len() {
        progress |= try_synthesize_inst_at(chk, es, i)?;
        i += 1;
    }
    Ok(progress)
}

/// `trySynthesizeAppInstMVars` (`App.lean:355`): an application's own instance arguments (`own`,
/// their places in `es.inst_mvars`) each tried once, the ones still unassigned staying its own. Not
/// those of the applications elaborated as its arguments: those are pending already, Lean's
/// `synthesizeSyntheticMVars`' to synthesize.
fn try_synthesize_app_inst_mvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    own: &[usize],
) -> R<()> {
    for &i in own {
        try_synthesize_inst_at(chk, es, i)?;
    }
    Ok(())
}

/// `synthesizeAppInstMVars` (`App.lean:368`, `Term.synthesizeAppInstMVars`), at an application's
/// end: each of its own instance arguments tried once more, one still unassigned registered
/// pending (`registerSyntheticMVarWithCurrentRef mvarId (.typeClass none)`, then
/// `registerMVarErrorImplicitArgInfo mvarId ref app`) for Lean's next `synthesizeSyntheticMVars`.
fn synthesize_app_inst_mvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    own: &[usize],
    ref_slot: u32,
    app: ExprId,
) -> R<()> {
    for &i in own {
        try_synthesize_inst_at(chk, es, i)?;
        if !es.inst_resolved[i] {
            if es.inst_failed[i] {
                return decline(
                    "synthesizeAppInstMVars: an instance argument Lean fails to synthesize",
                );
            }
            let mvar = es.inst_mvars[i];
            es.pending.push(PendingInst { mvar, arg: Some(i) });
            es.errs.push(ElabErrInfo::PendingInst {
                mvar,
                slot: ref_slot,
            });
            es.errs.push(ElabErrInfo::ImplicitArg {
                mvar,
                slot: ref_slot,
                app,
            });
        }
    }
    Ok(())
}

/// `mkInstMVar` (`TermElabM.lean`) on the instance metavariable `m` just made: synthesized at once
/// (`synthesizeInstMVarCore`), else registered pending (`registerSyntheticMVarWithCurrentRef`).
pub(crate) fn mk_inst_mvar_pending<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    m: ExprId,
    slot: u32,
) -> R<()> {
    let i = es.push_inst_mvar(m);
    try_synthesize_inst_at(chk, es, i)?;
    if !es.inst_resolved[i] {
        if es.inst_failed[i] {
            return decline("mkInstMVar: an instance Lean fails to synthesize");
        }
        es.pending.push(PendingInst {
            mvar: m,
            arg: Some(i),
        });
        es.errs.push(ElabErrInfo::PendingInst { mvar: m, slot });
    }
    Ok(())
}

/// Whether the pending instance `es.pending[k]` is assigned now.
fn pending_resolved(es: &ElabState, k: usize) -> bool {
    let p = es.pending[k];
    match p.arg {
        Some(i) => es.inst_resolved[i],
        None => es.pending_done.contains(&p.mvar),
    }
}

/// `synthesizeSyntheticMVars` over the instances left pending from `from` on
/// ([`ElabState::pending_count`]), in the order they were registered, while one gets assigned;
/// with `all`, a `withSynthesize` point that declines when one stays pending (where Lean's
/// `postpone := .partial` keeps it).
pub(crate) fn synthesize_pending_insts<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    from: usize,
    all: bool,
) -> R<()> {
    let ks: Vec<usize> = (from..es.pending.len()).collect();
    synthesize_pending_at(chk, es, &ks, all)
}

/// `Op.toTree`'s `synthesizeSyntheticMVars (postpone := .yes)` once its leaves are elaborated: the
/// instances left pending, but the tree's own ([`ElabState::tree_owned`]). Lean's leaves have no
/// expected type there (a literal's `OfNat ?α n` is stuck until `applyCoe`), where the native tree
/// gave them the type `applyCoe` gives later, and its operator applications are made after. An
/// earlier term's are synthesized, and a separate tree's inside a leaf (`twoPow w (w - 1) - 1`'s
/// inner `1`), as Lean's synthesis takes them (`⟨n, n + 1, n + 2⟩`'s `1` at `n + 2`'s tree).
fn synthesize_pending_not_owned<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
) -> R<()> {
    let ks: Vec<usize> = (es.scope_from..es.pending.len())
        .filter(|k| !es.tree_owned.contains(k))
        .collect();
    synthesize_pending_at(chk, es, &ks, false)
}

/// [`synthesize_pending_insts`] over the pending instances at `ks` (places in `es.pending`, in
/// order).
fn synthesize_pending_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    ks: &[usize],
    all: bool,
) -> R<()> {
    loop {
        let mut progress = false;
        for &k in ks {
            if pending_resolved(es, k) {
                continue;
            }
            let p = es.pending[k];
            match p.arg {
                Some(i) => {
                    progress |= try_synthesize_inst_at(chk, es, i)?;
                    if !es.inst_resolved[i] && es.inst_failed[i] {
                        return decline(
                            "synthesizeSyntheticMVars: an instance Lean fails to synthesize",
                        );
                    }
                }
                // A literal's (`mkInstMVar`), assigned since or not (closing a binder abstracts
                // it, `?n x`).
                None => match synthesize_inst_core(chk, p.mvar)? {
                    InstOutcome::Resolved => {
                        es.pending_done.insert(p.mvar);
                        progress = true;
                    }
                    InstOutcome::Failed => {
                        return decline(
                            "synthesizeSyntheticMVars: a literal's instance Lean fails to synthesize",
                        );
                    }
                    InstOutcome::Stuck => {}
                },
            }
        }
        if !progress {
            break;
        }
    }
    if all && ks.iter().any(|&k| !pending_resolved(es, k)) {
        return decline("synthesize_pending_insts: an instance left pending");
    }
    Ok(())
}

/// Fixpoint synthesis over `es.inst_mvars[from..]`: repeats until no further instance metavariables
/// can be resolved, then declines if any remain unresolved.
pub(crate) fn synthesize_inst_mvars_fixpoint<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    from: usize,
) -> R<()> {
    loop {
        if !try_synthesize_inst_mvars(chk, es, from)? {
            break;
        }
    }
    for i in from..es.inst_mvars.len() {
        if !es.inst_resolved[i] {
            return decline("synthesize_inst_mvars: instance synthesis did not resolve mvar");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ctx::ReduceCtx;
    use crate::{Config, Flags, MCtx, NameGen, ProjInfo};
    use slean_term::{LevelsId, Local};

    /// Minimal `ArenaCtx` test host over an in-memory lean4export environment.
    struct TestCtx {
        mctx: MCtx,
        cfg: Config,
        local_insts: Vec<(NameId, ExprId)>,
        /// Optional mock typeclass resolution answer for `synth_pending`.
        mock_inst: Option<ExprId>,
    }

    impl ReduceCtx for TestCtx {
        const MVARS: bool = true;
        const FOREIGN_FVARS: bool = false;
        const KERNEL_RECURSORS: bool = true;
        const META_LEVELS: bool = true;

        fn unfold_ok(&self, _st: &Local<'_>, _c: &ConstantInfo) -> bool {
            true
        }
        fn zeta(&self) -> bool {
            true
        }
        fn zeta_delta(&self) -> bool {
            true
        }
        fn mvar_value(&mut self, _st: &mut Local<'_>, e: ExprId) -> Option<ExprId> {
            self.mctx.value(e)
        }
        fn whnf_delayed_assigned(
            chk: &mut Checker<'_, Self>,
            f: ExprId,
            e: ExprId,
        ) -> R<Option<ExprId>> {
            crate::whnf_delayed_assigned(chk, f, e)
        }
        fn mvar_type(&mut self, _st: &mut Local<'_>, e: ExprId) -> Option<ExprId> {
            self.mctx.decl(e).map(|d| d.ty)
        }
    }

    impl ArenaCtx for TestCtx {
        fn mctx(&self) -> &MCtx {
            &self.mctx
        }
        fn mctx_mut(&mut self) -> &mut MCtx {
            &mut self.mctx
        }
        fn local_instances<'c>(chk: &'c mut Checker<'_, Self>) -> &'c mut Vec<(NameId, ExprId)> {
            &mut chk.ctx.local_insts
        }
        fn config(&self) -> Config {
            self.cfg
        }
        fn with_config<T>(
            chk: &mut Checker<'_, Self>,
            cfg: Config,
            f: impl FnOnce(&mut Checker<'_, Self>) -> T,
        ) -> T {
            let old = chk.ctx.cfg;
            chk.ctx.cfg = cfg;
            let r = f(chk);
            chk.ctx.cfg = old;
            r
        }
        fn flags(&self) -> Flags {
            Flags::default()
        }
        fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
            None
        }
        fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<u32>> {
            None
        }
        fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
            Ok(None)
        }
        fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
            Ok(Vec::new())
        }
        fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: slean_term::MDataId) -> bool {
            false
        }
        fn is_nondep_let(_chk: &mut Checker<'_, Self>, _x: ExprId) -> bool {
            false
        }
        fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
            false
        }
        fn structure_field_projection(
            _chk: &mut Checker<'_, Self>,
            _induct: NameId,
            _i: u32,
        ) -> Option<NameId> {
            None
        }
        fn aux_parent_projection_info(
            _chk: &mut Checker<'_, Self>,
            _c: NameId,
        ) -> Option<(u32, bool)> {
            None
        }
        fn charge_heartbeats(&self, _n: u64) {}

        fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
            Ok(())
        }
        fn synth_pending(chk: &mut Checker<'_, Self>, m: ExprId) -> R<bool> {
            if let Some(val) = chk.ctx.mock_inst {
                let ok = defeq::is_def_eq(chk, m, val)?;
                return Ok(ok);
            }
            Ok(false)
        }
    }

    /// `T : Type`, `U : Type`, `t : T`, `u : U`, `Cls : Type → Type`, `instT : Cls T`,
    /// `myId : {α : Type} → α → α`, `useCls : {α : Type} → [Cls α] → α → α`.
    const ELAB_EXPORT: &str = concat!(
        r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
        "\n",
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        "\n",
        r#"{"in":2,"str":{"pre":0,"str":"U"}}"#,
        "\n",
        r#"{"in":3,"str":{"pre":0,"str":"t"}}"#,
        "\n",
        r#"{"in":4,"str":{"pre":0,"str":"u"}}"#,
        "\n",
        r#"{"in":5,"str":{"pre":0,"str":"myId"}}"#,
        "\n",
        r#"{"in":6,"str":{"pre":0,"str":"α"}}"#,
        "\n",
        r#"{"in":7,"str":{"pre":0,"str":"x"}}"#,
        "\n",
        r#"{"in":8,"str":{"pre":0,"str":"Cls"}}"#,
        "\n",
        r#"{"in":9,"str":{"pre":0,"str":"instT"}}"#,
        "\n",
        r#"{"in":10,"str":{"pre":0,"str":"useCls"}}"#,
        "\n",
        r#"{"in":11,"str":{"pre":0,"str":"inst"}}"#,
        "\n",
        r#"{"in":12,"str":{"pre":0,"str":"myEq"}}"#,
        "\n",
        r#"{"in":13,"str":{"pre":0,"str":"y"}}"#,
        "\n",
        r#"{"il":1,"succ":0}"#,
        "\n",
        r#"{"ie":0,"sort":1}"#,
        "\n",
        r#"{"ie":17,"sort":0}"#,
        "\n",
        r#"{"const":{"name":1,"us":[]},"ie":1}"#,
        "\n",
        r#"{"const":{"name":2,"us":[]},"ie":2}"#,
        "\n",
        r#"{"bvar":0,"ie":3}"#,
        "\n",
        r#"{"bvar":1,"ie":4}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"default","body":4,"name":7,"type":3},"ie":5}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"implicit","body":5,"name":6,"type":0},"ie":6}"#,
        "\n",
        r#"{"ie":7,"lam":{"binderInfo":"default","body":3,"name":7,"type":3}}"#,
        "\n",
        r#"{"ie":8,"lam":{"binderInfo":"implicit","body":7,"name":6,"type":0}}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"default","body":0,"name":6,"type":0},"ie":9}"#,
        "\n",
        r#"{"const":{"name":8,"us":[]},"ie":10}"#,
        "\n",
        r#"{"app":{"arg":1,"fn":10},"ie":11}"#,
        "\n",
        r#"{"app":{"arg":3,"fn":10},"ie":12}"#,
        "\n",
        r#"{"bvar":2,"ie":13}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"default","body":13,"name":7,"type":4},"ie":14}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"instImplicit","body":14,"name":11,"type":12},"ie":15}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"implicit","body":15,"name":6,"type":0},"ie":16}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"default","body":17,"name":13,"type":4},"ie":18}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"default","body":18,"name":7,"type":3},"ie":19}"#,
        "\n",
        r#"{"forallE":{"binderInfo":"implicit","body":19,"name":6,"type":0},"ie":20}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":1}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":2}}"#,
        "\n",
        r#"{"def":{"all":[5],"hints":{"regular":1},"levelParams":[],"name":5,"safety":"safe","type":6,"value":8}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":8,"type":9}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":9,"type":11}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":10,"type":16}}"#,
        "\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":12,"type":20}}"#,
        "\n",
    );

    fn with_test_checker<R>(f: impl FnOnce(&mut Checker<'_, TestCtx>) -> R) -> R {
        let ex = slean_olean::ndjson::read_bytes(ELAB_EXPORT.as_bytes(), 1).expect("read export");
        let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("build env");
        let mut st = ex.store.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let mut mctx = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        mctx.ngen = NameGen { prefix, idx: 1 };
        let ctx = TestCtx {
            mctx,
            local_insts: Vec::new(),
            cfg: Config {
                transparency: crate::Transparency::Default,
                beta: true,
                iota: true,
                zeta: true,
                zeta_have: true,
                zeta_delta: true,
                zeta_unused: true,
                proj: crate::ProjMode::Yes,
                eta_struct: 0,
                proof_irrelevance: true,
                assign_synthetic_opaque: false,
                fo_approx: false,
                ctx_approx: false,
                const_approx: false,
                quasi_pattern_approx: false,
                is_def_eq_stuck_ex: false,
                unification_hints: false,
                offset_cnstrs: true,
                config_univ_approx: true,
                in_type_class_resolution: false,
                univ_approx: true,
                synth_pending_depth: 0,
                max_synth_pending_depth: 1,
            },
            mock_inst: None,
        };
        let mut chk = Checker::with_ctx_on(st, &env, ctx, None);
        f(&mut chk)
    }

    #[test]
    fn arena_elab_nested_polymorphic_app_and_explicit_mode() {
        with_test_checker(|chk| {
            let t_ty_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_ty_nm, LevelsId::EMPTY);
            let t_nm = chk.st.mk_name_from_dotted("t");
            let id_nm = chk.st.mk_name_from_dotted("myId");
            // `myId (myId t)` against expected type `T` -> `@myId T (@myId T t)`.
            let term = ElabTerm::App {
                f: Box::new(ElabTerm::Const {
                    name: id_nm,
                    levels: None,
                    info_idx: 1,
                }),
                args: vec![ElabTerm::App {
                    f: Box::new(ElabTerm::Const {
                        name: id_nm,
                        levels: None,
                        info_idx: 2,
                    }),
                    args: vec![ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: 3,
                    }],
                    explicit: false,
                    info_idx: 4,
                }],
                explicit: false,
                info_idx: 5,
            };
            let out = elab_term(chk, &term, Some(t_ty), true).expect("elaborates cleanly");
            // spec 027 FR37: the two applications and their heads, and `t`, an argument: its
            // `elabIdent` node around `elabAppFnId`'s.
            assert_eq!(out.infos.len(), 6);
            let e = inst(chk, out.expr);
            let ty = infer::infer_type(chk, e).expect("infers type");
            assert!(defeq::is_def_eq(chk, ty, t_ty).expect("defeq"));
            // Instantiated result must have zero remaining metavariables (both `{α}` solved to `T`).
            assert!(!chk.st.expr(e).has_mvar());
        });
    }

    #[test]
    fn arena_elab_explicit_hole_at_inst_implicit_synthesizes_instance() {
        with_test_checker(|chk| {
            let inst_nm = chk.st.mk_name_from_dotted("instT");
            let inst_e = chk.st.mk_const(inst_nm, LevelsId::EMPTY);
            chk.ctx.mock_inst = Some(inst_e);
            let use_cls = chk.st.mk_name_from_dotted("useCls");
            let t_nm = chk.st.mk_name_from_dotted("t");
            // `@useCls _ _ t`: first `_` solved by `t : T`, second `_` at `[Cls α]` must queue
            // instance synthesis (`synth_pending`) and resolve to `instT` with zero leftover mvars.
            let term = ElabTerm::App {
                f: Box::new(ElabTerm::Const {
                    name: use_cls,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                args: vec![
                    ElabTerm::Hole { info_idx: NO_INFO },
                    ElabTerm::Hole { info_idx: NO_INFO },
                    ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                ],
                explicit: true,
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &term, None, false).expect("@useCls _ _ t elaborates");
            assert_eq!(out.skipped_hole_scopes, 1);
            let e = inst(chk, out.expr);
            assert!(
                !chk.st.expr(e).has_mvar(),
                "expected instance hole in `@useCls _ _ t` to be synthesized, got {}",
                chk.pp(e)
            );
        });
    }

    #[test]
    fn arena_elab_arrow_uses_lean_hygienic_binder_and_rolls_back_on_mismatch() {
        with_test_checker(|chk| {
            let t_nm = chk.st.mk_name_from_dotted("T");
            let u_nm = chk.st.mk_name_from_dotted("U");
            let u_ty = chk.st.mk_const(u_nm, LevelsId::EMPTY);
            let t_val = chk.st.mk_name_from_dotted("t");
            let id_nm = chk.st.mk_name_from_dotted("myId");

            // `T → U` must use Lean's exact `a._@._internal._hyg.0` binder name.
            let arrow = ElabTerm::Arrow {
                domain: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                body: Box::new(ElabTerm::Const {
                    name: u_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &arrow, None, false).expect("arrow elaborates");
            let names = ElabNames::intern(&mut chk.st);
            match chk.st.expr_view(out.expr) {
                ExprView::Pi(bname, _, _, BinderInfo::Default) => {
                    assert_eq!(bname, names.arrow_binder);
                }
                other => panic!("expected Pi, got {other:?}"),
            }

            // Type mismatch (`myId t` against expected type `U`) must decline and leave zero
            // newly created or assigned metavariables for write-back.
            let created_before = chk.ctx.mctx().created_mvars().count();
            let assigned_before = chk.ctx.mctx().engine_assigned().len();
            let mismatch = ElabTerm::App {
                f: Box::new(ElabTerm::Const {
                    name: id_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                args: vec![ElabTerm::Const {
                    name: t_val,
                    levels: None,
                    info_idx: NO_INFO,
                }],
                explicit: false,
                info_idx: NO_INFO,
            };
            assert!(elab_term(chk, &mismatch, Some(u_ty), false).is_err());
            assert_eq!(chk.ctx.mctx().created_mvars().count(), created_before);
            assert_eq!(chk.ctx.mctx().engine_assigned().len(), assigned_before);
        });
    }

    #[test]
    fn arena_elab_binrel_elaborates_operands_without_relation_expected_type() {
        with_test_checker(|chk| {
            let eq_nm = chk.st.mk_name_from_dotted("myEq");
            let id_nm = chk.st.mk_name_from_dotted("myId");
            let t_nm = chk.st.mk_name_from_dotted("t");
            let u_nm = chk.st.mk_name_from_dotted("u");
            let zero = chk.st.intern_level(LevelView::Zero);
            let prop_ty = chk.st.mk_sort(zero);

            // Positive: `myEq (myId t) t : Prop` elaborates both operands with `None` (NOT `Prop`),
            // unifies `{α} := T`, and checks the resulting type is `Prop` with 0 leftover mvars.
            let eq_term = ElabTerm::BinRel {
                f: Box::new(ElabTerm::Const {
                    name: eq_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                lhs: Box::new(ElabTerm::App {
                    f: Box::new(ElabTerm::Const {
                        name: id_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    }),
                    args: vec![ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    }],
                    explicit: false,
                    info_idx: NO_INFO,
                }),
                rhs: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &eq_term, Some(prop_ty), false).expect("myEq elaborates");
            let e = inst(chk, out.expr);
            assert!(!chk.st.expr(e).has_mvar());
            let ty = infer::infer_type(chk, e).expect("infers Prop");
            assert!(defeq::is_def_eq(chk, ty, prop_ty).expect("defeq Prop"));

            // Negative: `myEq t u` (type mismatch T vs U) declines cleanly with 0 leaked mvars.
            let created_before = chk.ctx.mctx().created_mvars().count();
            let bad_rel = ElabTerm::BinRel {
                f: Box::new(ElabTerm::Const {
                    name: eq_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                lhs: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                rhs: Box::new(ElabTerm::Const {
                    name: u_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                info_idx: NO_INFO,
            };
            assert!(elab_term(chk, &bad_rel, Some(prop_ty), false).is_err());
            assert_eq!(chk.ctx.mctx().created_mvars().count(), created_before);
        });
    }

    #[test]
    fn arena_elab_standalone_const_with_implicits_records_raw_head_for_ilean() {
        with_test_checker(|chk| {
            let id_nm = chk.st.mk_name_from_dotted("myId");
            let t_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let t_to_t = chk
                .st
                .mk_pi(NameId::ANONYMOUS, t_ty, t_ty, BinderInfo::Default);
            // Standalone `myId` against `T → T`: the term's node (`elabIdent`) holding the applied
            // `@myId T`, around the head's own node holding the raw `Const(myId)` (for `.ilean`
            // references), as `elabAppFnId`'s `addTermInfo` records it (spec 027 FR37).
            let term = ElabTerm::Const {
                name: id_nm,
                levels: None,
                info_idx: 7,
            };
            let out = elab_term(chk, &term, Some(t_to_t), true).expect("standalone myId");
            assert_eq!(out.infos.len(), 2);
            assert_eq!(out.infos[0].info_idx, 7);
            assert!(!out.infos[0].head);
            assert_eq!(out.infos[0].expr, out.expr);
            assert!(matches!(
                chk.st.expr_view(out.infos[0].expr),
                ExprView::App(_, _)
            ));
            assert_eq!((out.infos[1].info_idx, out.infos[1].parent), (7, 0));
            assert!(out.infos[1].head);
            assert!(
                matches!(chk.st.expr_view(out.infos[1].expr), ExprView::Const(c, _) if c == id_nm)
            );
        });
    }

    /// spec 027 DEC-2: compound terms record pre-order `parent` links so `arena_elab` builds
    /// nested `InfoTree::node` trees matching Lean's `withInfoContext` (`plainTermGoal` /
    /// `interactiveTermGoals`).
    #[test]
    fn arena_elab_nested_info_tree_records_parent_links() {
        with_test_checker(|chk| {
            let id_nm = chk.st.mk_name_from_dotted("myId");
            let t_nm = chk.st.mk_name_from_dotted("t");
            let t_ty_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_ty_nm, LevelsId::EMPTY);
            let term = ElabTerm::Paren {
                inner: Box::new(ElabTerm::App {
                    f: Box::new(ElabTerm::Const {
                        name: id_nm,
                        levels: None,
                        info_idx: 2,
                    }),
                    args: vec![ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: 3,
                    }],
                    explicit: false,
                    info_idx: 1,
                }),
                info_idx: 0,
            };
            let out = elab_term(chk, &term, Some(t_ty), true).expect("paren app elaborates");
            // Slot 0 (Paren, root) -> Slot 1 (App, parent 0) -> Slot 2 (myId's head, parent 1) &
            // Slot 3 (`t`'s `elabIdent` node, parent 1) -> Slot 3 (`t`'s head, parent 3).
            assert_eq!(out.infos.len(), 5);
            assert_eq!((out.infos[0].info_idx, out.infos[0].parent), (0, u32::MAX));
            assert_eq!((out.infos[1].info_idx, out.infos[1].parent), (1, 0));
            assert_eq!((out.infos[2].info_idx, out.infos[2].parent), (2, 1));
            assert!(out.infos[2].head);
            assert_eq!((out.infos[3].info_idx, out.infos[3].parent), (3, 1));
            assert!(!out.infos[3].head);
            assert_eq!((out.infos[4].info_idx, out.infos[4].parent), (3, 3));
            assert!(out.infos[4].head);
        });
    }

    /// spec 027 DEC-2: named arguments bind implicit and explicit parameters by binder name and
    /// decline cleanly with 0 leaked metavariables when an unknown argument name is supplied.
    #[test]
    fn arena_elab_named_arguments_bind_and_decline_unknown() {
        with_test_checker(|chk| {
            let id_nm = chk.st.mk_name_from_dotted("myId");
            let t_nm = chk.st.mk_name_from_dotted("T");
            let t_val = chk.st.mk_name_from_dotted("t");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            // Inspect `myId`'s exact implicit & explicit binder names from the test export.
            let id_ty = chk.find_or_load_const(id_nm).expect("myId").cval().ty;
            let ExprView::Pi(b_alpha, _, body1, BinderInfo::Implicit) = chk.st.expr_view(id_ty)
            else {
                panic!("expected implicit first binder on myId");
            };
            let ExprView::Pi(b_x, _, _, BinderInfo::Default) = chk.st.expr_view(body1) else {
                panic!("expected explicit second binder on myId");
            };

            // `myId (x := t) (α := T)` (reversed source order vs telescope order!).
            let term = ElabTerm::AppNamed {
                f: Box::new(ElabTerm::Const {
                    name: id_nm,
                    levels: None,
                    info_idx: 1,
                }),
                named_args: vec![
                    (
                        b_x,
                        ElabTerm::Const {
                            name: t_val,
                            levels: None,
                            info_idx: 2,
                        },
                    ),
                    (
                        b_alpha,
                        ElabTerm::Const {
                            name: t_nm,
                            levels: None,
                            info_idx: 3,
                        },
                    ),
                ],
                args: Vec::new(),
                explicit: false,
                info_idx: 0,
            };
            let out = elab_term(chk, &term, Some(t_ty), true).expect("named myId");
            let e = inst(chk, out.expr);
            assert!(!chk.st.expr(e).has_mvar());
            // The application, its head, and each named argument's `elabIdent` node around its
            // head's (spec 027 FR37).
            assert_eq!(out.infos.len(), 6);
            assert_eq!((out.infos[0].info_idx, out.infos[0].parent), (0, u32::MAX));

            // Negative: unknown named argument declines cleanly with 0 leaked metavariables.
            let nope = chk.st.mk_name_from_dotted("nope");
            let created_before = chk.ctx.mctx().created_mvars().count();
            let bad = ElabTerm::AppNamed {
                f: Box::new(ElabTerm::Const {
                    name: id_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                named_args: vec![(
                    nope,
                    ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                )],
                args: vec![ElabTerm::Const {
                    name: t_val,
                    levels: None,
                    info_idx: NO_INFO,
                }],
                explicit: false,
                info_idx: NO_INFO,
            };
            assert!(elab_term(chk, &bad, Some(t_ty), false).is_err());
            assert_eq!(chk.ctx.mctx().created_mvars().count(), created_before);
        });
    }

    /// spec 027 DEC-2: `NatHeads` Bloom filter matches every `Nat` head and rejects non-`Nat`
    /// names without false negatives.
    #[test]
    fn nat_heads_bloom_filter_matches_all_entries() {
        let entries = [
            (NameId(1), "Nat.succ"),
            (NameId(17), "Nat.add"),
            (NameId(999), "OfNat.ofNat"),
            (NameId(123_456), "HAdd.hAdd"),
        ];
        let table = crate::NatHeads::from_entries(entries);
        for (id, nm) in entries {
            assert_eq!(table.get(id), Some(nm));
        }
        assert_eq!(table.get(NameId(2)), None);
        assert_eq!(table.get(NameId(543_210)), None);
    }

    /// spec 027 DEC-2: `ElabTerm::StructInst` declines cleanly with 0 leaked metavariables when
    /// the target type is not a flat non-inherited structure (`struct_direct_fields` returns None).
    #[test]
    fn arena_elab_struct_inst_declines_cleanly_when_unsupported() {
        with_test_checker(|chk| {
            let t_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let f_nm = chk.st.mk_name_from_dotted("x");
            let t_val = chk.st.mk_name_from_dotted("t");
            let created_before = chk.ctx.mctx().created_mvars().count();
            let term = ElabTerm::StructInst {
                fields: vec![(
                    f_nm,
                    ElabTerm::Const {
                        name: t_val,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                )],
                explicit_ty: None,
                info_idx: NO_INFO,
            };
            assert!(elab_term(chk, &term, Some(t_ty), false).is_err());
            assert_eq!(chk.ctx.mctx().created_mvars().count(), created_before);
        });
    }

    /// spec 027 DEC-2: `unwrap_opt_or_auto_param` matches `Lean.Expr.consumeTypeAnnotations`,
    /// stripping `outParam` and `semiOutParam` (as well as `optParam`/`autoParam`) so class output
    /// parameter annotations never leak into auto-implicit or metavariable types
    /// (`Init.Data.Iterators.Consumers.Monadic.Loop` -> `Init.Data.Slice.InternalLemmas`).
    #[test]
    fn arena_elab_consume_type_annotations_strips_out_param_and_semi_out_param() {
        with_test_checker(|chk| {
            let names = ElabNames::intern(&mut chk.st);
            let t_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let out_c = chk.st.mk_const(names.out_param, LevelsId::EMPTY);
            let semi_c = chk.st.mk_const(names.semi_out_param, LevelsId::EMPTY);
            let opt_c = chk.st.mk_const(names.opt_param, LevelsId::EMPTY);
            let out_t = chk.st.mk_app(out_c, t_ty);
            let semi_out_t = chk.st.mk_app(semi_c, out_t);
            assert_eq!(unwrap_opt_or_auto_param(chk, &names, out_t), (t_ty, false));
            assert_eq!(
                unwrap_opt_or_auto_param(chk, &names, semi_out_t),
                (t_ty, false)
            );
            let opt_out_t = chk.st.mk_apps(opt_c, &[out_t, t_ty]);
            assert_eq!(
                unwrap_opt_or_auto_param(chk, &names, opt_out_t),
                (t_ty, true)
            );
        });
    }

    /// spec 027 FR20: `whnf_delayed_assigned` expands a delayed-assigned metavariable applied to
    /// enough arguments once its pending metavariable instantiates without expression
    /// metavariables, and leaves under-applied or still-mvar-containing pending terms untouched.
    #[test]
    fn whnf_delayed_assigned_expands_when_pending_is_ground() {
        with_test_checker(|chk| {
            let a_nm = chk.st.mk_name_from_dotted("a");
            let b_nm = chk.st.mk_name_from_dotted("b");
            let m_nm = chk.st.mk_name_from_dotted("_uniq.101");
            let p_nm = chk.st.mk_name_from_dotted("_uniq.102");
            let x = chk.st.mk_fvar(slean_term::FVarId(7));
            let a = chk.st.mk_const(a_nm, LevelsId::EMPTY);
            let b = chk.st.mk_const(b_nm, LevelsId::EMPTY);
            let m = chk.st.mk_mvar(m_nm);
            let pending = chk.st.mk_mvar(p_nm);
            chk.ctx.mctx.add_delayed(
                m,
                crate::DelayedAssign {
                    fvars: vec![x],
                    pending,
                },
            );
            let body = chk.st.mk_pi(NameId::ANONYMOUS, x, b, BinderInfo::Default);
            let app = chk.st.mk_app(m, a);
            // Before `pending` is assigned, `whnf_core(m a)` does not expand or decline.
            assert_eq!(chk.whnf_core(app, false, false).unwrap(), app);
            // After `pending := x → b` (ground in expr mvars), `whnf_core(m a)` reduces to `a → b`.
            chk.ctx.mctx.assign(pending, body);
            let expected = chk.st.mk_pi(NameId::ANONYMOUS, a, b, BinderInfo::Default);
            assert_eq!(chk.whnf_core(app, false, false).unwrap(), expected);
            // Under-applied `m` (0 args < 1 fvar) does not expand.
            assert_eq!(chk.whnf_core(m, false, false).unwrap(), m);
        });
    }

    /// spec 027 FR34: `ElabTerm::Sort` evaluates universe level expressions matching Lean's
    /// `elabLevel` (`mkLevelMax'`, `mkLevelIMax'`, `Succ`, `Param`, and fresh level mvar `Hole`).
    #[test]
    fn arena_elab_sort_type_and_level_simplifications() {
        with_test_checker(|chk| {
            let u_nm = chk.st.mk_name_from_dotted("u");
            let u = chk.st.mk_param(u_nm);
            // `Type u` == `Sort (u + 1)`
            let type_u = ElabTerm::Sort {
                level: ElabLevel::Succ(Box::new(ElabLevel::Param(u_nm))),
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &type_u, None, false).expect("Type u elaborates");
            let succ_u = chk.st.mk_succ(u);
            assert_eq!(out.expr, chk.st.mk_sort(succ_u));

            // `Sort (max 0 u)` simplifies to `Sort u` (`mkLevelMax'`)
            let max_0_u = ElabTerm::Sort {
                level: ElabLevel::Max(Box::new(ElabLevel::Zero), Box::new(ElabLevel::Param(u_nm))),
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &max_0_u, None, false).expect("Sort (max 0 u)");
            assert_eq!(out.expr, chk.st.mk_sort(u));

            // `Sort (imax u 0)` simplifies to `Prop` (`Sort 0`, `mkLevelIMax'`)
            let imax_u_0 = ElabTerm::Sort {
                level: ElabLevel::IMax(Box::new(ElabLevel::Param(u_nm)), Box::new(ElabLevel::Zero)),
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &imax_u_0, None, false).expect("Sort (imax u 0)");
            assert_eq!(out.expr, chk.st.mk_sort(LevelId::ZERO));

            // `Sort _` allocates a fresh level metavariable.
            let sort_hole = ElabTerm::Sort {
                level: ElabLevel::Hole,
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &sort_hole, None, false).expect("Sort _");
            assert!(matches!(
                chk.st.expr_view(out.expr),
                ExprView::Sort(l) if chk.st.level(l).has_mvar()
            ));
        });
    }

    /// spec 027 FR34: explicit universe arguments (`f.{u}`) instantiate universe parameters
    /// directly and decline cleanly on arity mismatch.
    #[test]
    fn arena_elab_explicit_univ_const_checks_arity_and_instantiates() {
        with_test_checker(|chk| {
            let id_nm = chk.st.mk_name_from_dotted("myId");
            let t_nm = chk.st.mk_name_from_dotted("t");
            let t_ty_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_ty_nm, LevelsId::EMPTY);
            // `myId.{} t` (`myId` has 0 universe params) succeeds with explicit `Some(vec![])`.
            let ok_app = ElabTerm::App {
                f: Box::new(ElabTerm::Const {
                    name: id_nm,
                    levels: Some(vec![]),
                    info_idx: NO_INFO,
                }),
                args: vec![ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }],
                explicit: false,
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &ok_app, Some(t_ty), false).expect("myId.{} t elaborates");
            let e = inst(chk, out.expr);
            assert!(!chk.st.expr(e).has_mvar());

            // Wrong explicit universe count (`myId.{0}` when `myId` expects 0) declines cleanly.
            let bad_arity = ElabTerm::Const {
                name: id_nm,
                levels: Some(vec![ElabLevel::Zero]),
                info_idx: NO_INFO,
            };
            let before = chk.ctx.mctx().created_mark();
            assert!(elab_term(chk, &bad_arity, None, false).is_err());
            assert_eq!(chk.ctx.mctx().created_mark(), before);
        });
    }

    /// spec 027 FR34: `ElabTerm::CharLit` builds `Char.ofNat <raw_nat>`.
    #[test]
    fn arena_elab_char_lit_builds_char_of_nat() {
        with_test_checker(|chk| {
            let names = ElabNames::intern(&mut chk.st);
            let char_c = chk.st.mk_const(names.char_of_nat, LevelsId::EMPTY);
            let lit = chk.st.intern_expr(ExprView::NatSmall(b'A' as u64));
            let term = ElabTerm::CharLit {
                val: b'A' as u32,
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &term, None, false).expect("char literal elaborates");
            assert_eq!(out.expr, chk.st.mk_app(char_c, lit));
        });
    }

    /// spec 027 FR28: `ElabTerm::BinOp` declines cleanly when its two concrete operands have
    /// distinct types (so `extra.rs::elab_op` runs `findMaxType` + `Coe` identically to Lean, e.g.
    /// `dir / "idx"` coercing `String` to `System.FilePath`).
    #[test]
    fn arena_elab_binop_declines_on_heterogeneous_operand_types() {
        with_test_checker(|chk| {
            let t_nm = chk.st.mk_name_from_dotted("t");
            let u_nm = chk.st.mk_name_from_dotted("u");
            let g_nm = chk.st.mk_name_from_dotted("g");
            let binop = ElabTerm::BinOp {
                f: Box::new(ElabTerm::Const {
                    name: g_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                lhs: Box::new(ElabTerm::Const {
                    name: t_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                rhs: Box::new(ElabTerm::Const {
                    name: u_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                info_idx: NO_INFO,
            };
            let before = chk.ctx.mctx().created_mark();
            assert!(elab_term(chk, &binop, None, false).is_err());
            assert_eq!(chk.ctx.mctx().created_mark(), before);
        });
    }

    /// spec 027 FR28: `binrel%`'s operands are compared as Lean's `analyze` compares them: types
    /// that differ only by universe metavariables (`Sort ?u` against `Sort ?v`, as `Cardinal.{?u}`
    /// against `Cardinal.{?v}`) are not comparable without assigning one, so the native `binrel%`
    /// declines (Lean then asks `hasCoe`, recording `Init.Coe` as an extra module use), and the
    /// comparison assigns nothing; the same type, and definitionally equal closed types, are, and
    /// so is an operand of unknown type, which is unified with the other's.
    #[test]
    fn arena_elab_binrel_declines_on_types_that_differ_by_metavariables() {
        with_test_checker(|chk| {
            let names = ElabNames::intern(&mut chk.st);
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let v = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let su = chk.st.mk_sort(u);
            let sv = chk.st.mk_sort(v);
            assert!(!op_types_comparable(chk, &names, su, sv));
            assert_eq!(inst(chk, sv), sv, "no universe metavariable assigned");
            assert!(op_types_comparable(chk, &names, su, su));
            let t_nm = chk.st.mk_name_from_dotted("T");
            let u_nm = chk.st.mk_name_from_dotted("U");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let u_ty = chk.st.mk_const(u_nm, LevelsId::EMPTY);
            assert!(op_types_comparable(chk, &names, t_ty, t_ty));
            assert!(!op_types_comparable(chk, &names, t_ty, u_ty));
            // An operand of unknown type (a numeral's `?α`) is unified with the other's, as
            // `applyCoe` does, with no `hasCoe`.
            let alpha = mk_fresh_type_mvar(chk);
            assert!(op_types_comparable(chk, &names, alpha, t_ty));
            assert_eq!(inst(chk, alpha), t_ty);
        });
    }

    /// spec 027 FR28: `elab_app_args` instantiates `f_type`'s binder body with
    /// `instantiate_beta_rev_range` (`State.getFType`, `src/Lean/Elab/App.lean`) so applying a
    /// higher-order function like `congrArg` to a lambda beta-reduces `(fun x => ...) a` in the
    /// resulting type instead of leaving unreduced beta redexes (regression on
    /// `Init.Grind.Ring.CommSolver:2059:8`).
    #[test]
    fn arena_elab_app_beta_reduces_lambda_arg_in_result_type() {
        with_test_checker(|chk| {
            // `applyT : (fn : T → T) → (x : T) → P (fn x)` (built in-place via `instantiate_beta_rev_range`):
            let x_nm = chk.st.mk_name_from_dotted("x");
            let t_nm = chk.st.mk_name_from_dotted("T");
            let f_nm = chk.st.mk_name_from_dotted("f");
            let c_nm = chk.st.mk_name_from_dotted("t");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let f_c = chk.st.mk_const(f_nm, LevelsId::EMPTY);
            let t_c = chk.st.mk_const(c_nm, LevelsId::EMPTY);
            let b0 = chk.st.mk_bvar(0);
            let f_b0 = chk.st.mk_app(f_c, b0);
            // `lam = fun (x : T) => f x`
            let lam = chk.st.mk_lam(x_nm, t_ty, f_b0, BinderInfo::Default);
            // `body = (#0 t)` where `#0` is the function binder
            let body = chk.st.mk_app(b0, t_c);
            let reduced = crate::infer::instantiate_beta_rev_range(chk, body, 0, 1, &[lam]);
            let expected = chk.st.mk_app(f_c, t_c);
            assert_eq!(reduced, expected);
        });
    }

    /// spec 027 FR35: `ElabTerm::DotIdent` resolves `.field` against the expected type's head
    /// constant via `ArenaCtx::resolve_dot_ident` (both standalone and applied) and declines
    /// cleanly when no expected type is available or resolution returns `None`.
    #[test]
    fn arena_elab_dot_ident_resolves_against_expected_type_and_declines_without() {
        with_test_checker(|chk| {
            let f_nm = chk.st.mk_name_from_dotted("t");
            let t_ty_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_ty_nm, LevelsId::EMPTY);
            let dot = ElabTerm::DotIdent {
                field: f_nm,
                levels: None,
                info_idx: NO_INFO,
            };
            // Without an expected type, `.t` declines cleanly with 0 leaked mvars.
            let before = chk.ctx.mctx().created_mark();
            assert!(elab_term(chk, &dot, None, false).is_err());
            assert_eq!(chk.ctx.mctx().created_mark(), before);
            // With `expected_ty = Some(T)` and default `resolve_dot_ident -> None`, declines cleanly.
            assert!(elab_term(chk, &dot, Some(t_ty), false).is_err());
            assert_eq!(chk.ctx.mctx().created_mark(), before);
        });
    }

    /// spec 027 FR28: an instance synthesized is unified with its metavariable
    /// (`synthesizeInstMVarCore`'s `isDefEq (mkMVar instMVar) val`), whose check of their types may
    /// postpone a universe constraint; one that does not unify with it is declined.
    #[test]
    fn a_synthesized_instance_is_unified_with_its_metavariable() {
        with_test_checker(|chk| {
            let p_nm = chk.st.mk_name_from_dotted("p");
            let p = chk.st.mk_param(p_nm);
            let sort_p = chk.st.mk_sort(p);
            chk.ctx.mock_inst = Some(sort_p);
            let mvar = |chk: &mut Checker<'_, TestCtx>, ty: ExprId| {
                let lctx = chk.ctx.mctx().current_lctx();
                let kind = MVarKind::Synthetic;
                chk.ctx
                    .mctx_mut()
                    .mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, 0)
            };
            // `?i : Sort (max ?u ?v) := Sort p`: `max ?u ?v =?= p + 1` is postponed. (The test
            // host's search, which unifies a metavariable of its own, postpones it once already.)
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let v = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let max = chk.st.mk_max(u, v);
            let ty = chk.st.mk_sort(max);
            let m = mvar(chk, ty);
            let r = synthesize_inst_core(chk, m).expect("an instance");
            assert!(r == InstOutcome::Resolved);
            assert_eq!(inst(chk, m), sort_p);
            assert_eq!(chk.ctx.mctx().num_postponed(), 2);
            // A metavariable assigned `U` already, for which `T` is found.
            let [t, u] = ["T", "U"].map(|n| {
                let n = chk.st.mk_name_from_dotted(n);
                chk.st.mk_const(n, LevelsId::EMPTY)
            });
            chk.ctx.mock_inst = Some(t);
            let ty = infer::infer_type(chk, t).expect("`T`'s type");
            let m = mvar(chk, ty);
            chk.ctx.mctx_mut().assign(m, u);
            assert!(synthesize_inst_core(chk, m).is_err());
        });
    }

    /// spec 027 FR28: `propagate_expected_type` declines immediately when a trailing `optParam` or
    /// `autoParam` is omitted, instead of returning `Ok(false)` and letting `elab_app_args`
    /// elaborate earlier explicit arguments against unconstrained metavariables before declining.
    #[test]
    fn arena_elab_propagate_declines_early_on_omitted_autoparam() {
        with_test_checker(|chk| {
            let names = ElabNames::intern(&mut chk.st);
            let t_nm = chk.st.mk_name_from_dotted("T");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let auto_c = chk.st.mk_const(names.auto_param, LevelsId::EMPTY);
            // `autoParam T T`
            let auto_dom = chk.st.mk_apps(auto_c, &[t_ty, t_ty]);
            // `f_type = (x : T) → (hf : autoParam T T) → T`
            let x_nm = chk.st.mk_name_from_dotted("x");
            let hf_nm = chk.st.mk_name_from_dotted("hf");
            let inner = chk.st.mk_pi(hf_nm, auto_dom, t_ty, BinderInfo::Default);
            let f_type = chk.st.mk_pi(x_nm, t_ty, inner, BinderInfo::Default);
            let mut es = ElabState::new(&mut chk.st, false);
            let err = propagate_expected_type(chk, &mut es, &[], f_type, 1, &[], 0, false, t_ty)
                .expect_err("omitted autoParam must decline during propagate_expected_type");
            assert!(
                err.msg.contains("omitted autoParam/optParam"),
                "unexpected error: {}",
                err.msg
            );
        });
    }
}
