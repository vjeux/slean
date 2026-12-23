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

use crate::elab_app::{App, Arg, NamedArg, elab_app_args};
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

/// An operator notation the native elaborator takes ([`ElabTerm::Op`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpKind {
    /// `binop% f lhs rhs`.
    BinOp,
    /// `unop% f arg`.
    UnOp,
    /// `binrel% f lhs rhs`: typed without the expected type.
    BinRel,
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
        /// Syntax slot of the identifier itself (`id`), for its `CompletionInfo.dotId`.
        id_idx: u32,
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
    /// A macro Lean's `Op.toTree` expands inside an operator tree (`.macroExpansion`): an operand
    /// of `binop%`, `unop%` or `binrel%`, never a term of its own.
    OpMacro {
        /// What the operand expands to.
        inner: Box<ElabTerm>,
        /// Syntax slot of the operand before its expansion (`NO_INFO` when unused).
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
    /// An operator notation (`binop% f lhs rhs`, `unop% f arg`, `binrel% f lhs rhs`), which
    /// elaborates its operands' tree together (`Lean.Elab.Term.Op`).
    Op {
        /// The notation.
        kind: OpKind,
        /// The operator (`HAdd.hAdd`, `Neg.neg`, `Eq`).
        f: Box<ElabTerm>,
        /// Its operands.
        args: Vec<ElabTerm>,
        /// Caller-assigned syntax slot of the notation (`NO_INFO` when unused).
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
    /// What the record is.
    pub kind: InfoKind,
}

/// What an [`ElabInfoRecord`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InfoKind {
    /// A term's node (`elabTermAux`'s `withTermInfoContext'`), or a resolved field's
    /// (`addProjTermInfo`).
    Term,
    /// A binder's own `TermInfo` (`addLocalVarInfo`, `isBinder := true`).
    Binder,
    /// An identifier's or an application head's own `TermInfo`, which `elabAppFnId` records with
    /// `addTermInfo` and no elaborator, inside the node of the term elaborated around it, if any.
    Head,
    /// An operator (`binop% f …`), which `resolveId?` resolves: its `CompletionInfo.id` only.
    Operator,
    /// `elabAnonymousCtor`'s expansion of `⟨args⟩` into `Ctor args` (`withMacroExpansion` around
    /// `elabTerm`): the application's `elabApp` node. The slot is the `⟨…⟩` syntax's; the syntax
    /// after is made on commit, as `elabAnonymousCtor` makes it.
    Expansion,
    /// The constructor's own node inside an [`InfoKind::Expansion`].
    ExpansionHead,
    /// `addDotCompletionInfo`: the value `expr` accessed at the field whose syntax is the slot's
    /// (`CompletionInfo.dot`).
    DotCompletion,
    /// `resolveDottedIdentFn`'s `CompletionInfo.dotId` for the `id` of `.id`, the slot's syntax.
    /// `expr` is the expected type.
    DotIdCompletion,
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
    /// `CoeT`
    pub coe_t: NameId,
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
            coe_t: st.mk_name_from_dotted("CoeT"),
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
    /// An instance that could not be synthesized yet, left pending at a syntax slot
    /// (`registerSyntheticMVarWithCurrRef mvarId (.typeClass extraErrorMsg?)`).
    PendingInst {
        /// The instance metavariable.
        mvar: ExprId,
        /// The syntax slot.
        slot: u32,
        /// A numeral's instance.
        numeral: Option<Numeral>,
    },
}

/// What the extra message of a numeral's pending instance says (`elabNumLit`'s `extraMsg`, shown
/// when the instance cannot be synthesized).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numeral {
    /// The numeral.
    pub val: u64,
    /// Its type (`typeMVar`).
    pub ty: ExprId,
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
    pub(crate) record_info: bool,
    /// The instances left pending for Lean's `synthesizeSyntheticMVars`
    /// (`registerSyntheticMVarWithCurrRef mvarId (.typeClass _)`, [`ElabErrInfo::PendingInst`])
    /// in the order Lean registers them: a literal's (`mkInstMVar`), dot notation's, and each
    /// application's own instance arguments its `synthesizeAppInstMVars` does not assign.
    pending: Vec<ExprId>,
    /// The pending instances a synthesis pass here assigned (Lean's `synthesizeSyntheticMVars`
    /// drops them from its pending list): not registered for Lean.
    pending_done: crate::FxHashSet<ExprId>,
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
            pending: Vec::new(),
            pending_done: crate::FxHashSet::default(),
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
            pending: Vec::new(),
            pending_done: crate::FxHashSet::default(),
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

    /// The metavariables' error contexts and the pending instances, in the order Lean registers
    /// them, emptied: each under its own metavariable, assigned since or not. (Lean's
    /// `synthesizeSyntheticMVars` unifies the instance it finds for one a unification assigned since
    /// with its value, `?n x` where closing a binder abstracted it; dropped, that instance was never
    /// synthesized: Init/Data/String/Decode.lean.) An instance synthesized here since it was left
    /// pending is no longer in Lean's list.
    pub fn take_errs(&mut self) -> Vec<ElabErrInfo> {
        let mut errs = std::mem::take(&mut self.errs);
        errs.retain(|e| {
            !matches!(e, ElabErrInfo::PendingInst { mvar, .. } if self.pending_done.contains(mvar))
        });
        errs
    }

    /// `registerSyntheticMVarWithCurrRef mvarId (.typeClass extraErrorMsg?)`: the instance `mvar`
    /// left pending at the syntax slot `slot`, a numeral's when `numeral` is given.
    pub(crate) fn register_pending_inst(
        &mut self,
        mvar: ExprId,
        slot: u32,
        numeral: Option<Numeral>,
    ) {
        self.pending.push(mvar);
        self.errs.push(ElabErrInfo::PendingInst {
            mvar,
            slot,
            numeral,
        });
    }

    /// The instances still pending, in the order they were registered.
    pub(crate) fn pending_insts(&self) -> Vec<ExprId> {
        let pending = self.pending.iter().copied();
        pending.filter(|m| !self.pending_done.contains(m)).collect()
    }

    /// `_` for an instance argument of `@f`, at the syntax slot `slot`, taken as the instance
    /// metavariable `m : ty` (`addTermInfo' stx arg ty`): its own elaborator, and the macro scope
    /// that takes, do not run.
    pub(crate) fn skip_hole(&mut self, slot: u32, m: ExprId, ty: ExprId) {
        self.skipped_hole_scopes += 1;
        self.record_head(slot, m, Some(ty));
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

    /// Whether `m` is an instance left pending for Lean ([`ElabState::pending`]) that no synthesis
    /// pass here has assigned.
    pub(crate) fn is_pending_inst(&self, m: ExprId) -> bool {
        !self.pending_done.contains(&m) && self.pending.contains(&m)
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

    /// Records `kind` for the syntax slot `info_idx` in the open node: its place, when the info
    /// tree is on.
    fn push_info(
        &mut self,
        info_idx: u32,
        expr: ExprId,
        expected_ty: Option<ExprId>,
        kind: InfoKind,
    ) -> Option<usize> {
        if !self.record_info || info_idx == NO_INFO {
            return None;
        }
        self.infos.push(ElabInfoRecord {
            info_idx,
            parent: self.info_stack.last().copied().unwrap_or(u32::MAX),
            expr,
            expected_ty,
            scope: self.scope,
            kind,
        });
        Some(self.infos.len() - 1)
    }

    /// [`InfoKind::Term`], elaborated already.
    pub(crate) fn record(&mut self, info_idx: u32, expr: ExprId, expected_ty: Option<ExprId>) {
        self.push_info(info_idx, expr, expected_ty, InfoKind::Term);
    }

    /// [`InfoKind::Operator`].
    pub(crate) fn record_operator(&mut self, info_idx: u32, expr: ExprId) {
        self.push_info(info_idx, expr, None, InfoKind::Operator);
    }

    /// [`InfoKind::Head`]: the constant or variable `expr`, under the application's expected type.
    pub(crate) fn record_head(&mut self, info_idx: u32, expr: ExprId, expected_ty: Option<ExprId>) {
        self.push_info(info_idx, expr, expected_ty, InfoKind::Head);
    }

    /// [`InfoKind::DotCompletion`]: the value `expr` accessed, under the whole term's expected type.
    pub(crate) fn record_dot_completion(
        &mut self,
        info_idx: u32,
        expr: ExprId,
        expected_ty: Option<ExprId>,
    ) {
        self.push_info(info_idx, expr, expected_ty, InfoKind::DotCompletion);
    }

    /// Opens a term's node, which [`ElabState::leave_info`] closes.
    pub(crate) fn enter_info(
        &mut self,
        info_idx: u32,
        expected_ty: Option<ExprId>,
    ) -> Option<usize> {
        self.enter_node(info_idx, expected_ty, InfoKind::Term)
    }

    fn enter_node(
        &mut self,
        info_idx: u32,
        expected_ty: Option<ExprId>,
        kind: InfoKind,
    ) -> Option<usize> {
        let idx = self.push_info(info_idx, ExprId(0), expected_ty, kind)?;
        self.info_stack.push(idx as u32);
        Some(idx)
    }

    /// The number of info records so far (where [`ElabState::take_infos_from`] starts).
    pub(crate) fn info_count(&self) -> usize {
        self.infos.len()
    }

    /// `getResetInfoTrees`: the info recorded from `start` on in the open node, taken out, each
    /// record's parent counted from there (`u32::MAX`: a root).
    pub(crate) fn take_infos_from(&mut self, start: usize) -> Vec<ElabInfoRecord> {
        let mut infos = self.infos.split_off(start);
        let start = start as u32;
        for i in &mut infos {
            let inside = i.parent != u32::MAX && i.parent >= start;
            i.parent = if inside { i.parent - start } else { u32::MAX };
        }
        infos
    }

    /// Info taken out by [`ElabState::take_infos_from`] recorded here, its roots in the open node.
    pub(crate) fn put_infos(&mut self, infos: Vec<ElabInfoRecord>) {
        let at = self.infos.len() as u32;
        let open = self.info_stack.last().copied().unwrap_or(u32::MAX);
        self.infos.extend(infos.into_iter().map(|mut i| {
            i.parent = if i.parent == u32::MAX {
                open
            } else {
                i.parent + at
            };
            i
        }));
    }

    #[inline]
    pub(crate) fn leave_info(&mut self, slot: Option<usize>, res: &R<ExprId>) {
        if let Some(idx) = slot {
            self.info_stack.pop();
            if let Ok(e) = *res {
                self.infos[idx].expr = e;
            }
        }
    }

    /// [`InfoKind::Binder`], in the scope it opens.
    pub(crate) fn record_binder(&mut self, info_idx: u32, fvar: ExprId) {
        self.push_info(info_idx, fvar, None, InfoKind::Binder);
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
        let errs = es.take_errs();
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

/// How many of the fields of the constructor `ctor` are explicit (`elabAnonymousCtor`'s
/// `numExplicitFields`).
fn num_explicit_fields<C: ArenaCtx>(chk: &mut Checker<'_, C>, ctor: NameId) -> Option<usize> {
    let ci = chk.find_or_load_const(ctor)?;
    let ConstantInfo::Ctor(cv) = &*ci else {
        return None;
    };
    let (mut ty, mut params, mut explicit) = (cv.cval.ty, cv.num_params, 0);
    while let ExprView::Pi(_, _, b, bi) = chk.st.expr_view(ty) {
        if params > 0 {
            params -= 1;
        } else if bi == BinderInfo::Default {
            explicit += 1;
        }
        ty = b;
    }
    Some(explicit)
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
        | ElabTerm::TypeAscription { .. } => true,
        ElabTerm::Fun { binders, .. } => binders
            .iter()
            .any(|b| matches!(b.bi, BinderInfo::Implicit | BinderInfo::InstImplicit)),
        _ => false,
    }
}

/// Whether `useImplicitLambda` opens a term against the expected type `expected_ty` with implicit
/// lambdas: `whnfForall` of it has an implicit or an instance binder.
fn expects_implicit_lambda<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    expected_ty: Option<ExprId>,
) -> R<bool> {
    let Some(et) = expected_ty else {
        return Ok(false);
    };
    let et = whnf_forall(chk, et)?;
    Ok(matches!(
        chk.st.expr_view(et),
        ExprView::Pi(_, _, _, BinderInfo::Implicit | BinderInfo::InstImplicit)
    ))
}

/// `whnfForall e` (Lean/Meta/Basic.lean): `e` in weak head normal form when that is a function type,
/// else `e`.
#[inline]
pub(crate) fn whnf_forall<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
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
            let r = elab_app_args(chk, es, App::atom(*id, *info_idx), expected_ty);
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
            let r = elab_app_args(chk, es, App::atom(f, *info_idx), expected_ty);
            es.leave_info(slot, &r);
            r
        }
        ElabTerm::DotIdent { info_idx, .. } => {
            let slot = es.enter_info(*info_idx, expected_ty);
            let f = elab_app_head(chk, es, term, expected_ty)?;
            let r = elab_app_args(chk, es, App::atom(f, *info_idx), expected_ty);
            es.leave_info(slot, &r);
            r
        }
        ElabTerm::App {
            f,
            args,
            explicit,
            info_idx,
        } => {
            let f = elab_app_head(chk, es, f, expected_ty)?;
            let args: Vec<Arg<'_>> = args.iter().map(Arg::Stx).collect();
            let app = App {
                args: &args,
                explicit: *explicit,
                ..App::atom(f, *info_idx)
            };
            elab_app_args(chk, es, app, expected_ty)
        }
        ElabTerm::AppNamed {
            f,
            named_args,
            args,
            explicit,
            info_idx,
        } => {
            let f = elab_app_head(chk, es, f, expected_ty)?;
            let args: Vec<Arg<'_>> = args.iter().map(Arg::Stx).collect();
            let named_args = named_args.iter().map(|(name, val)| NamedArg {
                name: *name,
                val: Arg::Stx(val),
                num_implicit_params: 0,
            });
            let app = App {
                named_args: named_args.collect(),
                args: &args,
                explicit: *explicit,
                ..App::atom(f, *info_idx)
            };
            elab_app_args(chk, es, app, expected_ty)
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
            let et_whnf = chk.whnf(et)?;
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
            // Fewer arguments are an error, and those past the last explicit field go into a `⟨…⟩` of their
            // own: Lean's elaborator does both.
            if num_explicit_fields(chk, ctor_name) != Some(args.len()) {
                return decline(
                    "elab_anonymous_ctor: another number of arguments than of explicit fields",
                );
            }
            let ctor = elab_const_head(chk, ctor_name, None)?;
            // `withMacroExpansion stx (Ctor args) (elabTerm (Ctor args))`: the application's node
            // around the constructor's own.
            let slot = es.enter_node(*info_idx, Some(et), InfoKind::Expansion);
            es.push_info(*info_idx, ctor, Some(et), InfoKind::ExpansionHead);
            let args: Vec<Arg<'_>> = args.iter().map(Arg::Stx).collect();
            let app = App {
                args: &args,
                ..App::atom(ctor, *info_idx)
            };
            let r = elab_app_args(chk, es, app, Some(et));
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
                // `{ .. : T }` is `({ .. } : T)` (`expandStructInstExpectedType`): `elabType T`, the
                // expected type left to what elaborated the term.
                crate::elab_binders::elab_type(chk, es, ty_term)?
            } else {
                let Some(et) = expected_ty else {
                    return decline("elab_struct_inst: no expected type");
                };
                et
            };
            let et_whnf = chk.whnf(et)?;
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
            // The fields in the constructor's order.
            let mut args = Vec::with_capacity(direct_fields.len());
            for &fname in &direct_fields {
                let Some((_, val)) = fields.iter().find(|(n, _)| *n == fname) else {
                    return decline("elab_struct_inst: required field not supplied");
                };
                args.push(Arg::Stx(val));
            }
            let ctor = elab_const_head(chk, ctor_name, None)?;
            let app = App {
                args: &args,
                ..App::atom(ctor, *info_idx)
            };
            let e = elab_app_args(chk, es, app, Some(et))?;
            synthesize_pending_insts(chk, es, es.scope_from, false)?;
            es.leave_synth_scope(outer_scope);
            Ok(e)
        }
        ElabTerm::Op {
            kind: OpKind::BinRel,
            f,
            args,
            info_idx,
        } => crate::elab_op::elab_bin_rel(chk, es, f, args, *info_idx, expected_ty),
        ElabTerm::Op { .. } => crate::elab_op::elab_op(chk, es, term, expected_ty),
        ElabTerm::OpMacro { .. } => decline("elab_term: an operator tree's macro on its own"),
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
    }
}

/// `Expr.cleanupAnnotations` (Lean/Expr.lean): metadata and [`consume_type_annotations`]' annotations
/// around `e` removed, as often as they nest.
pub(crate) fn cleanup_annotations<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    names: &ElabNames,
    mut e: ExprId,
) -> ExprId {
    loop {
        let before = e;
        e = consume_type_annotations(chk, names, crate::offset::consume_mdata(chk, e));
        if e == before {
            return e;
        }
    }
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
            slean_kernel::mk_level_imax_prime(&mut chk.st, u, v)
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
    // `mkInstMVar`: synthesized at once, its metavariables and all (`OfNat (?n → MyUnit) 1` has its
    // instance), and left pending only when that search is stuck on the type's metavariables
    // (`OfNat ?α 1`). Neither an enclosing application's end (its `synthesizeAppInstMVars` takes only
    // its own instance arguments) nor this term's end synthesizes it: what elaborates on may
    // abstract it over the context first, as `wlog`'s revert does (Mathlib's `RiemannMapping`: the
    // hypothesis it then depends on stays). A search that fails (`OfNat (List ?α) 2`, whose only
    // candidate `Grind.Semiring.ofNat` fails whatever `?α` is) throws `failed to synthesize` there:
    // in an overloaded notation, that alternative fails.
    let inst_mvar = mk_inst_mvar(chk, es, inst_ty, info_idx, Some(Numeral { val, ty }))?;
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

/// `getDecLevel type` (Lean/Meta/DecLevel.lean): `u` for `type : Sort (u + 1)`.
fn get_dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    let l = infer::get_level(chk, ty)?;
    // `normalizeLevel`.
    let l = crate::inst_level(chk, l);
    let l = level::normalize(chk, l);
    match level::dec_level(chk, l)? {
        Some(u) => Ok(u),
        None => decline("getDecLevel: not a successor (`Prop`)"),
    }
}

/// `ensureType e` (Lean/Elab/Term/TermElabM.lean) where `e` is a type (`isType`); what needs a
/// unification with `Sort ?u` or a coercion is declined.
pub(crate) fn ensure_is_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
    let ty = infer::infer_type(chk, e)?;
    let ty = crate::funinfo::default_whnf(chk, ty)?;
    match chk.st.expr_view(ty) {
        ExprView::Sort(_) => Ok(()),
        _ => decline("ensureType: not a type yet, or a coercion"),
    }
}

/// Checks Lean's `Expr.isProp e` (`e == Sort 0`, i.e. the sort `Prop` itself — matching
/// `Lean.Elab.Term.ElabAppArgs.propagateExpectedType` which disables propagation only when the
/// expected type is literally `Prop`, NOT when it is a proposition `p : Prop`).
pub(crate) fn is_prop_sort<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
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

/// `Expr.isOptParam` or `Expr.isAutoParam` (Lean/Expr.lean), for `n` the constant's name.
pub(crate) fn is_param_annotation<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, n: NameId) -> bool {
    matches!(chk.st.expr_view(e), ExprView::App(f, _)
        if matches!(chk.st.expr_view(f), ExprView::App(h, _)
            if matches!(chk.st.expr_view(h), ExprView::Const(c, _) if c == n)))
}

/// `Expr.consumeTypeAnnotations` (Lean/Expr.lean): the `optParam`, `autoParam`, `outParam` and
/// `semiOutParam` applications around `e` removed.
pub(crate) fn consume_type_annotations<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    names: &ElabNames,
    mut e: ExprId,
) -> ExprId {
    while let ExprView::App(f, a) = chk.st.expr_view(e) {
        e = match chk.st.expr_view(f) {
            ExprView::Const(c, _) if c == names.out_param || c == names.semi_out_param => a,
            ExprView::App(_, ty)
                if is_param_annotation(chk, e, names.opt_param)
                    || is_param_annotation(chk, e, names.auto_param) =>
            {
                ty
            }
            _ => break,
        };
    }
    e
}

/// `isMVarApp e` (Lean/Elab/Term/TermElabM.lean): `e` is `?m ..`, reducible definitions unfolded.
pub(crate) fn is_mvar_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = crate::Transparency::Reducible;
    let e = C::with_config(chk, cfg, |chk| chk.whnf(e))?;
    let head = app_head(chk, e);
    Ok(matches!(chk.st.expr_view(head), ExprView::MVar(_)))
}

/// `resolveDottedIdentFn` (Lean/Elab/App.lean): `.id` as a constant in the namespace of the
/// expected type's head, once the type's parameters are taken (`withForallBody`), the head's
/// definition unfolded while the namespace does not have it.
fn resolve_dotted_ident_fn<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    id: NameId,
    id_idx: u32,
    levels: Option<&[ElabLevel]>,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    // `tryPostponeIfNoneOrMVar expectedType?`.
    let Some(et) = expected_ty else {
        return decline("resolveDottedIdentFn: no expected type");
    };
    if is_mvar_app(chk, et)? {
        return decline("resolveDottedIdentFn: the expected type is not known");
    }
    es.push_info(id_idx, et, Some(et), InfoKind::DotIdCompletion);
    crate::synth::scoped(chk, |chk| dotted_ident_in(chk, es, id, levels, et))
}

/// [`resolve_dotted_ident_fn`] for the expected type `et`, under its binders.
fn dotted_ident_in<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    id: NameId,
    levels: Option<&[ElabLevel]>,
    et: ExprId,
) -> R<ExprId> {
    let mut ty = et;
    loop {
        // `withForallBody`: `whnfCoreUnfoldingAnnotations`, then `forallTelescope`.
        loop {
            ty = chk.whnf_core(ty, false, false)?;
            let inner = consume_type_annotations(chk, &es.names, ty);
            if inner != ty {
                ty = inner;
                continue;
            }
            let mut xs = Vec::new();
            while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(ty) {
                let d = chk.instantiate_rev(d, &xs);
                xs.push(crate::fresh_local(chk, n, d, bi, None));
                ty = b;
            }
            if xs.is_empty() {
                break;
            }
            crate::synth::open_binders(chk, &xs)?;
            ty = chk.instantiate_rev(ty, &xs);
        }
        // `go`: where the namespace does not have it Lean throws, and unfolds the definition.
        ty = inst(chk, ty);
        match chk.st.expr_view(app_head(chk, ty)) {
            ExprView::Const(type_name, _) => {
                if let Some(c) = C::resolve_dot_ident(chk, type_name, id)? {
                    return elab_const_head_elab(chk, c, levels);
                }
            }
            ExprView::MVar(_) => {
                return decline("resolveDottedIdentFn: the resulting type is not known");
            }
            _ => {}
        }
        match defeq::unfold_definition(chk, ty)? {
            Some(unfolded) => ty = unfolded,
            None => return decline("resolveDottedIdentFn: not found"),
        }
    }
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
        // `elabDottedIdent`: its node (`elabAppFnResolutions`' `addTermInfo`) is at `.id`.
        ElabTerm::DotIdent {
            field,
            levels,
            info_idx: f_info,
            id_idx,
        } => {
            let levels = levels.as_deref();
            let c = resolve_dotted_ident_fn(chk, es, *field, *id_idx, levels, expected_ty)?;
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

/// What [`synthesize_inst_core`] made of an instance metavariable.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum InstOutcome {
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
pub(crate) fn synthesize_inst_core<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
) -> R<InstOutcome> {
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

/// `mkInstMVar type extraErrorMsg?` (Lean/Elab/Term/TermElabM.lean): an instance metavariable,
/// synthesized at once (`synthesizeInstMVarCore`), else registered pending at the syntax slot `slot`
/// (`registerSyntheticMVarWithCurrRef`) with `numeral`'s extra message.
pub(crate) fn mk_inst_mvar<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    ty: ExprId,
    slot: u32,
    numeral: Option<Numeral>,
) -> R<ExprId> {
    let lctx = chk.ctx.mctx().current_lctx();
    let m = chk
        .ctx
        .mctx_mut()
        .mk_fresh_expr_mvar_in(&mut chk.st, ty, MVarKind::Synthetic, lctx, 0);
    match synthesize_inst_core(chk, m)? {
        InstOutcome::Resolved => {}
        InstOutcome::Stuck => es.register_pending_inst(m, slot, numeral),
        InstOutcome::Failed => return decline("mkInstMVar: failed to synthesize an instance"),
    }
    Ok(m)
}

/// `synthesizeSyntheticMVars` over the instances registered pending from the place `from` on
/// (`ElabState::pending`): each tried, in the order they were registered, as long as one gets
/// synthesized. With `all`, one left pending is declined (a `withSynthesize` point, whose default
/// instances the native elaborator does not apply).
pub(crate) fn synthesize_pending_insts<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    from: usize,
    all: bool,
) -> R<()> {
    loop {
        let mut progress = false;
        let mut left = false;
        for k in from..es.pending.len() {
            let m = es.pending[k];
            if es.pending_done.contains(&m) {
                continue;
            }
            match synthesize_inst_core(chk, m)? {
                InstOutcome::Resolved => {
                    es.pending_done.insert(m);
                    progress = true;
                }
                InstOutcome::Stuck => left = true,
                InstOutcome::Failed => {
                    return decline("synthesizeSyntheticMVars: failed to synthesize an instance");
                }
            }
        }
        if !left {
            return Ok(());
        }
        if !progress {
            break;
        }
    }
    if all {
        return decline("synthesizeSyntheticMVars: an instance left pending");
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::ctx::ReduceCtx;
    use crate::{Config, Flags, MCtx, NameGen, ProjInfo};
    use slean_term::{LevelsId, Local};

    /// Minimal `ArenaCtx` test host over an in-memory lean4export environment.
    pub(crate) struct TestCtx {
        mctx: MCtx,
        cfg: Config,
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

    pub(crate) fn with_test_checker<R>(f: impl FnOnce(&mut Checker<'_, TestCtx>) -> R) -> R {
        let ex = slean_olean::ndjson::read_bytes(ELAB_EXPORT.as_bytes(), 1).expect("read export");
        let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("build env");
        let mut st = ex.store.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let mut mctx = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        mctx.ngen = NameGen { prefix, idx: 1 };
        let ctx = TestCtx {
            mctx,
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
                can_unfold_at_matcher: false,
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
            let eq_term = ElabTerm::Op {
                kind: OpKind::BinRel,
                f: Box::new(ElabTerm::Const {
                    name: eq_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                args: vec![
                    ElabTerm::App {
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
                    },
                    ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                ],
                info_idx: NO_INFO,
            };
            let out = elab_term(chk, &eq_term, Some(prop_ty), false).expect("myEq elaborates");
            let e = inst(chk, out.expr);
            assert!(!chk.st.expr(e).has_mvar());
            let ty = infer::infer_type(chk, e).expect("infers Prop");
            assert!(defeq::is_def_eq(chk, ty, prop_ty).expect("defeq Prop"));

            // Negative: `myEq t u` (type mismatch T vs U) declines cleanly with 0 leaked mvars.
            let created_before = chk.ctx.mctx().created_mvars().count();
            let bad_rel = ElabTerm::Op {
                kind: OpKind::BinRel,
                f: Box::new(ElabTerm::Const {
                    name: eq_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                args: vec![
                    ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                    ElabTerm::Const {
                        name: u_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                ],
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
            assert_eq!(out.infos[0].kind, InfoKind::Term);
            assert_eq!(out.infos[0].expr, out.expr);
            assert!(matches!(
                chk.st.expr_view(out.infos[0].expr),
                ExprView::App(_, _)
            ));
            assert_eq!((out.infos[1].info_idx, out.infos[1].parent), (7, 0));
            assert_eq!(out.infos[1].kind, InfoKind::Head);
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
            assert_eq!(out.infos[2].kind, InfoKind::Head);
            assert_eq!((out.infos[3].info_idx, out.infos[3].parent), (3, 1));
            assert_eq!(out.infos[3].kind, InfoKind::Term);
            assert_eq!((out.infos[4].info_idx, out.infos[4].parent), (3, 3));
            assert_eq!(out.infos[4].kind, InfoKind::Head);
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

    /// spec 027 DEC-2: `consume_type_annotations` matches `Lean.Expr.consumeTypeAnnotations`,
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
            let opt_out_t = chk.st.mk_apps(opt_c, &[out_t, t_ty]);
            for t in [out_t, semi_out_t, opt_out_t, t_ty] {
                assert_eq!(consume_type_annotations(chk, &names, t), t_ty);
            }
            assert!(is_param_annotation(chk, opt_out_t, names.opt_param));
            assert!(!is_param_annotation(chk, opt_out_t, names.auto_param));
            assert!(!is_param_annotation(chk, out_t, names.opt_param));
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

    /// spec 027 FR28: an operator that does not take its operands' types (`g : T → T → T` on
    /// `t : T` and `u : U`, with no coercion) declines, leaving no metavariable.
    #[test]
    fn arena_elab_binop_declines_on_heterogeneous_operand_types() {
        with_test_checker(|chk| {
            let t_nm = chk.st.mk_name_from_dotted("t");
            let u_nm = chk.st.mk_name_from_dotted("u");
            let g_nm = chk.st.mk_name_from_dotted("g");
            let binop = ElabTerm::Op {
                kind: OpKind::BinOp,
                f: Box::new(ElabTerm::Const {
                    name: g_nm,
                    levels: None,
                    info_idx: NO_INFO,
                }),
                args: vec![
                    ElabTerm::Const {
                        name: t_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                    ElabTerm::Const {
                        name: u_nm,
                        levels: None,
                        info_idx: NO_INFO,
                    },
                ],
                info_idx: NO_INFO,
            };
            let before = chk.ctx.mctx().created_mark();
            assert!(elab_term(chk, &binop, None, false).is_err());
            assert_eq!(chk.ctx.mctx().created_mark(), before);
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
                id_idx: NO_INFO,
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
}
