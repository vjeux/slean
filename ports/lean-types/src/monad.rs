//! The monads of Lean's elaborator as lean-obj handles (elaborator core's `Layer`, spec 023) over
//! the generated context and state types, and their closure families.
//!
//! - `CoreM := ReaderT Core.Context (StateRefT Core.State (EIO Exception))`
//! - `MetaM := ReaderT Meta.Context (StateRefT Meta.State CoreM)`
//! - `TermElabM := ReaderT Term.Context (StateRefT Term.State MetaM)`
//! - `TacticM := ReaderT Tactic.Context (StateRefT Tactic.State TermElabM)`
//! - `CommandElabM := ReaderT Command.Context (StateRefT Command.State (EIO Exception))`
//! - grind's `SymM`, `GrindM` and `GoalM` (kernel track), with reader-only and state-only layers

use crate::lean::{core_m, elab, meta};
use lean_obj::monad::{Io, Layer, ReaderLayer, StateLayer};

pub type CoreM<'a> = Layer<'a, core_m::Context, core_m::State, Io<'a>>;
pub type MetaM<'a> = Layer<'a, meta::basic::Context, meta::basic::State, CoreM<'a>>;
pub type TermM<'a> =
    Layer<'a, elab::term::term_elab_m::Context, elab::term::term_elab_m::TermState, MetaM<'a>>;
pub type TacticM<'a> =
    Layer<'a, elab::tactic::basic::Context, elab::term::term_elab_m::TacticState, TermM<'a>>;
pub type CommandM<'a> = Layer<'a, elab::command::Context, elab::command::State, Io<'a>>;

/// `MacroM := ReaderT Macro.Context (EStateM Macro.Exception Macro.State)` (Init/Prelude.lean):
/// the context borrowed and the state a value threaded through each call (spec 016). A
/// compiled `MacroM` function takes them as its last two arguments, the state owned, and returns
/// an `EStateM.Result`: `ok [a, s]` (tag 0) or `error [e, s]` (tag 1), `s` the next state.
pub struct MacroM<'a> {
    ctx: &'a crate::init::prelude::Context,
    st: Option<crate::init::prelude::State>,
}

impl<'a> MacroM<'a> {
    /// A handle over `ctx` and the state `st`.
    pub fn new(ctx: &'a crate::init::prelude::Context, st: crate::init::prelude::State) -> Self {
        MacroM { ctx, st: Some(st) }
    }

    /// The context (`read`).
    pub fn ctx(&self) -> &crate::init::prelude::Context {
        self.ctx
    }

    /// The state (`get`).
    pub fn state(&self) -> &crate::init::prelude::State {
        self.st
            .as_ref()
            .expect("MacroM: the state is out for a call")
    }

    /// Replaces the state (`set`).
    pub fn set_state(&mut self, s: crate::init::prelude::State) {
        self.st = Some(s);
    }

    /// The state, moved out for a call into compiled Lean, which consumes it;
    /// [`MacroM::finish`] puts the next one back.
    pub fn take_state(&mut self) -> crate::init::prelude::State {
        self.st.take().expect("MacroM: the state is out for a call")
    }

    /// Decodes a compiled call's `EStateM.Result`, keeping its state as the handle's.
    pub fn finish<A: lean_obj::Value>(
        &mut self,
        r: lean_obj::Obj,
    ) -> Result<A, crate::init::prelude::Exception> {
        let c = r.ctor().expect("EStateM.Result: a constructor object");
        assert!(
            c.has_shape(2, 0) && c.tag() <= 1,
            "EStateM.Result: ok or error with two fields"
        );
        let ok = c.tag() == 0;
        let v = c.field(0).clone();
        self.st = Some(crate::init::prelude::State::from_obj(c.field(1).clone()));
        if ok {
            Ok(A::from_obj(v))
        } else {
            Err(crate::init::prelude::Exception::from_obj(v))
        }
    }

    /// The `EStateM.Result` a compiled caller gets for `r`, with this handle's state.
    pub fn result<A: lean_obj::Value>(
        mut self,
        r: Result<A, crate::init::prelude::Exception>,
    ) -> lean_obj::Obj {
        let s = self.take_state().into_obj();
        match r {
            Ok(a) => lean_obj::Obj::new_ctor(0, [a.into_obj(), s], 0).finish(),
            Err(e) => lean_obj::Obj::new_ctor(1, [e.into_obj(), s], 0).finish(),
        }
    }
}

/// `import!`'s `m..2 value` slots (spec 016).
impl lean_obj::monad::ValueStateHandle for MacroM<'_> {
    fn ctx_obj(&self) -> &lean_obj::Obj {
        lean_obj::Value::as_obj(self.ctx)
    }

    fn take_state_obj(&mut self) -> lean_obj::Obj {
        lean_obj::Value::into_obj(self.take_state())
    }

    fn put_state_obj(&mut self, s: lean_obj::Obj) {
        self.set_state(<crate::init::prelude::State as lean_obj::Value>::from_obj(
            s,
        ));
    }
}

/// `FmtM := ReaderT Fmt.Context (EStateM Fmt.Error Fmt.State)` (`Lean/Fmt/FmtM/Attribute.lean`):
/// the context borrowed and the state a value threaded through each call (same `-v` shape as
/// [`MacroM`]).
pub struct FmtM<'a> {
    ctx: &'a crate::lean::fmt::fmt_m::attribute::FmtContext,
    st: Option<crate::lean::fmt::fmt_m::attribute::State>,
}

impl<'a> FmtM<'a> {
    /// A handle over `ctx` and the state `st`.
    pub fn new(
        ctx: &'a crate::lean::fmt::fmt_m::attribute::FmtContext,
        st: crate::lean::fmt::fmt_m::attribute::State,
    ) -> Self {
        FmtM { ctx, st: Some(st) }
    }

    /// The context (`read`).
    pub fn ctx(&self) -> &crate::lean::fmt::fmt_m::attribute::FmtContext {
        self.ctx
    }

    /// The state (`get`).
    pub fn state(&self) -> &crate::lean::fmt::fmt_m::attribute::State {
        self.st.as_ref().expect("FmtM: the state is out for a call")
    }

    /// Replaces the state (`set`).
    pub fn set_state(&mut self, s: crate::lean::fmt::fmt_m::attribute::State) {
        self.st = Some(s);
    }

    /// Updates the state (`modify`).
    pub fn modify_state(
        &mut self,
        f: impl FnOnce(
            crate::lean::fmt::fmt_m::attribute::State,
        ) -> crate::lean::fmt::fmt_m::attribute::State,
    ) {
        let s = self.take_state();
        self.st = Some(f(s));
    }

    /// The state, moved out for a call into compiled Lean, which consumes it;
    /// [`FmtM::finish`] puts the next one back.
    pub fn take_state(&mut self) -> crate::lean::fmt::fmt_m::attribute::State {
        self.st.take().expect("FmtM: the state is out for a call")
    }

    /// Decodes a compiled call's `EStateM.Result`, keeping its state as the handle's.
    pub fn finish<A: lean_obj::Value>(
        &mut self,
        r: lean_obj::Obj,
    ) -> Result<A, crate::lean::fmt::fmt_m::error::Error> {
        let c = r.ctor().expect("EStateM.Result: a constructor object");
        assert!(
            c.has_shape(2, 0) && c.tag() <= 1,
            "EStateM.Result: ok or error with two fields"
        );
        let ok = c.tag() == 0;
        let v = c.field(0).clone();
        self.st = Some(crate::lean::fmt::fmt_m::attribute::State::from_obj(
            c.field(1).clone(),
        ));
        if ok {
            Ok(A::from_obj(v))
        } else {
            Err(crate::lean::fmt::fmt_m::error::Error::from_obj(v))
        }
    }

    /// The `EStateM.Result` a compiled caller gets for `r`, with this handle's state.
    pub fn result<A: lean_obj::Value>(
        mut self,
        r: Result<A, crate::lean::fmt::fmt_m::error::Error>,
    ) -> lean_obj::Obj {
        let s = self.take_state().into_obj();
        match r {
            Ok(a) => lean_obj::Obj::new_ctor(0, [a.into_obj(), s], 0).finish(),
            Err(e) => lean_obj::Obj::new_ctor(1, [e.into_obj(), s], 0).finish(),
        }
    }
}

/// `import!`'s `m..2 value` slots (spec 016).
impl lean_obj::monad::ValueStateHandle for FmtM<'_> {
    fn ctx_obj(&self) -> &lean_obj::Obj {
        lean_obj::Value::as_obj(self.ctx)
    }

    fn take_state_obj(&mut self) -> lean_obj::Obj {
        lean_obj::Value::into_obj(self.take_state())
    }

    fn put_state_obj(&mut self, s: lean_obj::Obj) {
        self.set_state(<crate::lean::fmt::fmt_m::attribute::State as lean_obj::Value>::from_obj(s));
    }
}
/// `CompilerM := ReaderT CompilerM.Context (StateRefT CompilerM.State CoreM)` (LCNF).
pub type CompilerM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::compiler_m::Context,
    crate::lean::compiler::lcnf::compiler_m::State,
    CoreM<'a>,
>;

/// `FormatterM := ReaderT Formatter.Context (StateRefT Formatter.State CoreM)`
/// (`Lean/PrettyPrinter/Formatter.lean`).
pub type FormatterM<'a> = Layer<
    'a,
    crate::lean::pretty_printer::formatter::Context,
    crate::lean::pretty_printer::formatter::FormatterState,
    CoreM<'a>,
>;
/// `ParenthesizerM := ReaderT Parenthesizer.Context (StateRefT Parenthesizer.State CoreM)`
/// (`Lean/PrettyPrinter/Parenthesizer.lean`).
pub type ParenthesizerM<'a> = Layer<
    'a,
    crate::lean::pretty_printer::parenthesizer::Context,
    crate::lean::pretty_printer::parenthesizer::State,
    CoreM<'a>,
>;

/// The closure families (`lean_obj::closure::MonadFamily`) of the monads.
pub struct CoreFamily;
pub struct MetaFamily;
pub struct TermFamily;
pub struct TacticFamily;
pub struct CommandFamily;

impl lean_obj::closure::MonadFamily for CoreFamily {
    type Handle<'a> = CoreM<'a>;
}
impl lean_obj::closure::MonadFamily for MetaFamily {
    type Handle<'a> = MetaM<'a>;
}
impl lean_obj::closure::MonadFamily for TermFamily {
    type Handle<'a> = TermM<'a>;
}
impl lean_obj::closure::MonadFamily for TacticFamily {
    type Handle<'a> = TacticM<'a>;
}
impl lean_obj::closure::MonadFamily for CommandFamily {
    type Handle<'a> = CommandM<'a>;
}

/// The closure families of the pretty printer's monads.
pub struct FormatterFamily;
pub struct ParenthesizerFamily;
pub struct DelabFamily;

impl lean_obj::closure::MonadFamily for FormatterFamily {
    type Handle<'a> = FormatterM<'a>;
}
impl lean_obj::closure::MonadFamily for ParenthesizerFamily {
    type Handle<'a> = ParenthesizerM<'a>;
}
impl lean_obj::closure::MonadFamily for DelabFamily {
    type Handle<'a> = DelabM<'a>;
}

/// `ToLCNF.M := ReaderT ToLCNF.Context (StateRefT ToLCNF.State CompilerM)`
/// (`Lean/Compiler/LCNF/ToLCNF.lean`).
pub type ToLcnfM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::to_lcnf::Context,
    crate::lean::compiler::lcnf::to_lcnf::State,
    CompilerM<'a>,
>;

/// [`ToLcnfM`]'s family.
pub struct ToLcnfFamily;
impl lean_obj::closure::MonadFamily for ToLcnfFamily {
    type Handle<'a> = ToLcnfM<'a>;
}

/// `ToLCNF.BindCasesM := StateRefT (FVarIdMap (FunDecl .pure)) CompilerM`
/// (`Lean/Compiler/LCNF/ToLCNF.lean`, the IR track's LCNF share).
pub type BindCasesM<'a> = StateLayer<
    'a,
    crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::expr::FVarId,
        crate::lean::compiler::lcnf::basic::FunDecl,
    >,
    CompilerM<'a>,
>;

/// [`BindCasesM`]'s family.
pub struct BindCasesFamily;
impl lean_obj::closure::MonadFamily for BindCasesFamily {
    type Handle<'a> = BindCasesM<'a>;
}

/// `GoToM := ReaderT GoToContext MetaM` (`Lean/Server/GoTo.lean`, the server track).
pub type GoToM<'a> = ReaderLayer<'a, crate::lean::server::go_to::GoToContext, MetaM<'a>>;

/// The completion collectors' `M := ReaderT Context (StateRefT State (CancellableT MetaM))`
/// (`Lean/Server/Completion/CompletionCollectors.lean`, private; elaborator core's server share).
/// `CancellableT m := ReaderT RequestCancellationToken (ExceptT RequestCancellation m)`: the
/// `ExceptT` layer adds no argument (results are `Except RequestCancellation α`).
pub type CompletionM<'a> = Layer<
    'a,
    crate::lean::server::completion::completion_collectors::Context,
    crate::lean::server::completion::completion_collectors::State,
    ReaderLayer<'a, crate::lean::server::request_cancellation::RequestCancellationToken, MetaM<'a>>,
>;

/// `SizeOfSpecNested.M := ReaderT SizeOfSpecNested.Context MetaM` (`Lean/Meta/SizeOf.lean`, the
/// meta-match track).
pub type SizeOfSpecNestedM<'a> = ReaderLayer<'a, crate::lean::meta::size_of::Context, MetaM<'a>>;

/// `DelabM := ReaderT Delaborator.Context (StateRefT Delaborator.State MetaM)`
/// (`Lean/PrettyPrinter/Delaborator/Basic.lean`); `Delab := DelabM Term` unfolds to it.
pub type DelabM<'a> = Layer<
    'a,
    crate::lean::pretty_printer::delaborator::basic::Context,
    crate::lean::pretty_printer::delaborator::basic::State,
    MetaM<'a>,
>;

/// `TopDownAnalyze.AnalyzeM := ReaderT Context (StateRefT State MetaM)`
/// (`Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`, the tactic-meta track).
pub type AnalyzeM<'a> = Layer<
    'a,
    crate::lean::pretty_printer::delaborator::top_down_analyze::TopDownAnalyzeContext,
    crate::lean::pretty_printer::delaborator::top_down_analyze::TopDownAnalyzeState,
    MetaM<'a>,
>;

/// `Try.Collector.M := ReaderT Context (StateRefT Result MetaM)`
/// (`Lean/Meta/Tactic/Try/Collect.lean`, the tactic-meta track).
pub type TryCollectorM<'a> = Layer<
    'a,
    crate::lean::meta::tactic::r#try::collect::Context,
    crate::lean::meta::tactic::r#try::collect::Result,
    MetaM<'a>,
>;

/// `Lean.Elab.Tactic.Do.VCGenM := ReaderT Context (StateRefT State MetaM)`
/// (`Lean/Elab/Tactic/Do/VCGen/Basic.lean`, the legacy `mvcgen`'s monad).
pub type DoVCGenM<'a> = Layer<
    'a,
    crate::lean::elab::tactic::r#do::vc_gen::basic::Context,
    crate::lean::elab::tactic::r#do::vc_gen::basic::State,
    MetaM<'a>,
>;
/// [`DoVCGenM`]'s family.
pub struct DoVCGenFamily;
impl lean_obj::closure::MonadFamily for DoVCGenFamily {
    type Handle<'a> = DoVCGenM<'a>;
}

/// `Lean.Meta.Simp.SimpM := ReaderT MethodsRef $ ReaderT Simp.Context $ StateRefT Simp.State
/// MetaM` (`Lean/Meta/Tactic/Simp/Types.lean`; `SimpM` here is Sym's). The `MethodsRef` is the `Methods` object itself
/// (`MethodsRef.toMethods` is an `unsafeCast`).
pub type MetaSimpM<'a> = ReaderLayer<
    'a,
    meta::tactic::simp::types::Methods,
    Layer<'a, meta::tactic::simp::types::Context, meta::tactic::simp::types::State, MetaM<'a>>,
>;
/// The closure family of `Lean.Meta.Simp.SimpM` (simprocs, dischargers and `Methods`' fields are
/// `SimpM` actions).
pub struct MetaSimpFamily;
impl lean_obj::closure::MonadFamily for MetaSimpFamily {
    type Handle<'a> = MetaSimpM<'a>;
}
/// `SymM := ReaderT Sym.Context (StateRefT Sym.State MetaM)` (`Lean/Meta/Sym/SymM.lean`).
pub type SymM<'a> = Layer<'a, meta::sym::sym_m::Context, meta::sym::sym_m::SymState, MetaM<'a>>;
/// `GrindM := ReaderT MethodsRef (ReaderT Grind.Context (StateRefT Grind.State SymM))`
/// (`Lean/Meta/Tactic/Grind/Types.lean`). The `MethodsRef` is the `Methods` object itself
/// (`getMethods` is an `unsafeCast`).
pub type GrindM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::types::Methods,
    Layer<
        'a,
        meta::tactic::grind::types::Context,
        meta::tactic::grind::types::GrindState,
        SymM<'a>,
    >,
>;
// `Lean.Elab.Tactic.VCGen.VCGenM`: >= v4.35 (`Lean.Elab.Tactic.VCGen.Context`); placeholder `Obj`
// on <= v4.34 where `slean-tactic-do` is skipped (spec 036 FR4).

pub type VCGenM<'a> = Layer<
    'a,
    crate::lean::elab::tactic::vc_gen::context::Context,
    crate::lean::elab::tactic::vc_gen::context::State,
    GrindM<'a>,
>;

/// [`VCGenM`]'s family.
pub struct VCGenFamily;
impl lean_obj::closure::MonadFamily for VCGenFamily {
    type Handle<'a> = VCGenM<'a>;
}
/// `GoalM := StateRefT Goal GrindM`.
pub type GoalM<'a> = StateLayer<'a, meta::tactic::grind::types::Goal, GrindM<'a>>;
/// `RingM := ReaderT RingM.Context GoalM` (`Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`).
pub type RingM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::comm_ring::ring_m::Context, GoalM<'a>>;
/// `StructProjCases.M := StateRefT State CompilerM` (`Lean/Compiler/LCNF/StructProjCases.lean`).
/// Its state is pass-internal: the Rust port keeps its own (spec 023 FR71), and the check restores
/// Lean's cell instead of comparing it.
pub type StructProjCasesM<'a> =
    StateLayer<'a, crate::lean::compiler::lcnf::struct_proj_cases::State, CompilerM<'a>>;
/// `Simp.ConstantFold.FolderM := StateRefT (Array (CodeDecl .pure)) CompilerM`
/// (`Lean/Compiler/LCNF/Simp/ConstantFold.lean`): the auxiliary declarations a constant folder adds.
pub type LcnfFolderM<'a> =
    StateLayer<'a, lean_obj::LArray<crate::lean::compiler::lcnf::basic::CodeDecl>, CompilerM<'a>>;
/// [`LcnfFolderM`]'s family: a `Folder` is `Array Arg → FolderM (Option LetValue)`.
pub struct LcnfFolderFamily;
impl lean_obj::closure::MonadFamily for LcnfFolderFamily {
    type Handle<'a> = LcnfFolderM<'a>;
}
/// `PP.M := ReaderT LocalContext CompilerM` (`Lean/Compiler/LCNF/PrettyPrinter.lean`).
pub type LcnfPPM<'a> = ReaderLayer<'a, crate::lean::local_context::LocalContext, CompilerM<'a>>;
/// `NormalizerM pu t := ReaderT (FVarSubst pu) CompilerM` (`Lean/Compiler/LCNF/CompilerM.lean`:
/// `normFunDeclImp`, `normCodeImp`; the substitution untyped, a `HashMap FVarId (Arg pu)`).
pub type NormalizerM<'a> = ReaderLayer<'a, lean_obj::Obj, CompilerM<'a>>;
/// [`LcnfPPM`]'s family (`join`'s printers are `PP.M` actions).
pub struct LcnfPPFamily;
impl lean_obj::closure::MonadFamily for LcnfPPFamily {
    type Handle<'a> = LcnfPPM<'a>;
}
/// `NameGen.MkNameM := StateRefT MkNameState MetaM` (`Lean/Elab/DeclNameGen.lean`).
pub type DeclMkNameM<'a> = StateLayer<'a, crate::lean::elab::decl_name_gen::MkNameState, MetaM<'a>>;
/// `Cutsat.SearchM := ReaderT Search.Kind (StateRefT Search.State GoalM)`
/// (`Lean/Meta/Tactic/Grind/Arith/Cutsat/SearchM.lean`); the kind is an enumeration compiled
/// unboxed (`u8`).
pub type SearchM<'a> = lean_obj::monad::ScalarReaderLayer<
    u8,
    StateLayer<'a, meta::tactic::grind::arith::cutsat::search_m::State, GoalM<'a>>,
>;
/// Cutsat's private `ProofM := ReaderT ProofM.Context (StateRefT ProofM.State GoalM)`
/// (`Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean`). Its state's cache is keyed by pointer, so
/// the check restores the cell instead of comparing it (spec 023 FR57).
pub type CutsatProofM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::arith::cutsat::proof::Context,
    StateLayer<'a, meta::tactic::grind::arith::cutsat::proof::State, GoalM<'a>>,
>;
/// `EMatch.M := ReaderT EMatch.Context (StateRefT EMatch.SearchState GoalM)`
/// (`Lean/Meta/Tactic/Grind/EMatch.lean`).
pub type EMatchM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::e_match::Context,
    StateLayer<'a, meta::tactic::grind::e_match::SearchState, GoalM<'a>>,
>;
/// `Linear.LinearM := ReaderT LinearM.Context GoalM` (`Grind/Arith/Linear/LinearM.lean`).
pub type LinearM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::linear::linear_m::Context, GoalM<'a>>;
/// `Linear.SearchM := StateRefT Search.State LinearM` (`Grind/Arith/Linear/SearchM.lean`).
pub type LinearSearchM<'a> =
    StateLayer<'a, meta::tactic::grind::arith::linear::search_m::State, LinearM<'a>>;
/// `Linear.ProofM := ReaderT ProofM.Context (StateRefT ProofM.State LinearM)`
/// (`Grind/Arith/Linear/Proof.lean`): its state's caches are restored, not compared.
pub type LinearProofM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::arith::linear::proof::Context,
    StateLayer<'a, meta::tactic::grind::arith::linear::proof::State, LinearM<'a>>,
>;
/// `Linear.OfNatModuleM := ReaderT OfNatModuleM.Context GoalM` (`Grind/Arith/Linear/OfNatModule.lean`).
pub type OfNatModuleM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::linear::of_nat_module::Context, GoalM<'a>>;
/// `CommRing.SemiringM := ReaderT SemiringM.Context GoalM`.
pub type SemiringM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::comm_ring::semiring_m::Context, GoalM<'a>>;
/// `CommRing.NonCommRingM := ReaderT NonCommRingM.Context GoalM`.
pub type NonCommRingM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::comm_ring::non_comm_ring_m::Context, GoalM<'a>>;
/// `CommRing.NonCommSemiringM := ReaderT NonCommSemiringM.Context GoalM`.
pub type NonCommSemiringM<'a> =
    ReaderLayer<'a, meta::tactic::grind::arith::comm_ring::non_comm_semiring_m::Context, GoalM<'a>>;
/// `CommRing.ProofM := ReaderT ProofM.Context (StateRefT ProofM.State RingM)`
/// (`Grind/Arith/CommRing/Proof.lean`): its state's caches are restored, not compared.
pub type CommRingProofM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::arith::comm_ring::proof::Context,
    StateLayer<'a, meta::tactic::grind::arith::comm_ring::proof::State, RingM<'a>>,
>;
/// `AC.ACM := ReaderT ACM.Context GoalM` (`Grind/AC/Util.lean`).
pub type ACM<'a> = ReaderLayer<'a, meta::tactic::grind::ac::util::Context, GoalM<'a>>;
/// `AC.ProofM := ReaderT ProofM.Context (StateRefT ProofM.State ACM)` (`Grind/AC/Proof.lean`):
/// its state's caches are restored, not compared.
pub type ACProofM<'a> = ReaderLayer<
    'a,
    meta::tactic::grind::ac::proof::Context,
    StateLayer<'a, meta::tactic::grind::ac::proof::State, ACM<'a>>,
>;
/// `Order.OrderM := ReaderT OrderM.Context GoalM` (`Grind/Order/OrderM.lean`).
pub type OrderM<'a> = ReaderLayer<'a, meta::tactic::grind::order::order_m::Context, GoalM<'a>>;

pub struct SymFamily;
pub struct GrindFamily;
pub struct GoalFamily;

/// `DSimpM := ReaderT MethodsRef (ReaderT DSimp.Context (StateRefT DSimp.State SymM))`
/// (`Lean/Meta/Sym/DSimp/DSimpM.lean`, kernel-perf track). The `MethodsRef` is the `Methods`
/// object itself (`MethodsRef.toMethods` is an `unsafeCast`).
pub type DSimpM<'a> = ReaderLayer<
    'a,
    meta::sym::d_simp::d_simp_m::Methods,
    Layer<'a, meta::sym::d_simp::d_simp_m::Context, meta::sym::d_simp::d_simp_m::State, SymM<'a>>,
>;
/// `SimpM := ReaderT MethodsRef (ReaderT Simp.Context (StateRefT Simp.State SymM))`
/// (`Lean/Meta/Sym/Simp/SimpM.lean`, kernel-perf track). The `MethodsRef` is the `Methods`
/// object itself.
pub type SimpM<'a> = ReaderLayer<
    'a,
    meta::sym::simp::simp_m::Methods,
    Layer<'a, meta::sym::simp::simp_m::Context, meta::sym::simp::simp_m::State, SymM<'a>>,
>;
/// `CanonM := ReaderT Canon.Context SymM` (`Lean/Meta/Sym/Canon.lean`, kernel-perf track):
/// the context is a structure of one `Bool` (`insideType`), compiled unboxed (`u8`).
pub type CanonM<'a> = lean_obj::monad::ScalarReaderLayer<u8, SymM<'a>>;

/// `PolyM := ReaderT PolyConfig (OptionT SymM)` (`Lean/Meta/Sym/Arith/SafePoly.lean`, kernel-perf
/// track): the `OptionT` layer adds no argument, its `Option` is the result.
pub type PolyM<'a> = ReaderLayer<'a, meta::sym::arith::safe_poly::PolyConfig, SymM<'a>>;

/// `DefEqM := ReaderT DefEqM.Context (StateRefT Bool SymM)` (`Lean/Meta/Sym/Pattern.lean`,
/// kernel-perf track): `isDefEqMainImpl`, the `lean_sym_def_eq` export `isDefEqMain`'s `@[extern]`
/// names.
pub type DefEqM<'a> = Layer<'a, meta::sym::pattern::DefEqMContext, crate::Boxed<bool>, SymM<'a>>;

/// `InferControlInfo.InferM := ReaderT ControlInfoCache TermElabM` (`Lean/Elab/Do/InferControlInfo.lean`).
pub type InferControlInfoM<'a> =
    ReaderLayer<'a, elab::r#do::infer_control_info::ControlInfoCache, TermM<'a>>;

/// `SmartUnfoldingM := StateRefT (ExprStructMap Expr) (OptionT MetaM)` (`Lean/Meta/WHNF.lean`).
pub type SmartUnfoldingM<'a> = StateLayer<'a, lean_obj::Obj, MetaM<'a>>;

/// `NormM := ReaderT NormM.Context (StateRefT NormM.State SymM)` (`Lean/Meta/Sym/Arith/Norm.lean`,
/// kernel-perf track): the state's maps are keyed by pointer, so it is restored, not compared.
pub type NormM<'a> =
    Layer<'a, meta::sym::arith::norm::Context, meta::sym::arith::norm::State, SymM<'a>>;

pub struct DSimpFamily;
pub struct SimpFamily;
pub struct CanonFamily;

pub struct PolyFamily;
pub struct NormFamily;

// `ReifyM`: `ReaderT Context (StateRefT State Grind.GrindM)` in >= v4.36,
// `ReaderT Context (StateRefT State Sym.SymM)` in v4.35, `StateRefT State MetaM` in <= v4.34
// (spec 036 FR4).

pub type ReifyM<'a> = Layer<
    'a,
    meta::tactic::bv_decide::reflect::basic::Context,
    meta::tactic::bv_decide::reflect::basic::State,
    GrindM<'a>,
>;

/// `LemmaM := StateRefT LemmaState ReifyM` (same file): pointer-keyed caches, restored.
pub type LemmaM<'a> =
    StateLayer<'a, meta::tactic::bv_decide::reflect::basic::LemmaState, ReifyM<'a>>;

/// `CegarM := ReaderT CegarM.Context (StateRefT CegarM.State LemmaM)`
/// (`Lean/Meta/Tactic/BVDecide/Prover/Cegar/Basic.lean`): its state holds the solver, restored.
pub type CegarM<'a> = Layer<
    'a,
    meta::tactic::bv_decide::prover::cegar::basic::Context,
    meta::tactic::bv_decide::prover::cegar::basic::State,
    LemmaM<'a>,
>;

/// `BvSolverM := ReaderT TacticContext (StateRefT BitVecSolverState Sym.SymM)`
/// (`Lean/Meta/Tactic/BVDecide/Prover/Cegar/BitVec.lean`, v4.37): the incremental bitblaster's
/// push/pop/solve interface over its bitvector state, SAT solver, time budget and assumptions.
pub type BvSolverM<'a> = Layer<
    'a,
    meta::tactic::bv_decide::tactic_context::TacticContext,
    meta::tactic::bv_decide::prover::cegar::bit_vec::BitVecSolverState,
    SymM<'a>,
>;

// `SimprocM` and `PreProcessM`: >= v4.35 (`BVDecide.Normalize.{Simproc.OpCache,Basic.PreProcessContext}`);
// placeholder `Obj` on <= v4.34 (spec 036 FR4).

pub type SimprocM<'a> =
    StateLayer<'a, meta::tactic::bv_decide::normalize::simproc::OpCache, SimpM<'a>>;
pub type PreProcessM<'a> = Layer<
    'a,
    meta::tactic::bv_decide::normalize::basic::PreProcessContext,
    meta::tactic::bv_decide::normalize::basic::PreProcessState,
    GrindM<'a>,
>;

/// `AnalysisM := ReaderT Context PreProcessM` (`Normalize/TypeAnalysis.lean`, a private abbrev):
/// the context is a structure of one `Bool` (`restricted`), compiled unboxed (`u8`).
pub type AnalysisM<'a> = lean_obj::monad::ScalarReaderLayer<u8, PreProcessM<'a>>;

impl lean_obj::closure::MonadFamily for DSimpFamily {
    type Handle<'a> = DSimpM<'a>;
}
impl lean_obj::closure::MonadFamily for SimpFamily {
    type Handle<'a> = SimpM<'a>;
}
impl lean_obj::closure::MonadFamily for CanonFamily {
    type Handle<'a> = CanonM<'a>;
}

impl lean_obj::closure::MonadFamily for PolyFamily {
    type Handle<'a> = PolyM<'a>;
}
impl lean_obj::closure::MonadFamily for NormFamily {
    type Handle<'a> = NormM<'a>;
}

impl lean_obj::closure::MonadFamily for SymFamily {
    type Handle<'a> = SymM<'a>;
}
impl lean_obj::closure::MonadFamily for GrindFamily {
    type Handle<'a> = GrindM<'a>;
}
impl lean_obj::closure::MonadFamily for GoalFamily {
    type Handle<'a> = GoalM<'a>;
}
/// bv_decide's reflection monads (kernel-perf track): Rust closures as `ReifyM`/`LemmaM` actions
/// (the reified terms' lazy proofs).
pub struct ReifyFamily;
pub struct LemmaFamily;
pub struct PreProcessFamily;
impl lean_obj::closure::MonadFamily for PreProcessFamily {
    type Handle<'a> = PreProcessM<'a>;
}
impl lean_obj::closure::MonadFamily for ReifyFamily {
    type Handle<'a> = ReifyM<'a>;
}
impl lean_obj::closure::MonadFamily for LemmaFamily {
    type Handle<'a> = LemmaM<'a>;
}

/// `Lean.Elab.Term.ElabAppArgs.M := ReaderT ElabAppArgs.Context (StateRefT ElabAppArgs.State
/// TermElabM)` (`Lean/Elab/App.lean`; frontend track).
pub type ElabAppArgsM<'a> = Layer<
    'a,
    crate::lean::elab::app::ElabAppArgsContext,
    crate::lean::elab::app::ElabAppArgsState,
    TermM<'a>,
>;
/// `Lean.Elab.Term.ElabElim.M := ReaderT ElabElim.Context (StateRefT ElabElim.State TermElabM)`
/// (`Lean/Elab/App.lean`; frontend track).
pub type ElabElimM<'a> = Layer<
    'a,
    crate::lean::elab::app::ElabElimContext,
    crate::lean::elab::app::ElabElimState,
    TermM<'a>,
>;
/// `Lean.Elab.Do.DoElabM := ReaderT Do.Context TermElabM` (`Lean/Elab/Do/Basic.lean`; elab-do
/// track).
pub type DoElabM<'a> = ReaderLayer<'a, crate::lean::elab::r#do::basic::Context, TermM<'a>>;
/// [`DoElabM`]'s family (the `do` elaborator's continuations are `DoElabM` actions).
pub struct DoElabFamily;
impl lean_obj::closure::MonadFamily for DoElabFamily {
    type Handle<'a> = DoElabM<'a>;
}
/// `Lean.Elab.Term.Do.ToCodeBlock.M := ReaderT ToCodeBlock.Context TermElabM` (the legacy `do`
/// elaborator's code-block builder, `Lean/Elab/Do/Legacy.lean`; elab-do track).
pub type ToCodeBlockM<'a> =
    ReaderLayer<'a, crate::lean::elab::r#do::legacy::ToCodeBlockContext, TermM<'a>>;
/// [`ToCodeBlockM`]'s family.
pub struct ToCodeBlockFamily;
impl lean_obj::closure::MonadFamily for ToCodeBlockFamily {
    type Handle<'a> = ToCodeBlockM<'a>;
}
pub struct ElabAppArgsFamily;
pub struct ElabElimFamily;
impl lean_obj::closure::MonadFamily for ElabAppArgsFamily {
    type Handle<'a> = ElabAppArgsM<'a>;
}
impl lean_obj::closure::MonadFamily for ElabElimFamily {
    type Handle<'a> = ElabElimM<'a>;
}

/// `Meta.Canonicalizer.CanonM := ReaderT TransparencyMode (StateRefT Canonicalizer.State MetaM)`
/// (`Lean/Meta/Canonicalizer.lean`, tactics track's request for omega): the transparency mode is
/// passed unboxed (`u8`); the state's cache is keyed by pointer (`ExprVisited`), so it is
/// restored, not compared.
pub type MetaCanonM<'a> =
    lean_obj::monad::ScalarReaderLayer<u8, StateLayer<'a, meta::canonicalizer::State, MetaM<'a>>>;
/// `Omega.OmegaM' := StateRefT State (ReaderT Context CanonM)`
/// (`Lean/Elab/Tactic/Omega/OmegaM.lean`, tactics track).
pub type OmegaPrimeM<'a> = StateLayer<
    'a,
    elab::tactic::omega::omega_m::State,
    ReaderLayer<'a, elab::tactic::omega::omega_m::Context, MetaCanonM<'a>>,
>;
/// `Omega.OmegaM := StateRefT Cache OmegaM'` (same file): the cache maps expressions to
/// `OmegaM' Expr` closures, so it is restored, not compared.
pub type OmegaM<'a> = StateLayer<'a, lean_obj::Obj, OmegaPrimeM<'a>>;
pub struct MetaCanonFamily;
pub struct OmegaPrimeFamily;
pub struct OmegaFamily;
impl lean_obj::closure::MonadFamily for MetaCanonFamily {
    type Handle<'a> = MetaCanonM<'a>;
}
impl lean_obj::closure::MonadFamily for OmegaPrimeFamily {
    type Handle<'a> = OmegaPrimeM<'a>;
}
impl lean_obj::closure::MonadFamily for OmegaFamily {
    type Handle<'a> = OmegaM<'a>;
}

/// `Lean.Elab.Term.StructInst.StructInstM := ReaderT StructInstContext (StateRefT StructInstState
/// TermElabM)` (`Lean/Elab/StructInst.lean`; frontend track).
pub type StructInstM<'a> = Layer<
    'a,
    crate::lean::elab::struct_inst::StructInstContext,
    crate::lean::elab::struct_inst::StructInstState,
    TermM<'a>,
>;
pub struct StructInstFamily;
impl lean_obj::closure::MonadFamily for StructInstFamily {
    type Handle<'a> = StructInstM<'a>;
}

/// `Lean.Elab.Tactic.Grind.GrindTacticM := ReaderT Grind.Context (StateRefT Grind.State
/// TermElabM)` (`Lean/Elab/Tactic/Grind/Basic.lean`; grind-elab track). Its state holds grind's
/// and Sym's states, whose address-keyed maps differ between runs: restored, not compared
/// (spec 023 FR57).
pub type GrindTacticM<'a> = Layer<
    'a,
    crate::lean::elab::tactic::grind::basic::Context,
    crate::lean::elab::tactic::grind::basic::State,
    TermM<'a>,
>;
pub struct GrindTacticFamily;
impl lean_obj::closure::MonadFamily for GrindTacticFamily {
    type Handle<'a> = GrindTacticM<'a>;
}
/// `Lean.Doc.DocM := ReaderT Doc.Context (StateRefT Doc.InternalState (StateRefT Doc.State
/// TermElabM))` (`Lean/Elab/DocString.lean`; docstring track): `Doc.Context` is a structure of one
/// `SuggestionMode`, an enumeration passed unboxed (`u8`).
pub type DocM<'a> = lean_obj::monad::ScalarReaderLayer<
    u8,
    StateLayer<
        'a,
        elab::doc_string::InternalState,
        StateLayer<'a, elab::doc_string::State, TermM<'a>>,
    >,
>;
/// `Lean.Elab.Term.CollectPatternVars.M := StateRefT State TermElabM`
/// (`Lean/Elab/PatternVar.lean`; elab-decl track).
pub type CollectPatternVarsM<'a> = StateLayer<'a, elab::pattern_var::State, TermM<'a>>;
/// `Lean.Elab.Term.ToDepElimPattern.M := ReaderT Context (StateRefT State TermElabM)`
/// (`Lean/Elab/Match.lean`; elab-decl track).
pub type ToDepElimPatternM<'a> =
    Layer<'a, elab::r#match::Context, elab::r#match::ToDepElimPatternState, TermM<'a>>;
/// `Lean.Elab.Term.ToDepElimPattern.TopSortM := StateRefT TopSort.State TermElabM`
/// (`Lean/Elab/Match.lean`; elab-decl track).
pub type TopSortM<'a> = StateLayer<'a, elab::r#match::TopSortState, TermM<'a>>;
/// `Lean.Elab.Term.Quotation.PrecheckM := ReaderT Precheck.Context TermElabM`
/// (`Lean/Elab/Quotation/Precheck.lean`; elab-decl track).
pub type PrecheckM<'a> = ReaderLayer<'a, elab::quotation::precheck::Context, TermM<'a>>;
/// `Lean.Elab.ComputedFields.M := ReaderT Context MetaM` (`Lean/Elab/ComputedFields.lean`;
/// elab-decl track).
pub type ComputedFieldsM<'a> = ReaderLayer<'a, elab::computed_fields::Context, MetaM<'a>>;
pub struct CollectPatternVarsFamily;
pub struct ToDepElimPatternFamily;
pub struct TopSortFamily;
pub struct PrecheckFamily;
pub struct ComputedFieldsFamily;
impl lean_obj::closure::MonadFamily for CollectPatternVarsFamily {
    type Handle<'a> = CollectPatternVarsM<'a>;
}
impl lean_obj::closure::MonadFamily for ToDepElimPatternFamily {
    type Handle<'a> = ToDepElimPatternM<'a>;
}
impl lean_obj::closure::MonadFamily for TopSortFamily {
    type Handle<'a> = TopSortM<'a>;
}
impl lean_obj::closure::MonadFamily for PrecheckFamily {
    type Handle<'a> = PrecheckM<'a>;
}
impl lean_obj::closure::MonadFamily for ComputedFieldsFamily {
    type Handle<'a> = ComputedFieldsM<'a>;
}

/// `TryTacticM := ReaderT Try.Ctx TacticM` (`Lean/Elab/Tactic/Try.lean`, the tactic-meta track).
pub type TryTacticM<'a> = ReaderLayer<'a, crate::lean::elab::tactic::r#try::Ctx, TacticM<'a>>;
pub struct TryTacticFamily;
impl lean_obj::closure::MonadFamily for TryTacticFamily {
    type Handle<'a> = TryTacticM<'a>;
}

/// `Closure.ClosureM := ReaderT Closure.Context (StateRefT Closure.State CompilerM)`
/// (`Lean/Compiler/LCNF/Closure.lean`; tactic-do's request).
pub type ClosureM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::closure::Context,
    crate::lean::compiler::lcnf::closure::State,
    CompilerM<'a>,
>;

/// `Simp.DiscrM := ReaderT DiscrM.Context CompilerM` (`Lean/Compiler/LCNF/Simp/DiscrM.lean`).
pub type LcnfDiscrM<'a> =
    ReaderLayer<'a, crate::lean::compiler::lcnf::simp::discr_m::Context, CompilerM<'a>>;

/// `Simp.SimpM := ReaderT Simp.Context (StateRefT Simp.State DiscrM)` (LCNF's simplifier,
/// `Lean/Compiler/LCNF/Simp/SimpM.lean`; build's and tactic-do's request).
pub type LcnfSimpM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::simp::simp_m::Context,
    crate::lean::compiler::lcnf::simp::simp_m::State,
    LcnfDiscrM<'a>,
>;

/// [`LcnfSimpM`]'s family (continuations of `withDiscrCtor`, `withInlining` & co.).
pub struct LcnfSimpFamily;
impl lean_obj::closure::MonadFamily for LcnfSimpFamily {
    type Handle<'a> = LcnfSimpM<'a>;
}

/// `Internalize.InternalizeM pu := ReaderT Context (StateRefT (FVarSubst pu) CompilerM)`
/// (`Lean/Compiler/LCNF/Internalize.lean`, kernel): the context is one `Bool` (`uniqueIdents`),
/// passed unboxed (`u8`); the state is the substitution.
pub type InternalizeM<'a> = lean_obj::monad::ScalarReaderLayer<
    u8,
    StateLayer<
        'a,
        crate::lean_std::data::hash_map::basic::HashMap<
            crate::lean::expr::FVarId,
            crate::lean::compiler::lcnf::basic::Arg,
        >,
        CompilerM<'a>,
    >,
>;
/// [`InternalizeM`]'s family.
pub struct InternalizeFamily;
impl lean_obj::closure::MonadFamily for InternalizeFamily {
    type Handle<'a> = InternalizeM<'a>;
}

/// [`CompilerM`]'s family.
pub struct CompilerFamily;
impl lean_obj::closure::MonadFamily for CompilerFamily {
    type Handle<'a> = CompilerM<'a>;
}

/// `MarkdownM := StateRefT MarkdownM.State CoreM` (`Lean/DocString/Markdown.lean`; grind-elab's
/// request).
pub type MarkdownM<'a> = StateLayer<'a, crate::lean::doc_string::markdown::State, CoreM<'a>>;

/// `ToParserDescrM := ReaderT ToParserDescrContext (StateRefT (Option Nat) TermElabM)`
/// (`Lean/Elab/Syntax.lean`; grind-elab's request).
pub type ToParserDescrM<'a> = Layer<
    'a,
    crate::lean::elab::syntax::ToParserDescrContext,
    crate::Option<lean_obj::Nat>,
    TermM<'a>,
>;

/// `ToLinear.M := StateRefT ToLinear.State MetaM` (`Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean`;
/// grind-elab's addAsVar, toLinearExpr and run).
pub type IntToLinearM<'a> =
    StateLayer<'a, crate::lean::meta::tactic::simp::arith::int::basic::State, MetaM<'a>>;
/// [`IntToLinearM`]'s family.
pub struct IntToLinearFamily;
impl lean_obj::closure::MonadFamily for IntToLinearFamily {
    type Handle<'a> = IntToLinearM<'a>;
}

// tactic-do's LCNF modules (the coordinator's 14:00 rebalance): their monads over CompilerM. The
// passes' own states are restored rather than compared (import-handles.txt).

/// `ScopeM := StateRefT FVarIdSet CompilerM` (`Lean/Compiler/LCNF/ScopeM.lean`).
pub type LcnfScopeM<'a> = StateLayer<
    'a,
    crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    CompilerM<'a>,
>;

/// [`LcnfScopeM`]'s family (ScopeM actions as Lean values).
pub struct LcnfScopeFamily;
impl lean_obj::closure::MonadFamily for LcnfScopeFamily {
    type Handle<'a> = LcnfScopeM<'a>;
}

/// `UnreachableBranches.InterpM := ReaderT InterpContext StateRefT InterpState CompilerM`
/// (`Lean/Compiler/LCNF/ElimDeadBranches.lean`).
pub type ElimDeadInterpM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::elim_dead_branches::InterpContext,
    crate::lean::compiler::lcnf::elim_dead_branches::InterpState,
    CompilerM<'a>,
>;

/// `JoinPointFinder.FindM := ReaderT FindCtx StateRefT FindState CompilerM`
/// (`Lean/Compiler/LCNF/JoinPoints.lean`).
pub type JpFindM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::join_points::FindCtx,
    crate::lean::compiler::lcnf::join_points::FindState,
    CompilerM<'a>,
>;

/// `JoinPointFinder.ReplaceM := ReaderT ReplaceCtx CompilerM`, `ReplaceCtx := HashMap FVarId Name`.
pub type JpReplaceM<'a> = ReaderLayer<
    'a,
    crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::init::prelude::Name,
    >,
    CompilerM<'a>,
>;

/// `JoinPointContextExtender.ExtendM := ReaderT ExtendContext StateRefT ExtendState ScopeM`.
pub type JpExtendM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::join_points::ExtendContext,
    crate::lean::compiler::lcnf::join_points::ExtendState,
    LcnfScopeM<'a>,
>;

/// `JoinPointCommonArgs.ReduceAnalysisM := ReaderT AnalysisCtx StateRefT AnalysisState ScopeM`.
pub type JpReduceAnalysisM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::join_points::AnalysisCtx,
    crate::lean::compiler::lcnf::join_points::AnalysisState,
    LcnfScopeM<'a>,
>;

/// `LambdaLifting.LiftM := ReaderT Context (StateRefT State (ScopeT CompilerM))`
/// (`Lean/Compiler/LCNF/LambdaLifting.lean`; meta-match).
pub type LambdaLiftM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::lambda_lifting::Context,
    crate::lean::compiler::lcnf::lambda_lifting::State,
    LcnfScopeM<'a>,
>;

/// `JoinPointCommonArgs.ReduceActionM := ReaderT AnalysisState CompilerM`.
pub type JpReduceActionM<'a> =
    ReaderLayer<'a, crate::lean::compiler::lcnf::join_points::AnalysisState, CompilerM<'a>>;

/// `FloatLetIn.BaseFloatM := ReaderT BaseFloatContext CompilerM`
/// (`Lean/Compiler/LCNF/FloatLetIn.lean`).
pub type BaseFloatM<'a> =
    ReaderLayer<'a, crate::lean::compiler::lcnf::float_let_in::BaseFloatContext, CompilerM<'a>>;

/// `FloatLetIn.FloatM := StateRefT FloatState BaseFloatM`.
pub type FloatM<'a> =
    StateLayer<'a, crate::lean::compiler::lcnf::float_let_in::FloatState, BaseFloatM<'a>>;

/// `ReduceJpArity.ReduceM := ReaderT (FVarIdMap (Array Bool)) CompilerM`
/// (`Lean/Compiler/LCNF/ReduceJpArity.lean`).
pub type ReduceJpArityM<'a> = ReaderLayer<
    'a,
    crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::expr::FVarId,
        lean_obj::LArray<crate::Boxed<bool>>,
    >,
    CompilerM<'a>,
>;

/// `Lean.Meta.ElimEmptyInductive.M := StateRefT Nat MetaM` (`Lean/Meta/Tactic/Contradiction.lean`, the
/// tactic-meta track): the remaining fuel.
pub type ElimEmptyInductiveM<'a> = StateLayer<'a, lean_obj::Nat, MetaM<'a>>;

/// The unnamed `StateRefT CollectMVars.State MetaM` of `Lean.Meta.collectMVars` and
/// `collectMVarsAtDecl` (`Lean/Meta/CollectMVars.lean`; elaborator core's request, keyed
/// `StateRefT Lean.CollectMVars.State Lean.Meta.MetaM` in import-handles.txt, spec 016).
pub type CollectMVarsM<'a> = StateLayer<'a, crate::lean::util::collect_m_vars::State, MetaM<'a>>;
/// [`CollectMVarsM`]'s family.
pub struct CollectMVarsFamily;
impl lean_obj::closure::MonadFamily for CollectMVarsFamily {
    type Handle<'a> = CollectMVarsM<'a>;
}

/// The unnamed `StateRefT CollectFVars.State MetaM` of `Lean.Expr.collectFVars`
/// (`Lean/Meta/CollectFVars.lean`; elaborator core's request, spec 016).
pub type CollectFVarsM<'a> = StateLayer<'a, crate::lean::util::collect_f_vars::State, MetaM<'a>>;
/// [`CollectFVarsM`]'s family.
pub struct CollectFVarsFamily;
impl lean_obj::closure::MonadFamily for CollectFVarsFamily {
    type Handle<'a> = CollectFVarsM<'a>;
}

/// The match compiler's unnamed `StateRefT State MetaM` (`Lean/Meta/Match/Match.lean`: `process`,
/// `solveCnstrs`, `processLeaf`, …; meta-match, keyed `StateRefT Lean.Meta.Match.State Lean.Meta.MetaM`
/// in import-handles.txt, spec 016).
pub type MatchM<'a> = StateLayer<'a, crate::lean::meta::r#match::r#match::State, MetaM<'a>>;
/// [`MatchM`]'s family.
pub struct MatchFamily;
impl lean_obj::closure::MonadFamily for MatchFamily {
    type Handle<'a> = MatchM<'a>;
}

/// IndPredBelow's unnamed `StateRefT (Array NewDecl) MetaM` (`Lean/Meta/IndPredBelow.lean`:
/// `mkBelowMatcher.convertToBelow`; meta-match, spec 016).
pub type BelowDeclsM<'a> =
    StateLayer<'a, lean_obj::LArray<crate::lean::meta::ind_pred_below::NewDecl>, MetaM<'a>>;
/// [`BelowDeclsM`]'s family.
pub struct BelowDeclsFamily;
impl lean_obj::closure::MonadFamily for BelowDeclsFamily {
    type Handle<'a> = BelowDeclsM<'a>;
}

/// `WithPtrEq.M := ReaderT Context (StateRefT (Std.HashSet Expr) MetaM)`
/// (`Lean/Compiler/LCNF/WithPtrEq.lean`; meta-match): the checked inductive applications.
pub type WithPtrEqM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::with_ptr_eq::Context,
    crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    MetaM<'a>,
>;
/// [`WithPtrEqM`]'s family.
pub struct WithPtrEqFamily;
impl lean_obj::closure::MonadFamily for WithPtrEqFamily {
    type Handle<'a> = WithPtrEqM<'a>;
}

/// `Match.SimpH.M := StateRefT State MetaM` (`Lean/Meta/Match/SimpH.lean`; meta-match).
pub type SimpHM<'a> = StateLayer<'a, crate::lean::meta::r#match::simp_h::State, MetaM<'a>>;
/// `StateRefT CollectUsedDeclsState CoreM` (`Lean/Compiler/LCNF/EmitUtil.lean`'s
/// `collectUsedDecls` helpers).
pub type CollectUsedDeclsM<'a> =
    StateLayer<'a, crate::lean::compiler::lcnf::emit_util::CollectUsedDeclsState, CoreM<'a>>;

// tactic-do's unnamed LCNF stacks, keyed by their spelled state or context type in
// import-handles.txt (spec 016).

/// `ReaderT FVarIdSet CompilerM` of `CompilerM.codeBind.go` (`Lean/Compiler/LCNF/Bind.lean`).
pub type CodeBindM<'a> = ReaderLayer<
    'a,
    crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    CompilerM<'a>,
>;

/// `StateRefT (Std.HashSet FVarId) CompilerM` of `FloatLetIn.initialDecisions`' visitors
/// (`Lean/Compiler/LCNF/FloatLetIn.lean`).
pub type InitialDecisionsM<'a> = StateLayer<
    'a,
    crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    CompilerM<'a>,
>;

/// `StateRefT (Std.HashMap FVarId Decision) BaseFloatM` of FloatLetIn's `goFVar`, `goAlt` and
/// `goCases`.
pub type FloatDecisionsM<'a> = StateLayer<
    'a,
    crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::lean::compiler::lcnf::float_let_in::Decision,
    >,
    BaseFloatM<'a>,
>;

/// `StateRefT (Array (CodeDecl .pure)) SimpM` of `Simp.inlineProjInst?`'s `visit` and `visitCode`
/// (`Lean/Compiler/LCNF/Simp/InlineProj.lean`).
pub type InlineProjM<'a> =
    StateLayer<'a, lean_obj::LArray<crate::lean::compiler::lcnf::basic::CodeDecl>, LcnfSimpM<'a>>;

/// `StateRefT UsedLocalDecls CompilerM`, ElimDead's private `M`
/// (`Lean/Compiler/LCNF/ElimDead.lean`; `UsedLocalDecls := FVarIdSet`).
pub type ElimDeadM<'a> = StateLayer<
    'a,
    crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    CompilerM<'a>,
>;

/// `Lean.Compiler.LCNF.ToMonoM := StateRefT ToMonoM.State CompilerM`
/// (`Lean/Compiler/LCNF/ToMono.lean`).
pub type ToMonoM<'a> = StateLayer<'a, crate::lean::compiler::lcnf::to_mono::State, CompilerM<'a>>;

/// `Lean.Compiler.LCNF.Specialize.SpecializeM := ReaderT Context $ StateRefT State CompilerM`
/// (`Lean/Compiler/LCNF/Specialize.lean`).
pub type SpecializeM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::specialize::Context,
    crate::lean::compiler::lcnf::specialize::State,
    CompilerM<'a>,
>;

/// `Lean.Compiler.LCNF.InferType.Pure.InferTypeM := ReaderT LocalContext CompilerM`
/// (`Lean/Compiler/LCNF/InferType.lean`).
pub type LcnfInferTypeM<'a> =
    ReaderLayer<'a, crate::lean::local_context::LocalContext, CompilerM<'a>>;

/// `Lean.Compiler.LCNF.Check.Pure.CheckM := ReaderT Context $ StateRefT State InferTypeM`
/// (`Lean/Compiler/LCNF/Check.lean`).
pub type LcnfCheckM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::check::Context,
    crate::lean::compiler::lcnf::check::State,
    LcnfInferTypeM<'a>,
>;

/// `Lean.Compiler.LCNF.PullLetDecls.PullM := ReaderT Context $ StateRefT State CompilerM`
/// (`Lean/Compiler/LCNF/PullLetDecls.lean`).
pub type LcnfPullM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::pull_let_decls::Context,
    crate::lean::compiler::lcnf::pull_let_decls::State,
    CompilerM<'a>,
>;

/// `Lean.Compiler.LCNF.FindUsed.FindUsedM := ReaderT Context <| StateRefT State CompilerM`
/// (`Lean/Compiler/LCNF/ReduceArity.lean`).
pub type FindUsedM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::reduce_arity::FindUsedContext,
    crate::lean::compiler::lcnf::reduce_arity::State,
    CompilerM<'a>,
>;

/// `Lean.Compiler.LCNF.ReduceArity.ReduceM := ReaderT Context CompilerM`
/// (`Lean/Compiler/LCNF/ReduceArity.lean`).
pub type ReduceArityM<'a> =
    ReaderLayer<'a, crate::lean::compiler::lcnf::reduce_arity::ReduceArityContext, CompilerM<'a>>;

/// `Lean.Compiler.LCNF.CSE.M := StateRefT State CompilerM` (`Lean/Compiler/LCNF/CSE.lean`).
pub type CseM<'a> = StateLayer<'a, crate::lean::compiler::lcnf::cse::State, CompilerM<'a>>;

/// `Lean.Compiler.LCNF.ExtractClosed.ExtractM := StateRefT (Array (CodeDecl .pure)) CompilerM`
/// (`Lean/Compiler/LCNF/ExtractClosed.lean`).
pub type ExtractM<'a> =
    StateLayer<'a, lean_obj::LArray<crate::lean::compiler::lcnf::basic::CodeDecl>, CompilerM<'a>>;

/// `Lean.Compiler.LCNF.ExtractClosed.M := ReaderT Context $ StateRefT State CompilerM`
/// (`Lean/Compiler/LCNF/ExtractClosed.lean`).
pub type ExtractClosedM<'a> = Layer<
    'a,
    crate::lean::compiler::lcnf::extract_closed::Context,
    crate::lean::compiler::lcnf::extract_closed::State,
    CompilerM<'a>,
>;

/// `Lean.Compiler.LCNF.PullFunDecls.PullM := StateRefT (List ToPull) CompilerM`
/// (`Lean/Compiler/LCNF/PullFunDecls.lean`).
pub type PullFunDeclsM<'a> =
    StateLayer<'a, crate::List<crate::lean::compiler::lcnf::pull_fun_decls::ToPull>, CompilerM<'a>>;

/// `Lean.Elab.Frontend.FrontendM := ReaderT Context $ StateRefT State IO`
/// (`Lean/Elab/Frontend.lean`).
pub type FrontendM<'a> =
    Layer<'a, crate::lean::elab::frontend::Context, crate::lean::elab::frontend::State, Io<'a>>;
