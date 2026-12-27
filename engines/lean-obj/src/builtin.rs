//! spec 002 FR19: what builtin attributes register. A ported function carrying `#[builtin_term_elab(..)]`, `#[builtin_tactic(..)]` and
//! the like (lean-obj-macros) defines one [`BuiltinEntry`] per registration (the attribute's own, its doc string, its declaration
//! ranges), under a C symbol (`lean_abi::builtin_symbol`). A module's `init!` step has the entry's address, in place of the original's
//! matching `_regBuiltin…` init entry, so the registrations keep Lean's order, and a step without its entry doesn't link.
//!
//! An entry holds the address of what it registers, too ([`Declared`]). So nothing is looked up by its name as a process starts, and a
//! program that slean's library is linked into has what its modules register, and no more (spec 035 FR51). The code performing a
//! registration (slean-lean's `rt::builtin::run`) is reached from the steps alone.

use crate::Obj;

/// The `KeyedDeclsAttribute` table a keyed builtin attribute adds to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum BuiltinTable {
    /// `Lean.Elab.Term.termElabAttribute` (`@[builtin_term_elab]`).
    TermElab,
    /// `Lean.Elab.Tactic.tacticElabAttribute` (`@[builtin_tactic]`).
    Tactic,
    /// `Lean.Elab.Command.commandElabAttribute` (`@[builtin_command_elab]`).
    CommandElab,
    /// `Lean.Elab.Tactic.Grind.grindTacElabAttribute` (`@[builtin_grind_tactic]`).
    GrindTactic,
    /// `Lean.Elab.macroAttribute` (`@[builtin_macro]`).
    Macro,
    /// `Lean.Elab.Tactic.Grind.symSimprocElabAttribute` (`@[builtin_sym_simproc]`).
    SymSimproc,
    /// `Lean.Elab.Tactic.Grind.symDSimprocElabAttribute` (`@[builtin_sym_dsimproc]`).
    SymDSimproc,
    /// `Lean.Elab.Tactic.Grind.symDischargerElabAttribute` (`@[builtin_sym_discharger]`).
    SymDischarger,
    /// `Lean.PrettyPrinter.formatterAttribute` (a parser's `X.formatter`).
    Formatter,
    /// `Lean.PrettyPrinter.parenthesizerAttribute` (a parser's `X.parenthesizer`).
    Parenthesizer,
    /// `Lean.PrettyPrinter.categoryParenthesizerAttribute` (a syntax category's parenthesizer).
    CategoryParenthesizer,
    /// `Lean.PrettyPrinter.Delaborator.delabAttribute` (`@[builtin_delab]`).
    Delab,
    /// `Lean.Elab.Term.Quotation.precheckAttribute` (`@[builtin_quot_precheck]`).
    QuotPrecheck,
    /// `Lean.Elab.Do.doElemElabAttribute` (`@[builtin_doElem_elab]`).
    DoElem,
    /// `Lean.Elab.Do.controlInfoElemAttribute` (`@[builtin_doElem_control_info]`).
    ControlInfoElem,
    /// `Lean.Elab.Tactic.Try.tryTacticElabAttribute` (`@[builtin_try_tactic]`).
    TryTactic,
    /// `Lean.Elab.Command.inductiveElabAttr` (`@[builtin_inductive_elab]`): its values are
    /// descriptors (the declaration's constant), not closures.
    InductiveElab,
}

/// What an entry registers of a declaration.
#[derive(Clone, Copy)]
pub enum Declared {
    /// The closure of a function, as `mkConst` of it compiles: its boxed entry, of so many arguments.
    Function(unsafe extern "C" fn(), u32),
    /// A constant: its global.
    Constant(*const *mut crate::ffi::lean_object),
}

// SAFETY: a function, or the address of a global that its module's initializer writes, on the one thread that initializers run on
// (as Lean's).
unsafe impl Sync for Declared {}
// SAFETY: as `Sync`'s.
unsafe impl Send for Declared {}

/// A position of a declaration range: line, column and UTF-16 column.
pub type BuiltinPos = (u64, u64, u64);

/// What an entry registers, as data.
pub enum BuiltinData {
    /// `addBuiltin table key decl v`, `v` the declaration's value: its closure, or its constant (a descriptor table's,
    /// `InductiveElab`).
    Keyed {
        table: BuiltinTable,
        key: &'static str,
        value: Declared,
    },
    /// `addBuiltinDocString decl doc`.
    DocString { doc: &'static str },
    /// `addBuiltinDeclarationRanges decl { range, selectionRange }` (start and end of each).
    DeclRange {
        range: (BuiltinPos, BuiltinPos),
        selection: (BuiltinPos, BuiltinPos),
    },
    /// `registerBuiltinSimproc decl keys proc` (`registerBuiltinDSimproc` when `dsimproc`): the
    /// simproc's discrimination-tree keys, one string per key (`c:<name>:<arity>`, `*`, `o`,
    /// `->`, `n:<nat>`, `s:<string>`, `p:<structure>:<index>:<arity>`), and the closure of the
    /// declaration.
    SimprocDecl {
        dsimproc: bool,
        keys: &'static [&'static str],
        value: Declared,
    },
    /// `addSimprocBuiltinAttr decl post proc` (`addSEvalprocBuiltinAttr` when `seval`), `proc` the
    /// declaration's closure as `Sum.inl` (`Sum.inr` when `dsimproc`).
    SimprocAttr {
        seval: bool,
        post: bool,
        dsimproc: bool,
        value: Declared,
    },
    /// `addBVNormalizeProcBuiltinAttr decl post proc` (Lean v4.33's `bv_normalize` simprocs),
    /// `proc` the declaration's closure as `Sum.inl` (the attribute refuses a dsimproc).
    BvNormalizeProcAttr { post: bool, value: Declared },
    /// `registerBuiltinCbvSimproc decl keys proc` (keys as [`BuiltinData::SimprocDecl`]'s).
    CbvSimprocDecl {
        keys: &'static [&'static str],
        value: Declared,
    },
    /// `addCbvSimprocBuiltinAttr decl phase proc`, `phase` the `CbvSimprocPhase` (`pre` 0, `eval`
    /// 1, `post` 2).
    CbvSimprocAttr { phase: u8, value: Declared },
    /// `registerBuiltinUpwardPropagator key proc` (`registerBuiltinDownwardPropagator` when not
    /// `up`), `key` the function symbol the propagator handles (the attribute's `↑And`/`↓And`),
    /// not the propagator's own name.
    GrindPropagator {
        up: bool,
        key: &'static str,
        value: Declared,
    },
    /// `addBuiltinLeadingParser category decl p prio` (`addBuiltinTrailingParser` when not
    /// `leading`), `p` the parser constant: the declaration's.
    Parser {
        category: &'static str,
        leading: bool,
        value: Declared,
        prio: u32,
    },
    /// A registrar's call (`registrar`, the Lean function: `addBuiltinIncrementalElab decl`,
    /// `MissingDocs.addBuiltinHandler key v`, `Doc.addBuiltinRoleExpander role wrapper v`, …): its
    /// name arguments `names` and, where it takes one, the declaration's value. With a `wrap`, the value is the closure of that
    /// function with the declaration's value fixed (`SimpleHandler.toHandler D`).
    Call {
        registrar: &'static str,
        names: &'static [&'static str],
        value: Option<Declared>,
        wrap: Option<Declared>,
    },
}

/// A registration of the declaration `decl` (its Lean name, printed), run when its module initializes.
pub struct BuiltinEntry {
    pub decl: &'static str,
    pub data: BuiltinData,
}

impl Declared {
    /// spec 002 FR19: the declaration's value, shared: the function's closure, or the constant that its module's initializer has set
    /// before the module's registrations run (Lean's order).
    pub fn value(self) -> Obj {
        use crate::Value as _;
        let closure = |fixed: Vec<Obj>| self.closure_with(fixed).into_obj();
        match self {
            Declared::Function(..) => closure(Vec::new()),
            Declared::Constant(global) => {
                // SAFETY: a constant's variable, which its module's initializer set; it outlives the borrow, and the clone takes its
                // own reference.
                unsafe { crate::ffi::borrow::<Obj>(&*global).clone() }
            }
        }
    }

    /// The function's closure with its first arguments `fixed`, fewer than it has: a wrapper applied to a declaration
    /// (`SimpleHandler.toHandler D`: `pap(toHandler, [D])`).
    ///
    /// # Panics
    /// Where it's a constant.
    pub fn closure_with(self, fixed: Vec<Obj>) -> crate::closure::Closure {
        let Declared::Function(entry, arity) = self else {
            panic!("a constant isn't a function to close over")
        };
        // SAFETY: a declaration's boxed entry takes its `arity` arguments boxed, of which `fixed` (owned objects, fewer than `arity`,
        // checked by `Closure::pap`) are the first.
        unsafe { crate::closure::Closure::pap(entry as *const std::ffi::c_void, arity, fixed) }
    }
}
