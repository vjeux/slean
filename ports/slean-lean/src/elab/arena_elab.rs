//! Stage 4c bridge from `TermElabM` (`Syntax`) to `slean_meta_arena::elab::elab_term`.
//!
//! Lowers compound surface term trees (positional applications, `@` explicit applications,
//! parenthesized expressions, type ascriptions, anonymous constructors, binary/unary operators,
//! arrows, sorts, holes, numerals, string literals, and unambiguously resolved local/global
//! identifiers — expanding pure child macros along the way) into [`slean_meta_arena::elab::ElabTerm`]
//! and elaborates the entire tree in one persistent `Checker<'_, MetaCtx>` arena session via
//! [`crate::meta::arena::run_arena_elab`].
//!
//! Any unsupported syntax, coercion, postponement, macro error, or type error declines cleanly
//! with zero `MetaM` mutations so the standard `TermElabM` elaborator handles it identically.

#![forbid(unsafe_code)]

use crate::elab::binders as binders_elab;
use crate::elab::options::name_of;
use crate::elab::term::term_elab_m as tem;
use lean_obj::{LString, LeanLazy, Nat, Value as _};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameApi as _, PreresolvedView, Syntax, SyntaxView};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
use lean_types::lean::elab::info_tree::types::{
    Info, InfoApi as _, MacroExpansionInfo, MacroExpansionInfoApi as _,
};
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use slean_init::core_data::init::prelude::{
    syntax_get_arg as get_arg, syntax_get_args as get_args, syntax_get_kind as get_kind,
};
use slean_meta_arena::elab::ElabTerm;
use slean_term::{ExprId, NameId, TermsMut as _};

type TermResult<T> = core::result::Result<T, lean_types::lean::exception::Exception>;

pub(crate) mod binders;
pub(crate) mod lval;

static KIND_APP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));
static KIND_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static KIND_PAREN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "paren"]));
static KIND_TYPE_ASCRIPTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "typeAscription"]));
static KIND_HYGIENIC_LPAREN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hygienicLParen"]));
static KIND_HYGIENE_INFO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["hygieneInfo"]));
static KIND_ANONYMOUS_CTOR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "anonymousCtor"]));
static KIND_STRUCT_INST: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInst"]));
static KIND_STRUCT_INST_FIELD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstField"]));
static KIND_STRUCT_INST_LVAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstLVal"]));
static KIND_STRUCT_INST_FIELD_DEF: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstFieldDef"]));
static KIND_BINOP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "binop"]));
static KIND_BINREL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "binrel"]));
static KIND_UNOP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "unop"]));
static KIND_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static KIND_SYNTHETIC_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static KIND_PROP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "prop"]));
static KIND_TYPE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "type"]));
static KIND_SORT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "sort"]));
static KIND_EXPLICIT_UNIV: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicitUniv"]));
static KIND_DOT_IDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "dotIdent"]));
static KIND_LEVEL_PAREN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "paren"]));
static KIND_LEVEL_MAX: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "max"]));
static KIND_LEVEL_IMAX: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "imax"]));
static KIND_LEVEL_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "hole"]));
static KIND_LEVEL_ADD_LIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "addLit"]));
static OPT_MAX_UNIVERSE_OFFSET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["maxUniverseOffset"]));
static KIND_ARROW: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "arrow"]));
static KIND_NAMED_ARG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "namedArgument"]));
static KIND_ELLIPSIS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "ellipsis"]));
static KIND_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static KIND_NUM: LeanLazy<Name> = LeanLazy::new(|| name_of(&["num"]));
static KIND_STR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["str"]));
static KIND_CHAR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["char"]));
static KIND_QUOTED_NAME: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "quotedName"]));

const MAX_LOWER_DEPTH: u32 = 96;
const MAX_MACRO_STEPS: u32 = 16;
const MAX_LOWER_NODES: u32 = 4096;

std::thread_local! {
    /// Countdown skipping `try_elab_term` across nested `elab_term_aux` frames after hitting
    /// `MAX_LOWER_DEPTH` or `MAX_LOWER_NODES`, preventing `O(depth^2)` rescans on deep terms such
    /// as `deep_term_recursion.lean`.
    static DEPTH_SKIP: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Lowered universe level expression (pure; no `TermM` state mutation on lowering).
enum LoweredLevel {
    Zero,
    Succ(Box<LoweredLevel>),
    Max(Box<LoweredLevel>, Box<LoweredLevel>),
    IMax(Box<LoweredLevel>, Box<LoweredLevel>),
    Param(Name),
    Hole,
}

impl LoweredLevel {
    fn to_arena(
        &self,
        st: &mut slean_term::Local<'_>,
        intern_name: &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> NameId,
    ) -> slean_meta_arena::elab::ElabLevel {
        use slean_meta_arena::elab::ElabLevel;
        match self {
            LoweredLevel::Zero => ElabLevel::Zero,
            LoweredLevel::Succ(l) => ElabLevel::Succ(Box::new(l.to_arena(st, intern_name))),
            LoweredLevel::Max(a, b) => ElabLevel::Max(
                Box::new(a.to_arena(st, intern_name)),
                Box::new(b.to_arena(st, intern_name)),
            ),
            LoweredLevel::IMax(a, b) => ElabLevel::IMax(
                Box::new(a.to_arena(st, intern_name)),
                Box::new(b.to_arena(st, intern_name)),
            ),
            LoweredLevel::Param(n) => ElabLevel::Param(intern_name(st, n)),
            LoweredLevel::Hole => ElabLevel::Hole,
        }
    }
}

/// Intermediate lowered tree built from `Syntax` before entering `arena::PERSIST`.
enum LoweredTerm {
    FVar {
        slot: usize,
        info_idx: u32,
    },
    Const {
        name: Name,
        levels: Option<Vec<LoweredLevel>>,
        info_idx: u32,
    },
    DotIdent {
        field: Name,
        levels: Option<Vec<LoweredLevel>>,
        info_idx: u32,
    },
    App {
        f: Box<LoweredTerm>,
        args: Vec<LoweredTerm>,
        explicit: bool,
        info_idx: u32,
    },
    AppNamed {
        f: Box<LoweredTerm>,
        named_args: Vec<(Name, LoweredTerm)>,
        args: Vec<LoweredTerm>,
        explicit: bool,
        info_idx: u32,
    },
    NatLit {
        val: u64,
        info_idx: u32,
    },
    StrLit {
        val: LString,
        info_idx: u32,
    },
    CharLit {
        val: u32,
        info_idx: u32,
    },
    Sort {
        level: LoweredLevel,
        info_idx: u32,
    },
    QuotedName {
        name: Name,
        info_idx: u32,
    },
    Hole {
        info_idx: u32,
    },
    SyntheticHole {
        info_idx: u32,
    },
    Paren {
        inner: Box<LoweredTerm>,
        info_idx: u32,
    },
    TypeAscription {
        term: Box<LoweredTerm>,
        ty: Box<LoweredTerm>,
        info_idx: u32,
    },
    Prop {
        info_idx: u32,
    },
    Type0 {
        info_idx: u32,
    },
    Arrow {
        domain: Box<LoweredTerm>,
        body: Box<LoweredTerm>,
        info_idx: u32,
    },
    AnonymousCtor {
        args: Vec<LoweredTerm>,
        info_idx: u32,
    },
    BinOp {
        f: Box<LoweredTerm>,
        lhs: Box<LoweredTerm>,
        rhs: Box<LoweredTerm>,
        info_idx: u32,
    },
    BinRel {
        f: Box<LoweredTerm>,
        lhs: Box<LoweredTerm>,
        rhs: Box<LoweredTerm>,
        info_idx: u32,
    },
    UnOp {
        f: Box<LoweredTerm>,
        arg: Box<LoweredTerm>,
        info_idx: u32,
    },
    /// A variable of a binder of the term ([`binders`]), by its depth among the binders open.
    Bound {
        idx: u32,
        info_idx: u32,
    },
    /// `∀ binders*, body` or `binder → body` ([`binders`]).
    Forall {
        binders: Vec<binders::LoweredBinder>,
        body: Box<LoweredTerm>,
        info_idx: u32,
    },
    /// `fun binders* => body` ([`binders`]).
    Fun {
        binders: Vec<binders::LoweredBinder>,
        body: Box<LoweredTerm>,
        info_idx: u32,
    },
    /// `let x [: ty] := val; body` or `have x [: ty] := val; body` ([`binders`]).
    Let {
        name: Name,
        ty: Box<LoweredTerm>,
        val: Box<LoweredTerm>,
        body: Box<LoweredTerm>,
        nondep: bool,
        ref_idx: u32,
        ty_idx: u32,
        info_idx: u32,
    },
    /// Dot notation ([`lval`]): the head, its accesses, the final application's arguments.
    LVals {
        base: Box<LoweredTerm>,
        lvals: Vec<lval::LoweredLVal>,
        args: Vec<LoweredTerm>,
        /// [`ElabTerm::LVals`]'s.
        univ_checkpoint: bool,
        info_idx: u32,
    },
    StructInst {
        fields: Vec<(Name, LoweredTerm)>,
        explicit_ty: Option<Box<LoweredTerm>>,
        info_idx: u32,
    },
}

impl LoweredTerm {
    fn to_arena(
        &self,
        st: &mut slean_term::Local<'_>,
        intern_name: &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> NameId,
        fvars: &[ExprId],
    ) -> ElabTerm {
        match self {
            LoweredTerm::FVar { slot, info_idx } => ElabTerm::FVar {
                id: fvars[*slot],
                info_idx: *info_idx,
            },
            LoweredTerm::Const {
                name,
                levels,
                info_idx,
            } => ElabTerm::Const {
                name: intern_name(st, name),
                levels: levels
                    .as_ref()
                    .map(|ls| ls.iter().map(|l| l.to_arena(st, intern_name)).collect()),
                info_idx: *info_idx,
            },
            LoweredTerm::DotIdent {
                field,
                levels,
                info_idx,
            } => ElabTerm::DotIdent {
                field: intern_name(st, field),
                levels: levels
                    .as_ref()
                    .map(|ls| ls.iter().map(|l| l.to_arena(st, intern_name)).collect()),
                info_idx: *info_idx,
            },
            LoweredTerm::App {
                f,
                args,
                explicit,
                info_idx,
            } => ElabTerm::App {
                f: Box::new(f.to_arena(st, intern_name, fvars)),
                args: args
                    .iter()
                    .map(|a| a.to_arena(st, intern_name, fvars))
                    .collect(),
                explicit: *explicit,
                info_idx: *info_idx,
            },
            LoweredTerm::AppNamed {
                f,
                named_args,
                args,
                explicit,
                info_idx,
            } => ElabTerm::AppNamed {
                f: Box::new(f.to_arena(st, intern_name, fvars)),
                named_args: named_args
                    .iter()
                    .map(|(nm, a)| (intern_name(st, nm), a.to_arena(st, intern_name, fvars)))
                    .collect(),
                args: args
                    .iter()
                    .map(|a| a.to_arena(st, intern_name, fvars))
                    .collect(),
                explicit: *explicit,
                info_idx: *info_idx,
            },
            LoweredTerm::NatLit { val, info_idx } => ElabTerm::NatLit {
                val: *val,
                info_idx: *info_idx,
            },
            LoweredTerm::StrLit { val, info_idx } => ElabTerm::StrLit {
                val: st.intern_str(val.as_str()),
                info_idx: *info_idx,
            },
            LoweredTerm::CharLit { val, info_idx } => ElabTerm::CharLit {
                val: *val,
                info_idx: *info_idx,
            },
            LoweredTerm::Sort { level, info_idx } => ElabTerm::Sort {
                level: level.to_arena(st, intern_name),
                info_idx: *info_idx,
            },
            LoweredTerm::QuotedName { name, info_idx } => ElabTerm::QuotedName {
                name: intern_name(st, name),
                info_idx: *info_idx,
            },
            LoweredTerm::Hole { info_idx } => ElabTerm::Hole {
                info_idx: *info_idx,
            },
            LoweredTerm::SyntheticHole { info_idx } => ElabTerm::SyntheticHole {
                info_idx: *info_idx,
            },
            LoweredTerm::Paren { inner, info_idx } => ElabTerm::Paren {
                inner: Box::new(inner.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::TypeAscription { term, ty, info_idx } => ElabTerm::TypeAscription {
                term: Box::new(term.to_arena(st, intern_name, fvars)),
                ty: Box::new(ty.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::Prop { info_idx } => ElabTerm::Sort {
                level: slean_meta_arena::elab::ElabLevel::Zero,
                info_idx: *info_idx,
            },
            LoweredTerm::Type0 { info_idx } => ElabTerm::Sort {
                level: slean_meta_arena::elab::ElabLevel::Succ(Box::new(
                    slean_meta_arena::elab::ElabLevel::Zero,
                )),
                info_idx: *info_idx,
            },
            LoweredTerm::Arrow {
                domain,
                body,
                info_idx,
            } => ElabTerm::Arrow {
                domain: Box::new(domain.to_arena(st, intern_name, fvars)),
                body: Box::new(body.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::AnonymousCtor { args, info_idx } => ElabTerm::AnonymousCtor {
                args: args
                    .iter()
                    .map(|a| a.to_arena(st, intern_name, fvars))
                    .collect(),
                info_idx: *info_idx,
            },
            LoweredTerm::StructInst {
                fields,
                explicit_ty,
                info_idx,
            } => ElabTerm::StructInst {
                fields: fields
                    .iter()
                    .map(|(nm, v)| (intern_name(st, nm), v.to_arena(st, intern_name, fvars)))
                    .collect(),
                explicit_ty: explicit_ty
                    .as_ref()
                    .map(|t| Box::new(t.to_arena(st, intern_name, fvars))),
                info_idx: *info_idx,
            },
            LoweredTerm::BinOp {
                f,
                lhs,
                rhs,
                info_idx,
            } => ElabTerm::BinOp {
                f: Box::new(f.to_arena(st, intern_name, fvars)),
                lhs: Box::new(lhs.to_arena(st, intern_name, fvars)),
                rhs: Box::new(rhs.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::BinRel {
                f,
                lhs,
                rhs,
                info_idx,
            } => ElabTerm::BinRel {
                f: Box::new(f.to_arena(st, intern_name, fvars)),
                lhs: Box::new(lhs.to_arena(st, intern_name, fvars)),
                rhs: Box::new(rhs.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::UnOp { f, arg, info_idx } => ElabTerm::UnOp {
                f: Box::new(f.to_arena(st, intern_name, fvars)),
                arg: Box::new(arg.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::LVals {
                base,
                lvals,
                args,
                univ_checkpoint,
                info_idx,
            } => ElabTerm::LVals {
                univ_checkpoint: *univ_checkpoint,
                base: Box::new(base.to_arena(st, intern_name, fvars)),
                lvals: lvals.iter().map(|l| l.to_arena(st, intern_name)).collect(),
                args: args
                    .iter()
                    .map(|a| a.to_arena(st, intern_name, fvars))
                    .collect(),
                info_idx: *info_idx,
            },
            LoweredTerm::Bound { idx, info_idx } => ElabTerm::Bound {
                idx: *idx,
                info_idx: *info_idx,
            },
            LoweredTerm::Forall {
                binders,
                body,
                info_idx,
            } => ElabTerm::Forall {
                binders: binders
                    .iter()
                    .map(|b| b.to_arena(st, intern_name, fvars))
                    .collect(),
                body: Box::new(body.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::Fun {
                binders,
                body,
                info_idx,
            } => ElabTerm::Fun {
                binders: binders
                    .iter()
                    .map(|b| b.to_arena(st, intern_name, fvars))
                    .collect(),
                body: Box::new(body.to_arena(st, intern_name, fvars)),
                info_idx: *info_idx,
            },
            LoweredTerm::Let {
                name,
                ty,
                val,
                body,
                nondep,
                ref_idx,
                ty_idx,
                info_idx,
            } => ElabTerm::Let {
                name: intern_name(st, name),
                ty: Box::new(ty.to_arena(st, intern_name, fvars)),
                val: Box::new(val.to_arena(st, intern_name, fvars)),
                body: Box::new(body.to_arena(st, intern_name, fvars)),
                nondep: *nondep,
                ref_idx: *ref_idx,
                ty_idx: *ty_idx,
                info_idx: *info_idx,
            },
        }
    }
}

/// A metavariable's error context from a native elaboration
/// ([`slean_meta_arena::elab::ElabErrInfo`]), encoded: the caller registers it.
pub(crate) enum ArenaErr {
    /// `registerMVarErrorHoleInfo mvar stx[slot]`.
    Hole { mvar: Expr, slot: u32 },
    /// `registerMVarErrorImplicitArgInfo mvar stx[slot] app`.
    ImplicitArg { mvar: Expr, slot: u32, app: Expr },
    /// `registerMVarArgName mvar name`.
    ArgName { mvar: Expr, name: Name },
    /// `registerSyntheticMVar stx[slot] mvar (.typeClass none)`: a literal's instance left
    /// pending.
    PendingInst { mvar: Expr, slot: u32 },
    /// A binder's or a `let`'s type (`slean_meta_arena::elab::ElabErrInfo::TypeLevels`).
    TypeLevels {
        ty: Expr,
        slot: u32,
        scope: u32,
        binder: Option<Name>,
        nondep: bool,
    },
}

/// A `TermInfo` of a native elaboration ([`crate::meta::arena::ArenaElab`]): its syntax slot, its parent record
/// (`u32::MAX`: a root), its expression, its expected type, the binder of the term in scope
/// ([`crate::meta::arena::ArenaElab::lctxs`]; `slean_meta_arena::elab::NO_SCOPE`: none) and whether it is a binder's
/// own (`isBinder`).
pub(crate) struct ArenaInfo {
    pub(crate) slot: u32,
    pub(crate) parent: u32,
    pub(crate) expr: Expr,
    pub(crate) expected: Option<Expr>,
    pub(crate) scope: u32,
    pub(crate) binder: bool,
    /// `elabAppFnId`'s own node for an identifier or a head: no elaborator
    /// (`slean_meta_arena::elab::ElabInfoRecord::head`).
    pub(crate) head: bool,
    /// Part of an anonymous constructor's expansion
    /// (`slean_meta_arena::elab::ElabInfoRecord::expansion`).
    pub(crate) expansion: bool,
    /// A node Lean does not make: its children belong to its parent
    /// (`slean_meta_arena::elab::ElabInfoRecord::transparent`).
    pub(crate) transparent: bool,
}

struct LowerCtx {
    env: LeanEnvironment,
    info_enabled: bool,
    check_deprecated: bool,
    save_rec_app_syntax: bool,
    heed_elab_as_elim: bool,
    /// `m.state().pending_m_vars()` is empty at entry: forms whose Lean elaborator drains the
    /// global `syntheticMVars` queue (`binop%`/`binrel%`/`unop%` via `Op.toTree` and `let`/`have`
    /// via `withSynthesize`) decline when pending synthetic mvars exist so postponed elaborations
    /// resume at the exact same macro scope as Lean.
    synthetic_mvars_empty: bool,
    fvar_objs: Vec<Expr>,
    info_stxs: Vec<Syntax>,
    /// Each slot's `getRef` where it is elaborated (`withRef`'s `replaceRef`), and the current one.
    slot_refs: Vec<Syntax>,
    current_ref: Syntax,
    /// Each macro expansion by the slot of its `TermInfo` (whose syntax is the syntax before): the
    /// macro's declaration, the syntax after, and the binder of the term in scope there
    /// (`slean_meta_arena::elab::NO_SCOPE`: none).
    macro_slots: rustc_hash::FxHashMap<u32, (Name, Syntax, u32)>,
    /// The slots of `binop%`/`binrel%`/`unop%` trees' own nodes, which `Op.toExprCore` records
    /// with no elaborator (`mkTermInfo .anonymous ref`), inside the operator elaborator's node
    /// where `elabTerm` elaborated the tree.
    op_slots: rustc_hash::FxHashSet<u32>,
    /// The slots whose term nodes (not head nodes) Lean does not make, their children belonging
    /// to their parent: an application's `e |>.f` head, which `elabAppFn` takes apart instead of
    /// elaborating, and the identifier of `f.{u}`, which `elabExplicitUniv` elaborates as an
    /// application's head (`elabAppFnId`'s node alone, no `elabIdent`'s around it).
    transparent_slots: rustc_hash::FxHashSet<u32>,
    node_count: u32,
    /// Deferred `nextMacroScope` increments for non-macro child terms (applied once on commit so
    /// `_hyg.<N>` numbering stays faithful to `elab_term_aux` with zero per-node `Core.State` clones).
    pending_scope_bumps: u64,
    /// Count of observable hygiene events during lowering (macro expansions and fresh `_` binder
    /// names) so out-of-order named arguments or skippable `[inst]` holes decline before mutating
    /// observable `_hyg.<N>` numbering.
    hyg_events: u64,
    /// Whether an earlier argument in this term lowered a `_` hole in an explicit `@f ... _ ...`
    /// position that `elabAppArgs` may skip as an `[inst]` argument, which consumes 0 macro scopes
    /// in Lean instead of 1.
    saw_skippable_hole: bool,
    /// Whether a macro expansion or fresh binder name ran after a skippable hole (making its `_hyg`
    /// number or flushed `nextMacroScope` depend on whether the hole was actually skipped).
    hyg_after_skippable_hole: bool,
    /// The names of the term's binders in scope, outermost first ([`binders`]).
    binders: Vec<Name>,
    /// The index of each of those binders among the term's binders, in the order the native
    /// elaborator opens them (`ElabOut::locals`).
    binder_scopes: Vec<u32>,
    /// The term's binders so far.
    binders_opened: u32,
}

impl LowerCtx {
    /// Records an observable hygiene event (macro expansion or fresh `_` binder name).
    #[inline]
    pub(super) fn note_hyg_event(&mut self) {
        self.hyg_events += 1;
        if self.saw_skippable_hole {
            self.hyg_after_skippable_hole = true;
        }
    }
    /// A node's syntax slot: its `TermInfo`'s when the info tree is on, and the error context of
    /// the metavariables it creates in any case (`slean_meta_arena::elab::ElabErrInfo`).
    fn info_slot(&mut self, stx: &Syntax) -> u32 {
        let idx = self.info_stxs.len() as u32;
        self.info_stxs.push(stx.clone());
        self.slot_refs.push(crate::core::rt::imports::replace_ref(
            stx,
            &self.current_ref,
        ));
        idx
    }

    /// An operator tree node's slot ([`LowerCtx::op_slots`]).
    fn op_slot(&mut self, stx: &Syntax) -> u32 {
        let slot = self.info_slot(stx);
        self.op_slots.insert(slot);
        slot
    }

    /// The `TermInfo` slot of a macro expansion of `before` into `after` by `decl`, pushed on
    /// `outer`: `elabTermAux`'s (or `Op.toExprCore`'s) `withInfoContext' before (mkTermInfo decl)`
    /// around `withMacroExpansion before after`, which [`Lowered::commit`] nests that way.
    fn macro_expansion_info(
        &mut self,
        before: &Syntax,
        decl: Name,
        after: &Syntax,
        outer: &mut Vec<u32>,
    ) {
        let slot = self.info_slot(before);
        let scope = self
            .binder_scopes
            .last()
            .copied()
            .unwrap_or(slean_meta_arena::elab::NO_SCOPE);
        self.macro_slots.insert(slot, (decl, after.clone(), scope));
        outer.push(slot);
    }

    fn intern_fvar(&mut self, fvar: Expr) -> usize {
        let addr = fvar.as_obj().addr();
        if let Some(pos) = self
            .fvar_objs
            .iter()
            .position(|e| e.as_obj().addr() == addr)
        {
            return pos;
        }
        let slot = self.fvar_objs.len();
        self.fvar_objs.push(fvar);
        slot
    }

    fn flush_pending_scopes(&mut self, m: &mut TermM<'_>) {
        if self.pending_scope_bumps > 0 {
            if self.saw_skippable_hole {
                self.hyg_after_skippable_hole = true;
            }
            let st = m.inner().inner().with_state(|s| s.clone());
            let next = st
                .next_macro_scope()
                .add(&Nat::from_u64(self.pending_scope_bumps));
            m.inner_mut()
                .inner_mut()
                .state()
                .set(st.with_next_macro_scope(next));
            self.pending_scope_bumps = 0;
        }
    }

    #[inline]
    fn has_no_custom_term_elab(&self, kind: &Name) -> bool {
        let attr = crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get();
        let entries = crate::env::keyed_decls_attribute::get_entries(attr, self.env.clone(), kind);
        // Standard built-in syntax kinds have 0 or 1 registered elaborator; > 1 means a user
        // `@[term_elab]` override is active and must run through `elab_using_elab_fns`.
        entries.iter().nth(1).is_none()
    }
}

#[inline]
fn arg_at(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

/// Checks if `kind` can be the root of a compound native-arena elaboration tree.
#[inline]
fn is_eligible_root_kind(kind: &Name) -> bool {
    kind == KIND_APP.get()
        || lval::is_proj(kind)
        || lval::is_pipe_proj(kind)
        || kind == KIND_BINOP.get()
        || kind == KIND_BINREL.get()
        || kind == KIND_UNOP.get()
        || kind == KIND_ANONYMOUS_CTOR.get()
        || kind == KIND_STRUCT_INST.get()
        || kind == KIND_TYPE_ASCRIPTION.get()
        || kind == KIND_EXPLICIT.get()
        || kind == KIND_EXPLICIT_UNIV.get()
        || kind == KIND_DOT_IDENT.get()
        || kind == KIND_PAREN.get()
        || kind == KIND_ARROW.get()
        || kind == KIND_SORT.get()
        || kind == KIND_TYPE.get()
        || binders::is_fun(kind)
        || binders::is_forall(kind)
        || binders::is_let(kind)
}

/// Attempts Stage 4c end-to-end native-arena elaboration for compound term trees.
///
/// Returns `Ok(Some(expr))` on a complete arena hit, or `Ok(None)` without mutating `MetaM` when
/// the term falls outside the native subset so `elab_using_elab_fns` runs identically.
pub(crate) fn try_elab_term(
    m: &mut TermM<'_>,
    stx: &Syntax,
    kind: &Name,
    expected_type_q: &LOption<Expr>,
) -> TermResult<Option<Expr>> {
    if !is_eligible_root_kind(kind) {
        return Ok(None);
    }
    let Some(lowered) = lower_term(m, stx, kind, 4)? else {
        return Ok(None);
    };
    // Lean's `universeConstraintsCheckpoint` runs `processPostponed` at the end of each
    // application (and pipeline, `∀`, dependent arrow) it elaborates, over every universe
    // constraint postponed so far: one postponed before the term (an auto-bound binder's
    // `?u+1 =?= max (?v+1) ?w`) may be solved inside it, before its later arguments are unified
    // (`eposts : (ε → Pred) × EPosts`'s universe `max (max u ?v) ?w`, Std/WP/Monad/Lemmas.lean),
    // or at its end. The native elaborator sees only its own postponed constraints.
    if lowered.term.has_univ_checkpoint() && lean_postponed(m) > 0 {
        restore_macro_scope(m, lowered.saved_macro_scope);
        return Ok(None);
    }
    // Avoid entering `Dec::collect` for small expressions referencing `let`-bound local variables
    // (deep `do`-block let-chains would walk every transitively referenced `let` value).
    if lowered.ctx.node_count < 12 && lowered.names_let_fvar(m)? {
        restore_macro_scope(m, lowered.saved_macro_scope);
        return Ok(None);
    }
    let arena_res = crate::meta::arena::run_arena_elab(
        m.inner_mut(),
        expected_type_q.get(),
        lowered.fvar_objs(),
        lowered.info_enabled(),
        lowered.binders(),
        lowered.aux_full_names(),
        |st, intern_name, fvars| lowered.build(st, intern_name, fvars),
    )?;
    let Some(arena) = arena_res else {
        restore_macro_scope(m, lowered.saved_macro_scope);
        return Ok(None);
    };
    let expr = arena.expr;
    // The native elaborator ran each subterm's `universeConstraintsCheckpoint` where Lean's
    // elaborator runs it (`slean_meta_arena::elab::univ_checkpoint`); the constraints still stuck
    // are Meta's postponed ones now.
    lowered.commit(
        m,
        arena.infos,
        arena.errs,
        arena.skipped_hole_scopes,
        &arena.lctxs,
    )?;
    Ok(Some(expr))
}

/// The number of universe constraints postponed in `Meta.State` (`getNumPostponed`).
fn lean_postponed(m: &TermM<'_>) -> usize {
    use lean_types::lean::meta::basic::StateApi as _;
    m.inner()
        .with_state(|s| slean_rt::containers::PersistentArrayExt::size(s.postponed()))
}

impl LoweredTerm {
    /// Whether Lean runs `universeConstraintsCheckpoint` in the term (`elabApp`, `elabPipeProj`,
    /// `elabForall`, `elabDepArrow` or `let`, its own or a subterm's).
    fn has_univ_checkpoint(&self) -> bool {
        match self {
            Self::App { f, args, .. } => !args.is_empty() || f.has_univ_checkpoint(),
            Self::LVals {
                base,
                args,
                univ_checkpoint,
                ..
            } => {
                *univ_checkpoint
                    || base.has_univ_checkpoint()
                    || args.iter().any(Self::has_univ_checkpoint)
            }
            Self::AppNamed { .. } | Self::Forall { .. } | Self::Let { .. } => true,
            Self::Paren { inner, .. } => inner.has_univ_checkpoint(),
            Self::TypeAscription { term, ty, .. } => {
                term.has_univ_checkpoint() || ty.has_univ_checkpoint()
            }
            Self::Arrow { domain, body, .. } => {
                domain.has_univ_checkpoint() || body.has_univ_checkpoint()
            }
            Self::AnonymousCtor { args, .. } => args.iter().any(Self::has_univ_checkpoint),
            Self::BinOp { f, lhs, rhs, .. } | Self::BinRel { f, lhs, rhs, .. } => {
                f.has_univ_checkpoint() || lhs.has_univ_checkpoint() || rhs.has_univ_checkpoint()
            }
            Self::UnOp { f, arg, .. } => f.has_univ_checkpoint() || arg.has_univ_checkpoint(),
            Self::Fun { binders, body, .. } => {
                body.has_univ_checkpoint() || binders.iter().any(|b| b.ty().has_univ_checkpoint())
            }
            Self::StructInst {
                fields,
                explicit_ty,
                ..
            } => {
                fields.iter().any(|(_, t)| t.has_univ_checkpoint())
                    || explicit_ty
                        .as_deref()
                        .is_some_and(Self::has_univ_checkpoint)
            }
            Self::FVar { .. }
            | Self::Const { .. }
            | Self::DotIdent { .. }
            | Self::NatLit { .. }
            | Self::StrLit { .. }
            | Self::CharLit { .. }
            | Self::Sort { .. }
            | Self::QuotedName { .. }
            | Self::Hole { .. }
            | Self::SyntheticHole { .. }
            | Self::Prop { .. }
            | Self::Type0 { .. }
            | Self::Bound { .. } => false,
        }
    }
}

/// A surface term lowered for native elaboration ([`lower_term`]), with what committing its
/// elaboration writes into `TermElabM` ([`Lowered::commit`]).
pub(crate) struct Lowered {
    term: LoweredTerm,
    ctx: LowerCtx,
    saved_macro_scope: Nat,
    aux_full_names: Vec<Name>,
}

impl Lowered {
    /// The free variables the term names, in slot order (decoded with the question).
    pub(crate) fn fvar_objs(&self) -> &[Expr] {
        &self.ctx.fvar_objs
    }

    /// Whether the term names a `let`-bound local variable.
    fn names_let_fvar(&self, m: &mut TermM<'_>) -> TermResult<bool> {
        for fv in &self.ctx.fvar_objs {
            if let ExprView::Fvar { fvar_id } = fv.view() {
                let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                    m.inner_mut(),
                    fvar_id.clone(),
                )?;
                if crate::data::vocab::local_context::is_let(&decl, true) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether the elaboration records `TermInfo`s.
    pub(crate) fn info_enabled(&self) -> bool {
        self.ctx.info_enabled
    }

    /// The term's binders ([`binders`]), which the native elaborator opens in this order.
    pub(crate) fn binders(&self) -> u32 {
        self.ctx.binders_opened
    }

    /// The full names of the auxiliary declarations in scope, for the dot-notation lookups'
    /// local recursive calls ([`lval::aux_decl_full_names`]).
    pub(crate) fn aux_full_names(&self) -> Vec<Name> {
        self.aux_full_names.clone()
    }

    /// The term as the native elaborator's, its variables `fvars` (decoded `fvar_objs`).
    pub(crate) fn build(
        &self,
        st: &mut slean_term::Local<'_>,
        intern_name: &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> NameId,
        fvars: &[ExprId],
    ) -> ElabTerm {
        self.term.to_arena(st, intern_name, fvars)
    }

    /// Commits a native elaboration of the term: the macro scopes its children took (but the
    /// `skipped_hole_scopes` holes taken as instance arguments, which Lean does not elaborate),
    /// the macro expansions' infos and the `TermInfo` trees `encoded_infos`, each with the local
    /// context of the binder of the term in scope (`lctxs`, the elaborator's order) or the
    /// question's, then the metavariables' error contexts `errs` in the order Lean registers them
    /// (one assigned since is never reported: its encoding is no longer a metavariable).
    pub(crate) fn commit(
        self,
        m: &mut TermM<'_>,
        encoded_infos: Vec<ArenaInfo>,
        errs: Vec<ArenaErr>,
        skipped_hole_scopes: u32,
        lctxs: &[lean_types::lean::local_context::LocalContext],
    ) -> TermResult<()> {
        let lctx = self.ctx;
        let effective_bumps = lctx
            .pending_scope_bumps
            .saturating_sub(u64::from(skipped_hole_scopes));
        if effective_bumps > 0 {
            let st = m.inner().inner().with_state(|s| s.clone());
            let next = st.next_macro_scope().add(&Nat::from_u64(effective_bumps));
            m.inner_mut()
                .inner_mut()
                .state()
                .set(st.with_next_macro_scope(next));
        }

        if lctx.info_enabled {
            let local_ctx = m.inner().ctx().lctx().clone();
            let scope_lctx = |scope: u32| lctxs.get(scope as usize).cloned();
            use lean_types::init::core::SumView;
            use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeApi as _};
            let n = encoded_infos.len();
            let mut children: Vec<Vec<InfoTree>> = (0..n).map(|_| Vec::new()).collect();
            let mut roots: Vec<InfoTree> = Vec::new();
            let attr =
                crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get();
            let completions = !crate::elab::info_tree::batch::elide_lsp_only_leaves();
            let completion_id = |stx: &Syntax, scope: u32, expected: &Option<Expr>| {
                use lean_types::lean::elab::info_tree::types::{
                    CompletionInfo, CompletionInfoApi as _,
                };
                let id = slean_init::core_data::init::prelude::syntax_get_id(stx);
                let expected = match expected {
                    Some(t) => LOption::some(t.clone()),
                    None => LOption::none(),
                };
                InfoTree::node(
                    Info::of_completion_info(CompletionInfo::id(
                        stx.clone(),
                        id,
                        false,
                        scope_lctx(scope).unwrap_or_else(|| local_ctx.clone()),
                        expected,
                    )),
                    ::lean_obj::retype(crate::data::data::persistent_array::empty()),
                )
            };
            // The operator trees' own nodes: `Op.toExprCore`'s, for an operator or for a macro of
            // the tree, with no expected type (`withTermInfoContext' .anonymous ref`).
            let mut tree_nodes = vec![false; n];
            // The operators resolved since the last leaf, by the record of the leaf after them:
            // `Op.toTree` keeps the trees recorded so far with each leaf (`getResetInfoTrees`),
            // the operators' `CompletionInfo.id`s (`resolveId?`) among them.
            let mut op_heads: Vec<usize> = Vec::new();
            let mut leaf_op_heads = rustc_hash::FxHashMap::<usize, Vec<usize>>::default();
            for (i, info) in encoded_infos.iter().enumerate() {
                tree_nodes[i] = lctx.op_slots.contains(&info.slot)
                    || lctx.macro_slots.contains_key(&info.slot)
                        && tree_nodes[..i].get(info.parent as usize) == Some(&true);
                if info.head && info.transparent {
                    op_heads.extend(completions.then_some(i));
                } else if !op_heads.is_empty() && !tree_nodes[i] {
                    leaf_op_heads.insert(i, std::mem::take(&mut op_heads));
                }
            }
            for i in (0..n).rev() {
                let info = &encoded_infos[i];
                let (info_idx, parent) = (info.slot, info.parent);
                let mut my_children = std::mem::take(&mut children[i]);
                let op_completions = leaf_op_heads.remove(&i).into_iter().flatten().rev();
                let op_completions = op_completions.filter_map(|h| {
                    let stx = lctx.info_stxs.get(encoded_infos[h].slot as usize)?;
                    Some(completion_id(stx, encoded_infos[h].scope, &None))
                });
                if info.transparent || (!info.head && lctx.transparent_slots.contains(&info_idx)) {
                    // Its children, in their order, in its place among its parent's.
                    let siblings = if parent != u32::MAX && (parent as usize) < i {
                        &mut children[parent as usize]
                    } else {
                        &mut roots
                    };
                    siblings.extend(my_children);
                    siblings.extend(op_completions);
                    continue;
                }
                my_children.reverse();
                // An anonymous constructor's expansion ([`anonymous_ctor_expansion`]): the node's
                // syntax is what `elabAnonymousCtor` makes (`Ctor args`; `Ctor` for the head).
                let expansion = if info.expansion {
                    lctx.info_stxs
                        .get(info_idx as usize)
                        .and_then(|stx| anonymous_ctor_expansion(stx, &info.expr))
                } else {
                    None
                };
                let elab_stx = match &expansion {
                    Some((ident, _)) if info.head => Some(ident.clone()),
                    Some((_, app)) => Some(app.clone()),
                    None => lctx.info_stxs.get(info_idx as usize).cloned(),
                };
                let head_ident = elab_stx
                    .as_ref()
                    .filter(|stx| info.head && matches!(stx.view(), SyntaxView::Ident { .. }));
                // A head identifier's node (`elabAppFnId`'s `addTermInfo fIdent`) has
                // `resolveName'`'s syntax: the identifier's first component
                // (`Syntax.identComponents`), its macro scopes erased.
                let node_stx = match head_ident {
                    Some(stx) => crate::data::vocab::syntax::ident_components(
                        stx.clone(),
                        &LOption::some(Nat::small(0)),
                    )
                    .iter()
                    .next()
                    .cloned(),
                    None => elab_stx.clone(),
                };
                let tree_opt = if let Some(sub_stx) = node_stx.as_ref() {
                    let et_opt = match &info.expected {
                        Some(t) if !tree_nodes[i] => LOption::some(t.clone()),
                        _ => LOption::none(),
                    };
                    // Match `elabUsingElabFnsAux` -> `withTermInfoContext'` (`TermElabM.lean`):
                    // non-binder nodes record the syntax kind's registered term elaborator name
                    // (so `Info.docString?` finds e.g. `Lean.Elab.Term.elabDepArrow`'s docstring
                    // on hover in `tests/server_interactive/4078.lean`), and `isDisplayableTerm`
                    // is `false` (matching `withTermInfoContext'` / `addTermInfo`).
                    // An identifier's or a head's own node (`elabAppFnId`'s `addTermInfo`) has
                    // none either.
                    let macro_slot = lctx.macro_slots.get(&info_idx);
                    let elaborator =
                        if info.binder || info.head || lctx.op_slots.contains(&info_idx) {
                            Name::anonymous()
                        } else if let Some((decl, _, _)) = macro_slot {
                            // A macro expansion's: `mkTermInfo decl`.
                            decl.clone()
                        } else {
                            let kind = get_kind(sub_stx.clone());
                            use lean_types::lean::keyed_decls_attribute::{
                                AttributeEntryApi as _, OLeanEntryApi as _,
                            };
                            let entries = crate::env::keyed_decls_attribute::get_entries(
                                attr,
                                lctx.env.clone(),
                                &kind,
                            );
                            match entries.iter().next() {
                                Some(entry) => entry.to_o_lean_entry().decl_name().clone(),
                                None => Name::anonymous(),
                            }
                        };
                    let lctx_opt = match scope_lctx(info.scope) {
                        Some(l) => LOption::some(l),
                        None => LOption::none(),
                    };
                    // `addLocalVarInfo` (`isBinder`), or `elabTermAux`'s `TermInfo`.
                    let sum = tem::mk_term_info(
                        m,
                        elaborator,
                        sub_stx.clone(),
                        info.expr.clone(),
                        et_opt,
                        lctx_opt,
                        info.binder,
                        false,
                    )?;
                    let mut pa = crate::data::data::persistent_array::empty();
                    for ch in my_children {
                        pa = crate::data::data::persistent_array::push(pa, ch.into_obj());
                    }
                    if let Some((_, after, scope)) = macro_slot {
                        // `withMacroExpansion before after`: the expansion's node holds what the
                        // syntax after elaborated to.
                        let expansion = InfoTree::node(
                            Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                                scope_lctx(*scope).unwrap_or_else(|| local_ctx.clone()),
                                sub_stx.clone(),
                                after.clone(),
                            )),
                            ::lean_obj::retype(pa),
                        );
                        pa = crate::data::data::persistent_array::push(
                            crate::data::data::persistent_array::empty(),
                            expansion.into_obj(),
                        );
                    }
                    let pa = ::lean_obj::retype(pa);
                    let tree = match sum.view() {
                        SumView::Inl { val } => InfoTree::node(val.clone(), pa),
                        SumView::Inr { val } => InfoTree::hole(val.clone()),
                        _ => unreachable!(),
                    };
                    Some(match (&expansion, lctx.info_stxs.get(info_idx as usize)) {
                        // `withMacroExpansion ⟨…⟩ (Ctor args)` around the application's node.
                        (Some((_, app)), Some(before)) if !info.head => InfoTree::node(
                            Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                                scope_lctx(info.scope).unwrap_or_else(|| local_ctx.clone()),
                                before.clone(),
                                app.clone(),
                            )),
                            ::lean_obj::retype(crate::data::data::persistent_array::push(
                                crate::data::data::persistent_array::empty(),
                                tree.into_obj(),
                            )),
                        ),
                        _ => tree,
                    })
                } else {
                    None
                };
                // `resolveName`'s `CompletionInfo.id` (of the identifier as elaborated) before an
                // identifier's own node, where the info tree keeps LSP-only leaves.
                let completion = head_ident
                    .filter(|_| completions)
                    .map(|stx| completion_id(stx, info.scope, &info.expected));
                if let Some(tree) = tree_opt {
                    let siblings = if parent != u32::MAX && (parent as usize) < i {
                        &mut children[parent as usize]
                    } else {
                        &mut roots
                    };
                    // Built back to front: the completion leaves, pushed after, come first.
                    siblings.push(tree);
                    siblings.extend(completion);
                    siblings.extend(op_completions);
                }
            }
            for root in roots.into_iter().rev() {
                crate::elab::info_tree::main::push_info_tree(m, root);
            }
        }

        // The metavariables' error contexts, in the order Lean registers them (one assigned since is
        // never reported: its encoding is no longer a metavariable).
        for err in errs {
            let mvar = match &err {
                ArenaErr::Hole { mvar, .. }
                | ArenaErr::ImplicitArg { mvar, .. }
                | ArenaErr::ArgName { mvar, .. }
                | ArenaErr::PendingInst { mvar, .. } => mvar,
                ArenaErr::TypeLevels {
                    ty,
                    slot,
                    scope,
                    binder,
                    nondep,
                } => {
                    let r = lctx.info_stxs[*slot as usize].clone();
                    let local_ctx = match lctxs.get(*scope as usize) {
                        Some(l) => l.clone(),
                        None => m.inner().ctx().lctx().clone(),
                    };
                    let (ty, nondep) = (ty.clone(), *nondep);
                    match binder {
                        Some(id) => {
                            binders_elab::register_binder_type_infos(m, ty, id, r, local_ctx)?
                        }
                        None => binders_elab::register_let_type_infos(m, ty, r, nondep, local_ctx)?,
                    }
                    continue;
                }
            };
            let ExprView::Mvar { mvar_id } = mvar.view() else {
                continue;
            };
            let mvar_id = mvar_id.clone();
            match err {
                ArenaErr::Hole { slot, .. } => {
                    let stx = lctx.info_stxs[slot as usize].clone();
                    tem::register_mvar_error_hole_info(m, mvar_id, stx)?;
                }
                ArenaErr::ImplicitArg { slot, app, .. } => {
                    // A numeral's names its own syntax (`elabNumLit`'s `stx`); an application's,
                    // the current reference (`getRef`).
                    let own = &lctx.info_stxs[slot as usize];
                    let stx = if get_kind(own.clone()) == *KIND_NUM.get() {
                        own.clone()
                    } else {
                        lctx.slot_refs[slot as usize].clone()
                    };
                    tem::register_mvar_error_implicit_arg_info(m, mvar_id, stx, app)?;
                }
                ArenaErr::ArgName { name, .. } => tem::register_mvar_arg_name(m, mvar_id, name)?,
                ArenaErr::PendingInst { slot, .. } => {
                    use lean_types::lean::elab::term::term_elab_m::{
                        SyntheticMVarKind, SyntheticMVarKindApi as _,
                    };
                    let stx = lctx.slot_refs[slot as usize].clone();
                    tem::register_synthetic_mvar(
                        m,
                        stx,
                        mvar_id,
                        SyntheticMVarKind::type_class(LOption::none()),
                    )?;
                }
                // Registered above.
                ArenaErr::TypeLevels { .. } => {}
            }
        }

        Ok(())
    }
}

/// The core state's next macro scope.
pub(crate) fn next_macro_scope(m: &TermM<'_>) -> Nat {
    m.inner()
        .inner()
        .with_state(|s| s.next_macro_scope().clone())
}

/// Sets the core state's next macro scope back to `scope`.
pub(crate) fn restore_macro_scope(m: &mut TermM<'_>, scope: Nat) {
    let st = m.inner().inner().with_state(|s| s.clone());
    m.inner_mut()
        .inner_mut()
        .state()
        .set(st.with_next_macro_scope(scope));
}

/// `stx` (of root `kind`) lowered for native elaboration when the native subset covers it and
/// its tree has at least `min_nodes` nodes (below which a question of its own costs more than
/// Meta's elaboration). `None`: nothing changed.
pub(crate) fn lower_term(
    m: &mut TermM<'_>,
    stx: &Syntax,
    kind: &Name,
    min_nodes: u32,
) -> TermResult<Option<Lowered>> {
    let skipped = DEPTH_SKIP.with(|c| {
        let v = c.get();
        if v > 0 {
            c.set(v - 1);
            true
        } else {
            false
        }
    });
    if skipped {
        return Ok(None);
    }
    if m.ctx().in_pattern() || !crate::meta::arena::arena_elab_ready(m.inner()) {
        return Ok(None);
    }

    let (env, saved_macro_scope) = m
        .inner()
        .inner()
        .with_state(|s| (s.env().clone(), s.next_macro_scope().clone()));
    let info_enabled = {
        use crate::elab::info_tree::main::InfoTreeM as _;
        m.get_info_state().enabled()
    };
    let synthetic_mvars_empty = {
        use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
        m.with_state(|s| s.pending_m_vars().iter().next().is_none())
    };
    let mut lctx = LowerCtx {
        env,
        info_enabled,
        check_deprecated: m.ctx().check_deprecated(),
        save_rec_app_syntax: m.ctx().save_rec_app_syntax(),
        heed_elab_as_elim: m.ctx().heed_elab_as_elim(),
        synthetic_mvars_empty,
        fvar_objs: Vec::new(),
        info_stxs: Vec::new(),
        slot_refs: Vec::new(),
        current_ref: m.inner().inner().ctx().r#ref().clone(),
        macro_slots: Default::default(),
        op_slots: Default::default(),
        transparent_slots: Default::default(),
        node_count: 0,
        pending_scope_bumps: 0,
        hyg_events: 0,
        saw_skippable_hole: false,
        hyg_after_skippable_hole: false,
        binders: Vec::new(),
        binder_scopes: Vec::new(),
        binders_opened: 0,
    };

    let Some(lowered) = lower_syntax(m, &mut lctx, stx, Some(kind), 0, false)? else {
        restore_macro_scope(m, saved_macro_scope);
        return Ok(None);
    };
    if lctx.hyg_after_skippable_hole || lctx.node_count < min_nodes {
        restore_macro_scope(m, saved_macro_scope);
        return Ok(None);
    }
    Ok(Some(Lowered {
        term: lowered,
        ctx: lctx,
        saved_macro_scope,
        aux_full_names: lval::aux_decl_full_names(m),
    }))
}

fn lower_syntax(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    pre_kind: Option<&Name>,
    depth: u32,
    bump_scope: bool,
) -> TermResult<Option<LoweredTerm>> {
    if depth >= MAX_LOWER_DEPTH || ctx.node_count >= MAX_LOWER_NODES {
        DEPTH_SKIP.with(|c| c.set(MAX_LOWER_DEPTH));
        return Ok(None);
    }
    if matches!(stx.view(), SyntaxView::Missing) {
        return Ok(None);
    }
    // `elabTerm`'s `withRef stx`, back on success (a decline drops the whole lowering).
    let inner_ref = crate::core::rt::imports::replace_ref(stx, &ctx.current_ref);
    let outer_ref = std::mem::replace(&mut ctx.current_ref, inner_ref);

    // Expand pure macros on child nodes (`bump_scope == true` corresponds to a recursive
    // `elab_term_aux` call; `false` is root / `App` head `ident` / nested `binop%` inside `toTree`).
    let mut cur_stx = stx.clone();
    let mut cur_kind = match pre_kind {
        Some(k) => k.clone(),
        None => get_kind(cur_stx.clone()),
    };
    let mut macro_outer_slots: Vec<u32> = Vec::new();
    let mut consumed_final_scope = false;
    if depth > 0 {
        for _ in 0..MAX_MACRO_STEPS {
            if ctx.check_deprecated
                && crate::elab::deprecated_syntax::deprecation_entry(ctx.env.clone(), &cur_kind)
                    .is_some()
            {
                return Ok(None);
            }
            let entries = crate::env::keyed_decls_attribute::get_entries(
                crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
                ctx.env.clone(),
                &cur_kind,
            );
            if entries.is_nil() {
                break;
            }
            ctx.flush_pending_scopes(m);
            let expanded = lean_obj::except::try_catch(
                m,
                |m| {
                    // `elabTerm stx`'s `withRef stx`: the expansion's synthesized syntax takes its
                    // position from the syntax expanded (not from the root's).
                    let env = ctx.env.clone();
                    tem::with_ref(m, &cur_stx, |m| {
                        tem::with_fresh_macro_scope_r(m, |m| {
                            crate::elab::util::expand_macro_r(m, env, &cur_stx, &cur_kind)
                        })
                    })
                    .map(Some)
                },
                // Non-runtime macro exception -> decline lowering so `elab_term_aux` reports it.
                |_, _ex| Ok(None),
            )?;
            match expanded {
                Some(Some((decl, next_stx))) => {
                    ctx.note_hyg_event();
                    // `elab_term_aux` expands `cur_stx` in one scope, then recurses on `next_stx`
                    // in a fresh scope (`consumed_final_scope` stays false for `next_stx`).
                    consumed_final_scope = false;
                    if ctx.info_enabled {
                        ctx.macro_expansion_info(&cur_stx, decl, &next_stx, &mut macro_outer_slots);
                    }
                    cur_stx = next_stx;
                    if matches!(cur_stx.view(), SyntaxView::Missing) {
                        return Ok(None);
                    }
                    cur_kind = get_kind(cur_stx.clone());
                }
                Some(None) => {
                    // Macro returned `unsupportedSyntax`: `with_fresh_macro_scope_r` already
                    // consumed this final node's single macro scope.
                    consumed_final_scope = true;
                    break;
                }
                None => return Ok(None),
            }
        }
    }
    if bump_scope && !consumed_final_scope {
        ctx.pending_scope_bumps += 1;
    }

    if !ctx.has_no_custom_term_elab(&cur_kind) {
        return Ok(None);
    }
    // `f.{u}` elaborated as a term of its own (the root, or a child `elabTerm` elaborates) has
    // `elabTermAux`'s `TermInfo` around its identifier's.
    let elab_term_node = depth == 0 || bump_scope;
    if elab_term_node {
        explicit_univ_term_info(ctx, &cur_stx, &cur_kind, &mut macro_outer_slots);
    }
    // An operator tree `elabTerm` elaborates: the operator elaborator's node (`Op.elabBinOp`)
    // around the tree's own (`Op.toExprCore`).
    let op_node = (elab_term_node && ctx.info_enabled && is_op_kind(&cur_kind))
        .then(|| ctx.info_slot(&cur_stx));

    let Some(mut term) = lower_syntax_expanded(m, ctx, cur_stx, cur_kind, depth)? else {
        return Ok(None);
    };
    if let Some(slot) = op_node {
        term = LoweredTerm::Paren {
            inner: Box::new(term),
            info_idx: slot,
        };
    }
    for slot in macro_outer_slots.into_iter().rev() {
        term = LoweredTerm::Paren {
            inner: Box::new(term),
            info_idx: slot,
        };
    }
    ctx.current_ref = outer_ref;
    Ok(Some(term))
}

/// Lowers an operand inside `binop%` / `binrel%` / `unop%`, matching Lean's `Op.toTree`:
/// expands operand macros in the current macro scope (`expand_macro_r`, no `withFreshMacroScope`),
/// stays scope-neutral for nested operator nodes (`binop%`/`binrel%`/`unop%`), and charges one
/// `elabTerm` macro scope bump only at a real leaf.
fn lower_op_operand(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    if depth >= MAX_LOWER_DEPTH || ctx.node_count >= MAX_LOWER_NODES {
        DEPTH_SKIP.with(|c| c.set(MAX_LOWER_DEPTH));
        return Ok(None);
    }
    let mut cur_stx = stx.clone();
    let mut cur_kind = get_kind(cur_stx.clone());
    let mut macro_outer_slots: Vec<u32> = Vec::new();
    let mut is_leaf = false;
    for _ in 0..MAX_MACRO_STEPS {
        // `Op.toTree.go`'s own cases: `binop%` and `unop%` (`binrel%` is none of them, so a
        // relation inside a tree is a leaf, `elabTerm`'s macro scope and all).
        if cur_kind == *KIND_BINOP.get() || cur_kind == *KIND_UNOP.get() {
            break;
        }
        // Match Lean's `Op.toTree.go` (`extra.rs:908`): unwrap `(e)` directly when it has no `·`,
        // avoiding `expandParen`'s macro call and its extra macro scope; when it has `·`, go
        // straight to `processLeaf` (`elabTerm`) without expanding in `toTree.go` first.
        if cur_kind == *KIND_PAREN.get() {
            let lparen = arg_at(&cur_stx, 0);
            if get_kind(lparen.clone()) == *KIND_HYGIENIC_LPAREN.get() {
                let h = arg_at(&lparen, 1);
                if get_kind(h.clone()) == *KIND_HYGIENE_INFO.get() {
                    let e = arg_at(&cur_stx, 1);
                    let info = slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(
                        &lean_types::init::prelude::TSyntax::from_obj(h.into_obj()),
                    );
                    if !crate::elab::builtin_notation::has_cdot_entry(
                        e.clone(),
                        &LOption::some(info),
                    ) {
                        // `toTree.go` unwraps the parentheses with no info of their own.
                        cur_stx = e;
                        if matches!(cur_stx.view(), SyntaxView::Missing) {
                            return Ok(None);
                        }
                        cur_kind = get_kind(cur_stx.clone());
                        continue;
                    }
                    is_leaf = true;
                    break;
                }
            }
        }
        if ctx.check_deprecated
            && crate::elab::deprecated_syntax::deprecation_entry(ctx.env.clone(), &cur_kind)
                .is_some()
        {
            return Ok(None);
        }
        let entries = crate::env::keyed_decls_attribute::get_entries(
            crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
            ctx.env.clone(),
            &cur_kind,
        );
        if entries.is_nil() {
            is_leaf = true;
            break;
        }
        ctx.flush_pending_scopes(m);
        let expanded = lean_obj::except::try_catch(
            m,
            |m| {
                // `Op.toTree.go`'s `withRef s`.
                let env = ctx.env.clone();
                tem::with_ref(m, &cur_stx, |m| {
                    crate::elab::util::expand_macro_r(m, env, &cur_stx, &cur_kind)
                })
                .map(Some)
            },
            // Non-runtime macro exception -> decline lowering so `elab_term_aux` reports it.
            |_, _ex| Ok(None),
        )?;
        match expanded {
            Some(Some((decl, next_stx))) => {
                ctx.note_hyg_event();
                if ctx.info_enabled {
                    ctx.macro_expansion_info(&cur_stx, decl, &next_stx, &mut macro_outer_slots);
                }
                cur_stx = next_stx;
                if matches!(cur_stx.view(), SyntaxView::Missing) {
                    return Ok(None);
                }
                cur_kind = get_kind(cur_stx.clone());
            }
            Some(None) => {
                is_leaf = true;
                break;
            }
            None => return Ok(None),
        }
    }
    let Some(mut term) = (if is_leaf {
        // Real leaf (`processLeaf` -> `elabTerm`): run `lower_syntax` so `elab_term_aux`'s own
        // `withFreshMacroScope` + `expandMacroImpl?` (e.g. `typeAscription` or `hasCDot` paren)
        // consume the exact same macro scopes as Lean.
        lower_syntax(m, ctx, &cur_stx, Some(&cur_kind), depth, true)?
    } else {
        if !ctx.has_no_custom_term_elab(&cur_kind) {
            return Ok(None);
        }
        lower_syntax_expanded(m, ctx, cur_stx, cur_kind, depth)?
    }) else {
        return Ok(None);
    };
    for slot in macro_outer_slots.into_iter().rev() {
        term = LoweredTerm::Paren {
            inner: Box::new(term),
            info_idx: slot,
        };
    }
    Ok(Some(term))
}

/// spec 027 FR34: the `TermInfo` `elabTermAux` gives `f.{u}` when it is elaborated as a term of
/// its own (not as an application's head, which `elabAppFn` elaborates without `elabTerm`), around
/// the constant's own at the identifier: an outer slot, as a macro expansion's.
fn explicit_univ_term_info(
    ctx: &mut LowerCtx,
    stx: &Syntax,
    kind: &Name,
    outer_slots: &mut Vec<u32>,
) {
    if ctx.info_enabled && *kind == *KIND_EXPLICIT_UNIV.get() {
        outer_slots.push(ctx.info_slot(stx));
    }
}

/// `elabAnonymousCtor`'s expansion of `⟨args⟩` (`stx`), for `e` the application it elaborated to
/// or the constructor itself: the constructor's identifier (`mkCIdentFrom stx ctor (canonical :=
/// true)`) and the application `Ctor args`, its position `stx`'s (synthetic).
fn anonymous_ctor_expansion(stx: &Syntax, e: &Expr) -> Option<(Syntax, Syntax)> {
    let head = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = head.view() else {
        return None;
    };
    let info = slean_init::core_data::init::prelude::source_info_from_ref(stx, false);
    let f = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(stx, decl_name.clone(), true)
            .into_obj(),
    );
    let args: Vec<Syntax> = get_args(&arg_at(stx, 1))
        .iter()
        .step_by(2)
        .cloned()
        .collect();
    let arg_node = Syntax::node(
        info.clone(),
        name_of(&["null"]),
        lean_obj::LArray::from_vec(args),
    );
    let app = slean_init::core_data::init::prelude::syntax_node2(
        info,
        KIND_APP.get().clone(),
        f.clone(),
        arg_node,
    );
    Some((f, app))
}

/// A private constant the native lowering leaves to `resolveName`: one read from the exporting
/// view (`checkPrivateInPublic`: the `backward.privateInPublic` warning, or the name inaccessible
/// without it) or one of another module (`isInaccessiblePrivateName`'s `import all` check).
pub(super) fn private_needs_lean(env: &LeanEnvironment, n: &Name) -> bool {
    crate::core::private_name::is_private_name(n)
        && (env.is_exporting()
            || crate::env::environment::get_module_idx_for_q(env, n)
                .get()
                .is_some())
}

/// `binop%`, `binrel%` or `unop%`.
fn is_op_kind(kind: &Name) -> bool {
    kind == KIND_BINOP.get() || kind == KIND_BINREL.get() || kind == KIND_UNOP.get()
}

fn lower_syntax_expanded(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    cur_stx: Syntax,
    cur_kind: Name,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    ctx.node_count += 1;

    if cur_kind == *KIND_PAREN.get() {
        let inner_stx = arg_at(&cur_stx, 1);
        let Some(inner) = lower_syntax(m, ctx, &inner_stx, None, depth + 1, true)? else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::Paren {
            inner: Box::new(inner),
            info_idx,
        }));
    }

    if cur_kind == *KIND_EXPLICIT.get() {
        let inner = arg_at(&cur_stx, 1);
        let ik = get_kind(inner.clone());
        let bump = ik != *KIND_IDENT.get()
            && ik != *KIND_EXPLICIT_UNIV.get()
            && ik != *KIND_DOT_IDENT.get();
        let Some(f) = lower_syntax(m, ctx, &inner, Some(&ik), depth + 1, bump)? else {
            return Ok(None);
        };
        if matches!(f, LoweredTerm::LVals { .. }) {
            // `@x.f`: `numImplicitParams` and named `self` under explicit mode.
            return Ok(None);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        if bump {
            // `elabTerm t expectedType? (implicitLambda := false)`: `t`'s own elaboration.
            return Ok(Some(LoweredTerm::Paren {
                inner: Box::new(f),
                info_idx,
            }));
        }
        return Ok(Some(LoweredTerm::App {
            f: Box::new(f),
            args: Vec::new(),
            explicit: true,
            info_idx,
        }));
    }

    if cur_kind == *KIND_APP.get() {
        let fn_stx = arg_at(&cur_stx, 0);
        let args_node = arg_at(&cur_stx, 1);
        let raw_args = get_args(&args_node);
        let mut has_named = false;
        for a in raw_args.iter() {
            let ak = get_kind(a.clone());
            if ak == *KIND_ELLIPSIS.get() {
                return Ok(None);
            }
            if ak == *KIND_NAMED_ARG.get() {
                has_named = true;
            }
        }
        // Check if head is `@f` (`Lean.Parser.Term.explicit`). `elab_app` does not call
        // `elab_term_aux` on a bare `ident` head.
        let fn_kind = get_kind(fn_stx.clone());
        let (explicit, f_lowered) = if fn_kind == *KIND_EXPLICIT.get()
            && ctx.has_no_custom_term_elab(&fn_kind)
        {
            let inner = arg_at(&fn_stx, 1);
            let ik = get_kind(inner.clone());
            if ik != *KIND_IDENT.get()
                && ik != *KIND_EXPLICIT_UNIV.get()
                && ik != *KIND_DOT_IDENT.get()
            {
                // `elabAppFn`: an invalid occurrence of `@` (or `@e.f`).
                return Ok(None);
            }
            let Some(f) = lower_syntax(m, ctx, &inner, Some(&ik), depth + 1, false)? else {
                return Ok(None);
            };
            if matches!(f, LoweredTerm::LVals { .. }) {
                return Ok(None);
            }
            (true, f)
        } else {
            // `elabAppFn` elaborates an identifier, explicitUniv, dotIdent, or projection head
            // without `elabTerm`.
            let bump = fn_kind != *KIND_IDENT.get()
                && fn_kind != *KIND_EXPLICIT_UNIV.get()
                && fn_kind != *KIND_DOT_IDENT.get()
                && !lval::is_proj(&fn_kind)
                && !lval::is_bare_pipe_proj(&fn_stx);
            let Some(f) = lower_syntax(m, ctx, &fn_stx, Some(&fn_kind), depth + 1, bump)? else {
                return Ok(None);
            };
            if declines_as_elim(m, ctx, &f)? {
                return Ok(None);
            }
            if lval::is_bare_pipe_proj(&fn_stx) {
                if let LoweredTerm::LVals { info_idx, .. } = &f {
                    ctx.transparent_slots.insert(*info_idx);
                }
            }
            (false, f)
        };
        if has_named && matches!(f_lowered, LoweredTerm::LVals { .. }) {
            return Ok(None);
        }
        let hyg_before = ctx.hyg_events;
        let mut named_args: Vec<(Name, LoweredTerm)> = Vec::new();
        let mut args = Vec::with_capacity(raw_args.len());
        for a in raw_args.iter() {
            if has_named && get_kind(a.clone()) == *KIND_NAMED_ARG.get() {
                // `(` ident `:=` term `)`
                let id_stx = arg_at(a, 1);
                let SyntaxView::Ident { val, .. } = id_stx.view() else {
                    return Ok(None);
                };
                let is_atomic = matches!(
                    val.view(),
                    lean_types::init::prelude::NameView::Str { pre, .. }
                        if matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous)
                );
                if !is_atomic
                    || named_args.iter().any(|(n, _)| {
                        <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(
                            n.as_obj(),
                            val.as_obj(),
                        )
                    })
                {
                    return Ok(None);
                }
                let val_stx = arg_at(a, 3);
                let Some(la) = lower_syntax(m, ctx, &val_stx, None, depth + 1, true)? else {
                    return Ok(None);
                };
                named_args.push((val.clone(), la));
            } else {
                let Some(la) = lower_syntax(m, ctx, a, None, depth + 1, true)? else {
                    return Ok(None);
                };
                if explicit && matches!(la, LoweredTerm::Hole { .. }) {
                    ctx.saw_skippable_hole = true;
                }
                args.push(la);
            }
        }
        // `elabAppArgsAux` elaborates named arguments in parameter order rather than syntax order;
        // decline when >= 2 arguments include a macro expansion or fresh `_` binder name so `_hyg`
        // numbering stays identical to Lean.
        if has_named && raw_args.len() >= 2 && ctx.hyg_events != hyg_before {
            return Ok(None);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        if !named_args.is_empty() {
            return Ok(Some(LoweredTerm::AppNamed {
                f: Box::new(f_lowered),
                named_args,
                args,
                explicit,
                info_idx,
            }));
        }
        if let LoweredTerm::LVals {
            base,
            lvals,
            args: head_args,
            univ_checkpoint: head_checkpoint,
            info_idx: head_info,
        } = f_lowered
        {
            // Dot notation: the arguments are the last access's (`elabAppLValsAux`); a head in
            // parentheses is a term of its own, applied to them. `elabAppFn` takes a head
            // `e |>.f` in, as an access (no checkpoint of its own); `e |>.f a` is `elabTerm`'s
            // (`elabPipeProj`'s).
            if !head_args.is_empty() || (fn_kind != *KIND_IDENT.get() && !lval::is_proj(&fn_kind)) {
                return Ok(Some(LoweredTerm::App {
                    f: Box::new(LoweredTerm::LVals {
                        base,
                        lvals,
                        univ_checkpoint: head_checkpoint && !head_args.is_empty(),
                        args: head_args,
                        info_idx: head_info,
                    }),
                    args,
                    explicit,
                    info_idx,
                }));
            }
            return Ok(Some(LoweredTerm::LVals {
                base,
                lvals,
                args,
                univ_checkpoint: true,
                info_idx,
            }));
        }
        return Ok(Some(LoweredTerm::App {
            f: Box::new(f_lowered),
            args,
            explicit,
            info_idx,
        }));
    }

    if cur_kind == *KIND_BINOP.get() {
        if !ctx.synthetic_mvars_empty {
            return Ok(None);
        }
        let fn_stx = arg_at(&cur_stx, 1);
        let lhs_stx = arg_at(&cur_stx, 2);
        let rhs_stx = arg_at(&cur_stx, 3);
        let fn_kind = get_kind(fn_stx.clone());
        let Some(f) = lower_syntax(m, ctx, &fn_stx, Some(&fn_kind), depth + 1, false)? else {
            return Ok(None);
        };
        let Some(lhs) = lower_op_operand(m, ctx, &lhs_stx, depth + 1)? else {
            return Ok(None);
        };
        let Some(rhs) = lower_op_operand(m, ctx, &rhs_stx, depth + 1)? else {
            return Ok(None);
        };
        let info_idx = ctx.op_slot(&cur_stx);
        return Ok(Some(LoweredTerm::BinOp {
            f: Box::new(f),
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            info_idx,
        }));
    }

    if cur_kind == *KIND_BINREL.get() {
        if !ctx.synthetic_mvars_empty {
            return Ok(None);
        }
        let fn_stx = arg_at(&cur_stx, 1);
        let lhs_stx = arg_at(&cur_stx, 2);
        let rhs_stx = arg_at(&cur_stx, 3);
        let fn_kind = get_kind(fn_stx.clone());
        let Some(f) = lower_syntax(m, ctx, &fn_stx, Some(&fn_kind), depth + 1, false)? else {
            return Ok(None);
        };
        let Some(lhs) = lower_op_operand(m, ctx, &lhs_stx, depth + 1)? else {
            return Ok(None);
        };
        let Some(rhs) = lower_op_operand(m, ctx, &rhs_stx, depth + 1)? else {
            return Ok(None);
        };
        let info_idx = ctx.op_slot(&cur_stx);
        return Ok(Some(LoweredTerm::BinRel {
            f: Box::new(f),
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            info_idx,
        }));
    }

    if cur_kind == *KIND_UNOP.get() {
        if !ctx.synthetic_mvars_empty {
            return Ok(None);
        }
        let fn_stx = arg_at(&cur_stx, 1);
        let arg_stx = arg_at(&cur_stx, 2);
        let fn_kind = get_kind(fn_stx.clone());
        let Some(f) = lower_syntax(m, ctx, &fn_stx, Some(&fn_kind), depth + 1, false)? else {
            return Ok(None);
        };
        let Some(arg) = lower_op_operand(m, ctx, &arg_stx, depth + 1)? else {
            return Ok(None);
        };
        let info_idx = ctx.op_slot(&cur_stx);
        return Ok(Some(LoweredTerm::UnOp {
            f: Box::new(f),
            arg: Box::new(arg),
            info_idx,
        }));
    }

    if cur_kind == *KIND_STRUCT_INST.get() {
        // Keep `FieldInfo` emission for LSP / `.ilean` runs (`info_enabled == true`) on `struct_inst.rs`.
        if ctx.info_enabled {
            return Ok(None);
        }
        // `{` [sources `with`] structInstFields [optEllipsis] [`:` term] `}`
        let sources_opt = arg_at(&cur_stx, 1);
        if !get_args(&sources_opt).is_empty() {
            return Ok(None);
        }
        let ellipsis_opt = arg_at(&cur_stx, 3);
        if !get_args(&ellipsis_opt).is_empty() {
            return Ok(None);
        }
        let ty_opt = arg_at(&cur_stx, 4);
        let ty_args = get_args(&ty_opt);
        let explicit_ty = if ty_args.is_empty() {
            None
        } else if ty_args.len() == 2 {
            let Some(ty_stx) = ty_args.get(1) else {
                return Ok(None);
            };
            let Some(ty_l) = lower_syntax(m, ctx, ty_stx, None, depth + 1, true)? else {
                return Ok(None);
            };
            Some(Box::new(ty_l))
        } else {
            return Ok(None);
        };
        let fields_node = arg_at(&cur_stx, 2);
        let sep_node = arg_at(&fields_node, 0);
        let sep_args = get_args(&sep_node);
        let mut fields: Vec<(Name, LoweredTerm)> = Vec::with_capacity((sep_args.len() + 1) / 2);
        let mut idx = 0usize;
        while idx < sep_args.len() {
            let Some(f_stx) = sep_args.get(idx) else {
                return Ok(None);
            };
            idx += 2; // skip `,` separator
            if get_kind(f_stx.clone()) != *KIND_STRUCT_INST_FIELD.get() {
                return Ok(None);
            }
            let lval_stx = arg_at(f_stx, 0);
            if get_kind(lval_stx.clone()) != *KIND_STRUCT_INST_LVAL.get() {
                return Ok(None);
            }
            // Reject nested sub-lvals (`.sub` / `[i]`).
            if !get_args(&arg_at(&lval_stx, 1)).is_empty() {
                return Ok(None);
            }
            let field_id_stx = arg_at(&lval_stx, 0);
            let SyntaxView::Ident { val, .. } = field_id_stx.view() else {
                return Ok(None);
            };
            let is_atomic = matches!(
                val.view(),
                lean_types::init::prelude::NameView::Str { pre, .. }
                    if matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous)
            );
            if !is_atomic
                || fields.iter().any(|(n, _)| {
                    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(
                        n.as_obj(),
                        val.as_obj(),
                    )
                })
            {
                return Ok(None);
            }
            let decl_opt = arg_at(f_stx, 1);
            let decl_args = get_args(&decl_opt);
            let val_term = if decl_args.is_empty() {
                // Field punning `{ x }` -> `{ x := x }`.
                let Some(v) = lower_syntax(m, ctx, &field_id_stx, None, depth + 1, true)? else {
                    return Ok(None);
                };
                v
            } else if decl_args.len() == 1 {
                let Some(decl0) = decl_args.get(0) else {
                    return Ok(None);
                };
                if get_kind(decl0.clone()) != *KIND_STRUCT_INST_FIELD_DEF.get() {
                    return Ok(None);
                }
                // `:= [private] term`
                if !get_args(&arg_at(decl0, 1)).is_empty() {
                    return Ok(None);
                }
                let rhs = arg_at(decl0, 2);
                let Some(v) = lower_syntax(m, ctx, &rhs, None, depth + 1, true)? else {
                    return Ok(None);
                };
                v
            } else {
                return Ok(None);
            };
            fields.push((val.clone(), val_term));
        }
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::StructInst {
            fields,
            explicit_ty,
            info_idx,
        }));
    }

    if cur_kind == *KIND_TYPE_ASCRIPTION.get() {
        let lparen = arg_at(&cur_stx, 0);
        if get_kind(lparen.clone()) != *KIND_HYGIENIC_LPAREN.get() {
            return Ok(None);
        }
        let hygiene = arg_at(&lparen, 1);
        if get_kind(hygiene.clone()) != *KIND_HYGIENE_INFO.get()
            || !slean_init::core_data::init::prelude::syntax_matches_ident(
                &arg_at(&hygiene, 0),
                &Name::anonymous(),
            )
        {
            return Ok(None);
        }
        let ty_opt = arg_at(&cur_stx, 3);
        if !slean_init::core_data::init::prelude::syntax_matches_null(
            ty_opt.clone(),
            &Nat::from_u64(1),
        ) {
            return Ok(None);
        }
        let e_stx = arg_at(&cur_stx, 1);
        let ty_stx = arg_at(&ty_opt, 0);
        // Match `elabTypeAscription`: elaborate the type annotation before the term so macro
        // scopes mint in the exact same order as Lean.
        let Some(ty) = lower_syntax(m, ctx, &ty_stx, None, depth + 1, true)? else {
            return Ok(None);
        };
        let Some(term) = lower_syntax(m, ctx, &e_stx, None, depth + 1, true)? else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::TypeAscription {
            term: Box::new(term),
            ty: Box::new(ty),
            info_idx,
        }));
    }

    if cur_kind == *KIND_ANONYMOUS_CTOR.get() {
        // `elabAnonymousCtor` wraps the synthesized `Ctor args...` in one `elab_term_aux`.
        ctx.pending_scope_bumps += 1;
        let sep_args = get_args(&arg_at(&cur_stx, 1));
        let mut args = Vec::with_capacity(sep_args.len().div_ceil(2));
        for a in sep_args.iter().step_by(2) {
            let Some(la) = lower_syntax(m, ctx, a, None, depth + 1, true)? else {
                return Ok(None);
            };
            args.push(la);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::AnonymousCtor { args, info_idx }));
    }

    if cur_kind == *KIND_ARROW.get() {
        let dom_stx = arg_at(&cur_stx, 0);
        let bod_stx = arg_at(&cur_stx, 2);
        let Some(domain) = lower_syntax(m, ctx, &dom_stx, None, depth + 1, true)? else {
            return Ok(None);
        };
        let Some(body) = lower_syntax(m, ctx, &bod_stx, None, depth + 1, true)? else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::Arrow {
            domain: Box::new(domain),
            body: Box::new(body),
            info_idx,
        }));
    }

    if cur_kind == *KIND_HOLE.get() {
        // Synthetic opaque holes (`holesAsSyntheticOpaque`) stay on the Obj path.
        if m.ctx().holes_as_synthetic_opaque() {
            return Ok(None);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::Hole { info_idx }));
    }

    if cur_kind == *KIND_SYNTHETIC_HOLE.get() {
        // `?_`; a named `?x` may name an existing metavariable (`findUserName?`): Lean's path.
        if get_kind(arg_at(&cur_stx, 1)) != *KIND_HOLE.get() {
            return Ok(None);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::SyntheticHole { info_idx }));
    }

    if cur_kind == *KIND_PROP.get() {
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::Prop { info_idx }));
    }

    if cur_kind == *KIND_SORT.get() {
        let opt_lvl = arg_at(&cur_stx, 1);
        let level = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_lvl) {
            LoweredLevel::Zero
        } else {
            let Some(l) = lower_level(m, &arg_at(&opt_lvl, 0)) else {
                return Ok(None);
            };
            l
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::Sort { level, info_idx }));
    }

    if cur_kind == *KIND_TYPE.get() {
        let opt_lvl = arg_at(&cur_stx, 1);
        let info_idx = ctx.info_slot(&cur_stx);
        if get_args(&opt_lvl).is_empty() {
            return Ok(Some(LoweredTerm::Type0 { info_idx }));
        }
        let Some(l) = lower_level(m, &arg_at(&opt_lvl, 0)) else {
            return Ok(None);
        };
        return Ok(Some(LoweredTerm::Sort {
            level: LoweredLevel::Succ(Box::new(l)),
            info_idx,
        }));
    }

    if cur_kind == *KIND_DOT_IDENT.get() {
        // Keep `CompletionInfo::dot_id` emission for LSP / `.ilean` runs (`info_enabled == true`)
        // on `app.rs`.
        if ctx.info_enabled {
            return Ok(None);
        }
        let id = arg_at(&cur_stx, 1);
        if get_kind(id.clone()) != *KIND_IDENT.get() {
            return Ok(None);
        }
        let field = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &slean_init::core_data::init::prelude::syntax_get_id(&id),
        );
        if !crate::data::data::name::is_atomic(&field) {
            return Ok(None);
        }
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::DotIdent {
            field,
            levels: None,
            info_idx,
        }));
    }

    if cur_kind == *KIND_EXPLICIT_UNIV.get() {
        let head = arg_at(&cur_stx, 0);
        let head_kind = get_kind(head.clone());
        let sep =
            slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg_at(&cur_stx, 2));
        let mut levels = Vec::with_capacity(sep.len());
        for s in sep.iter() {
            let Some(l) = lower_level(m, s) else {
                return Ok(None);
            };
            levels.push(l);
        }
        if head_kind == *KIND_IDENT.get() {
            // spec 027 FR34: `elabAppFnId` records the constant's `TermInfo` at its identifier
            // (`fIdent`), not at `f.{u}`: an application's head `f.{u} a` has only that one, and
            // `f.{u}` as a term of its own also has `elabTermAux`'s around it
            // ([`explicit_univ_term_info`]).
            let Some(LoweredTerm::Const { name, info_idx, .. }) = lower_ident(m, ctx, &head)?
            else {
                return Ok(None);
            };
            ctx.transparent_slots.insert(info_idx);
            let f = LoweredTerm::Const {
                name,
                levels: Some(levels),
                info_idx,
            };
            // A term of its own, `f.{u}` is an application with no arguments (and as the head
            // of one, `@f.{u} a` included, it declines the same way).
            if declines_as_elim(m, ctx, &f)? {
                return Ok(None);
            }
            return Ok(Some(f));
        }
        let info_idx = ctx.info_slot(&cur_stx);
        if head_kind == *KIND_DOT_IDENT.get() && !ctx.info_enabled {
            let id = arg_at(&head, 1);
            if get_kind(id.clone()) != *KIND_IDENT.get() {
                return Ok(None);
            }
            let field = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(&id),
            );
            if !crate::data::data::name::is_atomic(&field) {
                return Ok(None);
            }
            return Ok(Some(LoweredTerm::DotIdent {
                field,
                levels: Some(levels),
                info_idx,
            }));
        }
        return Ok(None);
    }

    if cur_kind == *KIND_CHAR.get() {
        let opt_c = slean_init::core_data::init::meta::defs::syntax_is_char_lit_q(&cur_stx);
        let Some(c) = opt_c.get() else {
            return Ok(None);
        };
        let val = c.get();
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::CharLit { val, info_idx }));
    }

    if cur_kind == *KIND_NUM.get() {
        let Some(val) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&cur_stx)
            .get()
            .and_then(|n| n.to_u64())
        else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::NatLit { val, info_idx }));
    }

    if cur_kind == *KIND_STR.get() {
        let Some(val) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&cur_stx)
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::StrLit { val, info_idx }));
    }

    if cur_kind == *KIND_QUOTED_NAME.get() {
        let Some(name) =
            slean_init::core_data::init::meta::defs::syntax_is_name_lit_q(&arg_at(&cur_stx, 0))
                .get()
                .cloned()
        else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(&cur_stx);
        return Ok(Some(LoweredTerm::QuotedName { name, info_idx }));
    }

    if lval::is_proj(&cur_kind) {
        return lval::lower_proj(m, ctx, &cur_stx, depth);
    }

    if lval::is_pipe_proj(&cur_kind) {
        return lval::lower_pipe_proj(m, ctx, &cur_stx, depth);
    }

    if binders::is_fun(&cur_kind) {
        return binders::lower_fun(m, ctx, &cur_stx, depth);
    }

    if binders::is_forall(&cur_kind) {
        return binders::lower_forall(m, ctx, &cur_stx, depth);
    }

    if binders::is_let(&cur_kind) {
        if !ctx.synthetic_mvars_empty {
            return Ok(None);
        }
        return binders::lower_let(m, ctx, &cur_stx, depth);
    }

    if cur_kind == *KIND_IDENT.get() {
        let Some(f) = lower_ident(m, ctx, &cur_stx)? else {
            return Ok(None);
        };
        // An identifier term is an application with no arguments (`elabIdent` → `elabApp`).
        if declines_as_elim(m, ctx, &f)? {
            return Ok(None);
        }
        return Ok(Some(f));
    }

    Ok(None)
}

/// spec 027 FR28: whether the head `f` of a non-explicit application, possibly one with no
/// arguments (an identifier or `f.{u}` as a term of its own), is a recursor, `casesOn`, `recOn`,
/// `brecOn` or `@[elab_as_elim]` constant that Lean's `elabAppArgs` (`elabAsElim?`,
/// `src/Lean/Elab/App.lean`) elaborates through `ElabElim`: the motive comes from the expected
/// type and missing major premises become binders, so `⟨isEmptyElim, isEmptyElim⟩ : α ≃ β`
/// elaborates `isEmptyElim` to `fun a => isEmptyElim a`, which the compiler lifts to
/// `_redArg._lam_0`, where a plain application would leave `@isEmptyElim α _ (fun _ => β)`. The
/// native elaborator then declines.
fn declines_as_elim(m: &mut TermM<'_>, ctx: &LowerCtx, f: &LoweredTerm) -> TermResult<bool> {
    if !ctx.heed_elab_as_elim {
        return Ok(false);
    }
    let LoweredTerm::Const { name, .. } = f else {
        return Ok(false);
    };
    crate::elab::app::should_elab_as_elim(m.inner_mut().inner_mut(), name.clone())
}

fn lower_ident(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
) -> TermResult<Option<LoweredTerm>> {
    let SyntaxView::Ident {
        val, preresolved, ..
    } = stx.view()
    else {
        return Ok(None);
    };

    // 0. The term's own binders, the innermost local declarations.
    if let Some(bound) = binders::lower_bound_ident(ctx, stx, &val) {
        return Ok(bound);
    }

    // 1. Local free variable resolution (exact match to `TermElabM.resolveLocalName`).
    if let Some(p) = tem::resolve_local_name(m, val.clone())?.get().cloned() {
        let n_fields = p.snd().iter().count();
        let fvar_expr = p.fst().clone();
        if ctx.save_rec_app_syntax {
            if let ExprView::Fvar { fvar_id } = fvar_expr.view() {
                let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                    m.inner_mut(),
                    fvar_id.clone(),
                )?;
                if crate::data::vocab::local_context::is_aux_decl(&decl) {
                    return Ok(None);
                }
            }
        }
        let slot = ctx.intern_fvar(fvar_expr);
        if n_fields > 0 {
            // `x.f`: dot notation on a local.
            let head = lval::LoweredHead::FVar(slot);
            return Ok(lval::lower_ident_fields(ctx, stx, head, n_fields));
        }
        let info_idx = ctx.info_slot(stx);
        return Ok(Some(LoweredTerm::FVar { slot, info_idx }));
    }

    // 2. Preresolved declarations from macro quotations (unambiguous single non-projected decl).
    // `resolveName` keeps only their `decl` entries (`preresolved.filterMap`): a namespace entry
    // (a quoted `Nat` or `List` names one too) is no candidate, and with no `decl` entry left the
    // name resolves as any other (`realizeGlobalName`, step 3).
    let mut decls = preresolved.iter().filter_map(|p| match p.view() {
        PreresolvedView::Decl { n, fields } => Some((n.clone(), fields.is_nil())),
        _ => None,
    });
    let (decl_name, n_fields) = if let Some((decl_name, no_fields)) = decls.next() {
        // Any section variable keeps it Meta's (spec 027 FR40).
        let section_vars = m.ctx().section_f_vars().as_obj().unbox() != Some(1);
        if section_vars || !no_fields || decls.next().is_some() {
            return Ok(None);
        }
        (decl_name, 0)
    } else {
        // 3. Global resolution via `resolve_global_name` (read-only; must yield exactly 1
        // non-projected, non-deprecated existing constant).
        let (opts, ns, open_decls) = {
            let c = m.inner().inner().ctx().to_cold();
            (
                c.options().clone(),
                c.curr_namespace().clone(),
                c.open_decls().clone(),
            )
        };
        let candidates = crate::env::resolve_name::resolve_global_name(
            ctx.env.clone(),
            &opts,
            ns,
            open_decls,
            val.clone(),
        );
        let mut it = candidates.iter();
        let Some(head) = it.next() else {
            return Ok(None);
        };
        if it.next().is_some() {
            return Ok(None);
        }
        (head.fst().clone(), head.snd().iter().count())
    };
    if private_needs_lean(&ctx.env, &decl_name)
        || crate::elab::linter::deprecated::is_deprecated(&ctx.env, &decl_name)
        || crate::env::environment::find(&ctx.env, &decl_name, false).is_none()
    {
        return Ok(None);
    }
    if n_fields > 0 {
        // `C.x.f`: dot notation on a constant.
        let head = lval::LoweredHead::Const(decl_name);
        return Ok(lval::lower_ident_fields(ctx, stx, head, n_fields));
    }
    let info_idx = ctx.info_slot(stx);
    Ok(Some(LoweredTerm::Const {
        name: decl_name,
        levels: None,
        info_idx,
    }))
}

/// Pure lowering of a universe level syntax tree (`src/Lean/Elab/Level.lean`). Returns `None` on
/// any undeclared parameter (preserving `autoBoundImplicitLocal`), offset past `maxUniverseOffset`,
/// or unrecognized syntax kind.
fn lower_level(m: &TermM<'_>, stx: &Syntax) -> Option<LoweredLevel> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
    let max_offset = {
        let opts = m.inner().inner().ctx().to_cold().options();
        crate::elab::options::get_nat_option(opts, OPT_MAX_UNIVERSE_OFFSET.get(), 32)
            .to_u64()
            .unwrap_or(32)
    };
    let level_names = m.with_state(|s| s.level_names().clone());
    lower_level_go(stx, max_offset, &level_names)
}

fn lower_level_go(
    stx: &Syntax,
    max_offset: u64,
    level_names: &lean_types::List<Name>,
) -> Option<LoweredLevel> {
    let kind = get_kind(stx.clone());
    if kind == *KIND_LEVEL_PAREN.get() {
        lower_level_go(&arg_at(stx, 1), max_offset, level_names)
    } else if kind == *KIND_LEVEL_MAX.get() || kind == *KIND_LEVEL_IMAX.get() {
        let is_max = kind == *KIND_LEVEL_MAX.get();
        let args = get_args(&arg_at(stx, 1));
        let n = args.len();
        if n == 0 {
            return None;
        }
        let mut lvl = lower_level_go(args.get(n - 1)?, max_offset, level_names)?;
        for i in (0..n - 1).rev() {
            let l = lower_level_go(args.get(i)?, max_offset, level_names)?;
            lvl = if is_max {
                LoweredLevel::Max(Box::new(l), Box::new(lvl))
            } else {
                LoweredLevel::IMax(Box::new(l), Box::new(lvl))
            };
        }
        Some(lvl)
    } else if kind == *KIND_LEVEL_HOLE.get() {
        Some(LoweredLevel::Hole)
    } else if kind == *KIND_NUM.get() {
        let val = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(stx)
            .get()?
            .to_u64()?;
        if val > max_offset {
            return None;
        }
        let mut lvl = LoweredLevel::Zero;
        for _ in 0..val {
            lvl = LoweredLevel::Succ(Box::new(lvl));
        }
        Some(lvl)
    } else if kind == *KIND_IDENT.get() {
        let param = slean_init::core_data::init::prelude::syntax_get_id(stx);
        if !level_names.iter().any(|n| n == &param) {
            return None;
        }
        Some(LoweredLevel::Param(param))
    } else if kind == *KIND_LEVEL_ADD_LIT.get() {
        let base = lower_level_go(&arg_at(stx, 0), max_offset, level_names)?;
        let val = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg_at(stx, 2))
            .get()?
            .to_u64()?;
        if val > max_offset {
            return None;
        }
        let mut lvl = base;
        for _ in 0..val {
            lvl = LoweredLevel::Succ(Box::new(lvl));
        }
        Some(lvl)
    } else {
        None
    }
}
