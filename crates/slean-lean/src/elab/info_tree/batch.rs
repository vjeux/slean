//! Non-LSP batch `InfoTree` elision policy (spec 023 FR8).
//!
//! Active only inside [`crate::elab::frontend::run_frontend`] when no incremental snapshot is saved
//! (`--save-incremental`). Never active in the LSP server/file worker (`slean-server`) or REPL.
//!
//! Two safe tiers, both preserving `.olean`, `.ilean`, and every warning/diagnostic byte-for-byte
//! (spec 001 FR3):
//!
//! 1. **Full per-command elision (`infoState.enabled = false`)** when `-i <file>.ilean` is not
//!    requested, no custom `@[linter]` is registered, no trace option is set, the command is not
//!    wrapped in `set_option ... in` or `#info_trees`, and every `InfoTree`-reading built-in
//!    linter is disabled in the current scope's `Options` (e.g. `-Dlinter.all=false` or
//!    `set_option linter.all false`).
//! 2. **Slim default batch mode** (even with default linters ON and `-i <file>.ilean` ON):
//!    - Elides LSP-only leaves (`CompletionInfo`, `ChoiceResolutionInfo`, `ErrorNameInfo`,
//!      `UserWidgetInfo`), which zero linters and zero `.ilean` readers inspect.
//!    - Elides `TacticInfo`'s `mctxBefore`, `goalsBefore`, and `goalsAfter` snapshots when no
//!      tactic-before-state linter (`linter.tacticCheckInstances`,
//!      `linter.extra.unnecessarySeqFocus`, `autoTry.*`) or custom linter is active — keeping
//!      `meta.mctx` exclusive (`rc == 1`) during tactic execution while preserving `mctxAfter` for
//!      `unusedVariables` and `InfoTree.updateContext?`.
//!
//! Commands and tactics that read full `InfoTree`s dynamically (`#info_trees`, `#eval`, `try?`,
//! `autoTry`, Verso docstring highlighting) enter [`FullInfoGuard`], which re-enables full mode
//! for their dynamic extent.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use lean_obj::{LArray, LeanLazy, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::command::{Linter, LinterApi as _};
use lean_types::lean::elab::info_tree::types::{Info, InfoView};
use lean_types::prelude::*;

use crate::elab::options::name_of;

/// Number of active non-LSP batch `run_frontend` invocations in this process.
static BATCH_ACTIVE: AtomicU32 = AtomicU32::new(0);
/// Whether the active batch invocation writes an `.ilean` file (`-i`).
static BATCH_WRITES_ILEAN: AtomicBool = AtomicBool::new(false);
/// Per-command flag: safe to elide LSP-only info leaves on worker threads of this command.
static BATCH_SLIM_LEAVES: AtomicBool = AtomicBool::new(false);
/// Per-command flag: safe to elide `TacticInfo.mctxBefore`.
static BATCH_ELIDE_TACTIC_BEFORE: AtomicBool = AtomicBool::new(false);
/// Process-wide re-entrant depth of [`FullInfoGuard`] (`#info_trees`, `#eval`, `try?`,
/// `autoTry`, Verso highlighting). Atomic (not thread-local) so parallel sub-tactics such as
/// `first_par` inside `try?` inherit full `InfoTree` recording across worker threads.
static FULL_INFO_DEPTH: AtomicU32 = AtomicU32::new(0);

/// Whether the current command's `infoState.enabled` was automatically turned off by batch elision
/// (distinguishing it from an explicit `withEnableInfoTree false`).
const AUTO_ELIDED: crate::session::Field<Cell<bool>> =
    crate::session::Field(|s| &s.info_tree_batch.auto_elided);

/// Batch elision's part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    auto_elided: Cell<bool>,
}

impl Session {
    pub(crate) fn reset(&self) {
        self.auto_elided.set(false);
    }
}

thread_local! {
    /// Monotonic per-thread epoch incremented on entry to `run_linters` so `slean-linter`'s
    /// single-pass `CommandInfoSummary` cache is keyed safely with zero ABA risk.
    static LINTER_EPOCH: Cell<u64> = const { Cell::new(0) };
}

/// Advance and return the per-thread `run_linters` cache epoch (spec 023 FR8).
#[inline]
pub fn next_linter_epoch() -> u64 {
    LINTER_EPOCH.with(|e| {
        let next = e.get().wrapping_add(1);
        e.set(next);
        next
    })
}

/// Current per-thread `run_linters` cache epoch.
#[inline]
pub fn current_linter_epoch() -> u64 {
    LINTER_EPOCH.with(Cell::get)
}

/// RAII guard active for the duration of a batch `run_frontend` call.
pub struct BatchFrontendGuard {
    active: bool,
    prev_ilean: bool,
    prev_slim: bool,
    prev_tactic_before: bool,
}

impl Drop for BatchFrontendGuard {
    fn drop(&mut self) {
        if self.active {
            BATCH_WRITES_ILEAN.store(self.prev_ilean, Ordering::Release);
            BATCH_SLIM_LEAVES.store(self.prev_slim, Ordering::Release);
            BATCH_ELIDE_TACTIC_BEFORE.store(self.prev_tactic_before, Ordering::Release);
            BATCH_ACTIVE.fetch_sub(1, Ordering::Release);
        }
    }
}

/// Enter batch `InfoTree` elision mode for `run_frontend`. Inactive when saving an incremental
/// snapshot (`--save-incremental`), which must retain full snapshots for resumption.
pub fn enter_batch(writes_ilean: bool, allow_elision: bool) -> BatchFrontendGuard {
    if !allow_elision {
        return BatchFrontendGuard {
            active: false,
            prev_ilean: false,
            prev_slim: false,
            prev_tactic_before: false,
        };
    }
    let prev_ilean = BATCH_WRITES_ILEAN.swap(writes_ilean, Ordering::AcqRel);
    let prev_slim = BATCH_SLIM_LEAVES.swap(false, Ordering::AcqRel);
    let prev_tactic_before = BATCH_ELIDE_TACTIC_BEFORE.swap(false, Ordering::AcqRel);
    BATCH_ACTIVE.fetch_add(1, Ordering::AcqRel);
    BatchFrontendGuard {
        active: true,
        prev_ilean,
        prev_slim,
        prev_tactic_before,
    }
}

/// RAII guard forcing full `InfoTree` recording across all threads (used by `#info_trees`,
/// `#eval`, `try?`, `autoTry`, and Verso highlighting).
pub struct FullInfoGuard;

impl Drop for FullInfoGuard {
    fn drop(&mut self) {
        FULL_INFO_DEPTH.fetch_sub(1, Ordering::Release);
    }
}

/// Temporarily force full `InfoTree` recording (propagates to parallel worker threads such as
/// `first_par` inside `try?`).
#[inline]
pub fn enter_full_info() -> FullInfoGuard {
    FULL_INFO_DEPTH.fetch_add(1, Ordering::AcqRel);
    FullInfoGuard
}

/// Whether any [`FullInfoGuard`] is currently active.
#[inline]
pub fn in_full_info() -> bool {
    FULL_INFO_DEPTH.load(Ordering::Acquire) > 0
}

/// Whether we are running inside a non-LSP batch `run_frontend` call.
#[inline]
pub fn is_batch() -> bool {
    BATCH_ACTIVE.load(Ordering::Acquire) > 0
}

/// Whether the active batch `run_frontend` call writes an `.ilean` file (`-i`).
#[inline]
pub fn writes_ilean() -> bool {
    BATCH_WRITES_ILEAN.load(Ordering::Acquire)
}

/// Whether the current command's `infoState.enabled` was auto-disabled by batch elision.
#[inline]
pub fn is_auto_elided() -> bool {
    AUTO_ELIDED.with(Cell::get)
}

/// RAII guard for per-command auto-elided state and slim/tactic-before flags.
pub struct CommandPolicyGuard {
    prev_auto_elided: bool,
    prev_slim: bool,
    prev_tactic_before: bool,
}

impl Drop for CommandPolicyGuard {
    fn drop(&mut self) {
        AUTO_ELIDED.with(|a| a.set(self.prev_auto_elided));
        BATCH_SLIM_LEAVES.store(self.prev_slim, Ordering::Release);
        BATCH_ELIDE_TACTIC_BEFORE.store(self.prev_tactic_before, Ordering::Release);
    }
}

/// Apply a command's batch `InfoTree` policy for its dynamic extent.
pub fn apply_command_policy(policy: CommandPolicy, auto_elided: bool) -> CommandPolicyGuard {
    let prev_auto_elided = AUTO_ELIDED.with(|a| a.replace(auto_elided));
    let prev_slim = BATCH_SLIM_LEAVES.swap(policy.elide_lsp_leaves, Ordering::AcqRel);
    let prev_tactic_before =
        BATCH_ELIDE_TACTIC_BEFORE.swap(policy.elide_tactic_before, Ordering::AcqRel);
    CommandPolicyGuard {
        prev_auto_elided,
        prev_slim,
        prev_tactic_before,
    }
}

/// Whether LSP-only info leaves (`CompletionInfo`, `ChoiceResolutionInfo`, `ErrorNameInfo`,
/// `UserWidgetInfo`) may be skipped on this thread right now.
#[inline]
pub fn elide_lsp_only_leaves() -> bool {
    BATCH_ACTIVE.load(Ordering::Relaxed) > 0
        && BATCH_SLIM_LEAVES.load(Ordering::Relaxed)
        && !in_full_info()
}

/// Whether `Info` is an LSP-only leaf that no built-in linter and no `.ilean` builder inspects.
#[inline]
pub fn is_lsp_only_leaf(info: &Info) -> bool {
    match info.view() {
        InfoView::OfCompletionInfo { .. }
        | InfoView::OfErrorNameInfo { .. }
        | InfoView::OfUserWidgetInfo { .. } => true,
        _ => matches!(info.view(), InfoView::OfChoiceResolutionInfo { .. }),
    }
}

/// Whether `TacticInfo`'s `mctxBefore`, `goalsBefore`, and `goalsAfter` snapshots may be elided
/// (preserving `mctxAfter` for `unusedVariables` and `InfoTree.updateContext?`).
#[inline]
pub fn elide_tactic_before_state() -> bool {
    BATCH_ACTIVE.load(Ordering::Relaxed) > 0
        && BATCH_ELIDE_TACTIC_BEFORE.load(Ordering::Relaxed)
        && !in_full_info()
}

/// Per-command batch `InfoTree` decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommandPolicy {
    /// Whether `infoState.enabled` must stay `true` for this command.
    pub needs_info_tree: bool,
    /// Whether LSP-only leaves may be skipped when `needs_info_tree` is `true`.
    pub elide_lsp_leaves: bool,
    /// Whether `TacticInfo.{mctxBefore,goalsBefore,goalsAfter}` may be elided.
    pub elide_tactic_before: bool,
}

impl CommandPolicy {
    pub const FULL: Self = Self {
        needs_info_tree: true,
        elide_lsp_leaves: false,
        elide_tactic_before: false,
    };
}

/// Metadata for each of Lean 4.36's 20 built-in command linters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BuiltinLinter {
    AutoTry,
    SuspiciousUnexpanderPatterns,
    CheckUnivs,
    Coe,
    ConstructorNameAsVariable,
    DefProp,
    DocsOnAlt,
    DupNamespace,
    UnnecessarySeqFocus,
    UnreachableTactic,
    UnusedDecidableInType,
    GlobalAttributeIn,
    InternalModule,
    IndexVariables,
    ListVariables,
    MissingDocs,
    Omit,
    TacticCheckInstances,
    UnusedSimpArgs,
    UnusedVariables,
}

/// Build `_private.<mod_parts>.0.<decl_parts>` with a real `Name.num 0` component (matching Lean's
/// `mkPrivateNameCore`).
fn private_name(mod_parts: &[&str], decl_parts: &[&str]) -> Name {
    use lean_obj::Nat;
    use lean_types::init::prelude::NameApi as _;
    let mut n = Name::str(Name::anonymous(), lean_obj::LString::new("_private"));
    for p in mod_parts {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    n = Name::num(n, Nat::small(0));
    for p in decl_parts {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    n
}

static BUILTIN_LINTER_KINDS: [BuiltinLinter; 24] = {
    use BuiltinLinter::*;
    [
        AutoTry,
        AutoTry,
        SuspiciousUnexpanderPatterns,
        CheckUnivs,
        Coe,
        ConstructorNameAsVariable,
        DefProp,
        DocsOnAlt,
        DocsOnAlt,
        DupNamespace,
        UnnecessarySeqFocus,
        UnreachableTactic,
        UnusedDecidableInType,
        GlobalAttributeIn,
        GlobalAttributeIn,
        InternalModule,
        IndexVariables,
        ListVariables,
        MissingDocs,
        Omit,
        TacticCheckInstances,
        TacticCheckInstances,
        UnusedSimpArgs,
        UnusedVariables,
    ]
};

static BUILTIN_LINTER_NAMES: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(vec![
        name_of(&["Lean", "Elab", "Tactic", "AutoTry", "autoTryHook"]),
        private_name(
            &["Lean", "Elab", "Tactic", "AutoTry"],
            &["Lean", "Elab", "Tactic", "AutoTry", "autoTryHook"],
        ),
        name_of(&["Lean", "Linter", "suspiciousUnexpanderPatterns"]),
        name_of(&["Lean", "Linter", "CheckUnivs", "checkUnivsLinter"]),
        name_of(&["Lean", "Linter", "Coe", "coeLinter"]),
        name_of(&["Lean", "Linter", "constructorNameAsVariable"]),
        name_of(&["Lean", "Linter", "DefProp", "defPropLinter"]),
        name_of(&["Lean", "Linter", "DocsOnAlt", "docsOnAlt"]),
        private_name(
            &["Lean", "Linter", "DocsOnAlt"],
            &["Lean", "Linter", "DocsOnAlt", "docsOnAlt"],
        ),
        name_of(&[
            "Lean",
            "Linter",
            "Extra",
            "DupNamespaceLinter",
            "dupNamespace",
        ]),
        name_of(&[
            "Lean",
            "Linter",
            "Extra",
            "UnnecessarySeqFocus",
            "unnecessarySeqFocusLinter",
        ]),
        name_of(&[
            "Lean",
            "Linter",
            "Extra",
            "UnreachableTactic",
            "unreachableTacticLinter",
        ]),
        name_of(&[
            "Lean",
            "Linter",
            "Extra",
            "UnusedDecidableInType",
            "unusedDecidableInTypeLinter",
        ]),
        name_of(&["Lean", "Linter", "globalAttributeIn"]),
        private_name(
            &["Lean", "Linter", "GlobalAttributeIn"],
            &["Lean", "Linter", "globalAttributeIn"],
        ),
        name_of(&["Lean", "Linter", "InternalModule", "internalModuleLinter"]),
        name_of(&["Lean", "Linter", "List", "indexLinter"]),
        name_of(&["Lean", "Linter", "List", "listVariablesLinter"]),
        name_of(&["Lean", "Linter", "MissingDocs", "missingDocs"]),
        name_of(&["Lean", "Linter", "omit"]),
        name_of(&["Lean", "Linter", "tacticCheckInstances"]),
        private_name(
            &["Lean", "Linter", "TacticTypeCheck"],
            &["Lean", "Linter", "tacticCheckInstances"],
        ),
        name_of(&["Lean", "Linter", "unusedSimpArgs"]),
        name_of(&["Lean", "Linter", "UnusedVariables", "unusedVariables"]),
    ])
});

fn classify_builtin(n: &Name) -> Option<BuiltinLinter> {
    BUILTIN_LINTER_NAMES
        .get()
        .iter()
        .position(|k| k == n)
        .map(|i| BUILTIN_LINTER_KINDS[i])
}

static OPT_LINTER_ALL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "all"]));
static OPT_LINTER_EXTRA: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "extra"]));
static OPT_LINTER_CORE_INTERNAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "coreInternal"]));
static OPT_SUSPICIOUS_UNEXPANDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "suspiciousUnexpanderPatterns"]));
static OPT_CHECK_UNIVS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "checkUnivs"]));
static OPT_DEPRECATED_COERCIONS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "deprecatedCoercions"]));
static OPT_CTOR_AS_VAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "constructorNameAsVariable"]));
static OPT_DEF_PROP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "defProp"]));
static OPT_DOCS_ON_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "tactic", "docsOnAlt"]));
static OPT_DUP_NAMESPACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "extra", "dupNamespace"]));
static OPT_UNNECESSARY_SEQ_FOCUS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "extra", "unnecessarySeqFocus"]));
static OPT_UNREACHABLE_TACTIC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "extra", "unreachableTactic"]));
static OPT_UNUSED_DECIDABLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "extra", "unusedDecidableInType"]));
static OPT_INTERNAL_MODULE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "coreInternal", "internalModule"]));
static OPT_INDEX_VARIABLES: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "indexVariables"]));
static OPT_LIST_VARIABLES: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "listVariables"]));
static OPT_MISSING_DOCS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "missingDocs"]));
static OPT_OMIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["linter", "omit"]));
static OPT_TACTIC_CHECK_INSTANCES: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "tacticCheckInstances"]));
static OPT_UNUSED_SIMP_ARGS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "unusedSimpArgs"]));
static OPT_UNUSED_VARIABLES: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["linter", "unusedVariables"]));
static OPT_AUTOTRY_EMPTY: LeanLazy<Name> = LeanLazy::new(|| name_of(&["autoTry", "onEmptyProof"]));
static OPT_AUTOTRY_EMPTY_ALIAS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["tactic", "tryOnEmptyBy"]));
static OPT_AUTOTRY_UNSOLVED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["autoTry", "onUnsolvedGoal"]));
static OPT_AUTOTRY_SORRY: LeanLazy<Name> = LeanLazy::new(|| name_of(&["autoTry", "onSorry"]));
static CMD_IN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "in"]));
static CMD_SET_OPTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "set_option"]));
static CMD_GUARD_MSGS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "guardMsgsCmd"]));
static CMD_INFO_TREES: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "infoTreesCmd"]));
static CMD_EVAL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "eval"]));
static CMD_EVAL_BANG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "evalBang"]));
static CMD_RUN_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "runCmd"]));

fn get_bool_q(opts: &Options, n: &Name) -> Option<bool> {
    match crate::data::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => Some(v),
            _ => None,
        },
        None => None,
    }
}

fn eval_linter_opt(opts: &Options, opt: &Name, def_value: bool, set_opt: Option<&Name>) -> bool {
    if let Some(v) = get_bool_q(opts, opt) {
        return v;
    }
    if let Some(v) = get_bool_q(opts, OPT_LINTER_ALL.get()) {
        return v;
    }
    if def_value {
        return true;
    }
    if let Some(s) = set_opt
        && get_bool_q(opts, s) == Some(true)
    {
        return true;
    }
    false
}

fn auto_try_enabled(opts: &Options) -> bool {
    get_bool_q(opts, OPT_AUTOTRY_EMPTY.get()) == Some(true)
        || get_bool_q(opts, OPT_AUTOTRY_EMPTY_ALIAS.get()) == Some(true)
        || get_bool_q(opts, OPT_AUTOTRY_UNSOLVED.get()) == Some(true)
        || get_bool_q(opts, OPT_AUTOTRY_SORRY.get()) == Some(true)
}

fn is_core_module(main_module: &Name) -> bool {
    let root = slean_init::core_data::init::meta::defs::name_get_root(main_module);
    main_module == &name_of(&["elab", "linterCoe"])
        || root == name_of(&["Init"])
        || root == name_of(&["Std"])
}

/// Whether `stx` can override linter or trace options for its wrapped command (`set_option ... in`,
/// `#guard_msgs`, `set_option`, or a user-defined command elaborator outside Lean/Init/Std).
pub fn stx_is_set_option_in(stx: &Syntax) -> bool {
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if k == *CMD_IN.get() || k == *CMD_GUARD_MSGS.get() || k == *CMD_SET_OPTION.get() {
        return true;
    }
    let root = slean_init::core_data::init::meta::defs::name_get_root(&k);
    root != *N_LEAN.get() && root != *N_INIT.get() && root != *N_STD.get()
}

static N_LEAN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean"]));
static N_INIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Init"]));
static N_STD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Std"]));

fn stx_needs_full_info(stx: &Syntax) -> bool {
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if k == *CMD_IN.get()
        || k == *CMD_SET_OPTION.get()
        || k == *CMD_GUARD_MSGS.get()
        || k == *CMD_INFO_TREES.get()
        || k == *CMD_EVAL.get()
        || k == *CMD_EVAL_BANG.get()
        || k == *CMD_RUN_CMD.get()
    {
        return true;
    }
    // User-defined `elab ... : command` syntax kinds (e.g. `#probe`) may inspect `getInfoState`
    // directly: keep full `InfoTree`s for any command outside Lean/Init/Std.
    let root = slean_init::core_data::init::meta::defs::name_get_root(&k);
    root != *N_LEAN.get() && root != *N_INIT.get() && root != *N_STD.get()
}

/// Whether a registered built-in linter is definitely disabled under `opts` (for commands without
/// `set_option ... in` and without tracing enabled). Returns `None` for unknown/custom linters.
///
/// Conservative on custom linter sets: if `opts` has any unknown `linter.*` boolean set to `true`
/// we return `None` (do not skip).
pub fn builtin_linter_enabled(
    linter_name: &Name,
    opts: &Options,
    main_module: &Name,
) -> Option<bool> {
    use BuiltinLinter::*;
    let b = classify_builtin(linter_name)?;
    let on = match b {
        AutoTry => auto_try_enabled(opts),
        SuspiciousUnexpanderPatterns => {
            eval_linter_opt(opts, OPT_SUSPICIOUS_UNEXPANDER.get(), true, None)
        }
        CheckUnivs => eval_linter_opt(opts, OPT_CHECK_UNIVS.get(), true, None),
        Coe => {
            is_core_module(main_module)
                || eval_linter_opt(opts, OPT_DEPRECATED_COERCIONS.get(), true, None)
        }
        ConstructorNameAsVariable => eval_linter_opt(opts, OPT_CTOR_AS_VAR.get(), true, None),
        DefProp => eval_linter_opt(opts, OPT_DEF_PROP.get(), true, None),
        DocsOnAlt => eval_linter_opt(opts, OPT_DOCS_ON_ALT.get(), true, None),
        DupNamespace => eval_linter_opt(
            opts,
            OPT_DUP_NAMESPACE.get(),
            false,
            Some(OPT_LINTER_EXTRA.get()),
        ),
        UnnecessarySeqFocus => eval_linter_opt(
            opts,
            OPT_UNNECESSARY_SEQ_FOCUS.get(),
            false,
            Some(OPT_LINTER_EXTRA.get()),
        ),
        UnreachableTactic => eval_linter_opt(
            opts,
            OPT_UNREACHABLE_TACTIC.get(),
            false,
            Some(OPT_LINTER_EXTRA.get()),
        ),
        UnusedDecidableInType => eval_linter_opt(
            opts,
            OPT_UNUSED_DECIDABLE.get(),
            false,
            Some(OPT_LINTER_EXTRA.get()),
        ),
        GlobalAttributeIn => true,
        InternalModule => eval_linter_opt(
            opts,
            OPT_INTERNAL_MODULE.get(),
            false,
            Some(OPT_LINTER_CORE_INTERNAL.get()),
        ),
        IndexVariables => eval_linter_opt(opts, OPT_INDEX_VARIABLES.get(), false, None),
        ListVariables => eval_linter_opt(opts, OPT_LIST_VARIABLES.get(), false, None),
        MissingDocs => eval_linter_opt(opts, OPT_MISSING_DOCS.get(), false, None),
        Omit => eval_linter_opt(opts, OPT_OMIT.get(), false, None),
        TacticCheckInstances => {
            eval_linter_opt(opts, OPT_TACTIC_CHECK_INSTANCES.get(), false, None)
        }
        UnusedSimpArgs => eval_linter_opt(opts, OPT_UNUSED_SIMP_ARGS.get(), true, None),
        UnusedVariables => eval_linter_opt(opts, OPT_UNUSED_VARIABLES.get(), true, None),
    };
    Some(on)
}

/// Whether `b` reads `InfoTree`s.
fn builtin_reads_info_tree(b: BuiltinLinter) -> bool {
    use BuiltinLinter::*;
    !matches!(
        b,
        SuspiciousUnexpanderPatterns | DupNamespace | GlobalAttributeIn | Omit
    )
}

/// Whether `b` reads `TacticInfo.{mctxBefore,goalsBefore,goalsAfter}`.
fn builtin_reads_tactic_before(b: BuiltinLinter) -> bool {
    use BuiltinLinter::*;
    matches!(b, AutoTry | UnnecessarySeqFocus | TacticCheckInstances)
}

/// Whether `opts` sets any non-builtin `linter.*` boolean option to `true` (which could be a
/// user-registered linter set enabling one of the default-off built-in linters).
pub fn has_unknown_true_linter_opt(opts: &Options) -> bool {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean::data::kv_map::DataValue;
    type OptMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, DataValue>;
    let m = OptMap::cast_ref(opts.map());
    let linter_root = name_of(&["linter"]);
    m.foldl(false, |found, k, v| {
        if found {
            return true;
        }
        if slean_init::core_data::init::meta::defs::name_get_root(k) != linter_root {
            return false;
        }
        if !matches!(v.view(), DataValueView::OfBool { v: true }) {
            return false;
        }
        let known = k == OPT_LINTER_ALL.get()
            || k == OPT_LINTER_EXTRA.get()
            || k == OPT_LINTER_CORE_INTERNAL.get()
            || k == OPT_SUSPICIOUS_UNEXPANDER.get()
            || k == OPT_CHECK_UNIVS.get()
            || k == OPT_DEPRECATED_COERCIONS.get()
            || k == OPT_CTOR_AS_VAR.get()
            || k == OPT_DEF_PROP.get()
            || k == OPT_DOCS_ON_ALT.get()
            || k == OPT_DUP_NAMESPACE.get()
            || k == OPT_UNNECESSARY_SEQ_FOCUS.get()
            || k == OPT_UNREACHABLE_TACTIC.get()
            || k == OPT_UNUSED_DECIDABLE.get()
            || k == OPT_INTERNAL_MODULE.get()
            || k == OPT_INDEX_VARIABLES.get()
            || k == OPT_LIST_VARIABLES.get()
            || k == OPT_MISSING_DOCS.get()
            || k == OPT_OMIT.get()
            || k == OPT_TACTIC_CHECK_INSTANCES.get()
            || k == OPT_UNUSED_SIMP_ARGS.get()
            || k == OPT_UNUSED_VARIABLES.get()
            || k == &name_of(&["linter", "unusedVariables", "funArgs"])
            || k == &name_of(&["linter", "unusedVariables", "patternVars"])
            || k == &name_of(&["linter", "unusedVariables", "analyzeTactics"])
            || k == &name_of(&["linter", "deprecated"])
            || k == &name_of(&["linter", "deprecated", "deprecatedTarget"])
            || k == &name_of(&["linter", "ambiguousOpen"])
            || k == &name_of(&["linter", "extra", "dupNamespace", "consecutiveOnly"]);
        !known
    })
}

/// Compute the per-command batch `InfoTree` policy from the current scope's `Options`, command
/// `Syntax`, `main_module`, and registered `LINTERS_REF`.
pub fn command_policy(
    opts: &Options,
    stx: &Syntax,
    main_module: &Name,
    linters: &LArray<Linter>,
) -> CommandPolicy {
    if !is_batch() || in_full_info() || opts.has_trace() || stx_needs_full_info(stx) {
        return CommandPolicy::FULL;
    }
    if has_unknown_true_linter_opt(opts) {
        return CommandPolicy::FULL;
    }
    let mut needs_info = writes_ilean();
    let mut needs_tactic_before = false;
    for l in linters.iter() {
        let Some(b) = classify_builtin(l.name()) else {
            // Custom `@[linter]` (e.g. Mathlib or user plugin): keep full InfoTrees.
            return CommandPolicy::FULL;
        };
        let on = builtin_linter_enabled(l.name(), opts, main_module).unwrap_or(true);
        if on {
            if builtin_reads_info_tree(b) {
                needs_info = true;
            }
            if builtin_reads_tactic_before(b) {
                needs_tactic_before = true;
            }
        }
    }
    CommandPolicy {
        needs_info_tree: needs_info,
        elide_lsp_leaves: true,
        elide_tactic_before: !needs_tactic_before,
    }
}

/// Read the current registered `LINTERS_REF` array.
pub fn registered_linters() -> LArray<Linter> {
    let r = lean_obj::monad::LeanRef::<LArray<Linter>>::new(
        crate::lean_globals::lean::elab::command::LINTERS_REF
            .get()
            .clone(),
    )
    .expect("lintersRef is a reference");
    r.get()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR8: batch InfoTree elision is off outside `run_frontend`, re-enabled by
    /// `FullInfoGuard`, and respects `-i` (`.ilean`) and per-command flags.
    #[test]
    fn batch_guards_and_full_info_override() {
        assert!(!is_batch());
        assert!(!elide_lsp_only_leaves());
        assert!(!elide_tactic_before_state());

        let _b = enter_batch(false, true);
        assert!(is_batch());
        assert!(!writes_ilean());

        let policy = CommandPolicy {
            needs_info_tree: true,
            elide_lsp_leaves: true,
            elide_tactic_before: true,
        };
        let _cp = apply_command_policy(policy, false);
        assert!(elide_lsp_only_leaves());
        assert!(elide_tactic_before_state());

        {
            let _full = enter_full_info();
            assert!(!elide_lsp_only_leaves());
            assert!(!elide_tactic_before_state());
        }
        assert!(elide_lsp_only_leaves());
        assert!(elide_tactic_before_state());
    }

    /// spec 023 FR8: `--save-incremental` (`allow_elision = false`) keeps batch elision inactive.
    #[test]
    fn incremental_save_disables_batch_elision() {
        let _b = enter_batch(false, false);
        assert!(!is_batch());
        assert!(!elide_lsp_only_leaves());
        assert!(!elide_tactic_before_state());
    }
}
