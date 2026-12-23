//! What a run of `lean` on a file, with no editor attached, does otherwise than one for an editor
//! (spec 023 FR8).
//!
//! The info trees of a command are the ones Lean makes, whatever command it is: a tactic, a term
//! elaborator, an attribute or a linter of the file or of a package reads them while the command
//! runs, and what a program writes from them must be what it writes under Lean. What is left out is
//! what no Lean code can read: once a command is done and its linters have run, its trees are
//! dropped (without `-i`, whose `.ilean` is made of all of them), and a built-in linter that its
//! option turns off is not run.
//!
//! [`FullInfoGuard`] is held where Lean's own code reads the info trees as it runs (`#info_trees`,
//! `#eval`, `try?`, `autoTry`, Verso's highlighting): a proof served from the proof cache has none
//! for its tactics.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use lean_obj::{LArray, LeanLazy, Value as _};
use lean_types::Boxed;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _, Options};
use lean_types::prelude::*;

use crate::data::data::options::{get, get_q};
use crate::elab::options::name_of;
use crate::lean_globals::lean::linter as o;

/// Shared by the threads running one frontend's work: the process's, or a session's (spec 044 FR3:
/// the flags a session's commands set are not another session's).
#[derive(Default)]
struct Flags {
    /// Number of active non-LSP batch `run_frontend` invocations.
    active: AtomicU32,
    /// Whether the active batch invocation writes an `.ilean` file (`-i`).
    writes_ilean: AtomicBool,
    /// Re-entrant depth of [`FullInfoGuard`]. Atomic (not thread-local): parallel sub-tactics such
    /// as `first_par` inside `try?` are under it on their worker threads.
    full_info_depth: AtomicU32,
}

static FLAGS: lean_obj::session::SessionLocal<Flags> = lean_obj::session::SessionLocal::new();

/// The bound session's flags, or the process's.
fn flags() -> std::sync::Arc<Flags> {
    FLAGS.get()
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
pub struct BatchFrontendGuard(Option<InBatch>);

struct InBatch {
    flags: std::sync::Arc<Flags>,
    prev_ilean: bool,
    _if_left: slean_base::scoped::IfLeft,
}

/// The batch run ends: as `prev_ilean` said before it.
fn leave_batch(f: &Flags, prev_ilean: bool) {
    f.writes_ilean.store(prev_ilean, Ordering::Release);
    f.active.fetch_sub(1, Ordering::Release);
}

impl Drop for BatchFrontendGuard {
    fn drop(&mut self) {
        if let Some(b) = &self.0 {
            leave_batch(&b.flags, b.prev_ilean);
        }
    }
}

/// `run_frontend` runs for no editor until the guard is dropped. Not when it saves an incremental
/// snapshot (`--save-incremental`: `drop_trees` false), which keeps every command's trees.
pub fn enter_batch(writes_ilean: bool, drop_trees: bool) -> BatchFrontendGuard {
    let flags = flags();
    if !drop_trees {
        return BatchFrontendGuard(None);
    }
    let prev_ilean = flags.writes_ilean.swap(writes_ilean, Ordering::AcqRel);
    flags.active.fetch_add(1, Ordering::AcqRel);
    let its = flags.clone();
    BatchFrontendGuard(Some(InBatch {
        flags,
        prev_ilean,
        _if_left: slean_base::scoped::if_left(move || leave_batch(&its, prev_ilean)),
    }))
}

/// Held while Lean's own code reads the info trees of what it elaborates (`#info_trees`, `#eval`,
/// `try?`, `autoTry`, Verso's highlighting), on every thread of the frontend.
pub struct FullInfoGuard {
    flags: std::sync::Arc<Flags>,
    _if_left: slean_base::scoped::IfLeft,
}

impl Drop for FullInfoGuard {
    fn drop(&mut self) {
        self.flags.full_info_depth.fetch_sub(1, Ordering::Release);
    }
}

pub fn enter_full_info() -> FullInfoGuard {
    let flags = flags();
    flags.full_info_depth.fetch_add(1, Ordering::AcqRel);
    let its = flags.clone();
    let end = move || _ = its.full_info_depth.fetch_sub(1, Ordering::Release);
    let _if_left = slean_base::scoped::if_left(end);
    FullInfoGuard { flags, _if_left }
}

/// Whether any [`FullInfoGuard`] is currently active.
#[inline]
pub fn in_full_info() -> bool {
    FLAGS.with(|f| f.full_info_depth.load(Ordering::Acquire) > 0)
}

/// Whether we are running inside a non-LSP batch `run_frontend` call.
#[inline]
pub fn is_batch() -> bool {
    FLAGS.with(|f| f.active.load(Ordering::Acquire) > 0)
}

/// Whether the active batch `run_frontend` call writes an `.ilean` file (`-i`).
#[inline]
pub fn writes_ilean() -> bool {
    FLAGS.with(|f| f.writes_ilean.load(Ordering::Acquire))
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

static CMD_IN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "in"]));
static CMD_SET_OPTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "set_option"]));
static CMD_GUARD_MSGS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "guardMsgsCmd"]));

/// `getLinterValue opt` where the linter belongs to no set, or only to `set`, one of Lean's own.
fn linter_on(
    opts: &Options,
    opt: &LeanOption<Boxed<bool>>,
    set: Option<&LeanOption<Boxed<bool>>>,
) -> bool {
    let set_to = |o: &LeanOption<Boxed<bool>>| get_q(opts, o);
    set_to(opt)
        .or_else(|| set_to(o::init::LINTER_ALL.get()))
        .unwrap_or_else(|| opt.def_value().get() || set.and_then(set_to) == Some(true))
}

fn auto_try_enabled(opts: &Options) -> bool {
    use crate::lean_globals::lean::elab::tactic::auto_try as a;
    get(opts, a::AUTO_TRY_ON_EMPTY_PROOF.get())
        || get(opts, a::TACTIC_TRY_ON_EMPTY_BY.get())
        || get(opts, a::AUTO_TRY_ON_UNSOLVED_GOAL.get())
        || get(opts, a::AUTO_TRY_ON_SORRY.get())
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
        SuspiciousUnexpanderPatterns => linter_on(
            opts,
            o::builtin::LINTER_SUSPICIOUS_UNEXPANDER_PATTERNS.get(),
            None,
        ),
        CheckUnivs => linter_on(opts, o::check_univs::LINTER_CHECK_UNIVS.get(), None),
        Coe => {
            is_core_module(main_module)
                || linter_on(opts, o::coe::LINTER_DEPRECATED_COERCIONS.get(), None)
        }
        ConstructorNameAsVariable => linter_on(
            opts,
            o::constructor_as_variable::LINTER_CONSTRUCTOR_NAME_AS_VARIABLE.get(),
            None,
        ),
        DefProp => linter_on(opts, o::def_prop::LINTER_DEF_PROP.get(), None),
        DocsOnAlt => linter_on(opts, o::docs_on_alt::LINTER_TACTIC_DOCS_ON_ALT.get(), None),
        DupNamespace => linter_on(
            opts,
            o::extra::dup_namespace::LINTER_EXTRA_DUP_NAMESPACE.get(),
            Some(o::init::LINTER_EXTRA.get()),
        ),
        UnnecessarySeqFocus => linter_on(
            opts,
            o::extra::unnecessary_seq_focus::LINTER_EXTRA_UNNECESSARY_SEQ_FOCUS.get(),
            Some(o::init::LINTER_EXTRA.get()),
        ),
        UnreachableTactic => linter_on(
            opts,
            o::extra::unreachable_tactic::LINTER_EXTRA_UNREACHABLE_TACTIC.get(),
            Some(o::init::LINTER_EXTRA.get()),
        ),
        UnusedDecidableInType => linter_on(
            opts,
            o::extra::unused_decidable_in_type::LINTER_EXTRA_UNUSED_DECIDABLE_IN_TYPE.get(),
            Some(o::init::LINTER_EXTRA.get()),
        ),
        GlobalAttributeIn => true,
        InternalModule => linter_on(
            opts,
            o::internal_module::LINTER_CORE_INTERNAL_INTERNAL_MODULE.get(),
            Some(o::init::LINTER_CORE_INTERNAL.get()),
        ),
        IndexVariables => linter_on(opts, o::list::LINTER_INDEX_VARIABLES.get(), None),
        ListVariables => linter_on(opts, o::list::LINTER_LIST_VARIABLES.get(), None),
        MissingDocs => linter_on(opts, o::missing_docs::LINTER_MISSING_DOCS.get(), None),
        Omit => linter_on(opts, o::omit::LINTER_OMIT.get(), None),
        TacticCheckInstances => linter_on(
            opts,
            o::tactic_type_check::LINTER_TACTIC_CHECK_INSTANCES.get(),
            None,
        ),
        UnusedSimpArgs => linter_on(
            opts,
            crate::lean_globals::lean::elab::tactic::simp::UNUSED_SIMP_ARGS.get(),
            None,
        ),
        UnusedVariables => linter_on(
            opts,
            o::unused_variables::LINTER_UNUSED_VARIABLES.get(),
            None,
        ),
    };
    Some(on)
}

/// Whether `opts` sets any non-builtin `linter.*` boolean option to `true` (which could be a
/// user-registered linter set enabling one of the default-off built-in linters).
pub fn has_unknown_true_linter_opt(opts: &Options) -> bool {
    use lean_types::lean::data::kv_map::DataValue;
    use slean_rt::containers::TreeMapExt as _;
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
        let known = [
            o::init::LINTER_ALL.get(),
            o::init::LINTER_EXTRA.get(),
            o::init::LINTER_CORE_INTERNAL.get(),
            o::builtin::LINTER_SUSPICIOUS_UNEXPANDER_PATTERNS.get(),
            o::check_univs::LINTER_CHECK_UNIVS.get(),
            o::coe::LINTER_DEPRECATED_COERCIONS.get(),
            o::constructor_as_variable::LINTER_CONSTRUCTOR_NAME_AS_VARIABLE.get(),
            o::def_prop::LINTER_DEF_PROP.get(),
            o::docs_on_alt::LINTER_TACTIC_DOCS_ON_ALT.get(),
            o::extra::dup_namespace::LINTER_EXTRA_DUP_NAMESPACE.get(),
            o::extra::unnecessary_seq_focus::LINTER_EXTRA_UNNECESSARY_SEQ_FOCUS.get(),
            o::extra::unreachable_tactic::LINTER_EXTRA_UNREACHABLE_TACTIC.get(),
            o::extra::unused_decidable_in_type::LINTER_EXTRA_UNUSED_DECIDABLE_IN_TYPE.get(),
            o::internal_module::LINTER_CORE_INTERNAL_INTERNAL_MODULE.get(),
            o::list::LINTER_INDEX_VARIABLES.get(),
            o::list::LINTER_LIST_VARIABLES.get(),
            o::missing_docs::LINTER_MISSING_DOCS.get(),
            o::omit::LINTER_OMIT.get(),
            o::tactic_type_check::LINTER_TACTIC_CHECK_INSTANCES.get(),
            crate::lean_globals::lean::elab::tactic::simp::UNUSED_SIMP_ARGS.get(),
            o::unused_variables::LINTER_UNUSED_VARIABLES.get(),
            o::unused_variables::LINTER_UNUSED_VARIABLES_FUN_ARGS.get(),
            o::unused_variables::LINTER_UNUSED_VARIABLES_PATTERN_VARS.get(),
            o::unused_variables::LINTER_UNUSED_VARIABLES_ANALYZE_TACTICS.get(),
            o::deprecated::DEPRECATED.get(),
            o::deprecated::LINTER_DEPRECATED_DEPRECATED_TARGET.get(),
            o::ambiguous_open::LINTER_AMBIGUOUS_OPEN.get(),
            o::extra::dup_namespace::LINTER_EXTRA_DUP_NAMESPACE_CONSECUTIVE_ONLY.get(),
        ];
        !known.iter().any(|opt| k == opt.name())
    })
}
