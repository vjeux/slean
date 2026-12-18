//! Port of Lean v4.35.0's `src/Lean/Linter/Extra/UnnecessarySeqFocus.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the off-by-default `linter.extra.unnecessarySeqFocus`,
//! which flags `tac1 <;> tac2` where `tac1` left a single goal.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::{Name, PosRawApi as _, Syntax, SyntaxView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{Info, InfoTree, InfoTreeView, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::MessageData;
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt;
use slean_rt::containers::tree_set::TreeSetExt;
use std::collections::BTreeMap;

type R<T> = Result<T, Exception>;

/// A generic `CommandElabM` action (built over CommandElabM's instances) run on the handle.
fn run_command_action<T: lean_obj::Value>(m: &mut CommandM<'_>, act: Obj) -> R<T> {
    <lean_obj::closure::Closure as lean_obj::Value>::from_obj(act)
        .call(m, Vec::new())
        .map(lean_obj::Value::from_obj)
        .map_err(lean_obj::Value::from_obj)
}

/// `getLinterOptions` at `CommandElabM`.
fn get_linter_options(m: &mut CommandM<'_>) -> R<LinterOptions> {
    let act = crate::elab::linter::init::generic_entries::get_linter_options(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    run_command_action(m, act)
}

/// `getInfoTrees` at `CommandElabM`.
fn get_info_trees(m: &mut CommandM<'_>) -> R<PersistentArray<InfoTree>> {
    let act = crate::elab::info_tree::main::get_info_trees_entry(
        crate::lean_globals::lean::elab::command::INST_MONAD_INFO_TREE_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    run_command_action(m, act)
}

/// `logLintIf linterOption stx msg` at `CommandElabM`.
fn log_lint_if(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> R<Obj> {
    let act = crate::elab::linter::init::generic_entries::log_lint_if(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M
            .get()
            .clone(),
        lean_obj::Value::from_obj(opt),
        stx,
        msg,
    );
    run_command_action(m, act)
}

lean_obj::global! {
    /// `linter.extra.unnecessarySeqFocus : Lean.Option Bool`.
    pub static LINTER_UNNECESSARY_SEQ_FOCUS: Obj = "l_Lean_Linter_Extra_linter_extra_unnecessarySeqFocus";
    /// `multigoalKindsRef : IO.Ref NameSet`.
    pub static MULTIGOAL_KINDS_REF: Obj = "l_Lean_Linter_Extra_UnnecessarySeqFocus_multigoalKindsRef";
}

fn kinds_ref() -> lean_obj::monad::LeanRef<TreeSet<Name>> {
    lean_obj::monad::LeanRef::<TreeSet<Name>>::new(MULTIGOAL_KINDS_REF.get().clone())
        .expect("multigoalKindsRef")
}

/// `addBuiltinMultigoalKind k`.
pub fn add_builtin_multigoal_kind(k: Name) {
    let r = kinds_ref();
    let s = r.get();
    r.set(s.insert(slean_rt::containers::name::quick_cmp, k));
}

/// `addBuiltinMultigoalKinds ks`.
pub fn add_builtin_multigoal_kinds(ks: &[Name]) {
    let r = kinds_ref();
    let s = ks.iter().fold(r.get(), |s, k| {
        s.insert(slean_rt::containers::name::quick_cmp, k.clone())
    });
    r.set(s);
}

/// `isMultigoalKind k`.
pub fn is_multigoal_kind(k: &Name) -> bool {
    kinds_ref()
        .get()
        .contains(slean_rt::containers::name::quick_cmp, k)
}

fn tactic_seq_focus() -> Name {
    name(&["Lean", "Parser", "Tactic", "tactic_<;>_"])
}

fn conv_seq_focus() -> Name {
    name(&["Lean", "Parser", "Tactic", "Conv", "conv_<;>_"])
}

/// `isSeqFocus k`: a `<;>` node of the `tactic` or `conv` category.
pub fn is_seq_focus(k: &Name) -> bool {
    *k == tactic_seq_focus() || *k == conv_seq_focus()
}

/// `Syntax.Range` as an ordered key.
type Key = (Nat, Nat);

fn key(r: &Range) -> Key {
    (r.start().byte_idx().clone(), r.stop().byte_idx().clone())
}

/// `Entry`: the `<;>` syntax and whether it was found unnecessary.
struct Entry {
    stx: Syntax,
    used: bool,
}

fn get_tactics(stx: &Syntax, map: &mut BTreeMap<Key, Entry>) {
    if let SyntaxView::Node { kind, args, .. } = stx.view() {
        if is_seq_focus(kind) {
            if let Some(r) = crate::data::vocab::syntax::get_range_q(stx, true).get() {
                map.insert(
                    key(r),
                    Entry {
                        stx: stx.clone(),
                        used: false,
                    },
                );
            }
        }
        for a in args.iter() {
            get_tactics(a, map);
        }
    }
}

/// `getPath i c path`: the info at the end of `path` (each step: the children count and index).
fn get_path(i: &Info, c: &PersistentArray<InfoTree>, path: &[(usize, usize)]) -> Option<Info> {
    let Some(((n, idx), rest)) = path.split_first() else {
        return Some(i.clone());
    };
    if PersistentArrayExt::size(c) != *n {
        return None;
    }
    match PersistentArrayExt::get(c, *idx)?.view() {
        InfoTreeView::Node { i, children } => get_path(i, children, rest),
        _ => None,
    }
}

fn mark_used_tactics_list(
    multigoals: &TreeSet<Name>,
    trees: &PersistentArray<InfoTree>,
    map: &mut BTreeMap<Key, Entry>,
) {
    let ts: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    for t in ts {
        mark_used_tactics(multigoals, &t, map);
    }
}

fn mark_used_tactics(multigoals: &TreeSet<Name>, t: &InfoTree, map: &mut BTreeMap<Key, Entry>) {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, TacticInfoApi as _};
    match t.view() {
        InfoTreeView::Node { i, children } => {
            if let InfoView::OfTacticInfo { i: ti } = i.view() {
                let stx = ti.to_elab_info().stx();
                if let Some(r) = crate::data::vocab::syntax::get_range_q(stx, true).get() {
                    let k = key(r);
                    if map.contains_key(&k) {
                        let kind =
                            slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
                        let path: Option<&[(usize, usize)]> = if kind == tactic_seq_focus() {
                            Some(&[(1, 0), (2, 1), (1, 0), (5, 0)])
                        } else if kind == conv_seq_focus() {
                            Some(&[
                                (1, 0),
                                (1, 0),
                                (1, 0),
                                (1, 0),
                                (1, 0),
                                (2, 1),
                                (1, 0),
                                (5, 0),
                            ])
                        } else {
                            None
                        };
                        if let Some(path) = path {
                            let first = slean_init::core_data::init::prelude::syntax_get_arg(
                                stx,
                                &Nat::small(0),
                            );
                            let ok = ti.goals_before().iter().count() == 1
                                || !multigoals.contains(
                                    slean_rt::containers::name::quick_cmp,
                                    &slean_init::core_data::init::prelude::syntax_get_kind(first),
                                );
                            let is_bad = ok
                                && match get_path(i, children, path).as_ref().map(|i2| i2.view()) {
                                    Some(InfoView::OfTacticInfo { i: t2 }) => {
                                        t2.goals_after().iter().count() == 1
                                    }
                                    _ => false,
                                };
                            if is_bad {
                                if let Some(e) = map.get_mut(&k) {
                                    e.used = true;
                                }
                            } else {
                                map.remove(&k);
                            }
                        }
                    }
                }
            }
            mark_used_tactics_list(multigoals, children, map);
        }
        InfoTreeView::Context { t, .. } => mark_used_tactics(multigoals, t, map),
        _ => {}
    }
}

/// `unnecessarySeqFocusLinter.run`'s body (`unnecessarySeqFocusLinter._lam_1`, under
/// `withSetOptionIn`).
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let lo = get_linter_options(m)?;
    let enabled = m.with_state(|st| st.info_state().enabled());
    if !(crate::elab::linter::init::get_linter_value(
        &name(&["linter", "extra", "unnecessarySeqFocus"]),
        false,
        &lo,
    ) && enabled)
    {
        return Ok(());
    }
    if m.with_state(|st| crate::data::vocab::message::has_errors(st.messages())) {
        return Ok(());
    }
    let trees = get_info_trees(m)?;
    let multigoals = kinds_ref().get();
    let mut map = BTreeMap::new();
    get_tactics(stx, &mut map);
    mark_used_tactics_list(&multigoals, &trees, &mut map);
    let mut unused: Vec<(Range, Syntax)> = Vec::new();
    for (k, e) in map.iter() {
        if e.used {
            let s1 = slean_init::core_data::init::prelude::syntax_get_arg(&e.stx, &Nat::small(1));
            let r = crate::data::vocab::syntax::get_range_q(&s1, false)
                .get()
                .cloned()
                .unwrap_or_else(|| {
                    use lean_types::init::prelude::PosRaw;
                    Range::mk(PosRaw::mk(k.0.clone()), PosRaw::mk(k.1.clone()))
                });
            unused.push((r, s1));
        }
    }
    unused.sort_by(|a, b| {
        let (sa, ea) = key(&a.0);
        let (sb, eb) = key(&b.0);
        sa.cmp(&sb).then(eb.cmp(&ea))
    });
    let mut last: Key = (Nat::small(0), Nat::small(0));
    for (r, s1) in unused {
        let (start, stop) = key(&r);
        if last.0 <= start && stop <= last.1 {
            continue;
        }
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice",
        ));
        log_lint_if(m, LINTER_UNNECESSARY_SEQ_FOCUS.get().clone(), s1, msg)?;
        last = (start, stop);
    }
    Ok(())
}

/// Port entries of the unnecessary-`<;>` linter.
pub mod entries {
    use super::*;

    /// `addBuiltinMultigoalKind` (IO).
    #[lean_obj::lean_export(
        "Lean.Linter.Extra.UnnecessarySeqFocus.addBuiltinMultigoalKind",
        io,
        boxed
    )]
    pub fn add_builtin_multigoal_kind(
        k: Name,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_builtin_multigoal_kind(k);
        Ok(())
    }
    /// `addBuiltinMultigoalKinds` (IO).
    #[lean_obj::lean_export(
        "Lean.Linter.Extra.UnnecessarySeqFocus.addBuiltinMultigoalKinds",
        io,
        boxed
    )]
    pub fn add_builtin_multigoal_kinds(
        ks: &LArray<Name>,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_builtin_multigoal_kinds(&ks.iter().cloned().collect::<Vec<_>>());
        Ok(())
    }
    /// `isMultigoalKind` (BaseIO).
    #[lean_obj::lean_export("Lean.Linter.Extra.UnnecessarySeqFocus.isMultigoalKind", world, boxed)]
    pub fn is_multigoal_kind(k: &Name) -> bool {
        super::is_multigoal_kind(k)
    }
    /// `isSeqFocus`.
    #[lean_obj::lean_export("Lean.Linter.Extra.UnnecessarySeqFocus.isSeqFocus", boxed)]
    pub fn is_seq_focus(k: &Name) -> bool {
        super::is_seq_focus(k)
    }
    /// `unnecessarySeqFocusLinter._lam_1` (the linter body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "Lean.Linter.Extra.UnnecessarySeqFocus.unnecessarySeqFocusLinter._lam_1",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_1(m: &mut CommandM<'_>, stx: Obj) -> R<Obj> {
        super::run(m, &Syntax::from_obj(stx)).map(|()| Obj::boxed(0))
    }
}
