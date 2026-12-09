//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTree/Main.lean` (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0): the info-tree API the elaborators and tactics call. The monad-generic
//! pilot (PORT-DESIGN.md, spec 023 DEC-1), in safe Rust over lean-types (SAFETY.md tier 3); calls
//! into compiled Lean go through lean-calls.
//!
//! Lean's functions are generic over `[MonadInfoTree m]` (with `MonadFinally`, `MonadEnv`, ...).
//! Here each is written once, generic over the Rust trait [`InfoTreeM`] (static dispatch, no
//! dictionaries), implemented by the monad handles whose state holds the info state: `CoreM`, and
//! `MetaM`, `TermElabM` and `TacticM` through their `CoreM` layer, as Lean's lifting instance
//! does, and `CommandElabM`. `MonadFinally.tryFinally'` becomes running the action, then the
//! finalizer on its outcome.

use lean_calls::lean::data::persistent_array as pa;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{
    CompletionInfo, ElabInfo, Info, InfoState, InfoTree, MacroExpansionInfo, PartialContextInfo,
    TermInfo,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::{CommandM, CoreM, MetaM, TacticM, TermM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `MonadInfoTree m` (Lean/Elab/InfoTree/Types.lean).
pub trait InfoTreeM {
    fn get_info_state(&self) -> InfoState;
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState);
}

/// `instance : MonadInfoTree CoreM` (Lean/CoreM.lean): `Core.State.infoState`.
impl InfoTreeM for CoreM<'_> {
    fn get_info_state(&self) -> InfoState {
        self.with_state(|s| s.info_state().clone())
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        self.state().update(|s| {
            let i = s.info_state().clone();
            s.with_info_state(f(i))
        })
    }
}

/// `MetaM`, `TermElabM` and `TacticM` lift `CoreM`'s instance.
impl InfoTreeM for MetaM<'_> {
    fn get_info_state(&self) -> InfoState {
        self.inner().get_info_state()
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        self.inner_mut().modify_info_state(f)
    }
}
impl InfoTreeM for TermM<'_> {
    fn get_info_state(&self) -> InfoState {
        self.inner().get_info_state()
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        self.inner_mut().modify_info_state(f)
    }
}
impl InfoTreeM for TacticM<'_> {
    fn get_info_state(&self) -> InfoState {
        self.inner().get_info_state()
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        self.inner_mut().modify_info_state(f)
    }
}

/// `instance : MonadInfoTree CommandElabM` (Lean/Elab/Command.lean): `Command.State.infoState`.
impl InfoTreeM for CommandM<'_> {
    fn get_info_state(&self) -> InfoState {
        self.with_state(|s| s.info_state().clone())
    }
    fn modify_info_state(&mut self, f: impl FnOnce(InfoState) -> InfoState) {
        self.state().update(|s| {
            let i = s.info_state().clone();
            s.with_info_state(f(i))
        })
    }
}

type Trees = PersistentArray<InfoTree>;

/// `modifyInfoTrees f` (private in Lean).
fn modify_info_trees<M: InfoTreeM>(m: &mut M, f: impl FnOnce(Trees) -> Trees) {
    m.modify_info_state(|s| {
        let trees = s.trees().clone();
        s.with_trees(f(trees))
    })
}

/// `getResetInfoTrees`: the current trees, which are reset to none.
pub fn get_reset_info_trees<M: InfoTreeM>(m: &mut M) -> Trees {
    let trees = m.get_info_state().trees().clone();
    modify_info_trees(m, |_| pa::empty());
    trees
}

/// `pushInfoTree t`.
pub fn push_info_tree<M: InfoTreeM>(m: &mut M, t: InfoTree) {
    if m.get_info_state().enabled() {
        modify_info_trees(m, |ts| pa::push(ts, t));
    }
}

/// `pushInfoLeaf t`.
pub fn push_info_leaf<M: InfoTreeM>(m: &mut M, t: Info) {
    if m.get_info_state().enabled() {
        push_info_tree(m, InfoTree::node(t, pa::empty()));
    }
}

/// `addCompletionInfo info`.
pub fn add_completion_info<M: InfoTreeM>(m: &mut M, info: CompletionInfo) {
    push_info_leaf(m, Info::of_completion_info(info));
}

/// `enableInfoTree flag`.
pub fn enable_info_tree<M: InfoTreeM>(m: &mut M, flag: bool) {
    m.modify_info_state(|s| s.with_enabled(flag));
}

/// `getInfoTrees`.
pub fn get_info_trees<M: InfoTreeM>(m: &M) -> Trees {
    m.get_info_state().trees().clone()
}

/// What `withInfoContext'`'s `mkInfo` yields: `Sum Info MVarId`.
pub enum InfoOrHole {
    Info(Info),
    Hole(MVarId),
}

/// `withInfoContext' x mkInfo mkInfoOnError`: the trees `x` pushes become the children of a node
/// with `mkInfo`'s info (or a hole), or `mkInfoOnError`'s when `x` fails.
pub fn with_info_context_<M: InfoTreeM, A>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<A, Exception>,
    mk_info: impl FnOnce(&mut M, &A) -> Result<InfoOrHole, Exception>,
    mk_info_on_error: impl FnOnce(&mut M) -> Result<Info, Exception>,
) -> Result<A, Exception> {
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = get_reset_info_trees(m);
    let r = x(m);
    let info = match &r {
        Err(_) => InfoOrHole::Info(mk_info_on_error(m)?),
        Ok(a) => mk_info(m, a)?,
    };
    modify_info_trees(m, |trees| match info {
        InfoOrHole::Info(info) => pa::push(trees_saved, InfoTree::node(info, trees)),
        InfoOrHole::Hole(mvar_id) => pa::push(trees_saved, InfoTree::hole(mvar_id)),
    });
    r
}

/// `withInfoTreeContext x mkInfoTree`: saves the trees `t₀`, runs `x` (pushing `t₁`), then sets
/// the trees to `t₀.push (← mkInfoTree t₁)`.
pub fn with_info_tree_context<M: InfoTreeM, A>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<A, Exception>,
    mk_info_tree: impl FnOnce(&mut M, Trees) -> Result<InfoTree, Exception>,
) -> Result<A, Exception> {
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = get_reset_info_trees(m);
    let r = x(m);
    let trees = m.get_info_state().trees().clone();
    let tree = mk_info_tree(m, trees)?;
    modify_info_trees(m, |_| pa::push(trees_saved, tree));
    r
}

/// `withInfoContext x mkInfo`: runs `x` as a new child node with header `mkInfo`.
pub fn with_info_context<M: InfoTreeM, A>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<A, Exception>,
    mk_info: impl FnOnce(&mut M) -> Result<Info, Exception>,
) -> Result<A, Exception> {
    with_info_tree_context(m, x, |m, trees| Ok(InfoTree::node(mk_info(m)?, trees)))
}

/// `withSavedPartialInfoContext x ctx?` (private in Lean): the trees `x` pushes, with the info
/// holes substituted, each wrapped in `ctx?`'s context when it gives one, are appended to the
/// saved ones. `ctx` runs once per tree, as in Lean.
pub fn with_saved_partial_info_context<M: InfoTreeM, A>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<A, Exception>,
    mut ctx: impl FnMut(&mut M) -> Result<Option<PartialContextInfo>, Exception>,
) -> Result<A, Exception> {
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = get_reset_info_trees(m);
    let r = x(m);
    let st = m.get_info_state();
    let mut trees: Trees = pa::empty();
    for tree in pa::to_array(st.trees()).iter() {
        let tree =
            lean_calls::lean::elab::info_tree::basic::substitute(tree.clone(), st.assignment());
        let tree = match ctx(m)? {
            None => tree,
            Some(c) => InfoTree::context(c, tree),
        };
        trees = pa::push(trees, tree);
    }
    modify_info_trees(m, |_| pa::append(trees_saved, &trees));
    r
}

/// `withEnableInfoTree flag x`.
pub fn with_enable_info_tree<M: InfoTreeM, A>(
    m: &mut M,
    flag: bool,
    x: impl FnOnce(&mut M) -> Result<A, Exception>,
) -> Result<A, Exception> {
    let saved = m.get_info_state().enabled();
    enable_info_tree(m, flag);
    let r = x(m);
    enable_info_tree(m, saved);
    r
}

/// `withMacroExpansionInfo stx output x` (`MonadLCtx`: the local context of `MetaM` and above).
pub fn with_macro_expansion_info<A>(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    output: &Syntax,
    x: impl FnOnce(&mut MetaM<'_>) -> Result<A, Exception>,
) -> Result<A, Exception> {
    let lctx = m.ctx().lctx().clone();
    let (stx, output) = (stx.clone(), output.clone());
    with_info_context(m, x, move |_| {
        Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
            lctx, stx, output,
        )))
    })
}

// ----- CoreM -----

/// `LocalContext.empty`, a constant of Lean.LocalContext.
fn empty_lctx() -> LocalContext {
    lean_calls::lean::local_context::EMPTY.get().clone()
}

/// `mkConstWithLevelParams n` at `CoreM` (Lean/MonadEnv.lean): `getConstVal`, then the constant
/// at its own universe parameters.
pub fn mk_const_with_level_params(m: &mut CoreM<'_>, n: &Name) -> Result<Expr, Exception> {
    let env = m.with_state(|s| s.env().clone());
    let val = lean_calls::lean::environment::find_const_val_q(env, n.clone(), false);
    let Some(val) = val.get() else {
        // The error path of `getConstVal`, as this module's compiled code specializes it.
        let r = lean_calls::lean::elab::info_tree::main::throw_unknown_constant_at_add_const_info(
            m,
            n.clone(),
        )?;
        unreachable!("throwUnknownConstant returned {r:?}");
    };
    let levels: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    Ok(Expr::r#const(n.clone(), List::from_vec(levels)))
}

/// `addConstInfo stx n expectedType?` at `CoreM`.
pub fn add_const_info(
    m: &mut CoreM<'_>,
    stx: &Syntax,
    n: &Name,
    expected_type: Option<&Expr>,
) -> Result<(), Exception> {
    let expr = mk_const_with_level_params(m, n)?;
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        empty_lctx(),
        LOption::from_option(expected_type.cloned()),
        expr,
        false,
        false,
    );
    push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `realizeGlobalConstNoOverloadWithInfo id expectedType?`: resolves an identifier to a unique
/// constant, recording it in the info tree.
pub fn realize_global_const_no_overload_with_info(
    m: &mut CoreM<'_>,
    id: &Syntax,
    expected_type: Option<&Expr>,
) -> Result<Name, Exception> {
    let n =
        lean_calls::lean::reserved_name_action::realize_global_const_no_overload(m, id.clone())?;
    if m.get_info_state().enabled() {
        add_const_info(m, id, &n, expected_type)?;
    }
    Ok(n)
}

/// `realizeGlobalConstWithInfos id expectedType?`.
pub fn realize_global_const_with_infos(
    m: &mut CoreM<'_>,
    id: &Syntax,
    expected_type: Option<&Expr>,
) -> Result<List<Name>, Exception> {
    let ns = lean_calls::lean::reserved_name_action::realize_global_const(m, id.clone())?;
    if m.get_info_state().enabled() {
        for n in ns.iter() {
            add_const_info(m, id, n, expected_type)?;
        }
    }
    Ok(ns)
}

/// `realizeGlobalNameWithInfos ref id`.
pub fn realize_global_name_with_infos(
    m: &mut CoreM<'_>,
    r#ref: &Syntax,
    id: &Name,
) -> Result<List<Prod<Name, List<lean_obj::LString>>>, Exception> {
    let ns = lean_calls::lean::reserved_name_action::realize_global_name(m, id.clone())?;
    if m.get_info_state().enabled() {
        for p in ns.iter() {
            add_const_info(m, r#ref, p.fst(), None)?;
        }
    }
    Ok(ns)
}

// ----- The compiled entries (ports.txt) -----

/// `realizeGlobalConstNoOverloadWithInfo`'s entry.
pub fn realize_global_const_no_overload_with_info_entry(
    m: &mut CoreM<'_>,
    id: Syntax,
    expected_type: LOption<Expr>,
) -> Result<Name, Exception> {
    realize_global_const_no_overload_with_info(m, &id, expected_type.get())
}

/// `realizeGlobalConstWithInfos`'s entry.
pub fn realize_global_const_with_infos_entry(
    m: &mut CoreM<'_>,
    id: Syntax,
    expected_type: LOption<Expr>,
) -> Result<List<Name>, Exception> {
    realize_global_const_with_infos(m, &id, expected_type.get())
}

/// `realizeGlobalNameWithInfos`'s entry.
pub fn realize_global_name_with_infos_entry(
    m: &mut CoreM<'_>,
    r#ref: Syntax,
    id: Name,
) -> Result<List<Prod<Name, List<lean_obj::LString>>>, Exception> {
    realize_global_name_with_infos(m, &r#ref, &id)
}

/// `modifyInfoState fun s => { s with trees := s.trees ++ trees }`.
pub(crate) fn append_info_trees<M: InfoTreeM>(m: &mut M, trees: Trees) {
    modify_info_trees(m, move |t| pa::append(t, &trees));
}
