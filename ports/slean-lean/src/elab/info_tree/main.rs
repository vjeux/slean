//! Port of Lean v4.37.0's `src/Lean/Elab/InfoTree/Main.lean` (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0): the info-tree API the elaborators and tactics call. The monad-generic
//! pilot (spec 023 DEC-1), in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! Lean's functions are generic over `[MonadInfoTree m]` (with `MonadFinally`, `MonadEnv`, ...).
//! Here each is written once, generic over the Rust trait [`InfoTreeM`] (static dispatch, no
//! dictionaries), implemented by the monad handles whose state holds the info state: `CoreM`, and
//! `MetaM`, `TermElabM` and `TacticM` through their `CoreM` layer, as Lean's lifting instance
//! does, and `CommandElabM`. `MonadFinally.tryFinally'` becomes running the action, then the
//! finalizer on its outcome.

use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::RecordedDepsApi as _;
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
/// `DoElabM` (a reader over `TermElabM`) lifts it too.
impl InfoTreeM for lean_types::monad::DoElabM<'_> {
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
    modify_info_trees(m, |_| {
        ::lean_obj::retype(crate::data::data::persistent_array::empty())
    });
    trees
}

/// `pushInfoTree t`.
pub fn push_info_tree<M: InfoTreeM>(m: &mut M, t: InfoTree) {
    if m.get_info_state().enabled() {
        modify_info_trees(m, |ts| crate::data::data::persistent_array::push(ts, t));
    }
}

/// `pushInfoLeaf t`.
pub fn push_info_leaf<M: InfoTreeM>(m: &mut M, t: Info) {
    // spec 023 FR8: in non-LSP batch mode, skip LSP-only leaves (`CompletionInfo`,
    // `ChoiceResolutionInfo`, `ErrorNameInfo`, `UserWidgetInfo`) that no linter or `.ilean` reads.
    if crate::elab::info_tree::batch::elide_lsp_only_leaves()
        && crate::elab::info_tree::batch::is_lsp_only_leaf(&t)
    {
        return;
    }
    if m.get_info_state().enabled() {
        push_info_tree(
            m,
            InfoTree::node(
                t,
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ),
        );
    }
}

/// `addCompletionInfo info`.
pub fn add_completion_info<M: InfoTreeM>(m: &mut M, info: CompletionInfo) {
    if crate::elab::info_tree::batch::elide_lsp_only_leaves() {
        return;
    }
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
        InfoOrHole::Info(info) => {
            crate::data::data::persistent_array::push(trees_saved, InfoTree::node(info, trees))
        }
        InfoOrHole::Hole(mvar_id) => {
            crate::data::data::persistent_array::push(trees_saved, InfoTree::hole(mvar_id))
        }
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
    modify_info_trees(m, |_| {
        crate::data::data::persistent_array::push(trees_saved, tree)
    });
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
    let mut trees: Trees = ::lean_obj::retype(crate::data::data::persistent_array::empty());
    for tree in crate::data::data::persistent_array::to_array(st.trees()).iter() {
        let tree = crate::elab::info_tree::basic::substitute(tree.clone(), st.assignment());
        let tree = match ctx(m)? {
            None => tree,
            Some(c) => InfoTree::context(c, tree),
        };
        trees = crate::data::data::persistent_array::push(trees, tree);
    }
    modify_info_trees(m, |_| {
        crate::data::data::persistent_array::append(trees_saved, &trees)
    });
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
    crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone()
}

/// `mkConstWithLevelParams n` at `CoreM` (Lean/MonadEnv.lean): `getConstVal`, then the constant
/// at its own universe parameters.
pub fn mk_const_with_level_params(m: &mut CoreM<'_>, n: &Name) -> Result<Expr, Exception> {
    let env = m.with_state(|s| s.env().clone());
    let val = crate::env::environment::find_const_val_q(env, n.clone(), false);
    let Some(val) = val.get() else {
        // The error path of `getConstVal`.
        return crate::core::rt::monad_env::throw_unknown_constant(m, n.clone());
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
    let n = crate::meta::reserved_name_action::realize_global_const_no_overload(m, id.clone())?;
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
    let ns = crate::meta::reserved_name_action::realize_global_const(m, id.clone())?;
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
    let ns = crate::meta::reserved_name_action::realize_global_name(m, id.clone())?;
    if m.get_info_state().enabled() {
        for p in ns.iter() {
            add_const_info(m, r#ref, p.fst(), None)?;
        }
    }
    Ok(ns)
}

// ----- The compiled entries (ports.txt) -----

/// `realizeGlobalConstNoOverloadWithInfo`'s entry.
#[lean_obj::lean_export("Lean.Elab.realizeGlobalConstNoOverloadWithInfo", boxed)]
pub fn realize_global_const_no_overload_with_info_entry(
    m: &mut CoreM<'_>,
    id: Syntax,
    expected_type: LOption<Expr>,
) -> Result<Name, Exception> {
    realize_global_const_no_overload_with_info(m, &id, expected_type.get())
}

/// `realizeGlobalConstWithInfos`'s entry.
#[lean_obj::lean_export("Lean.Elab.realizeGlobalConstWithInfos", boxed)]
pub fn realize_global_const_with_infos_entry(
    m: &mut CoreM<'_>,
    id: Syntax,
    expected_type: LOption<Expr>,
) -> Result<List<Name>, Exception> {
    realize_global_const_with_infos(m, &id, expected_type.get())
}

/// `realizeGlobalNameWithInfos`'s entry.
#[lean_obj::lean_export("Lean.Elab.realizeGlobalNameWithInfos", boxed)]
pub fn realize_global_name_with_infos_entry(
    m: &mut CoreM<'_>,
    r#ref: Syntax,
    id: Name,
) -> Result<List<Prod<Name, List<lean_obj::LString>>>, Exception> {
    realize_global_name_with_infos(m, &r#ref, &id)
}

/// `CommandContextInfo.save` at `MetaM` (and the monads above it): the environment, file map,
/// metavariable context, options, current namespace, open declarations and name generator, no
/// command environment (Lean source: src/Lean/Elab/InfoTree/Main.lean). Added by elab-decl.
pub fn command_context_info_save_meta(
    m: &MetaM<'_>,
) -> lean_types::lean::elab::info_tree::types::CommandContextInfo {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi as _,
    };
    use lean_types::lean::meta::basic::StateApi as _;
    let cold = m.inner().ctx().to_cold().clone();
    let (env, ngen) = m
        .inner()
        .with_state(|s| (s.env().clone(), s.ngen().clone()));
    let mctx = m.with_state(|s| s.mctx().clone());
    CommandContextInfo::mk(
        env,
        LOption::none(),
        cold.file_map().clone(),
        mctx,
        cold.options().clone(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        ngen,
    )
}

/// `withSaveInfoContext x` at `TermElabM`: when info trees are enabled, the trees `x` pushes, each
/// substituted with the info state's assignment and wrapped in the command context saved at the
/// end, appended to the trees from before `x` (also when `x` fails; Lean source:
/// src/Lean/Elab/InfoTree/Main.lean). Added by elab-decl.
pub fn with_save_info_context_term<A>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> Result<A, Exception>,
) -> Result<A, Exception> {
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let saved = get_reset_info_trees(m);
    let r = x(m);
    let st = m.get_info_state();
    let mut out = saved;
    for tree in crate::data::data::persistent_array::to_array(st.trees()).iter() {
        let tree = crate::elab::info_tree::basic::substitute(tree.clone(), st.assignment());
        let ctx = command_context_info_save_meta(m.inner());
        out = crate::data::data::persistent_array::push(
            out,
            InfoTree::context(PartialContextInfo::command_ctx(ctx), tree),
        );
    }
    modify_info_trees(m, |_| out);
    r
}

/// `modifyInfoState fun s => { s with trees := s.trees ++ trees }`.
pub(crate) fn append_info_trees<M: InfoTreeM>(m: &mut M, trees: Trees) {
    modify_info_trees(m, move |t| {
        crate::data::data::persistent_array::append(t, &trees)
    });
}

// ---------------------------------------------------------------------------------------------
// Formatting (`Info.format` and its parts)

type Format = lean_types::init::data::format::basic::Format;
use lean_obj::{LString, Nat};

fn ftext(s: &str) -> Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    Format::text(LString::new(s))
}

fn fapp(a: Format, b: Format) -> Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    Format::append(a, b)
}

fn fname(n: Name) -> Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    Format::text(slean_init::core_data::init::data::to_string::name::name_to_string(n, true))
}

fn fnat(n: &Nat) -> Format {
    ftext(&n.to_string())
}

/// `formatStxRange.fmtPos ctx pos info` (private in Lean): the position `⟨line, column⟩`, marked
/// `†` for synthetic syntax (`†!` when canonical).
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.formatStxRange.fmtPos",
    boxed
)]
pub fn format_stx_range_fmt_pos(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    pos: &lean_types::init::prelude::PosRaw,
    info: &lean_types::init::prelude::SourceInfo,
) -> Format {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::data::position::PositionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    let fmap = ctx.to_command_context_info().file_map().clone();
    let p = crate::data::data::position::to_position(fmap, pos);
    let f = fapp(
        fapp(
            fapp(fapp(ftext("⟨"), fnat(p.line())), ftext(", ")),
            fnat(p.column()),
        ),
        ftext("⟩"),
    );
    match info.view() {
        SourceInfoView::Original { .. } => f,
        SourceInfoView::Synthetic {
            canonical: true, ..
        } => fapp(f, ftext("†!")),
        _ => fapp(f, ftext("†")),
    }
}

/// `formatStxRange ctx stx` (private in Lean): `start-end` of `stx` (positions `fmtPos`).
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.formatStxRange", boxed)]
pub fn format_stx_range(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    stx: &Syntax,
) -> Format {
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned();
    let pos = pos.unwrap_or_else(|| {
        <lean_types::init::prelude::PosRaw as lean_types::init::prelude::PosRawApi>::mk(
            Nat::from_u64(0),
        )
    });
    let end = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
        .unwrap_or_else(|| pos.clone());
    let head = slean_init::core_data::init::prelude::syntax_get_head_info(stx);
    let tail = slean_init::core_data::init::meta::defs::syntax_get_tail_info(stx);
    let a = format_stx_range_fmt_pos(ctx.clone(), &pos, &head);
    fapp(
        fapp(a, ftext("-")),
        format_stx_range_fmt_pos(ctx, &end, &tail),
    )
}

/// `formatElabInfo ctx info` (private in Lean): the syntax range, and ` @ elaborator` when there
/// is one.
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.formatElabInfo")]
pub fn format_elab_info(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: ElabInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::ElabInfoApi as _;
    let range = format_stx_range(ctx, info.stx());
    let elab = info.elaborator().clone();
    if matches!(elab.view(), lean_types::init::prelude::NameView::Anonymous) {
        range
    } else {
        fapp(fapp(range, ftext(" @ ")), fname(elab))
    }
}

/// `PartialTermInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.PartialTermInfo.format")]
pub fn partial_term_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::PartialTermInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::PartialTermInfoApi as _;
    fapp(
        ftext("[PartialTerm] @ "),
        format_elab_info(ctx, info.to_elab_info().clone()),
    )
}

/// `ChoiceInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.ChoiceInfo.format")]
pub fn choice_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::ChoiceInfo,
) -> Format {
    fapp(
        ftext("[Choice] @ "),
        format_elab_info(ctx, ElabInfo::from_obj(info.into_obj())),
    )
}

/// `FieldRedeclInfo.format ctx info` (a one-field structure: its syntax).
#[lean_obj::lean_export("Lean.Elab.FieldRedeclInfo.format", boxed)]
pub fn field_redecl_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: &lean_types::lean::elab::info_tree::types::FieldRedeclInfo,
) -> Format {
    let stx = &Syntax::from_obj(info.clone().into_obj());
    fapp(ftext("[FieldRedecl] @ "), format_stx_range(ctx, stx))
}

/// `DocInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.DocInfo.format")]
pub fn doc_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::DocInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::{DocInfoApi as _, ElabInfoApi as _};
    let elab = info.to_elab_info().clone();
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(elab.stx().clone());
    fapp(
        fapp(fapp(ftext("[Doc] "), fname(kind)), ftext(" @ ")),
        format_elab_info(ctx, elab),
    )
}

/// `ChoiceResolutionInfo.format ctx info`.

#[lean_obj::lean_export("Lean.Elab.ChoiceResolutionInfo.format")]
pub fn choice_resolution_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::ChoiceResolutionInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::ChoiceResolutionInfoApi as _;
    let stx = info.stx().clone();
    let idx = info.chosen_alt_idx().clone();
    let n = slean_init::core_data::init::prelude::syntax_get_num_args(&stx);
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(
        slean_init::core_data::init::prelude::syntax_get_arg(&stx, &idx),
    );
    let f = fapp(
        fapp(
            fapp(ftext("[ChoiceResolution] alternative "), fnat(&idx)),
            ftext(" of "),
        ),
        fnat(&n),
    );
    let f = fapp(fapp(fapp(f, ftext(" (")), fname(kind)), ftext(") @ "));
    fapp(f, format_stx_range(ctx, &stx))
}

/// `FVarAliasInfo.format info`.
#[lean_obj::lean_export("Lean.Elab.FVarAliasInfo.format")]
pub fn fvar_alias_info_format(
    info: lean_types::lean::elab::info_tree::types::FVarAliasInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::FVarAliasInfoApi as _;
    let user = slean_init::core_data::init::prelude::name_erase_macro_scopes(info.user_name());
    let id = Name::from_obj(info.id().clone().into_obj());
    let base = Name::from_obj(info.base_id().clone().into_obj());
    let f = fapp(
        fapp(fapp(ftext("[FVarAlias] "), fname(user)), ftext(": ")),
        fname(id),
    );
    fapp(fapp(f, ftext(" -> ")), fname(base))
}

/// `CustomInfo.format info`: `[CustomInfo(typeName)]`.
#[lean_obj::lean_export("Lean.Elab.CustomInfo.format")]
pub fn custom_info_format(info: lean_types::lean::elab::info_tree::types::CustomInfo) -> Format {
    use lean_types::lean::elab::info_tree::types::CustomInfoApi as _;
    let ty = slean_init::system::init::dynamic::dynamic_type_name_impl(info.value());
    fapp(fapp(ftext("[CustomInfo("), fname(ty)), ftext(")]"))
}

type IoResult<T> = core::result::Result<T, lean_types::init::system::io_error::Error>;

/// `CommandInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.CommandInfo.format", io, boxed)]
pub fn command_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::CommandInfo,
) -> IoResult<Format> {
    Ok(fapp(
        ftext("[Command] @ "),
        format_elab_info(ctx, ElabInfo::from_obj(info.into_obj())),
    ))
}

/// `OptionInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.OptionInfo.format", io, boxed)]
pub fn option_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::OptionInfo,
) -> IoResult<Format> {
    use lean_types::lean::elab::info_tree::types::OptionInfoApi as _;
    let f = fapp(
        fapp(ftext("[Option] "), fname(info.option_name().clone())),
        ftext(" @ "),
    );
    Ok(fapp(f, format_stx_range(ctx, info.stx())))
}

/// `ErrorNameInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.ErrorNameInfo.format", io, boxed)]
pub fn error_name_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::ErrorNameInfo,
) -> IoResult<Format> {
    use lean_types::lean::elab::info_tree::types::ErrorNameInfoApi as _;
    let f = fapp(
        fapp(ftext("[ErrorName] "), fname(info.error_name().clone())),
        ftext(" @ "),
    );
    Ok(fapp(f, format_stx_range(ctx, info.stx())))
}

/// `PartialContextInfo.format ctx`: `command`, `parent[name]` or `autoImplicits[#[…]]`.
#[lean_obj::lean_export("Lean.Elab.PartialContextInfo.format")]
pub fn partial_context_info_format(ctx: PartialContextInfo) -> Format {
    use lean_types::lean::elab::info_tree::types::PartialContextInfoView;
    match ctx.view() {
        PartialContextInfoView::CommandCtx { .. } => ftext("command"),
        PartialContextInfoView::ParentDeclCtx { parent_decl } => {
            let n = slean_init::core_data::init::data::to_string::name::name_to_string(
                parent_decl.clone(),
                true,
            );
            ftext(&format!("parent[{}]", n.as_str()))
        }
        PartialContextInfoView::AutoImplicitCtx { auto_implicits } => {
            // `toString autoImplicits.toList`: `[e₁, e₂]` (`Expr.dbgToString`)
            let items: Vec<String> = auto_implicits
                .iter()
                .map(|e| slean_leanobj::print::dbg_to_string(e).as_str().to_string())
                .collect();
            ftext(&format!("autoImplicits[#[{}]]", items.join(", ")))
        }
        _ => unreachable!("PartialContextInfo has three constructors"),
    }
}

/// `Info.format ctx info`: the formatter of each kind of info node.
#[lean_obj::lean_export("Lean.Elab.Info.format", io, boxed)]
pub fn info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: Info,
) -> IoResult<Format> {
    use lean_types::lean::elab::info_tree::types::InfoView as V;
    match info.view() {
        V::OfTacticInfo { i } => tactic_info_format(ctx, i.clone()),
        V::OfTermInfo { i } => term_info_format(ctx, i.clone()),
        V::OfPartialTermInfo { i } => Ok(partial_term_info_format(ctx, i.clone())),
        V::OfCommandInfo { i } => command_info_format(ctx, i.clone()),
        V::OfMacroExpansionInfo { i } => macro_expansion_info_format(&ctx, i.clone()),
        V::OfOptionInfo { i } => option_info_format(ctx, i.clone()),
        V::OfErrorNameInfo { i } => error_name_info_format(ctx, i.clone()),
        V::OfFieldInfo { i } => field_info_format(ctx, i.clone()),
        V::OfCompletionInfo { i } => completion_info_format(ctx, i.clone()),
        V::OfUserWidgetInfo { i } => Ok(crate::elab::info_tree::main::user_widget_info_format(
            i.clone(),
        )),
        V::OfCustomInfo { i } => Ok(custom_info_format(i.clone())),
        V::OfFVarAliasInfo { i } => Ok(fvar_alias_info_format(i.clone())),
        V::OfFieldRedeclInfo { i } => Ok(field_redecl_info_format(ctx, i)),
        V::OfDelabTermInfo { i } => delab_term_info_format(ctx, i.clone()),
        V::OfChoiceInfo { i } => Ok(choice_info_format(ctx, i.clone())),
        V::OfDocInfo { i } => Ok(doc_info_format(ctx, i.clone())),
        V::OfDocElabInfo { i } => Ok(doc_elab_info_format(ctx, i.clone())),
        _ => match info.view() {
            V::OfChoiceResolutionInfo { i } => Ok(choice_resolution_info_format(ctx, i.clone())),
            _ => unreachable!("Info has eighteen constructors"),
        },
    }
}

/// `InfoTree.format tree ctx?`: the tree as nested bullets (`• info`, each child on its own
/// line), contexts merged on the way down.
#[lean_obj::lean_export("Lean.Elab.InfoTree.format", io, boxed)]
pub fn info_tree_format(
    tree: InfoTree,
    ctx_q: LOption<lean_types::lean::elab::info_tree::types::ContextInfo>,
) -> IoResult<Format> {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::elab::info_tree::types::InfoTreeView;
    match tree.view() {
        InfoTreeView::Hole { mvar_id } => {
            let n = Name::from_obj(mvar_id.clone().into_obj());
            Ok(slean_init::core_data::init::data::format::basic::nest_d(
                fapp(ftext("• ?"), fname(n)),
            ))
        }
        InfoTreeView::Context { i, t } => info_tree_format(
            t.clone(),
            crate::elab::info_tree::basic::merge_into_outer_q(i.clone(), ctx_q),
        ),
        InfoTreeView::Node { i, children } => {
            let Some(ctx) = ctx_q.get().cloned() else {
                return Ok(ftext("• <context-not-available>"));
            };
            let fmt = info_format(ctx, i.clone())?;
            let children = crate::data::data::persistent_array::to_array(children);
            if children.is_empty() {
                return Ok(slean_init::core_data::init::data::format::basic::nest_d(
                    fapp(ftext("• "), fmt),
                ));
            }
            let ctx_q = crate::elab::info_tree::basic::update_context_q(ctx_q, i);
            let mut joined: Option<Format> = None;
            for c in children.iter() {
                let f = fapp(Format::line(), info_tree_format(c.clone(), ctx_q.clone())?);
                joined = Some(match joined {
                    None => f,
                    Some(acc) => fapp(acc, f),
                });
            }
            let joined = joined.expect("children are nonempty");
            Ok(slean_init::core_data::init::data::format::basic::nest_d(
                fapp(fapp(ftext("• "), fmt), joined),
            ))
        }
        _ => unreachable!("InfoTree has three constructors"),
    }
}

/// `ContextInfo.toPPContext info lctx`.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.toPPContext", boxed)]
pub fn context_info_to_pp_context(
    info: &lean_types::lean::elab::info_tree::types::ContextInfo,
    lctx: LocalContext,
) -> lean_types::lean::data::pp_context::PPContext {
    use lean_types::lean::data::pp_context::{PPContext, PPContextApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    let c = info.to_command_context_info();
    PPContext::mk(
        c.env().clone(),
        c.mctx().clone(),
        lctx,
        c.options().clone(),
        c.curr_namespace().clone(),
        c.open_decls().clone(),
    )
}

/// `ContextInfo.ppSyntax info lctx stx`: `stx` printed as a term.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.ppSyntax", io, boxed)]
pub fn context_info_pp_syntax(
    info: &lean_types::lean::elab::info_tree::types::ContextInfo,
    lctx: LocalContext,
    stx: Syntax,
) -> IoResult<Format> {
    Ok(crate::env::pp_ext::pp_term(
        context_info_to_pp_context(info, lctx),
        lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
    ))
}

/// `MacroExpansionInfo.format ctx info`: the macro call and its expansion.
#[lean_obj::lean_export("Lean.Elab.MacroExpansionInfo.format", io, boxed)]
pub fn macro_expansion_info_format(
    ctx: &lean_types::lean::elab::info_tree::types::ContextInfo,
    info: MacroExpansionInfo,
) -> IoResult<Format> {
    use lean_types::lean::elab::info_tree::types::MacroExpansionInfoApi as _;
    let stx = context_info_pp_syntax(ctx, info.lctx().clone(), info.stx().clone())?;
    let out = context_info_pp_syntax(ctx, info.lctx().clone(), info.output().clone())?;
    Ok(fapp(
        fapp(fapp(ftext("[MacroExpansion]\n"), stx), ftext("\n===>\n")),
        out,
    ))
}

/// `ContextInfo.ppGoals ctx goals`: the goals one per line (`no goals` when there are none).
#[lean_obj::lean_export("Lean.Elab.ContextInfo.ppGoals", io, boxed)]
pub fn context_info_pp_goals(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    goals: List<MVarId>,
) -> IoResult<Format> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    if goals.iter().next().is_none() {
        return Ok(ftext("no goals"));
    }
    let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![goals.into_obj()],
        0,
        |mm, caps, _| {
            let goals = List::<MVarId>::from_obj(caps[0].clone());
            let mut out: Option<Format> = None;
            for g in goals.iter() {
                let f = crate::meta::pp_goal::exports::pp_goal(mm, g).map_err(|e| e.into_obj())?;
                // `Std.Format.prefixJoin "\n"`
                let f = fapp(ftext("\n"), f);
                out = Some(match out {
                    None => f,
                    Some(acc) => fapp(acc, f),
                });
            }
            Ok(out.expect("goals are nonempty").into_obj())
        },
    );
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        k.into_obj(),
    ))
}

/// `TacticInfo.format ctx info`: the tactic's syntax and its goals before and after.
#[lean_obj::lean_export("Lean.Elab.TacticInfo.format", io, boxed)]
pub fn tactic_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::TacticInfo,
) -> IoResult<Format> {
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _, ElabInfoApi as _, TacticInfoApi as _,
    };
    let with_mctx = |m: lean_types::lean::metavar_context::MetavarContext| {
        let c = ctx.to_command_context_info().clone().with_mctx(m);
        ctx.clone().with_to_command_context_info(c)
    };
    let before = context_info_pp_goals(
        with_mctx(info.mctx_before().clone()),
        info.goals_before().clone(),
    )?;
    let after = context_info_pp_goals(
        with_mctx(info.mctx_after().clone()),
        info.goals_after().clone(),
    )?;
    let elab = info.to_elab_info().clone();
    let stx = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        elab.stx().clone(),
        LOption::none(),
        false,
    );
    let f = fapp(
        fapp(
            fapp(ftext("[Tactic] @ "), format_elab_info(ctx, elab)),
            ftext("\n"),
        ),
        stx,
    );
    Ok(fapp(
        fapp(fapp(fapp(f, ftext("\nbefore ")), before), ftext("\nafter ")),
        after,
    ))
}

/// `TermInfo.runMetaM info ctx x`: `x` under the term's local context.
#[lean_obj::lean_export("Lean.Elab.TermInfo.runMetaM", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn term_info_run_meta_m(
    info: TermInfo,
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    x: lean_obj::Obj,
) -> IoResult<lean_obj::Obj> {
    use lean_types::lean::elab::info_tree::types::TermInfoApi as _;
    crate::elab::info_tree::main::context_info_run_meta_m(ctx, info.lctx().clone(), x)
}

/// `TermInfo.format ctx info`: `[Term] e : type @ range` (the type `<failed-to-infer-type>` when
/// inference fails).
#[lean_obj::lean_export("Lean.Elab.TermInfo.format", io, boxed)]
pub fn term_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: TermInfo,
) -> IoResult<Format> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::info_tree::types::TermInfoApi as _;
    let lctx = info.lctx().clone();
    let caps = vec![info.into_obj(), ctx.clone().into_obj()];
    let k =
        Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(caps, 0, |mm, caps, _| {
            let info = TermInfo::from_obj(caps[0].clone());
            let ctx2 =
                lean_types::lean::elab::info_tree::types::ContextInfo::from_obj(caps[1].clone());
            let e = info.expr().clone();
            let ty = match crate::meta::infer_type::exports::infer_type_imp(mm, e.clone())
                .and_then(|t| crate::meta::basic_misc::exports::pp_expr(mm, t))
            {
                Ok(f) => f,
                Err(ex) => {
                    if crate::env::exception::is_interrupt(&ex)
                        || crate::env::core_m::is_runtime(ex.clone())
                    {
                        return Err(ex.into_obj());
                    }
                    ftext("<failed-to-infer-type>")
                }
            };
            let fe =
                crate::meta::basic_misc::exports::pp_expr(mm, e).map_err(|ex| ex.into_obj())?;
            let binder = if info.is_binder() {
                "(isBinder := true) "
            } else {
                ""
            };
            let f = fapp(
                fapp(fapp(fapp(ftext("[Term] "), fe), ftext(" ")), ftext(binder)),
                ftext(": "),
            );
            let f = fapp(
                fapp(fapp(f, ty), ftext(" @ ")),
                format_elab_info(ctx2.clone(), info.to_elab_info().clone()),
            );
            Ok(f.into_obj())
        });
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        k.into_obj(),
    ))
}

/// `FieldInfo.format ctx info`: `[Field] name : type := value @ range`.
#[lean_obj::lean_export("Lean.Elab.FieldInfo.format", io, boxed)]
pub fn field_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::FieldInfo,
) -> IoResult<Format> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::info_tree::types::FieldInfoApi as _;
    let lctx = info.lctx().clone();
    let caps = vec![info.into_obj(), ctx.clone().into_obj()];
    let k =
        Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(caps, 0, |mm, caps, _| {
            let info =
                lean_types::lean::elab::info_tree::types::FieldInfo::from_obj(caps[0].clone());
            let ctx2 =
                lean_types::lean::elab::info_tree::types::ContextInfo::from_obj(caps[1].clone());
            let val = info.val().clone();
            let ty = crate::meta::infer_type::exports::infer_type_imp(mm, val.clone())
                .and_then(|t| crate::meta::basic_misc::exports::pp_expr(mm, t))
                .map_err(|e| e.into_obj())?;
            let fv =
                crate::meta::basic_misc::exports::pp_expr(mm, val).map_err(|e| e.into_obj())?;
            let f = fapp(
                fapp(
                    fapp(ftext("[Field] "), fname(info.field_name().clone())),
                    ftext(" : "),
                ),
                ty,
            );
            let f = fapp(
                fapp(fapp(fapp(f, ftext(" := ")), fv), ftext(" @ ")),
                format_stx_range(ctx2.clone(), info.stx()),
            );
            Ok(f.into_obj())
        });
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        k.into_obj(),
    ))
}

/// `CompletionInfo.format ctx info`.
#[lean_obj::lean_export("Lean.Elab.CompletionInfo.format", io, boxed)]
pub fn completion_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: CompletionInfo,
) -> IoResult<Format> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::info_tree::types::CompletionInfoView;
    // `Option.format` (`format e` is `Expr.dbgToString`)
    let opt = |e: &LOption<Expr>| {
        use lean_types::OptionApi as _;
        match e.get() {
            None => ftext("none"),
            Some(e) => fapp(
                ftext("some "),
                ftext(slean_leanobj::print::dbg_to_string(e).as_str()),
            ),
        }
    };
    match info.view() {
        CompletionInfoView::Dot {
            term_info,
            expected_type_q,
        } => {
            let f = term_info_format(ctx, term_info.clone())?;
            Ok(fapp(
                fapp(fapp(ftext("[Completion-Dot] "), f), ftext(" : ")),
                opt(expected_type_q),
            ))
        }
        CompletionInfoView::Id {
            stx,
            lctx,
            expected_type_q,
            ..
        } => {
            let caps = vec![
                stx.clone().into_obj(),
                lctx.clone().into_obj(),
                expected_type_q.clone().into_obj(),
                ctx.clone().into_obj(),
                info.clone().into_obj(),
            ];
            let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
                caps,
                0,
                move |_, caps, _| {
                    let stx = Syntax::from_obj(caps[0].clone());
                    let lctx2 = LocalContext::from_obj(caps[1].clone());
                    let et = LOption::<Expr>::from_obj(caps[2].clone());
                    let ctx2 = lean_types::lean::elab::info_tree::types::ContextInfo::from_obj(
                        caps[3].clone(),
                    );
                    let info2 = CompletionInfo::from_obj(caps[4].clone());
                    let s = context_info_pp_syntax(&ctx2, lctx2.clone(), stx.clone())
                        .map_err(|e| e.into_obj())?;
                    let f = fapp(
                        fapp(fapp(ftext("[Completion-Id] "), s), ftext(" : ")),
                        opt(&et),
                    );
                    let range = format_stx_range(
                        ctx2.clone(),
                        &crate::elab::info_tree::basic::completion_info_stx(&info2),
                    );
                    Ok(fapp(fapp(f, ftext(" @ ")), range).into_obj())
                },
            );
            ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
                ctx,
                lctx.clone(),
                k.into_obj(),
            ))
        }
        _ => {
            let stx = crate::elab::info_tree::basic::completion_info_stx(&info);
            let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                stx.clone(),
                LOption::none(),
                false,
            );
            Ok(fapp(
                fapp(fapp(ftext("[Completion] "), f), ftext(" @ ")),
                format_stx_range(ctx, &stx),
            ))
        }
    }
}

/// `DocElabInfo.format ctx info`: `[DocElab] name (kind) @ range`.
#[lean_obj::lean_export("Lean.Elab.DocElabInfo.format")]
pub fn doc_elab_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::DocElabInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::DocElabInfoApi as _;
    let kind = ::lean_types::lean::elab::info_tree::types::lean_elab_inst_repr_doc_elab_kind_repr::<
        crate::data::derive_rt::Rt,
    >(
        lean_types::lean::elab::info_tree::types::DocElabKind::from_repr(info.kind() as u8),
        &Nat::from_u64(0),
    );
    let f = fapp(
        fapp(
            fapp(ftext("[DocElab] "), fname(info.name().clone())),
            ftext(" ("),
        ),
        kind,
    );
    fapp(
        fapp(f, ftext(") @ ")),
        format_elab_info(ctx, info.to_elab_info().clone()),
    )
}

/// `DelabTermInfo.docString? ppCtx info`: the hover docstring, `[Error: …]` when computing it fails.
#[lean_obj::lean_export("Lean.Elab.DelabTermInfo.docString?", io, boxed)]
pub fn delab_term_info_doc_string_q(
    pp_ctx: lean_types::lean::data::pp_context::PPContext,
    info: lean_types::lean::elab::info_tree::types::DelabTermInfo,
) -> IoResult<LOption<LString>> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::info_tree::types::DelabTermInfoApi as _;
    let Some(act) = info.mk_doc_string_q().get().cloned() else {
        return Ok(LOption::none());
    };
    let r = lean_obj::closure::Closure::cast_ref(&act)
        .apply2(pp_ctx.into_obj(), lean_obj::Obj::boxed(0));
    // not a Lean exception: the action's `IO` error.
    match lean_obj::closure::decode_est_out(r) {
        Ok(s) => Ok(LOption::some(LString::from_obj(s))),
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(
                lean_types::init::system::io_error::Error::from_obj(e),
            );
            Ok(LOption::some(LString::new(&format!(
                "[Error: {}]",
                msg.as_str()
            ))))
        }
    }
}

/// `DelabTermInfo.format ctx info`: the term info with its location, docstring and explicitness.
#[lean_obj::lean_export("Lean.Elab.DelabTermInfo.format", io, boxed)]
pub fn delab_term_info_format(
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    info: lean_types::lean::elab::info_tree::types::DelabTermInfo,
) -> IoResult<Format> {
    use lean_types::lean::data::declaration_range::{
        DeclarationLocationApi as _, DeclarationRangeApi as _,
    };
    use lean_types::lean::data::position::PositionApi as _;
    use lean_types::lean::elab::info_tree::types::{DelabTermInfoApi as _, TermInfoApi as _};
    let pos = |p: &lean_types::lean::data::position::Position| {
        fapp(
            fapp(
                fapp(fapp(ftext("⟨"), fnat(p.line())), ftext(", ")),
                fnat(p.column()),
            ),
            ftext("⟩"),
        )
    };
    let loc = match info.location_q().get() {
        Some(l) => {
            let r = l.range();
            let f = fapp(fapp(fname(l.module().clone()), ftext(" ")), pos(r.pos()));
            fapp(fapp(f, ftext("-")), pos(r.end_pos()))
        }
        None => ftext("none"),
    };
    let term = info.to_term_info().clone();
    let doc = delab_term_info_doc_string_q(
        context_info_to_pp_context(&ctx, term.lctx().clone()),
        info.clone(),
    )?;
    let tf = term_info_format(ctx, term)?;
    let f = fapp(
        fapp(
            fapp(fapp(ftext("[DelabTerm] @ "), tf), ftext("\nLocation: ")),
            loc,
        ),
        ftext("\nDocstring: "),
    );
    // `repr doc` (`Option.repr` at precedence 0, `String.quote`)
    let doc = {
        use lean_types::OptionApi as _;
        match doc.get() {
            None => ftext("none"),
            Some(s) => slean_init::core_data::init::data::repr::repr_add_app_paren(
                fapp(
                    ftext("some "),
                    ftext(
                        slean_init::core_data::init::data::repr::string_quote(s.clone()).as_str(),
                    ),
                ),
                &Nat::from_u64(0),
            ),
        }
    };
    let explicit = if info.explicit() { "true" } else { "false" };
    Ok(fapp(
        fapp(fapp(f, doc), ftext("\nExplicit: ")),
        ftext(explicit),
    ))
}

mod custom_info_paps {
    lean_obj::import! {
        pub pap fn format() -> lean_obj::closure::Closure = "l_Lean_Elab_CustomInfo_format" / 1;
    }
}

/// `instToFormatCustomInfo : ToFormat CustomInfo` (`CustomInfo.format`).
#[lean_obj::lean_export("Lean.Elab.instToFormatCustomInfo", module = "Lean.Elab.InfoTree.Main")]
pub fn inst_to_format_custom_info() -> lean_obj::Obj {
    use lean_obj::Value as _;
    custom_info_paps::format().into_obj()
}

/// `UserWidgetInfo.format info`: the widget's id and its props (run on an empty RPC object
/// store), rendered as JSON at width 80.
#[lean_obj::lean_export("Lean.Elab.UserWidgetInfo.format")]
pub fn user_widget_info_format(
    info: lean_types::lean::elab::info_tree::types::UserWidgetInfo,
) -> Format {
    use lean_types::lean::elab::info_tree::types::UserWidgetInfoApi as _;
    use lean_types::lean::server::rpc::basic::{
        RpcObjectStore, RpcObjectStoreApi as _, RpcWireFormat,
    };
    use lean_types::lean::widget::types::WidgetInstanceApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let wi = info.to_widget_instance();
    use lean_obj::Value as _;
    // `{}`: an empty `PersistentHashMap` is the same object whatever its key and value types.
    fn empty<T: lean_obj::Value>() -> T {
        let m: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Nat, lean_obj::Obj> =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
        T::from_obj(lean_obj::Value::into_obj(m))
    }
    let store = RpcObjectStore::mk(empty(), empty(), 0, RpcWireFormat::V1);
    let r = lean_obj::closure::Closure::cast_ref(wi.props()).apply1(store.into_obj());
    let json = r.ctor().expect("StateM's result pair").field(0).clone();
    let pretty =
        crate::data::data::json::pretty(lean_obj::Value::from_obj(json), &Nat::from_u64(80));
    let head = fapp(
        fapp(ftext("[UserWidget] "), fname(wi.id().clone())),
        ftext("\n"),
    );
    fapp(head, ftext(pretty.as_str()))
}

/// `{ mctx }`: the default `Meta.State` on `mctx` (empty caches, no postponed constraints).
pub(crate) fn meta_state_with_mctx(
    mctx: lean_types::lean::metavar_context::MetavarContext,
) -> lean_types::lean::meta::basic::State {
    use lean_types::lean::meta::basic::{Diagnostics, DiagnosticsApi as _, State, StateApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    // An empty `PersistentHashMap` is the same object whatever its key and value types.
    fn empty<T: lean_obj::Value>() -> T {
        use slean_rt::containers::PersistentHashMapExt as _;
        let m: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Nat, lean_obj::Obj> =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
        T::from_obj(lean_obj::Value::into_obj(m))
    }
    State::mk(
        mctx,
        // `{}` (a BudgetedCache, the SynthInstanceCache, the unfold cache: the derived default).
        <lean_types::lean::meta::basic::Cache as lean_types::derive::Inhabited>::default_value(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(
            crate::lean_globals::lean::expr::INST_EMPTY_COLLECTION_F_VAR_ID_SET
                .get()
                .clone()
                .into_obj(),
        ),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
        Diagnostics::mk(empty(), empty(), empty(), empty(), empty()),
    )
}

/// `ContextInfo.runMetaM`'s `CoreM` action (its `_lam_0`): `x.run ctx s`, with the final state.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.runMetaM._redArg._lam_0", via = "Lean.Core.CoreM", owned_slots = [0, 1], boxed)]
pub fn context_info_run_meta_m_lam_0(
    m: &mut CoreM<'_>,
    state: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, Exception> {
    use lean_obj::Value as _;
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_types::lean::meta::basic::Context::from_obj(ctx);
    let st = lean_types::lean::meta::basic::State::from_obj(state);
    let (r, s) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |mm| {
        lean_obj::closure::Closure::cast_ref(&x).call(mm, vec![])
    });
    r.map(|a| lean_types::Prod::new(a, s).into_obj())
        .map_err(Exception::from_obj)
}

mod run_meta_m_paps {
    lean_obj::import! {
        pub pap fn run(state: lean_obj::Obj, x: lean_obj::Obj, ctx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0___boxed" / 6;
    }
}

/// `ContextInfo.runMetaM info lctx x` without its erased type (its `_redArg`):
/// [`context_info_run_meta_m`] on raw objects.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.runMetaM._redArg", world, boxed)]
pub fn context_info_run_meta_m_red_arg(
    info: lean_obj::Obj,
    lctx: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let r = context_info_run_meta_m(
        lean_types::lean::elab::info_tree::types::ContextInfo::from_obj(info),
        lean_types::lean::local_context::LocalContext::from_obj(lctx),
        x,
    );
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `ContextInfo.runMetaM info lctx x`: `x` run on `lctx` and the info's metavariable context, as
/// `IO` (through `runCoreM`).
#[lean_obj::lean_export("Lean.Elab.ContextInfo.runMetaM", erased = [0], io, boxed)]
pub fn context_info_run_meta_m(
    info: lean_types::lean::elab::info_tree::types::ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    x: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    let mctx = info.to_command_context_info().mctx().clone();
    let meta_ctx = crate::elab::command::meta_context_with(false, lctx);
    let f = run_meta_m_paps::run(
        meta_state_with_mctx(mctx).into_obj(),
        x,
        meta_ctx.into_obj(),
    );
    let r = crate::elab::info_tree::main::context_info_run_core_m(info, f.into_obj())
        .map(lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj);
    r.map(|p| p.fst().clone())
}

mod reset_info_trees_paps {
    lean_obj::import! {
        pub pap fn cont(to_pure: lean_obj::Obj, modify_info_state: lean_obj::Obj, reset: lean_obj::Obj, to_bind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_getResetInfoTrees___redArg___lam__2" / 5;
        pub pap fn ret(to_pure: lean_obj::Obj, trees: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_getResetInfoTrees___redArg___lam__1" / 3;
        pub pap fn reset() -> lean_obj::closure::Closure = "l_Lean_Elab_getResetInfoTrees___redArg___lam__0" / 1;
    }
}

/// `getResetInfoTrees`'s state update (its `_lam_0`): `{ s with trees := {} }`.
#[lean_obj::lean_export("Lean.Elab.getResetInfoTrees._redArg._lam_0")]
pub fn get_reset_info_trees_reset(s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    InfoState::from_obj(s)
        .with_trees(lean_types::lean::data::persistent_array::PersistentArray::empty())
        .into_obj()
}

/// `getResetInfoTrees`'s last step (its `_lam_1`): `pure trees`.
#[lean_obj::lean_export("Lean.Elab.getResetInfoTrees._redArg._lam_1")]
pub fn get_reset_info_trees_ret(
    to_pure: lean_obj::Obj,
    trees: lean_obj::Obj,
    _r: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::cast_ref(&to_pure).apply(vec![lean_obj::Obj::boxed(0), trees])
}

/// `getResetInfoTrees`'s continuation after `getInfoState` (its `_lam_2`): the trees kept, the
/// state's trees reset, then the kept trees returned.
#[lean_obj::lean_export("Lean.Elab.getResetInfoTrees._redArg._lam_2")]
pub fn get_reset_info_trees_cont(
    to_pure: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    reset: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let trees = InfoState::from_obj(s).trees().clone().into_obj();
    let k = reset_info_trees_paps::ret(to_pure, trees);
    let x = lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![reset]);
    lean_obj::closure::Closure::cast_ref(&to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k.into_obj(),
    ])
}

/// `getResetInfoTrees` without its erased monad (its `_redArg`): the action that takes the info
/// trees and leaves none, built from the `Monad` and `MonadInfoTree` instances.
#[lean_obj::lean_export("Lean.Elab.getResetInfoTrees._redArg")]
pub fn get_reset_info_trees_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    let inst_monad = Monad::<lean_obj::Obj>::from_obj(inst_monad);
    let inst_info_tree = MonadInfoTree::<lean_obj::Obj>::from_obj(inst_info_tree);
    let to_bind = inst_monad.to_bind().clone().into_obj();
    let to_pure = inst_monad.to_applicative().to_pure().clone().into_obj();
    let get_info_state = inst_info_tree.get_info_state().clone();
    let k = reset_info_trees_paps::cont(
        to_pure,
        inst_info_tree.modify_info_state().clone(),
        reset_info_trees_paps::reset().into_obj(),
        to_bind.clone(),
    );
    lean_obj::closure::Closure::cast_ref(&to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_info_state,
        k.into_obj(),
    ])
}

mod with_info_tree_context_paps {
    lean_obj::import! {
        pub pap fn push_tree(trees_saved: lean_obj::Obj, tree: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoTreeContext___redArg___lam__1" / 3;
        pub pap fn set_trees(trees_saved: lean_obj::Obj, modify_info_state: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoTreeContext___redArg___lam__0" / 3;
        pub pap fn mk_tree(mk_info_tree: lean_obj::Obj, to_bind: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoTreeContext___redArg___lam__2" / 4;
        pub pap fn finalizer(to_bind: lean_obj::Obj, get_info_state: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoTreeContext___redArg___lam__3___boxed" / 4;
        pub pap fn run(to_functor: lean_obj::Obj, modify_info_state: lean_obj::Obj, mk_info_tree: lean_obj::Obj, to_bind: lean_obj::Obj, get_info_state: lean_obj::Obj, inst_finally: lean_obj::Obj, x: lean_obj::Obj, fst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoTreeContext___redArg___lam__4" / 9;
        /// `withInfoContext'`'s `if (← getInfoState).enabled then … else x` (shared by the compiler).
        pub pap fn if_enabled(x: lean_obj::Obj, inst_monad: lean_obj::Obj, inst_info_tree: lean_obj::Obj, to_bind: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed" / 6;
    }
    lean_obj::import! {
        /// `Prod.fst` as a closure (`withInfoContext'`'s closed term `_closed_0`).
        pub pap fn prod_fst() -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__0___boxed" / 1;
    }
}

/// `withInfoTreeContext`'s final trees (its `_lam_1`): `{ s with trees := treesSaved.push tree }`.
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg._lam_1")]
pub fn with_info_tree_context_push_tree(
    trees_saved: lean_obj::Obj,
    tree: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _, InfoTree};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let trees = PersistentArray::<InfoTree>::from_obj(trees_saved).push(InfoTree::from_obj(tree));
    InfoState::from_obj(s).with_trees(trees).into_obj()
}

/// `withInfoTreeContext`'s `modifyInfoTrees fun _ => treesSaved.push tree` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg._lam_0")]
pub fn with_info_tree_context_set_trees(
    trees_saved: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    tree: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let f = with_info_tree_context_paps::push_tree(trees_saved, tree);
    lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![f.into_obj()])
}

/// `withInfoTreeContext`'s `mkInfoTree st.trees >>= k` (its `_lam_2`).
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg._lam_2")]
pub fn with_info_tree_context_mk_tree(
    mk_info_tree: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    k: lean_obj::Obj,
    st: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let trees = InfoState::from_obj(st).trees().clone().into_obj();
    let x = lean_obj::closure::Closure::cast_ref(&mk_info_tree).apply(vec![trees]);
    lean_obj::closure::Closure::cast_ref(&to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k,
    ])
}

/// `withInfoTreeContext`'s finalizer (its `_lam_3`): `getInfoState >>= k`, the result ignored.
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg._lam_3", boxed)]
pub fn with_info_tree_context_finalizer(
    to_bind: lean_obj::Obj,
    get_info_state: lean_obj::Obj,
    k: lean_obj::Obj,
    _x: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::cast_ref(&to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_info_state,
        k,
    ])
}

/// `withInfoTreeContext`'s enabled branch after `getResetInfoTrees` (its `_lam_4`):
/// `Prod.fst <$> tryFinally' x (fun _ => …)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg._lam_4")]
pub fn with_info_tree_context_run(
    to_functor: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    mk_info_tree: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_info_state: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    fst: lean_obj::Obj,
    trees_saved: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Functor, FunctorApi as _};
    let map = Functor::<lean_obj::Obj>::from_obj(to_functor).map().clone();
    let set = with_info_tree_context_paps::set_trees(trees_saved, modify_info_state);
    let mk = with_info_tree_context_paps::mk_tree(mk_info_tree, to_bind.clone(), set.into_obj());
    let fin = with_info_tree_context_paps::finalizer(to_bind, get_info_state, mk.into_obj());
    let r = lean_obj::closure::Closure::cast_ref(&inst_finally).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        fin.into_obj(),
    ]);
    lean_obj::closure::Closure::cast_ref(&map).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        fst,
        r,
    ])
}

/// `withInfoTreeContext x mkInfoTree` without its erased types (its `_redArg`): `x` with the info
/// trees it adds gathered under `mkInfoTree`, when info trees are enabled.
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext._redArg")]
pub fn with_info_tree_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    mk_info_tree: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    let m = Monad::<lean_obj::Obj>::from_obj(inst_monad.clone());
    let it = MonadInfoTree::<lean_obj::Obj>::from_obj(inst_info_tree.clone());
    let to_bind = m.to_bind().clone().into_obj();
    let to_functor = m.to_applicative().to_functor().clone().into_obj();
    let get_info_state = it.get_info_state().clone();
    let run = with_info_tree_context_paps::run(
        to_functor,
        it.modify_info_state().clone(),
        mk_info_tree,
        to_bind.clone(),
        get_info_state.clone(),
        inst_finally,
        x.clone(),
        with_info_tree_context_paps::prod_fst().into_obj(),
    );
    let k = with_info_tree_context_paps::if_enabled(
        x,
        inst_monad,
        inst_info_tree,
        to_bind.clone(),
        run.into_obj(),
    );
    lean_obj::closure::Closure::cast_ref(&to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_info_state,
        k.into_obj(),
    ])
}

pub(crate) mod run_core_m_imports {
    lean_obj::import! {
        /// `Lean.Core.CoreM.toIO x ctx s` (compiled): `x` run with the context's heartbeats
        /// started now; the result and the final state, an exception as a user error.
        pub fn core_m_to_io(
            x: lean_obj::Obj,
            ctx: lean_obj::Obj,
            s: lean_obj::Obj,
        ) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> =
            "l_Lean_Core_CoreM_toIO___redArg";
    }

    /// `Core.withOptionsUnrestricted f x` as a `CoreM` action.
    pub fn with_options_unrestricted(
        f: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> lean_obj::closure::Closure {
        {
            lean_obj::import! {
                pap fn p(f: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::closure::Closure =
                    "l_Lean_Core_withOptionsUnrestricted___redArg___boxed" / 5;
            }
            p(f, x)
        }
    }
}

/// `ContextInfo.runCoreM info x` without its erased type (its `_redArg`): [`context_info_run_core_m`]
/// on raw objects.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.runCoreM._redArg", world, boxed)]
pub fn context_info_run_core_m_red_arg(info: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    let r = context_info_run_core_m(
        lean_types::lean::elab::info_tree::types::ContextInfo::from_obj(info),
        x,
    );
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `ContextInfo.runCoreM info x`: `x` run under the info's
/// options (`withOptions`, which a fresh context never records), from a default core context
/// (file `<InfoTree>`, the info's namespace and open declarations) and a default state on the
/// info's environment (not exporting) and name generator; the result.
#[lean_obj::lean_export("Lean.Elab.ContextInfo.runCoreM", erased = [0], io, boxed)]
pub fn context_info_run_core_m(
    info: lean_types::lean::elab::info_tree::types::ContextInfo,
    x: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::core_m::{CacheApi as _, DeclNameGeneratorApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let cci = info.to_command_context_info();
    let env = crate::env::environment::set_exporting(cci.env().clone(), false);
    // `{}`: the context's options before `withOptions`, and every field derived from them.
    let empty_opts = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let inherited = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
            ::lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_B_EQ.get()),
            ::lean_obj::retype_ref(
                slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME.get(),
            ),
            &Nat::from_u64(8),
        ),
    );
    let cold = lean_types::lean::core_m::Cold::mk(
        lean_obj::LString::new("<InfoTree>"),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        empty_opts.clone(),
        Nat::from_u64(1000),
        cci.curr_namespace().clone(),
        cci.open_decls().clone(),
        Nat::from_u64(0),
        crate::env::core_m::get_max_heartbeats(&empty_opts),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        inherited,
    );
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::from_u64(0),
        lean_types::init::prelude::Syntax::missing(),
        crate::env::core_m::option_flags_of_options(&empty_opts),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    let empty_cache_map =
        || lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    let recorded_deps: lean_obj::Obj = {
        lean_types::lean::core_m::RecordedDeps::mk(
            lean_obj::LArray::new(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            lean_obj::LArray::new(),
            Nat::from_u64(0),
            Nat::from_u64(0),
            Nat::from_u64(0),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
        )
        .into_obj()
    };
    let st = lean_types::lean::core_m::State::mk(env, slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE.get().add(&Nat::from_u64(1)), cci.ngen().clone(), lean_types::lean::core_m::DeclNameGenerator::mk(Name::anonymous(), Nat::from_u64(1), lean_types::List::nil()), <lean_types::lean::util::trace::TraceState as lean_types::lean::util::trace::TraceStateApi>::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), lean_types::lean::core_m::Cache::mk(empty_cache_map(), empty_cache_map()), lean_obj::Value::from_obj(recorded_deps), crate::lean_globals::lean::message::EMPTY.get().clone(), <lean_types::lean::elab::info_tree::types::InfoState as lean_types::lean::elab::info_tree::types::InfoStateApi>::mk(
            true,
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), lean_obj::LArray::new());
    // `withOptions (fun _ => info.options) x`; the function is applied before `x` runs.
    let opts = cci.options().clone();
    let f = lean_obj::closure::Closure::from_fn_local(1, move |_| opts.clone().into_obj());
    let x = run_core_m_imports::with_options_unrestricted(f.into_obj(), x);
    let r = run_core_m_imports::core_m_to_io(x.into_obj(), ctx.into_obj(), st.into_obj());
    r.map(|p| {
        lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::cast_ref(&p)
            .fst()
            .clone()
    })
}

/// `getResetInfoTrees` (its erased monad dropped): [`get_reset_info_trees_red_arg`].
#[lean_obj::lean_export("Lean.Elab.getResetInfoTrees", erased = [0])]
pub fn get_reset_info_trees_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
) -> lean_obj::Obj {
    get_reset_info_trees_red_arg(inst_monad.into_obj(), inst_info_tree.into_obj())
}

/// `withInfoTreeContext x mkInfoTree` (its erased types dropped): [`with_info_tree_context_red_arg`].
#[lean_obj::lean_export("Lean.Elab.withInfoTreeContext", erased = [0, 3])]
pub fn with_info_tree_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    x: lean_obj::Obj,
    mk_info_tree: lean_obj::Obj,
) -> lean_obj::Obj {
    with_info_tree_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        x,
        mk_info_tree,
    )
}

use lean_obj::Value as _;

mod push_info_paps {
    lean_obj::import! {
        pub pap fn push(t: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_pushInfoTree___redArg___lam__0" / 2;
        pub pap fn tree_if_enabled(to_pure: lean_obj::Obj, modify_info_state: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_pushInfoTree___redArg___lam__1___boxed" / 4;
        pub pap fn leaf_if_enabled(to_pure: lean_obj::Obj, t: lean_obj::Obj, inst_monad: lean_obj::Obj, inst_info_tree: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_pushInfoLeaf___redArg___lam__0___boxed" / 5;
    }
}

/// The `bind` and `pure` of a `Monad` instance and the `getInfoState` and `modifyInfoState` of a
/// `MonadInfoTree` instance.
fn info_tree_ops(
    inst_monad: &lean_obj::Obj,
    inst_info_tree: &lean_obj::Obj,
) -> (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj, lean_obj::Obj) {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(inst_monad);
    let it = MonadInfoTree::<lean_obj::Obj>::cast_ref(inst_info_tree);
    (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
        it.get_info_state().clone(),
        it.modify_info_state().clone(),
    )
}

/// `pure ()` in the monad of `to_pure`.
fn pure_unit(to_pure: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)])
}

/// `bind x k` in the monad of `to_bind`.
fn bind(to_bind: &lean_obj::Obj, x: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(to_bind).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k,
    ])
}

/// `pushInfoTree`'s update (its `_lam_0`): `{ s with trees := s.trees.push t }`.
#[lean_obj::lean_export("Lean.Elab.pushInfoTree._redArg._lam_0")]
pub fn push_info_tree_push(t: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _, InfoTree};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let s = InfoState::from_obj(s);
    let trees = s.trees().clone().push(InfoTree::from_obj(t));
    s.with_trees(trees).into_obj()
}

/// `pushInfoTree`'s continuation after `getInfoState` (its `_lam_1`): the update when info trees
/// are enabled, `pure ()` otherwise.
#[lean_obj::lean_export("Lean.Elab.pushInfoTree._redArg._lam_1", boxed)]
pub fn push_info_tree_if_enabled(
    to_pure: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    f: lean_obj::Obj,
    s: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    if !InfoState::cast_ref(s).enabled() {
        return pure_unit(&to_pure);
    }
    lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![f])
}

/// `pushInfoTree t` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.pushInfoTree._redArg")]
pub fn push_info_tree_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    t: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure, get_info_state, modify_info_state) =
        info_tree_ops(&inst_monad, &inst_info_tree);
    let k = push_info_paps::tree_if_enabled(
        to_pure,
        modify_info_state,
        push_info_paps::push(t).into_obj(),
    );
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `pushInfoTree t` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.pushInfoTree", erased = [0])]
pub fn push_info_tree_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    t: lean_types::lean::elab::info_tree::types::InfoTree,
) -> lean_obj::Obj {
    push_info_tree_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        t.into_obj(),
    )
}

/// `pushInfoLeaf`'s continuation after `getInfoState` (its `_lam_0`): `pushInfoTree (.node t {})`
/// when info trees are enabled, `pure ()` otherwise.
#[lean_obj::lean_export("Lean.Elab.pushInfoLeaf._redArg._lam_0", boxed)]
pub fn push_info_leaf_if_enabled(
    to_pure: lean_obj::Obj,
    t: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    s: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoState, InfoStateApi as _, InfoTree, InfoTreeApi as _,
    };
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    if !InfoState::cast_ref(s).enabled() {
        return pure_unit(&to_pure);
    }
    let tree = InfoTree::node(
        Info::from_obj(t),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    push_info_tree_red_arg(inst_monad, inst_info_tree, tree.into_obj())
}

/// `pushInfoLeaf t` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.pushInfoLeaf._redArg")]
pub fn push_info_leaf_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    t: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure, get_info_state, _) = info_tree_ops(&inst_monad, &inst_info_tree);
    let k = push_info_paps::leaf_if_enabled(to_pure, t, inst_monad, inst_info_tree);
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `pushInfoLeaf t` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.pushInfoLeaf", erased = [0])]
pub fn push_info_leaf_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    t: lean_types::lean::elab::info_tree::types::Info,
) -> lean_obj::Obj {
    push_info_leaf_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        t.into_obj(),
    )
}

/// `addCompletionInfo info` without its erased monad (its `_redArg`): `pushInfoLeaf (.ofCompletionInfo info)`.
#[lean_obj::lean_export("Lean.Elab.addCompletionInfo._redArg")]
pub fn add_completion_info_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    info: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, Info, InfoApi as _};
    let leaf = Info::of_completion_info(CompletionInfo::from_obj(info));
    push_info_leaf_red_arg(inst_monad, inst_info_tree, leaf.into_obj())
}

/// `addCompletionInfo info` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.addCompletionInfo", erased = [0])]
pub fn add_completion_info_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    info: lean_types::lean::elab::info_tree::types::CompletionInfo,
) -> lean_obj::Obj {
    add_completion_info_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        info.into_obj(),
    )
}

mod enable_info_tree_paps {
    lean_obj::import! {
        pub pap fn set_enabled(flag: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_enableInfoTree___redArg___lam__0___boxed" / 2;
        pub pap fn fst() -> lean_obj::closure::Closure = "l_Lean_Elab_withEnableInfoTree___redArg___lam__0___boxed" / 1;
        pub pap fn const_action(x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withEnableInfoTree___redArg___lam__1___boxed" / 2;
        pub pap fn restore(y: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withEnableInfoTree___redArg___lam__2___boxed" / 2;
        pub pap fn run(to_functor: lean_obj::Obj, inst_info_tree: lean_obj::Obj, flag: lean_obj::Obj, to_bind: lean_obj::Obj, k: lean_obj::Obj, inst_finally: lean_obj::Obj, fst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withEnableInfoTree___redArg___lam__3___boxed" / 8;
    }
}

/// `enableInfoTree`'s update (its `_lam_0`): `{ s with enabled := flag }`.
#[lean_obj::lean_export("Lean.Elab.enableInfoTree._redArg._lam_0", boxed)]
pub fn enable_info_tree_set(flag: u8, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    InfoState::from_obj(s).with_enabled(flag != 0).into_obj()
}

/// `enableInfoTree flag` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.enableInfoTree._redArg", boxed)]
pub fn enable_info_tree_red_arg(inst_info_tree: lean_obj::Obj, flag: u8) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    let modify = MonadInfoTree::<lean_obj::Obj>::cast_ref(&inst_info_tree)
        .modify_info_state()
        .clone();
    let f = enable_info_tree_paps::set_enabled(lean_obj::Obj::boxed(flag as usize));
    lean_obj::closure::Closure::cast_ref(&modify).apply(vec![f.into_obj()])
}

/// `enableInfoTree flag` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.enableInfoTree", erased = [0], boxed)]
pub fn enable_info_tree_entry(
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    flag: bool,
) -> lean_obj::Obj {
    enable_info_tree_red_arg(inst_info_tree.into_obj(), flag as u8)
}

/// `withEnableInfoTree`'s `Prod.fst` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree._redArg._lam_0", boxed)]
pub fn with_enable_info_tree_fst(x: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::ProdApi as _;
    lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::cast_ref(x)
        .fst()
        .clone()
}

/// `withEnableInfoTree`'s `fun _ => x` (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree._redArg._lam_1", boxed)]
pub fn with_enable_info_tree_const_action(x: &lean_obj::Obj, _r: lean_obj::Obj) -> lean_obj::Obj {
    x.clone()
}

/// `withEnableInfoTree`'s finalizer `fun _ => enableInfoTree saved` (its `_lam_2`).
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree._redArg._lam_2", boxed)]
pub fn with_enable_info_tree_restore(y: &lean_obj::Obj, _x: &lean_obj::Obj) -> lean_obj::Obj {
    y.clone()
}

/// `withEnableInfoTree`'s continuation after `getInfoState` (its `_lam_3`): `Prod.fst <$>
/// tryFinally' (enableInfoTree flag *> x) (fun _ => enableInfoTree saved)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree._redArg._lam_3", boxed)]
pub fn with_enable_info_tree_run(
    to_functor: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    flag: u8,
    to_bind: lean_obj::Obj,
    k: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    fst: lean_obj::Obj,
    s: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Functor, FunctorApi as _};
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let saved = InfoState::cast_ref(s).enabled();
    let map = Functor::<lean_obj::Obj>::cast_ref(&to_functor)
        .map()
        .clone();
    let body = bind(
        &to_bind,
        enable_info_tree_red_arg(inst_info_tree.clone(), flag),
        k,
    );
    let fin = enable_info_tree_paps::restore(enable_info_tree_red_arg(inst_info_tree, saved as u8));
    let y = lean_obj::closure::Closure::cast_ref(&inst_finally).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        body,
        fin.into_obj(),
    ]);
    lean_obj::closure::Closure::cast_ref(&map).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        fst,
        y,
    ])
}

/// `withEnableInfoTree flag x` without its erased types (its `_redArg`): `x` with info trees
/// enabled or disabled, the previous setting restored after.
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree._redArg", boxed)]
pub fn with_enable_info_tree_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    flag: u8,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(&inst_monad);
    let to_functor = m.to_applicative().to_functor().clone().into_obj();
    let (to_bind, _, get_info_state, _) = info_tree_ops(&inst_monad, &inst_info_tree);
    let k = enable_info_tree_paps::run(
        to_functor,
        inst_info_tree,
        lean_obj::Obj::boxed(flag as usize),
        to_bind.clone(),
        enable_info_tree_paps::const_action(x).into_obj(),
        inst_finally,
        enable_info_tree_paps::fst().into_obj(),
    );
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `withEnableInfoTree flag x` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.withEnableInfoTree", erased = [0, 1], boxed)]
pub fn with_enable_info_tree_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    flag: bool,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_enable_info_tree_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        flag as u8,
        x,
    )
}

mod add_const_info_paps {
    lean_obj::import! {
        pub pap fn push(stx: lean_obj::Obj, expected_type_q: lean_obj::Obj, inst_monad: lean_obj::Obj, inst_info_tree: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_addConstInfo___redArg___lam__0" / 5;
    }
}

/// `addConstInfo`'s continuation after `mkConstWithLevelParams n` (its `_lam_0`): the constant's
/// term info leaf (`elaborator := .anonymous`, the empty local context).
#[lean_obj::lean_export("Lean.Elab.addConstInfo._redArg._lam_0")]
pub fn add_const_info_push(
    stx: lean_obj::Obj,
    expected_type_q: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    e: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi as _, Info, InfoApi as _, TermInfo, TermInfoApi as _,
    };
    let info = TermInfo::mk(
        ElabInfo::mk(
            Name::anonymous(),
            lean_types::init::prelude::Syntax::from_obj(stx),
        ),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        lean_types::Option::from_obj(expected_type_q),
        lean_types::lean::expr::Expr::from_obj(e),
        false,
        false,
    );
    push_info_leaf_red_arg(
        inst_monad,
        inst_info_tree,
        Info::of_term_info(info).into_obj(),
    )
}

/// `addConstInfo stx n expectedType?` without its erased monad (its `_redArg`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.addConstInfo._redArg")]
pub fn add_const_info_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    stx: lean_obj::Obj,
    n: lean_obj::Obj,
    expected_type_q: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, _, _, _) = info_tree_ops(&inst_monad, &inst_info_tree);
    let k = add_const_info_paps::push(stx, expected_type_q, inst_monad.clone(), inst_info_tree);
    let c = crate::env::monad_env::mk_const_with_level_params(
        lean_obj::Value::from_obj(inst_monad),
        lean_obj::Value::from_obj(inst_env),
        lean_obj::Value::from_obj(inst_error),
        Name::from_obj(n),
    );
    bind(&to_bind, c.into_obj(), k.into_obj())
}

/// `addConstInfo stx n expectedType?` (its erased monad dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.addConstInfo", erased = [0])]
pub fn add_const_info_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    stx: lean_types::init::prelude::Syntax,
    n: Name,
    expected_type_q: lean_types::Option<lean_types::lean::expr::Expr>,
) -> lean_obj::Obj {
    add_const_info_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_env.into_obj(),
        inst_error.into_obj(),
        stx.into_obj(),
        n.into_obj(),
        expected_type_q.into_obj(),
    )
}

mod save_info_paps {
    lean_obj::import! {
        pub pap fn command_ctx(to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withSaveInfoContext___redArg___lam__0" / 2;
        pub pap fn auto_implicit_ctx(to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg___lam__0" / 2;
        pub pap fn macro_expansion_info(stx: lean_obj::Obj, output: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withMacroExpansionInfo___redArg___lam__0" / 4;
        /// `withInfoContext`'s `fun trees => do return .node (← mkInfo) trees` (shared by the compiler).
        pub pap fn node_of(to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, mk_info: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext___redArg___lam__1" / 4;
    }
}

/// The `bind` and `pure` of a `Monad` instance.
fn monad_ops(inst_monad: &lean_obj::Obj) -> (lean_obj::Obj, lean_obj::Obj) {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(inst_monad);
    (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    )
}

/// `withSaveInfoContext`'s `return some (.commandCtx ctx)` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withSaveInfoContext._redArg._lam_0")]
pub fn with_save_info_context_command_ctx(
    to_pure: lean_obj::Obj,
    ctx: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, PartialContextInfo, PartialContextInfoApi as _,
    };
    let p = lean_types::Option::some(PartialContextInfo::command_ctx(
        CommandContextInfo::from_obj(ctx),
    ));
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), p.into_obj()])
}

/// `withSaveInfoContext x` without its erased types (its `_redArg`): `x` under the command
/// context `CommandContextInfo.save` takes.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withSaveInfoContext._redArg")]
pub fn with_save_info_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_name_generator: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_mctx: lean_obj::Obj,
    inst_resolve_name: lean_obj::Obj,
    inst_file_map: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let save = crate::elab::info_tree::main::save_red_arg(
        inst_monad.clone(),
        inst_env,
        inst_mctx,
        inst_options,
        inst_resolve_name,
        inst_name_generator,
        inst_file_map,
    );
    let ctx_q = bind(
        &to_bind,
        save,
        save_info_paps::command_ctx(to_pure).into_obj(),
    );
    crate::elab::info_tree::main::with_saved_partial_info_context_red_arg(
        inst_monad,
        inst_info_tree,
        inst_finally,
        x,
        ctx_q,
    )
}

/// `withSaveAutoImplicitInfoContext`'s `return some (.autoImplicitCtx autoImplicits)` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withSaveAutoImplicitInfoContext._redArg._lam_0")]
pub fn with_save_auto_implicit_info_context_ctx(
    to_pure: lean_obj::Obj,
    auto_implicits: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        PartialContextInfo, PartialContextInfoApi as _,
    };
    let p = lean_types::Option::some(PartialContextInfo::auto_implicit_ctx(
        lean_obj::Value::from_obj(auto_implicits),
    ));
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), p.into_obj()])
}

/// `withSaveAutoImplicitInfoContext x` without its erased types (its `_redArg`): `x` under the
/// auto-bound implicits' partial context.
#[lean_obj::lean_export("Lean.Elab.withSaveAutoImplicitInfoContext._redArg")]
pub fn with_save_auto_implicit_info_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    get_auto_implicits: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let ctx_q = bind(
        &to_bind,
        get_auto_implicits,
        save_info_paps::auto_implicit_ctx(to_pure).into_obj(),
    );
    crate::elab::info_tree::main::with_saved_partial_info_context_red_arg(
        inst_monad,
        inst_info_tree,
        inst_finally,
        x,
        ctx_q,
    )
}

/// `withMacroExpansionInfo`'s `return .ofMacroExpansionInfo { lctx, stx, output }` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withMacroExpansionInfo._redArg._lam_0")]
pub fn with_macro_expansion_info_info(
    stx: lean_obj::Obj,
    output: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    lctx: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi as _, MacroExpansionInfo, MacroExpansionInfoApi as _,
    };
    let info = Info::of_macro_expansion_info(MacroExpansionInfo::mk(
        lean_obj::Value::from_obj(lctx),
        lean_obj::Value::from_obj(stx),
        lean_obj::Value::from_obj(output),
    ));
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), info.into_obj()])
}

/// `withMacroExpansionInfo stx output x` without its erased types (its `_redArg`): `x` as the child
/// of a macro expansion info node.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withMacroExpansionInfo._redArg")]
pub fn with_macro_expansion_info_red_arg(
    inst_finally: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    get_lctx: lean_obj::Obj,
    stx: lean_obj::Obj,
    output: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let mk_info = bind(
        &to_bind,
        get_lctx,
        save_info_paps::macro_expansion_info(stx, output, to_pure.clone()).into_obj(),
    );
    let mk_tree = save_info_paps::node_of(to_pure, to_bind, mk_info);
    with_info_tree_context_red_arg(
        inst_monad,
        inst_info_tree,
        inst_finally,
        x,
        mk_tree.into_obj(),
    )
}

/// `withSaveInfoContext x` (its erased types dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withSaveInfoContext", erased = [0, 3])]
pub fn with_save_info_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_name_generator: lean_types::init::meta::defs::MonadNameGenerator<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>,
    inst_resolve_name: lean_types::lean::resolve_name::MonadResolveName<lean_obj::Obj>,
    inst_file_map: lean_types::lean::data::position::MonadFileMap<lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_save_info_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_name_generator.into_obj(),
        inst_finally.into_obj(),
        inst_env.into_obj(),
        inst_options.into_obj(),
        inst_mctx.into_obj(),
        inst_resolve_name.into_obj(),
        inst_file_map.into_obj(),
        x,
    )
}

/// `withSaveAutoImplicitInfoContext x` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.withSaveAutoImplicitInfoContext", erased = [0, 3])]
pub fn with_save_auto_implicit_info_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    inst_auto_implicits: lean_types::lean::elab::info_tree::types::MonadAutoImplicits<
        lean_obj::Obj,
    >,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_save_auto_implicit_info_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        inst_auto_implicits.into_obj(),
        x,
    )
}

/// `withMacroExpansionInfo stx output x` (its erased types dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withMacroExpansionInfo", erased = [0, 1])]
pub fn with_macro_expansion_info_entry(
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_lctx: lean_types::lean::local_context::MonadLCtx<lean_obj::Obj>,
    stx: lean_types::init::prelude::Syntax,
    output: lean_types::init::prelude::Syntax,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_macro_expansion_info_red_arg(
        inst_finally.into_obj(),
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_lctx.into_obj(),
        stx.into_obj(),
        output.into_obj(),
        x,
    )
}

mod parent_decl_paps {
    lean_obj::import! {
        pub pap fn parent_decl_ctx(to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withSaveParentDeclInfoContext___redArg___lam__0" / 2;
    }
}

/// `withSaveParentDeclInfoContext`'s `return some (.parentDeclCtx declName)` (`none` without a
/// parent declaration; its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withSaveParentDeclInfoContext._redArg._lam_0")]
pub fn with_save_parent_decl_info_context_ctx(
    to_pure: lean_obj::Obj,
    decl_name_q: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        PartialContextInfo, PartialContextInfoApi as _,
    };
    let p = match lean_types::Option::<Name>::from_obj(decl_name_q)
        .get()
        .cloned()
    {
        Some(n) => lean_types::Option::some(PartialContextInfo::parent_decl_ctx(n)),
        None => lean_types::Option::none(),
    };
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), p.into_obj()])
}

/// `withSaveParentDeclInfoContext x` without its erased types (its `_redArg`): `x` under the parent
/// declaration's partial context.
#[lean_obj::lean_export("Lean.Elab.withSaveParentDeclInfoContext._redArg")]
pub fn with_save_parent_decl_info_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    get_parent_decl_name_q: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let ctx_q = bind(
        &to_bind,
        get_parent_decl_name_q,
        parent_decl_paps::parent_decl_ctx(to_pure).into_obj(),
    );
    crate::elab::info_tree::main::with_saved_partial_info_context_red_arg(
        inst_monad,
        inst_info_tree,
        inst_finally,
        x,
        ctx_q,
    )
}

/// `withSaveParentDeclInfoContext x` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.withSaveParentDeclInfoContext", erased = [0, 3])]
pub fn with_save_parent_decl_info_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    inst_parent_decl: lean_types::lean::elab::info_tree::types::MonadParentDecl<lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_save_parent_decl_info_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        inst_parent_decl.into_obj(),
        x,
    )
}

mod saved_partial_paps {
    lean_obj::import! {
        pub pap fn append(trees_saved: lean_obj::Obj, trees: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1___boxed" / 3;
        pub pap fn set_trees(trees_saved: lean_obj::Obj, modify_info_state: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__0" / 3;
        pub pap fn wrap(to_pure: lean_obj::Obj, tree: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2___boxed" / 3;
        pub pap fn tree(assignment: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, ctx_q: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3___boxed" / 5;
        pub pap fn trees(to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, ctx_q: lean_obj::Obj, inst_monad: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__4" / 6;
        pub pap fn run(to_functor: lean_obj::Obj, modify_info_state: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, ctx_q: lean_obj::Obj, inst_monad: lean_obj::Obj, get_info_state: lean_obj::Obj, inst_finally: lean_obj::Obj, x: lean_obj::Obj, fst: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__6" / 11;
    }
}

/// `withSavedPartialInfoContext`'s final trees (its `_lam_1`): `{ s with trees := treesSaved ++ trees }`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_1",
    boxed
)]
pub fn with_saved_partial_info_context_append(
    trees_saved: lean_obj::Obj,
    trees: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _, InfoTree};
    let all = crate::data::data::persistent_array::append(
        PersistentArray::<InfoTree>::from_obj(trees_saved),
        PersistentArray::<InfoTree>::cast_ref(trees),
    );
    InfoState::from_obj(s).with_trees(all).into_obj()
}

/// `withSavedPartialInfoContext`'s `modifyInfoTrees fun _ => treesSaved ++ trees` (its `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_0"
)]
pub fn with_saved_partial_info_context_set_trees(
    trees_saved: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    trees: lean_obj::Obj,
) -> lean_obj::Obj {
    let f = saved_partial_paps::append(trees_saved, trees);
    lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![f.into_obj()])
}

/// `withSavedPartialInfoContext`'s `pure` of a tree under the partial context, if any (its `_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_2",
    boxed
)]
pub fn with_saved_partial_info_context_wrap(
    to_pure: lean_obj::Obj,
    tree: lean_obj::Obj,
    ctx_q: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        InfoTree, InfoTreeApi as _, PartialContextInfo,
    };
    let t = match lean_types::Option::<PartialContextInfo>::cast_ref(ctx_q).get() {
        None => tree,
        Some(ctx) => InfoTree::context(ctx.clone(), InfoTree::from_obj(tree)).into_obj(),
    };
    lean_obj::closure::Closure::cast_ref(&to_pure).apply(vec![lean_obj::Obj::boxed(0), t])
}

/// `withSavedPartialInfoContext`'s per-tree step (its `_lam_3`): the tree with the info holes
/// substituted, under the context `ctx?` returns.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_3",
    boxed
)]
pub fn with_saved_partial_info_context_tree(
    assignment: &lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    ctx_q: lean_obj::Obj,
    tree: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::InfoTree;
    let tree = crate::elab::info_tree::basic::substitute(
        InfoTree::from_obj(tree),
        lean_obj::Value::cast_ref(assignment),
    );
    let k = saved_partial_paps::wrap(to_pure, tree.into_obj());
    bind(&to_bind, ctx_q, k.into_obj())
}

/// `withSavedPartialInfoContext`'s finalizer after `getInfoState` (its `_lam_4`): the state's trees
/// mapped by the per-tree step, then installed after the saved ones.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_4"
)]
pub fn with_saved_partial_info_context_trees(
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    ctx_q: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    k: lean_obj::Obj,
    st: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let st = InfoState::from_obj(st);
    let f = saved_partial_paps::tree(
        st.assignment().clone().into_obj(),
        to_pure,
        to_bind.clone(),
        ctx_q,
    );
    let trees = crate::data::data::persistent_array::map_m(
        lean_obj::Value::from_obj(inst_monad),
        f.into_obj(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(st.trees().clone())),
    );
    bind(&to_bind, trees, k)
}

/// `withSavedPartialInfoContext`'s enabled branch after `getResetInfoTrees` (its `_lam_6`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg._lam_6"
)]
pub fn with_saved_partial_info_context_run(
    to_functor: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    ctx_q: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    get_info_state: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    fst: lean_obj::Obj,
    trees_saved: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Functor, FunctorApi as _};
    let map = Functor::<lean_obj::Obj>::cast_ref(&to_functor)
        .map()
        .clone();
    let set = saved_partial_paps::set_trees(trees_saved, modify_info_state);
    let trees =
        saved_partial_paps::trees(to_pure, to_bind.clone(), ctx_q, inst_monad, set.into_obj());
    let fin = with_info_tree_context_paps::finalizer(to_bind, get_info_state, trees.into_obj());
    let y = lean_obj::closure::Closure::cast_ref(&inst_finally).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        fin.into_obj(),
    ]);
    lean_obj::closure::Closure::cast_ref(&map).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        fst,
        y,
    ])
}

/// `withSavedPartialInfoContext x ctx?` without its erased types (its `_redArg`; private in Lean):
/// `x` with the info trees it adds put under the partial context `ctx?` returns (info holes
/// substituted), when info trees are enabled.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext._redArg"
)]
pub fn with_saved_partial_info_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx_q: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let to_functor = Monad::<lean_obj::Obj>::cast_ref(&inst_monad)
        .to_applicative()
        .to_functor()
        .clone()
        .into_obj();
    let (to_bind, to_pure, get_info_state, modify_info_state) =
        info_tree_ops(&inst_monad, &inst_info_tree);
    let run = saved_partial_paps::run(
        to_functor,
        modify_info_state,
        to_pure,
        to_bind.clone(),
        ctx_q,
        inst_monad.clone(),
        get_info_state.clone(),
        inst_finally,
        x.clone(),
        with_info_tree_context_paps::prod_fst().into_obj(),
    );
    let k = with_info_tree_context_paps::if_enabled(
        x,
        inst_monad,
        inst_info_tree,
        to_bind.clone(),
        run.into_obj(),
    );
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `withSavedPartialInfoContext x ctx?` (its erased types dropped; private in Lean).
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Main.0.Lean.Elab.withSavedPartialInfoContext", erased = [0, 3])]
pub fn with_saved_partial_info_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    x: lean_obj::Obj,
    ctx_q: lean_obj::Obj,
) -> lean_obj::Obj {
    with_saved_partial_info_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        x,
        ctx_q,
    )
}

mod save_ctx_paps {
    lean_obj::import! {
        pub pap fn finish(env: lean_obj::Obj, mctx: lean_obj::Obj, opts: lean_obj::Obj, ns: lean_obj::Obj, open_decls: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__0" / 7;
        pub pap fn ngen(inst_ngen: lean_obj::Obj, env: lean_obj::Obj, mctx: lean_obj::Obj, opts: lean_obj::Obj, ns: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__1" / 8;
        pub pap fn open_decls(inst_ngen: lean_obj::Obj, env: lean_obj::Obj, mctx: lean_obj::Obj, opts: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, get_open_decls: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__2" / 8;
        pub pap fn namespace(inst_resolve: lean_obj::Obj, inst_ngen: lean_obj::Obj, env: lean_obj::Obj, mctx: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__3" / 7;
        pub pap fn options(inst_options: lean_obj::Obj, inst_resolve: lean_obj::Obj, inst_ngen: lean_obj::Obj, env: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__4" / 7;
        pub pap fn mctx(inst_mctx: lean_obj::Obj, inst_options: lean_obj::Obj, inst_resolve: lean_obj::Obj, inst_ngen: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__5" / 7;
        pub pap fn with_file_map(ctx: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_save___redArg___lam__0" / 3;
        pub pap fn file_map(to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, inst_file_map: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_CommandContextInfo_save___redArg___lam__1" / 4;
    }
}

/// `saveNoFileMap`'s result (its `_lam_0`): `{ env, fileMap := default, mctx, options, currNamespace,
/// openDecls, ngen }` (no command environment).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_0")]
pub fn save_no_file_map_finish(
    env: lean_obj::Obj,
    mctx: lean_obj::Obj,
    opts: lean_obj::Obj,
    ns: lean_obj::Obj,
    open_decls: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    ngen: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi as _,
    };
    let ctx = CommandContextInfo::mk(
        lean_obj::Value::from_obj(env),
        lean_types::Option::none(),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP
            .get()
            .default()
            .clone(),
        lean_obj::Value::from_obj(mctx),
        lean_obj::Value::from_obj(opts),
        Name::from_obj(ns),
        lean_obj::Value::from_obj(open_decls),
        lean_obj::Value::from_obj(ngen),
    );
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), ctx.into_obj()])
}

/// `saveNoFileMap` after the open declarations (its `_lam_1`): `getNGen`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_1")]
pub fn save_no_file_map_ngen(
    inst_ngen: lean_obj::Obj,
    env: lean_obj::Obj,
    mctx: lean_obj::Obj,
    opts: lean_obj::Obj,
    ns: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    open_decls: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::meta::defs::{MonadNameGenerator, MonadNameGeneratorApi as _};
    let get = MonadNameGenerator::<lean_obj::Obj>::cast_ref(&inst_ngen)
        .get_n_gen()
        .clone();
    bind(
        &to_bind,
        get,
        save_ctx_paps::finish(env, mctx, opts, ns, open_decls, to_pure).into_obj(),
    )
}

/// `saveNoFileMap` after the namespace (its `_lam_2`): `getOpenDecls`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_2")]
pub fn save_no_file_map_open_decls(
    inst_ngen: lean_obj::Obj,
    env: lean_obj::Obj,
    mctx: lean_obj::Obj,
    opts: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_open_decls: lean_obj::Obj,
    ns: lean_obj::Obj,
) -> lean_obj::Obj {
    let k = save_ctx_paps::ngen(inst_ngen, env, mctx, opts, ns, to_pure, to_bind.clone());
    bind(&to_bind, get_open_decls, k.into_obj())
}

/// `saveNoFileMap` after the options (its `_lam_3`): `getCurrNamespace`.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_3")]
pub fn save_no_file_map_namespace(
    inst_resolve: lean_obj::Obj,
    inst_ngen: lean_obj::Obj,
    env: lean_obj::Obj,
    mctx: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    opts: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::resolve_name::{MonadResolveName, MonadResolveNameApi as _};
    let r = MonadResolveName::<lean_obj::Obj>::cast_ref(&inst_resolve);
    let (get_ns, get_open_decls) = (r.get_curr_namespace().clone(), r.get_open_decls().clone());
    let k = save_ctx_paps::open_decls(
        inst_ngen,
        env,
        mctx,
        opts,
        to_pure,
        to_bind.clone(),
        get_open_decls,
    );
    bind(&to_bind, get_ns, k.into_obj())
}

/// `saveNoFileMap` after the metavariable context (its `_lam_4`): `getOptions`.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_4")]
pub fn save_no_file_map_options(
    inst_options: lean_obj::Obj,
    inst_resolve: lean_obj::Obj,
    inst_ngen: lean_obj::Obj,
    env: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    mctx: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi as _};
    let get = MonadOptions::<lean_obj::Obj>::cast_ref(&inst_options)
        .get_options()
        .clone();
    let k = save_ctx_paps::namespace(inst_resolve, inst_ngen, env, mctx, to_pure, to_bind.clone());
    bind(&to_bind, get, k.into_obj())
}

/// `saveNoFileMap` after the environment (its `_lam_5`): `getMCtx`.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg._lam_5")]
pub fn save_no_file_map_mctx(
    inst_mctx: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_resolve: lean_obj::Obj,
    inst_ngen: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    env: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi as _};
    let get = MonadMCtx::<lean_obj::Obj>::cast_ref(&inst_mctx)
        .get_m_ctx()
        .clone();
    let k = save_ctx_paps::options(
        inst_options,
        inst_resolve,
        inst_ngen,
        env,
        to_pure,
        to_bind.clone(),
    );
    bind(&to_bind, get, k.into_obj())
}

/// `CommandContextInfo.saveNoFileMap` without its erased monad (its `_redArg`): the command context
/// from the monad's environment, metavariable context, options, namespace, open declarations and
/// name generator, with the default file map.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap._redArg")]
pub fn save_no_file_map_red_arg(
    inst_monad: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_mctx: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_resolve: lean_obj::Obj,
    inst_ngen: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let get = MonadEnv::<lean_obj::Obj>::cast_ref(&inst_env)
        .get_env()
        .clone();
    let k = save_ctx_paps::mctx(
        inst_mctx,
        inst_options,
        inst_resolve,
        inst_ngen,
        to_pure,
        to_bind.clone(),
    );
    bind(&to_bind, get, k.into_obj())
}

/// `CommandContextInfo.save`'s last step (its `_lam_0`): `{ ctx with fileMap }`.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.save._redArg._lam_0")]
pub fn save_with_file_map(
    ctx: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    file_map: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi as _,
    };
    let ctx = CommandContextInfo::from_obj(ctx).with_file_map(lean_obj::Value::from_obj(file_map));
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), ctx.into_obj()])
}

/// `CommandContextInfo.save` after `saveNoFileMap` (its `_lam_1`): `getFileMap`.
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.save._redArg._lam_1")]
pub fn save_file_map(
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    inst_file_map: lean_obj::Obj,
    ctx: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::position::{MonadFileMap, MonadFileMapApi as _};
    let get = MonadFileMap::<lean_obj::Obj>::cast_ref(&inst_file_map)
        .get_file_map()
        .clone();
    bind(
        &to_bind,
        get,
        save_ctx_paps::with_file_map(ctx, to_pure).into_obj(),
    )
}

/// `CommandContextInfo.save` without its erased monad (its `_redArg`): `saveNoFileMap` with the
/// monad's file map.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.save._redArg")]
pub fn save_red_arg(
    inst_monad: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_mctx: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_resolve: lean_obj::Obj,
    inst_ngen: lean_obj::Obj,
    inst_file_map: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let ctx = save_no_file_map_red_arg(
        inst_monad,
        inst_env,
        inst_mctx,
        inst_options,
        inst_resolve,
        inst_ngen,
    );
    bind(
        &to_bind,
        ctx,
        save_ctx_paps::file_map(to_pure, to_bind.clone(), inst_file_map).into_obj(),
    )
}

/// `CommandContextInfo.saveNoFileMap` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.saveNoFileMap", erased = [0])]
pub fn save_no_file_map_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_resolve: lean_types::lean::resolve_name::MonadResolveName<lean_obj::Obj>,
    inst_ngen: lean_types::init::meta::defs::MonadNameGenerator<lean_obj::Obj>,
) -> lean_obj::Obj {
    save_no_file_map_red_arg(
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_mctx.into_obj(),
        inst_options.into_obj(),
        inst_resolve.into_obj(),
        inst_ngen.into_obj(),
    )
}

/// `CommandContextInfo.save` (its erased monad dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.CommandContextInfo.save", erased = [0])]
pub fn save_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_resolve: lean_types::lean::resolve_name::MonadResolveName<lean_obj::Obj>,
    inst_ngen: lean_types::init::meta::defs::MonadNameGenerator<lean_obj::Obj>,
    inst_file_map: lean_types::lean::data::position::MonadFileMap<lean_obj::Obj>,
) -> lean_obj::Obj {
    save_red_arg(
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_mctx.into_obj(),
        inst_options.into_obj(),
        inst_resolve.into_obj(),
        inst_ngen.into_obj(),
        inst_file_map.into_obj(),
    )
}

mod info_context_paps {
    lean_obj::import! {
        pub pap fn set_tree(info: lean_obj::Obj, trees_saved: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__1" / 3;
        pub pap fn modify(trees_saved: lean_obj::Obj, modify_info_state: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__2" / 3;
        pub pap fn apply_to(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__3" / 2;
        pub pap fn on_error(to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__4" / 4;
        pub pap fn finalizer(to_bind: lean_obj::Obj, mk_info_on_error: lean_obj::Obj, on_error: lean_obj::Obj, mk_info: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__6" / 6;
        pub pap fn run(to_functor: lean_obj::Obj, modify_info_state: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, mk_info_on_error: lean_obj::Obj, mk_info: lean_obj::Obj, inst_finally: lean_obj::Obj, x: lean_obj::Obj, fst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext_x27___redArg___lam__5" / 10;
        pub pap fn node(trees: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoContext___redArg___lam__0" / 3;
    }
}

/// `withInfoContext'`'s `Prod.fst` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_0", boxed)]
pub fn with_info_context_prime_fst(p: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::ProdApi as _;
    lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::cast_ref(p)
        .fst()
        .clone()
}

/// `withInfoContext'`'s tree update (its `_lam_1`): `treesSaved.push (.node info trees)` for an
/// info, `treesSaved.push (.hole mvarId)` for a hole.
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_1")]
pub fn with_info_context_prime_set_tree(
    info: lean_obj::Obj,
    trees_saved: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::core::{Sum, SumView};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoState, InfoStateApi as _, InfoTree, InfoTreeApi as _,
    };
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let s = InfoState::from_obj(s);
    let info = Sum::<Info, lean_types::lean::expr::MVarId>::from_obj(info);
    let tree = match info.view() {
        SumView::Inl { val } => InfoTree::node(val.clone(), s.trees().clone()),
        SumView::Inr { val } => InfoTree::hole(val.clone()),
        SumView::_Phantom(never, _) => match never {},
    };
    let trees = PersistentArray::<InfoTree>::from_obj(trees_saved).push(tree);
    s.with_trees(trees).into_obj()
}

/// `withInfoContext'`'s `modifyInfoTrees` (its `_lam_2`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_2")]
pub fn with_info_context_prime_modify(
    trees_saved: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    info: lean_obj::Obj,
) -> lean_obj::Obj {
    let f = info_context_paps::set_tree(info, trees_saved);
    lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![f.into_obj()])
}

/// `withInfoContext'`'s `fun info => f info` (its `_lam_3`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_3")]
pub fn with_info_context_prime_apply_to(f: lean_obj::Obj, info: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&f).apply(vec![info])
}

/// `withInfoContext'`'s error path after `mkInfoOnError` (its `_lam_4`): `pure (.inl info) >>= k`.
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_4")]
pub fn with_info_context_prime_on_error(
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    k: lean_obj::Obj,
    info: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::core::{Sum, SumApi as _};
    use lean_types::lean::elab::info_tree::types::Info;
    let inl = Sum::<Info, lean_types::lean::expr::MVarId>::inl(Info::from_obj(info));
    let x = lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), inl.into_obj()]);
    bind(&to_bind, x, k)
}

/// `withInfoContext'`'s finalizer (its `_lam_6`): `mkInfoOnError` without a result, `mkInfo a` with one.
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_6")]
pub fn with_info_context_prime_finalizer(
    to_bind: lean_obj::Obj,
    mk_info_on_error: lean_obj::Obj,
    on_error: lean_obj::Obj,
    mk_info: lean_obj::Obj,
    k: lean_obj::Obj,
    a_q: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    match lean_types::Option::<lean_obj::Obj>::from_obj(a_q)
        .get()
        .cloned()
    {
        None => bind(&to_bind, mk_info_on_error, on_error),
        Some(a) => {
            let x = lean_obj::closure::Closure::cast_ref(&mk_info).apply(vec![a]);
            bind(&to_bind, x, k)
        }
    }
}

/// `withInfoContext'`'s enabled branch after `getResetInfoTrees` (its `_lam_5`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_5")]
pub fn with_info_context_prime_run(
    to_functor: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    mk_info_on_error: lean_obj::Obj,
    mk_info: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    fst: lean_obj::Obj,
    trees_saved: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Functor, FunctorApi as _};
    let map = Functor::<lean_obj::Obj>::cast_ref(&to_functor)
        .map()
        .clone();
    let modify = info_context_paps::modify(trees_saved, modify_info_state);
    let k = info_context_paps::apply_to(modify.into_obj()).into_obj();
    let on_error = info_context_paps::on_error(to_pure, to_bind.clone(), k.clone());
    let fin =
        info_context_paps::finalizer(to_bind, mk_info_on_error, on_error.into_obj(), mk_info, k);
    let y = lean_obj::closure::Closure::cast_ref(&inst_finally).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        fin.into_obj(),
    ]);
    lean_obj::closure::Closure::cast_ref(&map).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        fst,
        y,
    ])
}

/// `withInfoContext'`'s `if (← getInfoState).enabled then … else x` (its `_lam_7`; shared with
/// `withInfoTreeContext` and `withSavedPartialInfoContext`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg._lam_7", boxed)]
pub fn with_info_context_prime_if_enabled(
    x: &lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    k: lean_obj::Obj,
    s: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    if !InfoState::cast_ref(s).enabled() {
        return x.clone();
    }
    let saved = get_reset_info_trees_red_arg(inst_monad, inst_info_tree);
    bind(&to_bind, saved, k)
}

/// `withInfoContext' x mkInfo mkInfoOnError` without its erased types (its `_redArg`): `x` with
/// the info trees it adds gathered under the info `mkInfo` makes from its result (or
/// `mkInfoOnError` when it throws), or a hole.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withInfoContext'._redArg")]
pub fn with_info_context_prime_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    mk_info: lean_obj::Obj,
    mk_info_on_error: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let to_functor = Monad::<lean_obj::Obj>::cast_ref(&inst_monad)
        .to_applicative()
        .to_functor()
        .clone()
        .into_obj();
    let (to_bind, to_pure, get_info_state, modify_info_state) =
        info_tree_ops(&inst_monad, &inst_info_tree);
    let run = info_context_paps::run(
        to_functor,
        modify_info_state,
        to_pure,
        to_bind.clone(),
        mk_info_on_error,
        mk_info,
        inst_finally,
        x.clone(),
        with_info_tree_context_paps::prod_fst().into_obj(),
    );
    let k = with_info_tree_context_paps::if_enabled(
        x,
        inst_monad,
        inst_info_tree,
        to_bind.clone(),
        run.into_obj(),
    );
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `withInfoContext' x mkInfo mkInfoOnError` (its erased types dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withInfoContext'", erased = [0, 3])]
pub fn with_info_context_prime_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    x: lean_obj::Obj,
    mk_info: lean_obj::Obj,
    mk_info_on_error: lean_obj::Obj,
) -> lean_obj::Obj {
    with_info_context_prime_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        x,
        mk_info,
        mk_info_on_error,
    )
}

/// `withInfoContext`'s `return .node info trees` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext._redArg._lam_0")]
pub fn with_info_context_node(
    trees: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    info: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{Info, InfoTree, InfoTreeApi as _};
    let t = InfoTree::node(Info::from_obj(info), lean_obj::Value::from_obj(trees));
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), t.into_obj()])
}

/// `withInfoContext`'s `fun trees => do return .node (← mkInfo) trees` (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.withInfoContext._redArg._lam_1")]
pub fn with_info_context_node_of(
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    mk_info: lean_obj::Obj,
    trees: lean_obj::Obj,
) -> lean_obj::Obj {
    bind(
        &to_bind,
        mk_info,
        info_context_paps::node(trees, to_pure).into_obj(),
    )
}

/// `withInfoContext x mkInfo` without its erased types (its `_redArg`): `withInfoTreeContext x
/// fun trees => do return .node (← mkInfo) trees`.
#[lean_obj::lean_export("Lean.Elab.withInfoContext._redArg")]
pub fn with_info_context_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    mk_info: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure) = monad_ops(&inst_monad);
    let mk_tree = save_info_paps::node_of(to_pure, to_bind, mk_info);
    with_info_tree_context_red_arg(
        inst_monad,
        inst_info_tree,
        inst_finally,
        x,
        mk_tree.into_obj(),
    )
}

/// `withInfoContext x mkInfo` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.withInfoContext", erased = [0, 3])]
pub fn with_info_context_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    x: lean_obj::Obj,
    mk_info: lean_obj::Obj,
) -> lean_obj::Obj {
    with_info_context_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        inst_finally.into_obj(),
        x,
        mk_info,
    )
}

mod info_hole_paps {
    lean_obj::import! {
        pub pap fn get_trees(to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_getInfoTrees___redArg___lam__0" / 2;
        pub pap fn mvar_id_beq() -> lean_obj::closure::Closure = "l_Lean_instBEqMVarId_beq___boxed" / 2;
        pub pap fn mvar_id_hash() -> lean_obj::closure::Closure = "l_Lean_instHashableMVarId_hash___boxed" / 1;
        pub pap fn find_assignment(beq: lean_obj::Obj, hash: lean_obj::Obj, mvar_id: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0___boxed" / 5;
        pub pap fn assign(beq: lean_obj::Obj, hash: lean_obj::Obj, mvar_id: lean_obj::Obj, info_tree: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_assignInfoHoleId___redArg___lam__0" / 5;
        pub pap fn assign_if_unassigned(inst_info_tree: lean_obj::Obj, f: lean_obj::Obj, dflt: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_assignInfoHoleId___redArg___lam__1___boxed" / 4;
        pub pap fn modify_after(modify_info_state: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoHole___redArg___lam__0___boxed" / 3;
        pub pap fn restore(trees_saved: lean_obj::Obj, dflt: lean_obj::Obj, beq: lean_obj::Obj, hash: lean_obj::Obj, mvar_id: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoHole___redArg___lam__1___boxed" / 6;
        pub pap fn run(to_functor: lean_obj::Obj, dflt: lean_obj::Obj, beq: lean_obj::Obj, hash: lean_obj::Obj, mvar_id: lean_obj::Obj, modify_info_state: lean_obj::Obj, inst_finally: lean_obj::Obj, x: lean_obj::Obj, fst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withInfoHole___redArg___lam__2" / 10;
    }
}

/// `getInfoTrees`'s `return s.trees` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.getInfoTrees._redArg._lam_0")]
pub fn get_info_trees_ret(to_pure: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let trees = InfoState::from_obj(s).trees().clone().into_obj();
    lean_obj::closure::Closure::cast_ref(&to_pure).apply(vec![lean_obj::Obj::boxed(0), trees])
}

/// `getInfoTrees` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.getInfoTrees._redArg")]
pub fn get_info_trees_red_arg(
    inst_info_tree: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure, get_info_state, _) = info_tree_ops(&inst_monad, &inst_info_tree);
    bind(
        &to_bind,
        get_info_state,
        info_hole_paps::get_trees(to_pure).into_obj(),
    )
}

/// `getInfoTrees` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.getInfoTrees", erased = [0])]
pub fn get_info_trees_entry(
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_obj::Obj {
    get_info_trees_red_arg(inst_info_tree.into_obj(), inst_monad.into_obj())
}

/// The info-hole assignment's key instances (`instBEqMVarId`, `instHashableMVarId`, as closures).
fn mvar_id_instances() -> (lean_obj::Obj, lean_obj::Obj) {
    (
        info_hole_paps::mvar_id_beq().into_obj(),
        info_hole_paps::mvar_id_hash().into_obj(),
    )
}

/// `getInfoHoleIdAssignment?`'s `return s.assignment[mvarId]` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.getInfoHoleIdAssignment?._redArg._lam_0", boxed)]
pub fn get_info_hole_id_assignment_find(
    beq: lean_obj::Obj,
    hash: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    s: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _, InfoTree};
    let r =
        crate::data::data::persistent_hash_map::find_q::<lean_types::lean::expr::MVarId, InfoTree>(
            lean_obj::Value::from_obj(beq),
            lean_obj::Value::from_obj(hash),
            InfoState::cast_ref(s).assignment(),
            lean_obj::Value::from_obj(mvar_id),
        );
    lean_obj::closure::Closure::cast_ref(&to_pure)
        .apply(vec![lean_obj::Obj::boxed(0), r.into_obj()])
}

/// `getInfoHoleIdAssignment? mvarId` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.getInfoHoleIdAssignment?._redArg")]
pub fn get_info_hole_id_assignment_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, to_pure, get_info_state, _) = info_tree_ops(&inst_monad, &inst_info_tree);
    let (beq, hash) = mvar_id_instances();
    bind(
        &to_bind,
        get_info_state,
        info_hole_paps::find_assignment(beq, hash, mvar_id, to_pure).into_obj(),
    )
}

/// `getInfoHoleIdAssignment? mvarId` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.getInfoHoleIdAssignment?", erased = [0])]
pub fn get_info_hole_id_assignment_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    mvar_id: lean_types::lean::expr::MVarId,
) -> lean_obj::Obj {
    get_info_hole_id_assignment_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        mvar_id.into_obj(),
    )
}

/// `assignInfoHoleId`'s update (its `_lam_0`): `{ s with assignment := s.assignment.insert mvarId infoTree }`.
#[lean_obj::lean_export("Lean.Elab.assignInfoHoleId._redArg._lam_0")]
pub fn assign_info_hole_id_assign(
    beq: lean_obj::Obj,
    hash: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    info_tree: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let s = InfoState::from_obj(s);
    let a = crate::data::data::persistent_hash_map::insert(
        lean_obj::Value::from_obj(beq),
        lean_obj::Value::from_obj(hash),
        s.assignment().clone(),
        lean_obj::Value::from_obj(mvar_id),
        lean_obj::Value::from_obj(info_tree),
    );
    s.with_assignment(a).into_obj()
}

static ASSIGN_INFO_HOLE_ID_PANIC: lean_obj::LeanLazy<lean_obj::LString> = lean_obj::LeanLazy::new(
    || {
        slean_init::system::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Elab.InfoTree.Main"),
            &lean_obj::LString::new("Lean.Elab.assignInfoHoleId"),
            Nat::from_u64(384),
            Nat::from_u64(2),
            &lean_obj::LString::new(
                "assertion violation: ( __do_lift._@.Lean.Elab.InfoTree.Main.2379084842._hygCtx._hyg.19.0 ).isNone\n  ",
            ),
        )
    },
);

/// `assignInfoHoleId`'s `assert!` (its `_lam_1`): the update when the hole is unassigned, a panic
/// (`default`) otherwise.
#[lean_obj::lean_export("Lean.Elab.assignInfoHoleId._redArg._lam_1", boxed)]
pub fn assign_info_hole_id_if_unassigned(
    inst_info_tree: lean_obj::Obj,
    f: lean_obj::Obj,
    dflt: &lean_obj::Obj,
    assigned: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    if lean_types::Option::<lean_obj::Obj>::cast_ref(assigned)
        .get()
        .is_none()
    {
        let modify = MonadInfoTree::<lean_obj::Obj>::cast_ref(&inst_info_tree)
            .modify_info_state()
            .clone();
        return lean_obj::closure::Closure::cast_ref(&modify).apply(vec![f]);
    }
    slean_init::core_data::init::prelude::panic(
        lean_types::init::prelude::Inhabited::cast_ref(dflt),
        ASSIGN_INFO_HOLE_ID_PANIC.get().clone(),
    )
}

/// `assignInfoHoleId mvarId infoTree` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.assignInfoHoleId._redArg")]
pub fn assign_info_hole_id_red_arg(
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    info_tree: lean_obj::Obj,
) -> lean_obj::Obj {
    let (to_bind, _) = monad_ops(&inst_monad);
    let (beq, hash) = mvar_id_instances();
    let f = info_hole_paps::assign(beq, hash, mvar_id.clone(), info_tree);
    let x =
        get_info_hole_id_assignment_red_arg(inst_monad.clone(), inst_info_tree.clone(), mvar_id);
    let dflt = slean_init::core_data::init::prelude::inst_inhabited_of_monad(
        lean_obj::Value::from_obj(inst_monad),
        lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)),
    );
    let k = info_hole_paps::assign_if_unassigned(inst_info_tree, f.into_obj(), dflt.into_obj());
    bind(&to_bind, x, k.into_obj())
}

/// `assignInfoHoleId mvarId infoTree` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.assignInfoHoleId", erased = [0])]
pub fn assign_info_hole_id_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    mvar_id: lean_types::lean::expr::MVarId,
    info_tree: lean_types::lean::elab::info_tree::types::InfoTree,
) -> lean_obj::Obj {
    assign_info_hole_id_red_arg(
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        mvar_id.into_obj(),
        info_tree.into_obj(),
    )
}

/// `withInfoHole`'s finalizer (its `_lam_0`): `modifyInfoState f`.
#[lean_obj::lean_export("Lean.Elab.withInfoHole._redArg._lam_0", boxed)]
pub fn with_info_hole_modify(
    modify_info_state: lean_obj::Obj,
    f: lean_obj::Obj,
    _x: &lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&modify_info_state).apply(vec![f])
}

/// `withInfoHole`'s update (its `_lam_1`): the saved trees back, the hole assigned the last new tree
/// when there is one.
#[lean_obj::lean_export("Lean.Elab.withInfoHole._redArg._lam_1", boxed)]
pub fn with_info_hole_restore(
    trees_saved: lean_obj::Obj,
    dflt: &lean_obj::Obj,
    beq: lean_obj::Obj,
    hash: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _, InfoTree};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let _ = dflt;
    let s = InfoState::from_obj(s);
    let n = slean_rt::containers::persistent_array::PersistentArrayExt::size(s.trees());
    if n == 0 {
        return s
            .with_trees(lean_obj::Value::from_obj(trees_saved))
            .into_obj();
    }
    let last: InfoTree = s.trees().get(n - 1).expect("index below the size").clone();
    let a = crate::data::data::persistent_hash_map::insert(
        lean_obj::Value::from_obj(beq),
        lean_obj::Value::from_obj(hash),
        s.assignment().clone(),
        lean_obj::Value::from_obj(mvar_id),
        last,
    );
    s.with_trees(lean_obj::Value::from_obj(trees_saved))
        .with_assignment(a)
        .into_obj()
}

/// `withInfoHole`'s enabled branch after `getResetInfoTrees` (its `_lam_2`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withInfoHole._redArg._lam_2")]
pub fn with_info_hole_run(
    to_functor: lean_obj::Obj,
    dflt: lean_obj::Obj,
    beq: lean_obj::Obj,
    hash: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    modify_info_state: lean_obj::Obj,
    inst_finally: lean_obj::Obj,
    x: lean_obj::Obj,
    fst: lean_obj::Obj,
    trees_saved: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Functor, FunctorApi as _};
    let map = Functor::<lean_obj::Obj>::cast_ref(&to_functor)
        .map()
        .clone();
    let restore = info_hole_paps::restore(trees_saved, dflt, beq, hash, mvar_id);
    let fin = info_hole_paps::modify_after(modify_info_state, restore.into_obj());
    let y = lean_obj::closure::Closure::cast_ref(&inst_finally).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        fin.into_obj(),
    ]);
    lean_obj::closure::Closure::cast_ref(&map).apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        fst,
        y,
    ])
}

/// `withInfoHole mvarId x` without its erased types (its `_redArg`): `x`, the info tree it adds
/// assigned to the hole `mvarId`, when info trees are enabled.
#[lean_obj::lean_export("Lean.Elab.withInfoHole._redArg")]
pub fn with_info_hole_red_arg(
    inst_finally: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_info_tree: lean_obj::Obj,
    mvar_id: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let to_functor = Monad::<lean_obj::Obj>::cast_ref(&inst_monad)
        .to_applicative()
        .to_functor()
        .clone()
        .into_obj();
    let (to_bind, _, get_info_state, modify_info_state) =
        info_tree_ops(&inst_monad, &inst_info_tree);
    let (beq, hash) = mvar_id_instances();
    let dflt = crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE_DEFAULT
        .get()
        .clone()
        .into_obj();
    let run = info_hole_paps::run(
        to_functor,
        dflt,
        beq,
        hash,
        mvar_id,
        modify_info_state,
        inst_finally,
        x.clone(),
        with_info_tree_context_paps::prod_fst().into_obj(),
    );
    let k = with_info_tree_context_paps::if_enabled(
        x,
        inst_monad,
        inst_info_tree,
        to_bind.clone(),
        run.into_obj(),
    );
    bind(&to_bind, get_info_state, k.into_obj())
}

/// `withInfoHole mvarId x` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.withInfoHole", erased = [0, 1])]
pub fn with_info_hole_entry(
    inst_finally: lean_types::init::control::except::MonadFinally<lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_info_tree: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
    mvar_id: lean_types::lean::expr::MVarId,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_info_hole_red_arg(
        inst_finally.into_obj(),
        inst_monad.into_obj(),
        inst_info_tree.into_obj(),
        mvar_id.into_obj(),
        x,
    )
}

/// `withSaveInfoContext x` at a monad over `MetaM` (`meta_of` reaches its `MetaM` layer): with info
/// trees enabled, `x` with fresh info trees, then each tree it made (its metavariables
/// substituted) wrapped in the current command context (`CommandContextInfo.save`, the same for
/// every tree) and appended to the saved ones, also when `x` throws.
pub fn with_save_info_context_meta<'b, H, R, E>(
    t: &mut H,
    meta_of: impl for<'x> Fn(&'x mut H) -> &'x mut MetaM<'b>,
    x: impl FnOnce(&mut H) -> Result<R, E>,
) -> Result<R, E> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi as _, InfoStateApi as _, InfoTree,
        InfoTreeApi as _, PartialContextInfo, PartialContextInfoApi as _,
    };
    use lean_types::lean::meta::basic::StateApi as _;
    if !meta_of(t)
        .inner_mut()
        .with_state(|s| s.info_state().enabled())
    {
        return x(t);
    }
    // getResetInfoTrees
    let trees_saved = meta_of(t)
        .inner_mut()
        .with_state(|s| s.info_state().trees().clone());
    meta_of(t).inner_mut().state().update(|s| {
        let i = s.info_state().clone().with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ));
        s.with_info_state(i)
    });
    let r = x(t);
    let ctx = meta_of(t).inner_mut().ctx().clone();
    let (env, ngen, st) = meta_of(t)
        .inner_mut()
        .with_state(|s| (s.env().clone(), s.ngen().clone(), s.info_state().clone()));
    let info = CommandContextInfo::mk(
        env,
        LOption::none(),
        ctx.to_cold().file_map().clone(),
        meta_of(t).with_state(|s| s.mctx().clone()),
        crate::env::core_m_ops::checked_options(&ctx),
        ctx.to_cold().curr_namespace().clone(),
        ctx.to_cold().open_decls().clone(),
        ngen,
    );
    let caps = vec![st.assignment().clone().into_obj(), info.into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
        let tree = InfoTree::from_obj(args.remove(0));
        let tree =
            crate::elab::info_tree::basic::substitute(tree, lean_obj::Value::cast_ref(&c[0]));
        let info = CommandContextInfo::cast_ref(&c[1]).clone();
        InfoTree::context(PartialContextInfo::command_ctx(info), tree).into_obj()
    });
    let trees = crate::data::data::persistent_array::map(
        f.into_obj(),
        ::lean_obj::retype(st.trees().clone()),
    );
    let merged = ::lean_obj::retype(crate::data::data::persistent_array::append(
        ::lean_obj::retype(trees_saved),
        &trees,
    ));
    meta_of(t).inner_mut().state().update(|s| {
        let i = s.info_state().clone().with_trees(merged);
        s.with_info_state(i)
    });
    r
}

/// `withSavedPartialInfoContext x ctx?` (private in Lean) at a monad with its own info state:
/// with info trees enabled, `x` with fresh info trees, then each tree it made (its metavariables
/// substituted) wrapped in the partial context `ctx?` gives (when it gives one; a read of the
/// context, the same for every tree) and appended to the saved ones, also when `x` throws.
pub fn with_saved_partial_info_context_with<H: InfoTreeM, R, E>(
    t: &mut H,
    x: impl FnOnce(&mut H) -> Result<R, E>,
    ctx_q: impl FnOnce(&mut H) -> LOption<lean_types::lean::elab::info_tree::types::PartialContextInfo>,
) -> Result<R, E> {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        InfoStateApi as _, InfoTree, InfoTreeApi as _, PartialContextInfo,
    };
    if !t.get_info_state().enabled() {
        return x(t);
    }
    let trees_saved = t.get_info_state().trees().clone();
    t.modify_info_state(|s| {
        s.with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ))
    });
    let r = x(t);
    let st = t.get_info_state();
    let ctx = ctx_q(t);
    let caps = vec![st.assignment().clone().into_obj(), ctx.into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
        let tree = InfoTree::from_obj(args.remove(0));
        let tree =
            crate::elab::info_tree::basic::substitute(tree, lean_obj::Value::cast_ref(&c[0]));
        match LOption::<PartialContextInfo>::cast_ref(&c[1]).get() {
            None => tree.into_obj(),
            Some(ctx) => InfoTree::context(ctx.clone(), tree).into_obj(),
        }
    });
    let trees = crate::data::data::persistent_array::map(
        f.into_obj(),
        ::lean_obj::retype(st.trees().clone()),
    );
    let merged = ::lean_obj::retype(crate::data::data::persistent_array::append(
        ::lean_obj::retype(trees_saved),
        &trees,
    ));
    t.modify_info_state(|s| s.with_trees(merged));
    r
}

/// `withInfoTreeContext x mkInfoTree` at a monad with its own info state: with info trees enabled,
/// `x` with fresh info trees, then the tree `mkInfoTree` makes of the trees it added pushed onto
/// the saved ones, also when `x` throws (an exception of `mkInfoTree` replaces `x`'s outcome).
pub fn with_info_tree_context_with<H: InfoTreeM, R, E>(
    t: &mut H,
    x: impl FnOnce(&mut H) -> Result<R, E>,
    mk_info_tree: impl FnOnce(
        &mut H,
        lean_types::lean::data::persistent_array::PersistentArray<InfoTree>,
    ) -> Result<InfoTree, E>,
) -> Result<R, E> {
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    if !t.get_info_state().enabled() {
        return x(t);
    }
    let trees_saved = t.get_info_state().trees().clone();
    t.modify_info_state(|s| {
        s.with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ))
    });
    let r = x(t);
    let trees = t.get_info_state().trees().clone();
    let tree = mk_info_tree(t, trees)?;
    t.modify_info_state(|s| s.with_trees(trees_saved.push(tree)));
    r
}

/// `throwUnknownConstant constName` at `CoreM`, as this module's compiled `addConstInfo` chain
/// specializes it (`getConstVal`'s error path; other crates' Rust calls the symbol too):
/// slean_core's `throwUnknownConstant`.
#[lean_obj::lean_export(
    "Lean.throwUnknownConstant._at_.Lean.getConstVal._at_.Lean.mkConstWithLevelParams._at_.Lean.Elab.addConstInfo._at_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo.spec_0.spec_0.spec_1.spec_2._redArg",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn throw_unknown_constant_spec(
    m: &mut CoreM<'_>,
    n: lean_obj::Obj,
) -> Result<lean_obj::Obj, Exception> {
    crate::core::rt::monad_env::throw_unknown_constant(m, Name::from_obj(n))
}
