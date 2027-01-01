//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTree/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! merging partial contexts, the syntax and local context of info nodes, hole substitution and
//! the trailing-whitespace update of info trees, in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! `InfoState.substituteLazy`'s `Task.mapList` continuation is an `import!` pap of its exported
//! Rust `_lam_0` (a Rust closure must not run on a task thread). Stays compiled: the derived
//! `TypeName LinterInfoGroup` instance.

pub(crate) use crate::core::rt::imports::local_context_empty as empty_lctx;
use crate::data::data::persistent_array::find_map;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, SubstringRaw, Syntax};
use lean_types::lean::data::persistent_array::{
    PersistentArray, PersistentArrayNode, PersistentArrayNodeApi, PersistentArrayNodeView,
};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::info_tree::types::{
    ChoiceInfo, ChoiceInfoApi, ChoiceResolutionInfoApi, CommandInfo, DocInfo, FieldRedeclInfoApi,
    PartialTermInfoApi, UserWidgetInfoApi,
};
use lean_types::lean::elab::info_tree::types::{
    CompletionInfo, CompletionInfoView, ContextInfo, CustomInfo, ElabInfo, FieldRedeclInfo, Info,
    InfoTree, InfoTreeView, InfoView, PartialContextInfo, PartialContextInfoView,
};
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::LocalContext;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::PersistentHashMapExt;

pub(crate) type Trees = PersistentArray<InfoTree>;

// ----- PersistentArray traversals (Lean/Data/PersistentArray.lean, at `Id`) -----

/// The elements of a persistent array in order (`foldl`/`forM` from the start).
pub(crate) fn pa_for_each<T: Value>(t: &PersistentArray<T>, mut f: impl FnMut(&T)) {
    find_map::<false, _, ()>(t, &mut |v| {
        f(v);
        None
    });
}

/// `Array.mapM f a` at `Id` (`mapMUnsafe`): each element taken out, mapped and put back, in place
/// when the array is exclusive; an empty array is returned as is (no element makes it exclusive).
fn map_array<T: Value>(mut a: LArray<T>, f: &mut impl FnMut(T) -> T) -> LArray<T> {
    if a.is_empty() {
        return a;
    }
    {
        let mut m = a.make_mut();
        for i in 0..m.len() {
            let v = m.take(i);
            m.set(i, f(v));
        }
    }
    a
}

/// `PersistentArray.mapM f t` at `Id`: the root's nodes, then the tail, rebuilt with the same shape
/// (`{ t with tail, root }`).
pub(crate) fn pa_map<T: Value>(
    t: PersistentArray<T>,
    f: &mut impl FnMut(T) -> T,
) -> PersistentArray<T> {
    fn node<T: Value>(
        n: PersistentArrayNode<T>,
        f: &mut impl FnMut(T) -> T,
    ) -> PersistentArrayNode<T> {
        enum Arr<T: Value> {
            Node(LArray<PersistentArrayNode<T>>),
            Leaf(LArray<T>),
        }
        let arr = match n.view() {
            PersistentArrayNodeView::Node { cs } => Arr::Node(cs.clone()),
            PersistentArrayNodeView::Leaf { vs } => Arr::Leaf(vs.clone()),
            _ => unreachable!(),
        };
        drop(n);
        match arr {
            Arr::Node(cs) => PersistentArrayNode::node(map_array(cs, &mut |c| node(c, f))),
            Arr::Leaf(vs) => PersistentArrayNode::leaf(map_array(vs, f)),
        }
    }
    let (root, tail) = (t.root().clone(), t.tail().clone());
    let (size, shift, tail_off) = (t.size().clone(), t.shift(), t.tail_off().clone());
    drop(t);
    let root = node(root, f);
    let tail = map_array(tail, f);
    PersistentArray::mk(root, tail, size, shift, tail_off)
}

// ----- Shared helpers -----

/// `p a` for a Lean predicate closure (`α → Bool`): the boxed `Bool` it returns.
pub(crate) fn apply_bool(p: &Closure, a: Obj) -> bool {
    p.apply1(a).unbox().expect("a closure returning Bool") != 0
}

/// `panic! msg` at a declaration of this file's module: Lean's message, then `default`.
pub(crate) fn panic_at<T: Value>(
    module: &str,
    decl: &str,
    line: u64,
    col: u64,
    msg: &str,
    default: T,
) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new(module),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    );
    lean_types::externs::init::prelude::panic_core(&Inhabited::mk(default), msg)
}

// ----- PartialContextInfo -----

/// `#[]`, `ContextInfo.autoImplicits`'s default (a closed term).
static EMPTY_EXPRS: LeanLazy<LArray<lean_types::lean::expr::Expr>> = LeanLazy::new(LArray::new);

/// `PartialContextInfo.mergeIntoOuter? inner outer?`: the inner context's fields override the
/// outer one's; a partial context without an outer command context panics (Lean's message).
#[lean_obj::lean_export("Lean.Elab.PartialContextInfo.mergeIntoOuter?")]
pub fn merge_into_outer_q(
    inner: PartialContextInfo,
    outer: LOption<ContextInfo>,
) -> LOption<ContextInfo> {
    const PANIC: &str = "Unexpected incomplete InfoTree context info.";
    let panic = |line| {
        panic_at(
            "Lean.Elab.InfoTree.Basic",
            "Lean.Elab.PartialContextInfo.mergeIntoOuter?",
            line,
            4,
            PANIC,
            LOption::none(),
        )
    };
    match (inner.view(), outer.get()) {
        (PartialContextInfoView::CommandCtx { info }, None) => LOption::some(ContextInfo::mk(
            info.clone(),
            LOption::none(),
            EMPTY_EXPRS.get().clone(),
        )),
        (PartialContextInfoView::ParentDeclCtx { .. }, None) => panic(35),
        (PartialContextInfoView::AutoImplicitCtx { .. }, None) => panic(37),
        (PartialContextInfoView::CommandCtx { info }, Some(outer)) => {
            let outer_env = outer.to_command_context_info().cmd_env_q();
            let cmd_env = if outer_env.get().is_some() {
                outer_env.clone()
            } else {
                info.cmd_env_q().clone()
            };
            let info = info.clone().with_cmd_env_q(cmd_env);
            LOption::some(outer.clone().with_to_command_context_info(info))
        }
        (PartialContextInfoView::ParentDeclCtx { parent_decl }, Some(outer)) => LOption::some(
            outer
                .clone()
                .with_parent_decl_q(LOption::some(parent_decl.clone())),
        ),
        (PartialContextInfoView::AutoImplicitCtx { auto_implicits }, Some(outer)) => {
            LOption::some(outer.clone().with_auto_implicits(auto_implicits.clone()))
        }
        _ => unreachable!(),
    }
}

// ----- CompletionInfo -----

/// `CompletionInfo.stx`.
#[lean_obj::lean_export("Lean.Elab.CompletionInfo.stx", boxed)]
pub fn completion_info_stx(c: &CompletionInfo) -> Syntax {
    match c.view() {
        CompletionInfoView::Dot { term_info, .. } => term_info.to_elab_info().stx().clone(),
        CompletionInfoView::Id { stx, .. }
        | CompletionInfoView::DotId { stx, .. }
        | CompletionInfoView::FieldId { stx, .. }
        | CompletionInfoView::NamespaceId { stx }
        | CompletionInfoView::Option { stx }
        | CompletionInfoView::ErrorName { stx, .. }
        | CompletionInfoView::EndSection { stx, .. }
        | CompletionInfoView::Tactic { stx } => stx.clone(),
        _ => unreachable!(),
    }
}

/// `CompletionInfo.lctx`: the completion's local context, or the empty one.
#[lean_obj::lean_export("Lean.Elab.CompletionInfo.lctx", boxed)]
pub fn completion_info_lctx(c: &CompletionInfo) -> LocalContext {
    match c.view() {
        CompletionInfoView::Dot { term_info, .. } => term_info.lctx().clone(),
        CompletionInfoView::Id { lctx, .. }
        | CompletionInfoView::DotId { lctx, .. }
        | CompletionInfoView::FieldId { lctx, .. } => lctx.clone(),
        _ => empty_lctx(),
    }
}

// ----- InfoTree -----

/// `InfoTree.findInfo? p t`: the first node (pre-order) whose info satisfies `p`.
#[lean_obj::lean_export("Lean.Elab.InfoTree.findInfo?")]
pub fn find_info_q(p: Obj, t: InfoTree) -> LOption<Info> {
    fn go(p: &Closure, t: &InfoTree) -> Option<Info> {
        match t.view() {
            InfoTreeView::Context { t, .. } => go(p, t),
            InfoTreeView::Node { i, children } => {
                if apply_bool(p, i.clone().into_obj()) {
                    Some(i.clone())
                } else {
                    find_map::<false, _, _>(children, &mut |c| go(p, c))
                }
            }
            _ => None,
        }
    }
    LOption::from_option(go(Closure::cast_ref(&p), &t))
}

/// `InfoTree.substitute tree assignment`: the holes replaced by their assigned trees, which are
/// substituted in turn. A subtree with no assigned hole is returned as is: Lean rebuilds it (in
/// place when it is exclusive) into an equal tree, and nothing observes the difference, so only
/// the paths to substituted holes are rebuilt here (the elaborator substitutes every tree a
/// `withInfoContext` level saves, most of them hole-free).
#[lean_obj::lean_export("Lean.Elab.InfoTree.substitute", boxed)]
pub fn substitute(tree: InfoTree, assignment: &PersistentHashMap<MVarId, InfoTree>) -> InfoTree {
    if assignment.is_empty() {
        return tree;
    }
    substitute_changed(&tree, assignment).unwrap_or(tree)
}

/// `substitute tree assignment` when it differs from `tree`, `None` when `tree` has no assigned
/// hole.
fn substitute_changed(
    tree: &InfoTree,
    assignment: &PersistentHashMap<MVarId, InfoTree>,
) -> Option<InfoTree> {
    match tree.view() {
        InfoTreeView::Context { i, t } => {
            substitute_changed(t, assignment).map(|t| InfoTree::context(i.clone(), t))
        }
        InfoTreeView::Node { i, children } => {
            pa_map_changed(children, &mut |t| substitute_changed(t, assignment))
                .map(|c| InfoTree::node(i.clone(), c))
        }
        InfoTreeView::Hole { mvar_id } => assignment
            .find(mvar_id)
            .map(|t| substitute(t.clone(), assignment)),
        _ => unreachable!(),
    }
}

/// `PersistentArray.mapM f t` at `Id` for an `f` that reports a change (`Some`) or none: `None`
/// when no element changes, else the array with the changed elements, the unchanged nodes and
/// tail shared.
fn pa_map_changed<T: Value>(
    t: &PersistentArray<T>,
    f: &mut impl FnMut(&T) -> Option<T>,
) -> Option<PersistentArray<T>> {
    fn node<T: Value>(
        n: &PersistentArrayNode<T>,
        f: &mut impl FnMut(&T) -> Option<T>,
    ) -> Option<PersistentArrayNode<T>> {
        match n.view() {
            PersistentArrayNodeView::Node { cs } => {
                array_map_changed(cs, &mut |c| node(c, f)).map(PersistentArrayNode::node)
            }
            PersistentArrayNodeView::Leaf { vs } => {
                array_map_changed(vs, f).map(PersistentArrayNode::leaf)
            }
            _ => unreachable!(),
        }
    }
    let root = node(t.root(), f);
    let tail = array_map_changed(t.tail(), f);
    if root.is_none() && tail.is_none() {
        return None;
    }
    Some(PersistentArray::mk(
        root.unwrap_or_else(|| t.root().clone()),
        tail.unwrap_or_else(|| t.tail().clone()),
        t.size().clone(),
        t.shift(),
        t.tail_off().clone(),
    ))
}

/// `Array.map f a` for an `f` that reports a change (`Some`) or none: `None` when no element
/// changes.
fn array_map_changed<T: Value>(
    a: &LArray<T>,
    f: &mut impl FnMut(&T) -> Option<T>,
) -> Option<LArray<T>> {
    let mut out: Option<Vec<T>> = None;
    for (i, v) in a.iter().enumerate() {
        match (f(v), out.as_mut()) {
            (Some(w), Some(o)) => o.push(w),
            (Some(w), None) => {
                let mut o = Vec::with_capacity(a.len());
                o.extend(a.iter().take(i).cloned());
                o.push(w);
                out = Some(o);
            }
            (None, Some(o)) => o.push(v.clone()),
            (None, None) => {}
        }
    }
    out.map(LArray::from_vec)
}

/// `Info.ofCustomInfo { stx := .missing, value := Dynamic.mk (⟨⟩ : LinterInfoGroup) }` (a closed
/// term; `Dynamic.mk` is the pair of the type's name and the value).
static LINTER_INFO_GROUP_INFO: LeanLazy<Info> = LeanLazy::new(|| {
    let type_name =
        crate::lean_globals::lean::elab::info_tree::basic::INST_TYPE_NAME_LINTER_INFO_GROUP
            .get()
            .clone()
            .into_obj();
    let value = Prod::<Obj, Obj>::new(type_name, Obj::boxed(0)).into_obj();
    Info::of_custom_info(CustomInfo::mk(Syntax::missing(), value))
});

/// Whether `i` is what a node has that `mkLinterInfoGroupNode` made.
pub(crate) fn is_linter_info_group(i: &Info) -> bool {
    i.as_obj().ptr_eq(LINTER_INFO_GROUP_INFO.get().as_obj())
}

/// `mkLinterInfoGroupNode trees`.
#[lean_obj::lean_export("Lean.Elab.mkLinterInfoGroupNode")]
pub fn mk_linter_info_group_node(trees: Trees) -> InfoTree {
    InfoTree::node(LINTER_INFO_GROUP_INFO.get().clone(), trees)
}

/// `pushInfoChild t child`: `child` appended to the children of a context's node.
#[lean_obj::lean_export("Lean.Elab.pushInfoChild")]
pub fn push_info_child(t: InfoTree, child: InfoTree) -> InfoTree {
    let parts = match t.view() {
        InfoTreeView::Context { i: ctx, t: inner } => match inner.view() {
            InfoTreeView::Node { i, children } => Some((ctx.clone(), i.clone(), children.clone())),
            _ => None,
        },
        _ => None,
    };
    match parts {
        Some((ctx, i, cs)) => {
            drop(t);
            InfoTree::context(
                ctx,
                InfoTree::node(i, crate::data::data::persistent_array::push(cs, child)),
            )
        }
        None => t,
    }
}

// ----- Info -----

/// `Info.toElabInfo?`.
#[lean_obj::lean_export("Lean.Elab.Info.toElabInfo?")]
pub fn to_elab_info_q(i: Info) -> LOption<ElabInfo> {
    // version-diff 4.35..4.36 (V4_36): `ofChoiceResolutionInfo` exists from v4.36 only: no other
    // behavior.
    let e = match i.view() {
        InfoView::OfTacticInfo { i } => Some(i.to_elab_info()),
        InfoView::OfTermInfo { i } => Some(i.to_elab_info()),
        InfoView::OfPartialTermInfo { i } => Some(i.to_elab_info()),
        InfoView::OfCommandInfo { i } => Some(i.to_elab_info()),
        InfoView::OfDelabTermInfo { i } => Some(i.to_term_info().to_elab_info()),
        InfoView::OfChoiceInfo { i } => Some(i.to_elab_info()),
        InfoView::OfDocInfo { i } => Some(i.to_elab_info()),
        InfoView::OfDocElabInfo { i } => Some(i.to_elab_info()),
        _ => None,
    };
    LOption::from_option(e.cloned())
}

/// `Info.updateContext? ctx? i`: a tactic node's context gets the tactic's final metavariable
/// context.
#[lean_obj::lean_export("Lean.Elab.Info.updateContext?", boxed)]
pub fn update_context_q(ctx: LOption<ContextInfo>, i: &Info) -> LOption<ContextInfo> {
    let mctx_after = match (ctx.get(), i.view()) {
        (Some(_), InfoView::OfTacticInfo { i }) => i.mctx_after().clone(),
        _ => return ctx,
    };
    let ctx = ctx.get().expect("some").clone();
    let cci = ctx.to_command_context_info().clone().with_mctx(mctx_after);
    LOption::some(ctx.with_to_command_context_info(cci))
}

/// `Info.stx`.
#[lean_obj::lean_export("Lean.Elab.Info.stx", boxed)]
pub fn info_stx(i: &Info) -> Syntax {
    match i.view() {
        InfoView::OfTacticInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfTermInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfPartialTermInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfCommandInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfMacroExpansionInfo { i } => i.stx().clone(),
        InfoView::OfOptionInfo { i } => i.stx().clone(),
        InfoView::OfErrorNameInfo { i } => i.stx().clone(),
        InfoView::OfFieldInfo { i } => i.stx().clone(),
        InfoView::OfCompletionInfo { i } => completion_info_stx(i),
        InfoView::OfCustomInfo { i } => i.stx().clone(),
        InfoView::OfUserWidgetInfo { i } => i.stx().clone(),
        InfoView::OfFVarAliasInfo { .. } => Syntax::missing(),
        InfoView::OfFieldRedeclInfo { i } => i.stx().clone(),
        InfoView::OfDelabTermInfo { i } => i.to_term_info().to_elab_info().stx().clone(),
        InfoView::OfChoiceInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfDocInfo { i } => i.to_elab_info().stx().clone(),
        InfoView::OfDocElabInfo { i } => i.to_elab_info().stx().clone(),
        _ => match i.view() {
            InfoView::OfChoiceResolutionInfo { i } => i.stx().clone(),
            _ => unreachable!(),
        },
    }
}

/// `{ e with stx }` for an `ElabInfo`.
fn elab_with_stx(e: &ElabInfo, stx: Syntax) -> ElabInfo {
    e.clone().with_stx(stx)
}

/// `CompletionInfo.setStx stx c` (private in Lean).
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Basic.0.Lean.Elab.CompletionInfo.setStx")]
pub fn completion_info_set_stx(stx: Syntax, c: CompletionInfo) -> CompletionInfo {
    match c.view() {
        CompletionInfoView::Dot {
            term_info,
            expected_type_q,
        } => {
            let ti = term_info
                .clone()
                .with_to_elab_info(elab_with_stx(term_info.to_elab_info(), stx));
            CompletionInfo::dot(ti, expected_type_q.clone())
        }
        CompletionInfoView::Id {
            id,
            dangling_dot,
            lctx,
            expected_type_q,
            ..
        } => CompletionInfo::id(
            stx,
            id.clone(),
            dangling_dot,
            lctx.clone(),
            expected_type_q.clone(),
        ),
        CompletionInfoView::DotId {
            id,
            lctx,
            expected_type_q,
            ..
        } => CompletionInfo::dot_id(stx, id.clone(), lctx.clone(), expected_type_q.clone()),
        CompletionInfoView::FieldId {
            id,
            lctx,
            struct_name,
            ..
        } => CompletionInfo::field_id(stx, id.clone(), lctx.clone(), struct_name.clone()),
        CompletionInfoView::NamespaceId { .. } => CompletionInfo::namespace_id(stx),
        CompletionInfoView::Option { .. } => CompletionInfo::option(stx),
        CompletionInfoView::ErrorName { partial_id, .. } => {
            CompletionInfo::error_name(stx, partial_id.clone())
        }
        CompletionInfoView::EndSection {
            id_q,
            dangling_dot,
            scope_names,
            ..
        } => CompletionInfo::end_section(stx, id_q.clone(), dangling_dot, scope_names.clone()),
        CompletionInfoView::Tactic { .. } => CompletionInfo::tactic(stx),
        _ => unreachable!(),
    }
}

/// `Info.setStx stx i` (private in Lean): `{ i with stx }` for each kind of info.
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Basic.0.Lean.Elab.Info.setStx")]
pub fn info_set_stx(stx: Syntax, i: Info) -> Info {
    match i.view() {
        InfoView::OfTacticInfo { i } => Info::of_tactic_info(
            i.clone()
                .with_to_elab_info(elab_with_stx(i.to_elab_info(), stx)),
        ),
        InfoView::OfTermInfo { i } => Info::of_term_info(
            i.clone()
                .with_to_elab_info(elab_with_stx(i.to_elab_info(), stx)),
        ),
        InfoView::OfPartialTermInfo { i } => Info::of_partial_term_info(
            i.clone()
                .with_to_elab_info(elab_with_stx(i.to_elab_info(), stx)),
        ),
        InfoView::OfCommandInfo { i } => {
            Info::of_command_info(CommandInfo::mk(elab_with_stx(i.to_elab_info(), stx)))
        }
        InfoView::OfMacroExpansionInfo { i } => {
            Info::of_macro_expansion_info(i.clone().with_stx(stx))
        }
        InfoView::OfOptionInfo { i } => Info::of_option_info(i.clone().with_stx(stx)),
        InfoView::OfErrorNameInfo { i } => Info::of_error_name_info(i.clone().with_stx(stx)),
        InfoView::OfFieldInfo { i } => Info::of_field_info(i.clone().with_stx(stx)),
        InfoView::OfCompletionInfo { i } => {
            Info::of_completion_info(completion_info_set_stx(stx, i.clone()))
        }
        InfoView::OfCustomInfo { i } => Info::of_custom_info(i.clone().with_stx(stx)),
        InfoView::OfUserWidgetInfo { i } => Info::of_user_widget_info(i.clone().with_stx(stx)),
        InfoView::OfFVarAliasInfo { i } => Info::of_f_var_alias_info(i.clone()),
        InfoView::OfFieldRedeclInfo { .. } => Info::of_field_redecl_info(FieldRedeclInfo::mk(stx)),
        InfoView::OfDelabTermInfo { i } => {
            let ti = i.to_term_info();
            let ti = ti
                .clone()
                .with_to_elab_info(elab_with_stx(ti.to_elab_info(), stx));
            Info::of_delab_term_info(i.clone().with_to_term_info(ti))
        }
        InfoView::OfChoiceInfo { i } => {
            Info::of_choice_info(ChoiceInfo::mk(elab_with_stx(i.to_elab_info(), stx)))
        }
        InfoView::OfDocInfo { i } => {
            Info::of_doc_info(DocInfo::mk(elab_with_stx(i.to_elab_info(), stx)))
        }
        InfoView::OfDocElabInfo { i } => Info::of_doc_elab_info(
            i.clone()
                .with_to_elab_info(elab_with_stx(i.to_elab_info(), stx)),
        ),
        _ => match i.view() {
            InfoView::OfChoiceResolutionInfo { i } => {
                Info::of_choice_resolution_info(i.clone().with_stx(stx))
            }
            _ => unreachable!(),
        },
    }
}

/// `InfoTree.addTrailing? trailing t`: `trailing` added to the syntax of every node it is adjacent
/// to (children are visited even when their parent's syntax does not change), or `none` when
/// nothing changed.
#[lean_obj::lean_export("Lean.Elab.InfoTree.addTrailing?")]
pub fn add_trailing_q(trailing: SubstringRaw, t: InfoTree) -> LOption<InfoTree> {
    // version-diff 4.33..4.34 (V4_34): the trailing position passed down is gated
    // (`if_else_ge_4_34!`).
    LOption::from_option(add_trailing(&trailing, &t))
}

fn add_trailing(trailing: &SubstringRaw, t: &InfoTree) -> Option<InfoTree> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            add_trailing(trailing, t).map(|t| InfoTree::context(i.clone(), t))
        }
        InfoTreeView::Node { i: info, children } => {
            let stx = crate::data::vocab::syntax::add_trailing_q(info_stx(info), trailing.clone());
            let mut changes = Vec::new();
            let mut idx = 0u64;
            pa_for_each(children, |c| {
                if let Some(c) = add_trailing(trailing, c) {
                    changes.push((idx, c));
                }
                idx += 1;
            });
            let changed = !changes.is_empty();
            let new_children = changes.into_iter().fold(children.clone(), |cs, (i, c)| {
                crate::data::data::persistent_array::set(cs, &Nat::from_u64(i), c)
            });
            let info = match stx.get() {
                None if !changed => return None,
                None => info.clone(),
                Some(stx) => info_set_stx(stx.clone(), info.clone()),
            };
            Some(InfoTree::node(info, new_children))
        }
        _ => None,
    }
}

/// `InfoTree.addTrailing trailing t`: `t` when nothing changed.
#[lean_obj::lean_export("Lean.Elab.InfoTree.addTrailing")]
pub fn add_trailing_entry(trailing: SubstringRaw, t: InfoTree) -> InfoTree {
    add_trailing(&trailing, &t).unwrap_or(t)
}

mod substitute_lazy_paps {
    lean_obj::import! {
        pub pap fn finish(s: lean_obj::Obj, trees: lean_obj::Obj, enabled: lean_obj::Obj, assignment: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_InfoState_substituteLazy___lam__0___boxed" / 5;
    }
}

/// The continuation of `InfoState.substituteLazy` (its `_lam_0`, run once the lazy assignment's
/// tasks finish): the trees with their lazy holes substituted, no lazy assignment left.
#[lean_obj::lean_export("Lean.Elab.InfoState.substituteLazy._lam_0", boxed)]
pub fn info_state_substitute_lazy_finish(
    s: Obj,
    trees: Obj,
    enabled: u8,
    assignment: Obj,
    _done: &Obj,
) -> Obj {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    // `s.trees.map (·.substitute <| s.lazyAssignment.map (·.get))`
    let s = InfoState::from_obj(s);
    let lazy: PersistentHashMap<MVarId, InfoTree> =
        crate::data::data::persistent_hash_map::map_values(s.lazy_assignment(), |t| {
            t.get().clone()
        });
    let trees = pa_map(Trees::from_obj(trees), &mut |t| substitute(t, &lazy));
    InfoState::mk(
        enabled != 0,
        Value::from_obj(assignment),
        PersistentHashMapExt::empty(),
        trees,
    )
    .into_obj()
}

/// `InfoState.substituteLazy s`: a task of `s` with every lazy hole substituted (`Task.mapList` over
/// the lazy assignment's tasks; its continuation is a closure over an exported Rust function, so
/// the state it captures is marked when the task runs on another thread).
#[lean_obj::lean_export("Lean.Elab.InfoState.substituteLazy")]
pub fn info_state_substitute_lazy(
    s: lean_types::lean::elab::info_tree::types::InfoState,
) -> lean_types::Task<lean_types::lean::elab::info_tree::types::InfoState> {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    // order: all of them are waited for
    let tasks: Vec<Obj> = s
        .lazy_assignment()
        .foldl_in_any_order(Vec::new(), |mut v, _k, t| {
            v.push(t.clone().into_obj());
            v
        });
    let (enabled, assignment, trees) = (s.enabled(), s.assignment().clone(), s.trees().clone());
    if tasks.is_empty() {
        // No lazy hole: `Task.mapList [] f` spawns `f []`, `{ s with trees := s.trees.map
        // (·.substitute ∅), lazyAssignment := {} }`, and `substitute ∅` rebuilds each tree
        // structurally unchanged, so the value is `{ s with lazyAssignment := {} }`, given here as a
        // finished task. That is a legal schedule of the original: its spawned task may already
        // have finished whenever anyone looks, so `IO.hasFinished` holding at once is one of the
        // outcomes Lean's own scheduling allows. The skipped rebuild's allocations ran on the
        // worker thread there, so the elaborating thread's heartbeats are unchanged. The spawn
        // marked the whole captured state multi-threaded and the rebuild copied every tree: on
        // one-line declarations, which never leave a hole, that was most of this function's cost.
        return lean_types::Task::pure(InfoState::mk(
            enabled,
            assignment,
            PersistentHashMapExt::empty(),
            trees,
        ));
    }
    let f = substitute_lazy_paps::finish(
        s.into_obj(),
        trees.into_obj(),
        Obj::boxed(enabled as usize),
        assignment.into_obj(),
    );
    Value::from_obj(slean_init::core_data::init::task::task_map_list(
        f.into_obj(),
        lean_types::List::from_vec(tasks).into_obj(),
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instTypeNameLinterInfoGroup", module = "Lean.Elab.InfoTree.Basic")] pub c_l_lean_elab_insttypenamelinterinfogroup "Lean.Elab.instTypeNameLinterInfoGroup" = {
        let v345_x_1 = s("LinterInfoGroup");
        let v345_x_2 = s("Elab");
        let v345_x_3 = s("Lean");
        f_l_lean_name_mkstr3(v345_x_3.clone(), v345_x_2.clone(), v345_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instImpl._@.Lean.Elab.InfoTree.Basic.357578575._hygCtx._hyg.7", module = "Lean.Elab.InfoTree.Basic")] pub c_lean_elab_instimpl_lean_elab_infotree_basic_357578575_hygctx_hyg_7 "Lean.Elab.instImpl._@.Lean.Elab.InfoTree.Basic.357578575._hygCtx._hyg.7" = { lean_obj::Value::into_obj(lean_name!("Lean.Elab.LinterInfoGroup")) } }
}
