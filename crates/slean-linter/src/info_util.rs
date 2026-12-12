//! Ports of the generic info-tree helpers of Lean v4.36.0 the linters run, at the types they use:
//! `InfoTree.visitM'` (src/Lean/Elab/InfoTree/Util.lean) with a pre-node function, and
//! `Dynamic.get?` (src/Init/Dynamic.lean).

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{ContextInfo, Info, InfoTree, InfoTreeView};
use lean_types::prelude::*;

fn to_lean_option<T: lean_obj::Value>(o: Option<T>) -> lean_types::Option<T> {
    match o {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `t.visitM' preNode (fun _ _ _ _ => pure ())` from the context `ctx`: `pre` runs on every node
/// under a context, in preorder, and its children are visited when it returns `true`. A node
/// with no context panics as Lean's does.
pub fn visit_m<E>(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    pre: &mut dyn FnMut(&ContextInfo, &Info, &PersistentArray<InfoTree>) -> Result<bool, E>,
) -> Result<(), E> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = lean_calls::lean::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                to_lean_option(ctx),
            );
            visit_m(t, ctx.get().cloned(), pre)
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                if pre(&ci, i, children)? {
                    let ctx2 = lean_calls::lean::elab::info_tree::basic::update_context_q(
                        lean_types::Option::some(ci),
                        i,
                    );
                    let ctx2 = ctx2.get().cloned();
                    let cs: Vec<InfoTree> = children.foldl(Vec::new(), |mut v, c| {
                        v.push(c.clone());
                        v
                    });
                    for c in &cs {
                        visit_m(c, ctx2.clone(), pre)?;
                    }
                }
                Ok(())
            }
            None => {
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.InfoTree.Util"),
                    &LString::new(
                        "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go",
                    ),
                    Nat::small(65),
                    Nat::small(21),
                    &LString::new("unexpected context-free info tree node"),
                );
                let _: Obj = lean_calls::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
                    msg,
                );
                Ok(())
            }
        },
        _ => Ok(()),
    }
}

/// `dyn.get? α` for the type named `type_name`: a `Dynamic` is the pair of its type's name and
/// its value (`Dynamic.mkImpl`).
pub fn dynamic_get(dynamic: &Obj, type_name: &Name) -> Option<Obj> {
    let c = dynamic.ctor()?;
    if c.num_objs() < 2 {
        return None;
    }
    let n = Name::from_obj(c.field(0).clone());
    (n == *type_name).then(|| c.field(1).clone())
}

/// `t.visitM' (postNode := post)` from the context `ctx`: `post` runs on every node under a
/// context after its children (the default `preNode` visits every child).
pub fn visit_m_post<E>(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    post: &mut dyn FnMut(&ContextInfo, &Info, &PersistentArray<InfoTree>) -> Result<(), E>,
) -> Result<(), E> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = lean_calls::lean::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                to_lean_option(ctx),
            );
            visit_m_post(t, ctx.get().cloned(), post)
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                let ctx2 = lean_calls::lean::elab::info_tree::basic::update_context_q(
                    lean_types::Option::some(ci.clone()),
                    i,
                );
                let ctx2 = ctx2.get().cloned();
                let cs: Vec<InfoTree> = children.foldl(Vec::new(), |mut v, c| {
                    v.push(c.clone());
                    v
                });
                for c in &cs {
                    visit_m_post(c, ctx2.clone(), post)?;
                }
                post(&ci, i, children)
            }
            None => visit_m(t, None, &mut |_, _, _| Ok(true)),
        },
        _ => Ok(()),
    }
}

/// `Syntax.find? stx p`: the first node, in preorder, satisfying `p`.
pub fn syntax_find(
    stx: &lean_types::init::prelude::Syntax,
    p: &dyn Fn(&lean_types::init::prelude::Syntax) -> bool,
) -> Option<lean_types::init::prelude::Syntax> {
    if p(stx) {
        return Some(stx.clone());
    }
    if let lean_types::init::prelude::SyntaxView::Node { args, .. } = stx.view() {
        for a in args.iter() {
            if let Some(s) = syntax_find(a, p) {
                return Some(s);
            }
        }
    }
    None
}

/// `t.collectNodesBottomUp p` from the context `ctx` (src/Lean/Elab/InfoTree/Util.lean): `p` runs
/// on every node under a context after its children, given their results in order, concatenated;
/// `None` for a hole or a context-free node (which panics, as Lean's `visitM` does).
pub fn collect_nodes_bottom_up<T>(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    p: &mut dyn FnMut(&ContextInfo, &Info, Vec<T>) -> Vec<T>,
) -> Option<Vec<T>> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = lean_calls::lean::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                to_lean_option(ctx),
            );
            collect_nodes_bottom_up(t, ctx.get().cloned(), p)
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                let ctx2 = lean_calls::lean::elab::info_tree::basic::update_context_q(
                    lean_types::Option::some(ci.clone()),
                    i,
                );
                let ctx2 = ctx2.get().cloned();
                let cs: Vec<InfoTree> = children.foldl(Vec::new(), |mut v, c| {
                    v.push(c.clone());
                    v
                });
                let mut acc = Vec::new();
                for c in &cs {
                    if let Some(r) = collect_nodes_bottom_up(c, ctx2.clone(), p) {
                        acc.extend(r);
                    }
                }
                Some(p(&ci, i, acc))
            }
            None => {
                let _ = visit_m::<()>(t, None, &mut |_, _, _| Ok(true));
                None
            }
        },
        _ => None,
    }
}

/// `dyn.typeName`.
pub fn dynamic_type_name(dynamic: &Obj) -> Option<Name> {
    let c = dynamic.ctor()?;
    (c.num_objs() >= 1).then(|| Name::from_obj(c.field(0).clone()))
}
