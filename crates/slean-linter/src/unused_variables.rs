//! Port of Lean v4.36.0's `src/Lean/Linter/UnusedVariables.lean` (Copyright Mario Carneiro and
//! Sebastian Ullrich, Apache 2.0) on lean-obj's safe API: the options, the alias resolution, the
//! `sorry` check, the info-tree pass collecting the linter's references (`collectReferences`) and
//! the walk over tactic metavariable assignments (`visitAssignments`), which the linter runs on
//! every command.

#![forbid(unsafe_code)]

use lean_containers::hash_map::HashMapExt;
use lean_containers::hash_set::HashSetExt;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, SourceInfoView, Syntax, SyntaxView};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::info_tree::types::{
    ContextInfo, Info, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi};
use lean_types::lean::linter::unused_variables::{
    FVarDefinition, FVarDefinitionApi, References, ReferencesApi,
};
use lean_types::lean::syntax::Range;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;
type Assignment = PersistentHashMap<MVarId, Expr>;

fn name(parts: &[&str]) -> Name {
    slean_core::rt::names::name(parts)
}

// ---------------------------------------------------------------------------------------------
// Options (getLinterUnusedVariables, getLinterUnusedVariablesFunArgs,
// getLinterUnusedVariablesPatternVars)

/// `getLinterUnusedVariables o`: `linter.unusedVariables` (default `true`).
pub fn get_linter_unused_variables(o: &LinterOptions) -> bool {
    crate::init::get_linter_value(&name(&["linter", "unusedVariables"]), true, o)
}

/// `getLinterUnusedVariablesFunArgs o`.
pub fn get_linter_unused_variables_fun_args(o: &LinterOptions) -> bool {
    let def = get_linter_unused_variables(o);
    crate::init::get_bool(
        o.to_options(),
        &name(&["linter", "unusedVariables", "funArgs"]),
        def,
    )
}

/// `getLinterUnusedVariablesPatternVars o`.
pub fn get_linter_unused_variables_pattern_vars(o: &LinterOptions) -> bool {
    let def = get_linter_unused_variables(o);
    crate::init::get_bool(
        o.to_options(),
        &name(&["linter", "unusedVariables", "patternVars"]),
        def,
    )
}

// ---------------------------------------------------------------------------------------------
// The ignore functions' registry (addBuiltinUnusedVariablesIgnoreFn)

lean_obj::global! {
    /// `builtinUnusedVariablesIgnoreFnsRef : IO.Ref (Array IgnoreFunction)`.
    pub static BUILTIN_IGNORE_FNS_REF: Obj = "l_Lean_Linter_builtinUnusedVariablesIgnoreFnsRef";
}

/// `addBuiltinUnusedVariablesIgnoreFn h`.
pub fn add_builtin_unused_variables_ignore_fn(h: Obj) -> IoResult<()> {
    match lean_obj::monad::LeanRef::<LArray<Obj>>::new(BUILTIN_IGNORE_FNS_REF.get().clone()) {
        Some(r) => {
            r.modify(|fns| fns.push(h));
            Ok(())
        }
        None => Err(lean_calls::init::system::io_error::user_error(
            LString::new("builtinUnusedVariablesIgnoreFnsRef is not an IO.Ref"),
        )),
    }
}

// ---------------------------------------------------------------------------------------------
// followAliases, hasSorry

/// `followAliases aliases x`: the end of `x`'s alias chain.
pub fn follow_aliases(aliases: &HashMap<FVarId, FVarId>, x: FVarId) -> FVarId {
    let mut x = x;
    while let Some(y) = aliases.get(&x) {
        x = y.clone();
    }
    x
}

/// `hasSorry stx`: whether `stx` contains a `sorry` term or a `sorry`/`admit` tactic.
pub fn has_sorry(stx: &Syntax) -> bool {
    let kinds = [
        name(&["Lean", "Parser", "Term", "sorry"]),
        name(&["Lean", "Parser", "Tactic", "tacticSorry"]),
        name(&["Lean", "Parser", "Tactic", "tacticAdmit"]),
    ];
    // `Syntax.find?` with `Syntax.isOfKind`: only nodes can have these kinds
    fn go(stx: &Syntax, kinds: &[Name; 3]) -> bool {
        match stx.view() {
            SyntaxView::Node { kind, args, .. } => {
                kinds.iter().any(|k| k == kind) || args.iter().any(|a| go(a, kinds))
            }
            _ => false,
        }
    }
    go(stx, &kinds)
}

// ---------------------------------------------------------------------------------------------
// collectReferences

/// The pass's fixed inputs.
struct Cx {
    cmd_stx_range: Range,
    linter_sets: Obj,
    analyze_tactics: Name,
    decl_id: Name,
}

/// `References`, field by field while the pass updates them.
struct Refs {
    const_decls: HashSet<Range>,
    fvar_defs: HashMap<Range, FVarDefinition>,
    fvar_uses: HashSet<FVarId>,
    fvar_aliases: HashMap<FVarId, FVarId>,
    assignments: LArray<Assignment>,
}

/// `String.Range.contains r pos` (excluding the stop position).
fn range_contains(r: &Range, pos: &lean_types::init::prelude::PosRaw) -> bool {
    use lean_types::init::prelude::PosRawApi;
    use lean_types::lean::syntax::RangeApi;
    r.start().byte_idx() <= pos.byte_idx() && pos.byte_idx() < r.stop().byte_idx()
}

fn is_original(stx: &Syntax) -> bool {
    matches!(
        lean_calls::init::prelude::get_head_info(stx).view(),
        SourceInfoView::Original { .. }
    )
}

/// `InfoTree.findInfo? (· matches .ofTacticInfo ..) t |>.isSome`.
fn has_tactic_info(t: &InfoTree) -> bool {
    match t.view() {
        InfoTreeView::Context { t, .. } => has_tactic_info(t),
        InfoTreeView::Node { i, children } => {
            matches!(i.view(), InfoView::OfTacticInfo { .. })
                || children.foldl(false, |found, c| found || has_tactic_info(c))
        }
        _ => false,
    }
}

/// `collectReferences.skipDeclIdIfPresent stx`.
fn skip_decl_id_if_present(cx: &Cx, stx: Syntax) -> Syntax {
    // `stx.isOfKind declId` (only a node has that kind), then `stx[0]`
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if *kind == cx.decl_id => {
            args.iter().next().cloned().unwrap_or_else(Syntax::missing)
        }
        _ => stx,
    }
}

/// `collectReferences.go trees ctx?` (under `ignored`, the pass's reader).
fn go<'a>(
    cx: &Cx,
    st: &mut Refs,
    trees: impl Iterator<Item = &'a InfoTree>,
    ctx: Option<ContextInfo>,
    ignored: bool,
) {
    for tree in trees {
        visit(cx, st, tree, ctx.clone(), ignored);
    }
}

/// `InfoTree.visitM'` with the pass's `preNode` (Lean/Elab/InfoTree/Util.lean: InfoTree.visitM).
fn visit(cx: &Cx, st: &mut Refs, t: &InfoTree, ctx: Option<ContextInfo>, ignored: bool) {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx =
                slean_elab::info_tree::basic::merge_into_outer_q(i.clone(), to_lean_option(ctx));
            visit(cx, st, t, ctx.get().cloned(), ignored);
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                if pre_node(cx, st, &ci, i, children, ignored) {
                    let ctx2 = slean_elab::info_tree::basic::update_context_q(
                        lean_types::Option::some(ci),
                        i,
                    );
                    let ctx2 = ctx2.get().cloned();
                    children.foldl((), |(), c| visit(cx, st, c, ctx2.clone(), ignored));
                }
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
            }
        },
        _ => {}
    }
}

/// `Lean.Linter.collectMacroExpansions? range tree` (src/Lean/Linter/Util.lean): from the
/// smallest node covering `range` upwards, the macro expansions on the way, the one applied first
/// first (`some []` when there are none, `none` when no node covers `range`). Its monad is only
/// `pure`, so it runs as a plain walk.
fn collect_macro_expansions_q(
    range: &Range,
    tree: &InfoTree,
    memo: &InfoRangeMemo,
) -> Option<Vec<lean_types::lean::elab::info_tree::types::MacroExpansionInfo>> {
    match collect_macro_expansions_go(range, tree, None, memo) {
        Some(Some(mut r)) => {
            r.reverse();
            Some(r)
        }
        _ => None,
    }
}

/// `collectMacroExpansions?.go`: `tree.visitM (postNode := …)` (`InfoTree.visitM.go`, the
/// default `preNode`), `none` for a hole or a context-free node (after its panic).
/// Info nodes' ranges (`Info.range?`) for one `run`, by node: `collectMacroExpansions?` asks it of
/// every node of every info tree, again for each declaration the linter checks, and computing a
/// range walks to the syntax's last token. The trees stay alive for the whole run, so a node's
/// address names it.
type InfoRangeMemo =
    std::cell::RefCell<slean_leanobj::fx::FxHashMap<usize, Option<(usize, usize)>>>;

fn collect_macro_expansions_go(
    range: &Range,
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    memo: &InfoRangeMemo,
) -> Option<Option<Vec<lean_types::lean::elab::info_tree::types::MacroExpansionInfo>>> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx =
                slean_elab::info_tree::basic::merge_into_outer_q(i.clone(), to_lean_option(ctx));
            collect_macro_expansions_go(range, t, ctx.get().cloned(), memo)
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                let ctx2 =
                    slean_elab::info_tree::basic::update_context_q(lean_types::Option::some(ci), i);
                let ctx2 = ctx2.get().cloned();
                // `results.filterMap id |>.filterMap id`: the children's found lists.
                let results: Vec<Vec<_>> = children.foldl(Vec::new(), |mut acc, c| {
                    if let Some(Some(r)) = collect_macro_expansions_go(range, c, ctx2.clone(), memo)
                    {
                        acc.push(r);
                    }
                    acc
                });
                let mei = match i.view() {
                    InfoView::OfMacroExpansionInfo { i } => Some(i.clone()),
                    _ => None,
                };
                if let Some(first) = results.into_iter().next() {
                    let mut r = Vec::new();
                    if let Some(m) = mei {
                        r.push(m);
                    }
                    r.extend(first);
                    return Some(Some(r));
                }
                // `i.contains range.start && i.contains (includeStop := true) range.stop`
                let key = i.as_obj().addr();
                let cached = memo.borrow().get(&key).copied();
                let info_range = cached.unwrap_or_else(|| {
                    let r = slean_elab::info_tree::util::range_q(i).get().map(range_pos);
                    memo.borrow_mut().insert(key, r);
                    r
                });
                let (range_start, range_stop) = range_pos(range);
                let contains = |pos: usize, include_stop: bool| {
                    info_range.is_some_and(|(start, stop)| {
                        start <= pos
                            && if include_stop {
                                pos <= stop
                            } else {
                                pos < stop
                            }
                    })
                };
                if contains(range_start, false) && contains(range_stop, true) {
                    return Some(Some(mei.into_iter().collect()));
                }
                Some(None)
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
                None
            }
        },
        _ => None,
    }
}

fn to_lean_option<T: Value>(o: Option<T>) -> lean_types::Option<T> {
    match o {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// The pass's `preNode ci info children`: whether to visit the children.
fn pre_node(
    cx: &Cx,
    st: &mut Refs,
    ci: &ContextInfo,
    info: &Info,
    children: &lean_types::lean::data::persistent_array::PersistentArray<InfoTree>,
    ignored: bool,
) -> bool {
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi, ContextInfoApi, FVarAliasInfoApi, TacticInfoApi, TermInfoApi,
    };
    use lean_types::lean::elab::term::term_elab_m::BodyInfoApi;
    use lean_types::lean::metavar_context::MetavarContextApi;
    let options: &Options = ci.to_command_context_info().options();
    match info.view() {
        InfoView::OfCustomInfo { .. } => {
            if !crate::init::get_bool(options, &cx.analyze_tactics, false) {
                if let Some(body) =
                    lean_calls::lean::elab::term::term_elab_m::get_body_info_q(info).get()
                {
                    if let Some(value) = body.value_q().get() {
                        let mctx = ci.to_command_context_info().mctx().clone();
                        let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(
                            mctx,
                            value.clone(),
                        );
                        let e = r.fst().clone();
                        let a = Assignment::empty().insert(MVarId::mk(Name::anonymous()), e);
                        let assignments = std::mem::replace(&mut st.assignments, LArray::new());
                        st.assignments = assignments.push(a);
                        let tactics_present =
                            children.foldl(false, |found, c| found || has_tactic_info(c));
                        let cs: Vec<InfoTree> = children.foldl(Vec::new(), |mut v, c| {
                            v.push(c.clone());
                            v
                        });
                        go(
                            cx,
                            st,
                            cs.iter(),
                            Some(ci.clone()),
                            ignored || tactics_present,
                        );
                        return false;
                    }
                }
            }
        }
        InfoView::OfTermInfo { i: ti } => {
            if ignored {
                return true;
            }
            match ti.expr().view() {
                ExprView::Const { .. } => {
                    if ti.is_binder() {
                        let Some(range) = slean_elab::info_tree::util::range_q(info).get().cloned()
                        else {
                            return true;
                        };
                        if !is_original(&slean_elab::info_tree::basic::info_stx(info)) {
                            return true;
                        }
                        let s = std::mem::replace(&mut st.const_decls, HashSet::empty());
                        st.const_decls = s.insert(range);
                    }
                }
                ExprView::Fvar { fvar_id } => {
                    let id = fvar_id.clone();
                    let Some(range) = slean_elab::info_tree::util::range_q(info).get().cloned()
                    else {
                        return true;
                    };
                    let info_stx = slean_elab::info_tree::basic::info_stx(info);
                    if !is_original(&info_stx) {
                        return true;
                    }
                    if ti.is_binder() {
                        let found =
                            slean_data::vocab::local_context::find_q(ti.lctx().clone(), id.clone());
                        let Some(ldecl) = found.get() else {
                            return true;
                        };
                        let user_name = slean_data::vocab::local_context::user_name(ldecl);
                        use lean_types::lean::syntax::RangeApi;
                        if !range_contains(&cx.cmd_stx_range, range.start())
                            || lean_calls::init::prelude::has_macro_scopes(&user_name)
                        {
                            return true;
                        }
                        let opts = LinterOptions::mk(options.clone(), cx.linter_sets.clone());
                        if !get_linter_unused_variables(&opts) {
                            return true;
                        }
                        let stx = skip_decl_id_if_present(cx, info_stx);
                        if let NameView::Str { str, .. } =
                            lean_calls::init::prelude::get_id(&stx).view()
                        {
                            if str.as_str().starts_with('_') {
                                return true;
                            }
                        }
                        let defs = std::mem::replace(&mut st.fvar_defs, HashMap::empty());
                        let def = match defs.get(&range) {
                            Some(r) => {
                                let r = r.clone();
                                let aliases = r.aliases().clone().push(id);
                                r.with_aliases(aliases)
                            }
                            None => FVarDefinition::mk(
                                user_name,
                                stx,
                                opts.to_options().clone(),
                                LArray::new().push(id),
                            ),
                        };
                        st.fvar_defs = defs.insert(range, def);
                    } else {
                        let s = std::mem::replace(&mut st.fvar_uses, HashSet::empty());
                        st.fvar_uses = s.insert(id);
                    }
                }
                _ => {}
            }
        }
        InfoView::OfTacticInfo { i: ti } => {
            if ignored {
                return true;
            }
            let a = ti.mctx_after().e_assignment().clone();
            let assignments = std::mem::replace(&mut st.assignments, LArray::new());
            st.assignments = assignments.push(a);
        }
        InfoView::OfFVarAliasInfo { i } => {
            if ignored {
                return true;
            }
            let id = follow_aliases(&st.fvar_aliases, i.base_id().clone());
            let m = std::mem::replace(&mut st.fvar_aliases, HashMap::empty());
            st.fvar_aliases = m.insert(i.id().clone(), id);
        }
        _ => {}
    }
    true
}

/// `collectReferences infoTrees cmdStxRange linterSets` on the state in `state` (a
/// `StateRefT References IO` computation's reference).
pub fn collect_references(
    info_trees: &LArray<InfoTree>,
    cmd_stx_range: Range,
    linter_sets: Obj,
    state: &lean_obj::monad::LeanRef<References>,
) {
    let cx = Cx {
        cmd_stx_range,
        linter_sets,
        analyze_tactics: name(&["linter", "unusedVariables", "analyzeTactics"]),
        decl_id: name(&["Lean", "Parser", "Command", "declId"]),
    };
    // the state taken out of the reference while the pass updates it (`ST.Ref.take` leaves a
    // box in its place), so that its maps update in place
    let mut taken = None;
    state.modify(|s| {
        taken = Some(s);
        References::from_obj(Obj::boxed(0))
    });
    let Some(s) = taken else {
        return;
    };
    let mut st = Refs {
        const_decls: s.const_decls().clone(),
        fvar_defs: s.fvar_defs().clone(),
        fvar_uses: s.fvar_uses().clone(),
        fvar_aliases: s.fvar_aliases().clone(),
        assignments: s.assignments().clone(),
    };
    drop(s);
    go(&cx, &mut st, info_trees.iter(), None, false);
    state.set(References::mk(
        st.const_decls,
        st.fvar_defs,
        st.fvar_uses,
        st.fvar_aliases,
        st.assignments,
    ));
}

// ---------------------------------------------------------------------------------------------
// visitAssignments

/// `visitAssignments set fvarUses assignments`: every free variable of the assignments' values
/// added to `fvarUses`, shared nodes, entries and expressions visited once.
pub fn visit_assignments(
    fvar_uses: &lean_obj::monad::LeanRef<HashSet<FVarId>>,
    assignments: &LArray<Assignment>,
) {
    use lean_types::lean::data::persistent_hash_map::{EntryView, NodeView};
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut found: Vec<FVarId> = Vec::new();
    fn visit_expr(e: &Expr, seen: &mut std::collections::HashSet<usize>, found: &mut Vec<FVarId>) {
        if !seen.insert(e.as_obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => found.push(fvar_id.clone()),
            _ if !e.has_fvar() => {}
            ExprView::App { r#fn, arg } => {
                visit_expr(r#fn, seen, found);
                visit_expr(arg, seen, found);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                visit_expr(binder_type, seen, found);
                visit_expr(body, seen, found);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit_expr(r#type, seen, found);
                visit_expr(value, seen, found);
                visit_expr(body, seen, found);
            }
            ExprView::Mdata { expr, .. } => visit_expr(expr, seen, found),
            ExprView::Proj { r#struct, .. } => visit_expr(r#struct, seen, found),
            _ => {}
        }
    }
    fn visit_node(
        node: &lean_types::lean::data::persistent_hash_map::Node<MVarId, Expr>,
        seen: &mut std::collections::HashSet<usize>,
        found: &mut Vec<FVarId>,
    ) {
        if !seen.insert(node.as_obj().addr()) {
            return;
        }
        match node.view() {
            NodeView::Entries { es } => {
                for entry in es.iter() {
                    if !seen.insert(entry.as_obj().addr()) {
                        continue;
                    }
                    match entry.view() {
                        EntryView::Entry { val, .. } => visit_expr(val, seen, found),
                        EntryView::Ref { node } => visit_node(node, seen, found),
                        _ => {}
                    }
                }
            }
            NodeView::Collision { vs, .. } => {
                for v in vs.iter() {
                    visit_expr(v, seen, found);
                }
            }
            _ => {}
        }
    }
    for a in assignments.iter() {
        use lean_types::lean::data::persistent_hash_map::PersistentHashMapApi;
        visit_node(a.root(), &mut seen, &mut found);
    }
    if !found.is_empty() {
        fvar_uses.modify(|mut s| {
            for id in found {
                s = s.insert(id);
            }
            s
        });
    }
}

// ---------------------------------------------------------------------------------------------
// MessageData.isUnusedVariableWarning

/// `MessageData.hasTag p msg` (Lean/Message.lean): a `tagged` name or a trace class satisfying `p`.
pub fn message_has_tag(
    msg: &lean_types::lean::message::MessageData,
    p: &dyn Fn(&Name) -> bool,
) -> bool {
    use lean_types::lean::message::{MessageDataView, TraceDataApi};
    match msg.view() {
        MessageDataView::WithContext { a1, .. }
        | MessageDataView::WithNamingContext { a1, .. }
        | MessageDataView::Nest { a1, .. }
        | MessageDataView::OfOriginatingSyntax { a1, .. } => message_has_tag(a1, p),
        MessageDataView::Group { a0 } => message_has_tag(a0, p),
        MessageDataView::Compose { a0, a1 } => message_has_tag(a0, p) || message_has_tag(a1, p),
        MessageDataView::Tagged { a0, a1 } => p(a0) || message_has_tag(a1, p),
        MessageDataView::Trace {
            data,
            msg,
            children,
        } => {
            p(data.cls())
                || message_has_tag(msg, p)
                || children.iter().any(|c| message_has_tag(c, p))
        }
        _ => false,
    }
}

/// `MessageData.isUnusedVariableWarning msg`: tagged with `linter.unusedVariables`.
pub fn is_unused_variable_warning(msg: &lean_types::lean::message::MessageData) -> bool {
    let tag = name(&["linter", "unusedVariables"]);
    message_has_tag(msg, &|n| *n == tag)
}

/// Port entries of the unused variables linter.
pub mod entries {
    use super::*;

    /// `getLinterUnusedVariables`.
    pub fn get_linter_unused_variables(o: &LinterOptions) -> bool {
        super::get_linter_unused_variables(o)
    }
    /// `getLinterUnusedVariablesFunArgs`.
    pub fn get_linter_unused_variables_fun_args(o: &LinterOptions) -> bool {
        super::get_linter_unused_variables_fun_args(o)
    }
    /// `getLinterUnusedVariablesPatternVars`.
    pub fn get_linter_unused_variables_pattern_vars(o: &LinterOptions) -> bool {
        super::get_linter_unused_variables_pattern_vars(o)
    }
    /// `addBuiltinUnusedVariablesIgnoreFn`.
    pub fn add_builtin_unused_variables_ignore_fn(h: Obj) -> IoResult<()> {
        super::add_builtin_unused_variables_ignore_fn(h)
    }
    /// `UnusedVariables.followAliases`.
    pub fn follow_aliases(aliases: &HashMap<FVarId, FVarId>, x: FVarId) -> FVarId {
        super::follow_aliases(aliases, x)
    }
    /// `MessageData.isUnusedVariableWarning`.
    pub fn is_unused_variable_warning(msg: lean_types::lean::message::MessageData) -> bool {
        super::is_unused_variable_warning(&msg)
    }
    /// `hasSorry` (private).
    pub fn has_sorry(stx: Syntax) -> bool {
        super::has_sorry(&stx)
    }
    /// `UnusedVariables.collectReferences` (`state`: the `StateRefT References IO` reference).
    pub fn collect_references(
        info_trees: &LArray<InfoTree>,
        cmd_stx_range: Range,
        linter_sets: Obj,
        state: &lean_types::init::system::st::Ref<Obj, References>,
    ) -> IoResult<()> {
        let r =
            lean_obj::monad::LeanRef::<References>::new(state.obj().clone()).ok_or_else(|| {
                lean_calls::init::system::io_error::user_error(LString::new("not an ST.Ref"))
            })?;
        super::collect_references(info_trees, cmd_stx_range, linter_sets, &r);
        Ok(())
    }
    /// `UnusedVariables.visitAssignments` (the pointer set `set` unused: the walk keeps its own).
    pub fn visit_assignments(
        _set: &Obj,
        fvar_uses: Obj,
        assignments: &LArray<Assignment>,
    ) -> IoResult<()> {
        let r = lean_obj::monad::LeanRef::<HashSet<FVarId>>::new(fvar_uses).ok_or_else(|| {
            lean_calls::init::system::io_error::user_error(LString::new("not an IO.Ref"))
        })?;
        super::visit_assignments(&r, assignments);
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// The linter (`unusedVariables._lam_0`, its `run`)

mod run_imports {
    pub use crate::rt_helpers::{get_linter_options, log_lint, to_linter_options};
    use lean_types::lean::exception::Exception;
    use lean_types::monad::CommandM;
    lean_obj::import! {
        /// `getUnusedVariablesIgnoreFns`.
        pub fn get_ignore_fns(m: &mut CommandM<'_>) -> Result<lean_obj::LArray<lean_obj::Obj>, Exception> =
            "l_Lean_Linter_getUnusedVariablesIgnoreFns"(m..2);
        /// `liftCoreM x` at `CommandElabM`.
        pub fn lift_core_m(m: &mut CommandM<'_>, x: lean_obj::Obj) -> Result<lean_obj::Obj, Exception> =
            "l_Lean_Elab_Command_liftCoreM___redArg"(x, m..2);
        /// `MessageData.hint hint suggestions ref? codeActionPrefix? forceList`, as a `CoreM` closure.
        pub pap fn hint_m(hint: lean_types::lean::message::MessageData, suggestions: lean_obj::LArray<lean_obj::Obj>, r: lean_obj::Obj, prefix: lean_obj::Obj, force_list: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_MessageData_hint___boxed" / 8;
    }
    lean_obj::global! {
        /// `linter.unusedVariables : Lean.Option Bool`.
        pub static LINTER_UNUSED_VARIABLES: lean_obj::Obj = "l_Lean_Linter_linter_unusedVariables";
        /// `linterSetsExt`.
        pub static LINTER_SETS_EXT: lean_obj::Obj = "l_Lean_Linter_linterSetsExt";
    }
}

fn range_pos(r: &Range) -> (usize, usize) {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    (
        r.start().byte_idx().to_small().unwrap_or(usize::MAX),
        r.stop().byte_idx().to_small().unwrap_or(usize::MAX),
    )
}

/// `stx.getRange?` (not canonical-only).
fn get_range(stx: &Syntax) -> Option<Range> {
    slean_data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()
}

/// Syntax nodes' ranges (`getRange?`, as positions) for one `run`, by node: `findStack?` asks it
/// of every node on the way to each declaration the linter checks, again for each declaration,
/// and computing a range walks to the node's last token (Lean/Linter/UnusedVariables.lean
/// recomputes them; a command of 600 `let`s and 300 `have`s spent most of its linting there).
/// The command's syntax and the macro expansions' outputs stay alive for the whole run, so a
/// node's address names it.
#[derive(Clone, Default)]
struct RangeMemo(
    std::sync::Arc<std::sync::Mutex<slean_leanobj::fx::FxHashMap<usize, Option<(usize, usize)>>>>,
);

impl RangeMemo {
    fn get(&self, stx: &Syntax) -> Option<(usize, usize)> {
        let key = stx.as_obj().addr();
        if let Some(r) = self.0.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
            return *r;
        }
        let r = get_range(stx).map(|r| range_pos(&r));
        self.0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(key, r);
        r
    }
}

fn bool_obj(b: bool) -> Obj {
    Obj::boxed(b as usize)
}

/// `root.findStack? visit accept`, with Rust predicates.
fn find_stack(
    root: &Syntax,
    visit: impl Fn(&Syntax) -> bool + Send + Sync + 'static,
    accept: impl Fn(&Syntax) -> bool + Send + Sync + 'static,
) -> Option<lean_types::List<lean_types::Prod<Syntax, Nat>>> {
    use lean_obj::closure::Closure;
    let v = Closure::from_fn_with(vec![], 1, move |_, a: Vec<Obj>| {
        bool_obj(visit(&Syntax::from_obj(a[0].clone())))
    });
    let acc = Closure::from_fn_with(vec![], 1, move |_, a: Vec<Obj>| {
        bool_obj(accept(&Syntax::from_obj(a[0].clone())))
    });
    slean_data::vocab::syntax::find_stack_q(root.clone(), v.into_obj(), acc.into_obj())
        .get()
        .cloned()
}

/// `range₁.includes range₂`.
fn includes(sup: (usize, usize), sub: (usize, usize)) -> bool {
    sup.0 <= sub.0 && sup.1 >= sub.1
}

/// `ignoreFns.any (· declStx stack linterOpts)`.
fn any_ignore(ignore_fns: &[Obj], decl_stx: &Syntax, stack: &Obj, opts: &LinterOptions) -> bool {
    ignore_fns.iter().any(|f| {
        let r = lean_obj::closure::Closure::from_obj(f.clone()).apply3(
            decl_stx.clone().into_obj(),
            stack.clone(),
            opts.clone().into_obj(),
        );
        r.unbox().unwrap_or(0) != 0
    })
}

/// `unusedVariables.run cmdStx`: the local variables the command declares and never uses (not
/// aliases of used ones, not global declarations, not ignored by an ignore function, also in a
/// macro expansion, nor used by a tactic's metavariable assignments), linted in position order,
/// each with the hint to rename it `_name`.
pub fn run(
    m: &mut lean_types::monad::CommandM<'_>,
    inst: &Obj,
    cmd_stx: &Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{InfoStateApi as _, MacroExpansionInfoApi as _};
    use run_imports as ri;
    let lo = ri::get_linter_options(m)?;
    if !get_linter_unused_variables(&lo) {
        return Ok(());
    }
    if m.with_state(|st| slean_data::vocab::message::has_errors(st.messages())) {
        return Ok(());
    }
    let Some(cmd_range) = get_range(cmd_stx) else {
        return Ok(());
    };
    if has_sorry(cmd_stx) {
        return Ok(());
    }
    let info_trees: LArray<InfoTree> = m.with_state(|st| {
        LArray::from_vec(st.info_state().trees().foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        }))
    });
    let env = m.with_state(|st| st.env().clone());
    let linter_sets = {
        use lean_types::lean::environment::{
            EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        let ext: PersistentEnvExtension<Obj, Obj, Obj> =
            PersistentEnvExtension::from_obj(ri::LINTER_SETS_EXT.get().clone());
        let mode = ext.to_env_extension().async_mode().clone();
        let state: Obj = slean_env::environment::persistent_get_state(
            lean_types::init::prelude::Inhabited::from_obj(inst.clone()),
            &ext,
            env.clone(),
            &mode,
            Name::anonymous(),
            false,
        );
        match state.ctor() {
            Some(c) => c.field(0).clone(),
            None => Obj::boxed(0),
        }
    };
    // `(collectReferences infoTrees cmdStxRange linterSets).run {}`
    let empty = raw_empty();
    let refs = lean_obj::monad::LeanRef::alloc(References::mk(
        HashSet::from_obj(empty.clone()),
        HashMap::from_obj(empty.clone()),
        HashSet::from_obj(empty.clone()),
        HashMap::from_obj(empty),
        LArray::new(),
    ));
    collect_references(&info_trees, cmd_range.clone(), linter_sets, &refs);
    let s = refs.get();
    if s.fvar_defs().size() == 0 {
        return Ok(());
    }
    // every alias resolved to its base
    let aliases: HashMap<FVarId, FVarId> = s
        .fvar_aliases()
        .fold(HashMap::from_obj(raw_empty()), |acc, id, base| {
            acc.insert(id.clone(), follow_aliases(s.fvar_aliases(), base.clone()))
        });
    let canon = |id: &FVarId| aliases.get(id).cloned().unwrap_or_else(|| id.clone());
    let uses0 = aliases.fold(s.fvar_uses().clone(), |uses, id, base| {
        if uses.contains(id) {
            uses.insert(base.clone())
        } else {
            uses
        }
    });
    let fvar_uses = lean_obj::monad::LeanRef::alloc(uses0);
    let ignore_fns: Vec<Obj> = ri::get_ignore_fns(m)?.iter().cloned().collect();
    let defs: Vec<(Range, FVarDefinition)> = s.fvar_defs().fold(Vec::new(), |mut v, r, d| {
        v.push((r.clone(), d.clone()));
        v
    });
    let cmd_pos = range_pos(&cmd_range);
    let _ = cmd_pos;
    let mut initialized = false;
    let mut unused: Vec<(Syntax, Name)> = Vec::new();
    let range_memo = RangeMemo::default();
    let info_range_memo = InfoRangeMemo::default();
    for (range, def) in defs {
        let decl_stx = def.stx().clone();
        let user_name = def.user_name().clone();
        let def_aliases: Vec<FVarId> = def.aliases().iter().cloned().collect();
        let used = |uses: &HashSet<FVarId>| def_aliases.iter().any(|id| uses.contains(&canon(id)));
        if used(&fvar_uses.get()) {
            continue;
        }
        if s.const_decls().contains(&range) {
            continue;
        }
        let rp = range_pos(&range);
        let memo = range_memo.clone();
        let Some(stack) = find_stack(
            cmd_stx,
            move |stx| memo.get(stx).is_some_and(|r| includes(r, rp)),
            |stx| !matches!(stx.view(), SyntaxView::Node { args, .. } if args.iter().next().is_some()),
        ) else {
            continue;
        };
        // `((id', _) :: stack)`
        let (id_prime, stack) = match stack.view() {
            lean_types::containers::ListView::Cons { head, tail } => {
                (head.fst().clone(), tail.clone())
            }
            _ => continue,
        };
        let linter_opts = ri::to_linter_options(m, def.opts().clone())?;
        let is_ident = matches!(id_prime.view(), SyntaxView::Ident { .. });
        if is_ident
            && any_ignore(
                &ignore_fns,
                &decl_stx,
                &stack.clone().into_obj(),
                &linter_opts,
            )
        {
            continue;
        }
        // the ignore functions again on the macro expansions' outputs
        let mut ignored = false;
        for tree in info_trees.iter() {
            let Some(expansions) = collect_macro_expansions_q(&range, tree, &info_range_memo)
            else {
                continue;
            };
            let hit = expansions.iter().any(|exp| {
                let out = exp.output().clone();
                let (visit_memo, accept_memo) = (range_memo.clone(), range_memo.clone());
                let found = find_stack(
                    &out,
                    move |stx| visit_memo.get(stx).is_some_and(|r| includes(r, rp)),
                    move |stx| {
                        matches!(stx.view(), SyntaxView::Ident { .. })
                            && accept_memo.get(stx) == Some(rp)
                    },
                );
                match found.as_ref().map(|l| l.view()) {
                    Some(lean_types::containers::ListView::Cons { tail, .. }) => any_ignore(
                        &ignore_fns,
                        &decl_stx,
                        &tail.clone().into_obj(),
                        &linter_opts,
                    ),
                    _ => false,
                }
            });
            if hit {
                ignored = true;
                break;
            }
        }
        if ignored {
            continue;
        }
        if !initialized {
            visit_assignments(&fvar_uses, s.assignments());
            fvar_uses.modify(|uses| {
                let arr: Vec<FVarId> = uses.fold(Vec::new(), |mut v, id| {
                    v.push(canon(id));
                    v
                });
                arr.into_iter()
                    .fold(HashSet::from_obj(raw_empty()), |acc, id| acc.insert(id))
            });
            initialized = true;
            if used(&fvar_uses.get()) {
                continue;
            }
        }
        unused.push((decl_stx, user_name));
    }
    // `unused.qsort (·.1.getPos?.get! < ·.1.getPos?.get!)`: distinct declarations' positions
    let pos = |stx: &Syntax| {
        use lean_types::init::prelude::PosRawApi as _;
        lean_calls::init::prelude::syntax_get_pos_q(stx, false)
            .get()
            .and_then(|p| p.byte_idx().to_small())
            .unwrap_or(0)
    };
    unused.sort_by_key(|(stx, _)| pos(stx));
    for (decl_stx, user_name) in unused {
        use lean_types::lean::message::{MessageData, MessageDataApi as _};
        use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
        use lean_types::lean::meta::try_this::{
            self, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
        };
        let text = format!(
            "_{}",
            lean_calls::init::data::to_string::name::to_string(user_name.clone(), true).as_str()
        );
        let try_this = try_this::Suggestion::mk(
            SuggestionText::string(LString::new(&text)),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        let suggestion = Suggestion::mk(
            try_this,
            lean_types::Option::some(decl_stx.clone()),
            lean_types::Option::none(),
            DiffGranularity::None,
        );
        let s_ = |t: &str| {
            slean_data::vocab::message_format::string_to_message_data_port(LString::new(t))
        };
        let hint_msg = s_(
            "The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:",
        );
        let closure = ri::hint_m(
            hint_msg,
            LArray::from_vec(vec![suggestion.into_obj()]),
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
        );
        let hint = MessageData::from_obj(ri::lift_core_m(m, closure.into_obj())?);
        let msg = [
            s_("Variable name `"),
            slean_data::vocab::message::message_of_name(user_name),
            s_("` is not explicitly referenced."),
            hint,
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap();
        ri::log_lint(m, ri::LINTER_UNUSED_VARIABLES.get().clone(), decl_stx, msg)?;
    }
    Ok(())
}

/// `{}` for a `Std.HashMap`/`Std.HashSet` (`emptyWithCapacity 8`).
fn raw_empty() -> Obj {
    lean_containers::hash_map::raw::empty(8)
}

/// Port entry of the linter's `run`.
pub mod run_entries {
    use super::*;

    /// `unusedVariables._lam_0` (`run`, given the linter sets' `Inhabited` default `inst`).
    pub fn lam_0(
        m: &mut lean_types::monad::CommandM<'_>,
        inst: Obj,
        cmd_stx: Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        run(m, &inst, &Syntax::from_obj(cmd_stx))?;
        Ok(Obj::boxed(0))
    }
}

lean_obj::global! {
    /// `unusedVariablesIgnoreFnsExt : PersistentEnvExtension Name (Name × IgnoreFunction)
    /// (List Name × Array IgnoreFunction)` (registered at startup).
    pub static UNUSED_VARIABLES_IGNORE_FNS_EXT: lean_obj::Obj = "l_Lean_Linter_unusedVariablesIgnoreFnsExt";
}

/// `getUnusedVariablesIgnoreFns : CommandElabM (Array IgnoreFunction)`
/// (src/Lean/Linter/UnusedVariables.lean): `(unusedVariablesIgnoreFnsExt.getState (← getEnv)).2`.
pub fn get_unused_variables_ignore_fns(
    m: &mut lean_types::monad::CommandM<'_>,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::StateApi as _;
    let env = m.with_state(|st| st.env().clone());
    // `Inhabited (List Name × Array IgnoreFunction)`: `([], #[])`
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(crate::missing_docs::persistent_state_snd(
        UNUSED_VARIABLES_IGNORE_FNS_EXT.get(),
        env,
        empty,
    ))
}

// ---------------------------------------------------------------------------------------------
// mkIgnoreFnImpl: an `IgnoreFunction` interpreted from the environment.

/// `mkIgnoreFnImpl constName` (`ImportM`, the implementation of the opaque `mkIgnoreFn`): the
/// value of the constant, which must have type `Lean.Linter.IgnoreFunction`.
pub fn mk_ignore_fn_impl(
    const_name: Name,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::environment::ContextApi as _;
    let user_error =
        |s: String| lean_types::init::system::io_error::Error::user_error(LString::new(&s));
    let shown = || lean_calls::init::data::to_string::name::to_string(const_name.clone(), true);
    let Some(info) = slean_env::environment::find_q(ctx.env().clone(), const_name.clone(), false)
        .get()
        .cloned()
    else {
        return Err(user_error(format!(
            "Unknown constant `{}`",
            shown().as_str()
        )));
    };
    let ty = slean_data::vocab::declaration::ci_type(&info);
    let ignore_fn = Name::str(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Lean")),
            LString::new("Linter"),
        ),
        LString::new("IgnoreFunction"),
    );
    if !matches!(ty.view(), ExprView::Const { decl_name, .. } if *decl_name == ignore_fn) {
        return Err(user_error(format!(
            "unexpected unused_variables_ignore_fn at '{}', must be of type `Lean.Linter.IgnoreFunction`",
            shown().as_str()
        )));
    }
    let r =
        lean_calls::lean::environment::eval_const::<Obj>(ctx.env(), ctx.opts(), &const_name, true);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(lean_types::init::system::io_error::Error::user_error(
            a0.clone(),
        )),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `mkIgnoreFnImpl constName`.
pub fn entry_mk_ignore_fn_impl(
    const_name: Name,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_ignore_fn_impl(const_name, ctx)
}
