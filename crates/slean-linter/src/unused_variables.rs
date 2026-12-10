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
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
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
            let ctx = lean_calls::lean::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                to_lean_option(ctx),
            );
            visit(cx, st, t, ctx.get().cloned(), ignored);
        }
        InfoTreeView::Node { i, children } => match ctx {
            Some(ci) => {
                if pre_node(cx, st, &ci, i, children, ignored) {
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
                        visit(cx, st, c, ctx2.clone(), ignored);
                    }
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
                        let Some(range) = lean_calls::lean::elab::info_tree::util::range_q(info)
                            .get()
                            .cloned()
                        else {
                            return true;
                        };
                        if !is_original(&lean_calls::lean::elab::info_tree::basic::info_stx(info)) {
                            return true;
                        }
                        let s = std::mem::replace(&mut st.const_decls, HashSet::empty());
                        st.const_decls = s.insert(range);
                    }
                }
                ExprView::Fvar { fvar_id } => {
                    let id = fvar_id.clone();
                    let Some(range) = lean_calls::lean::elab::info_tree::util::range_q(info)
                        .get()
                        .cloned()
                    else {
                        return true;
                    };
                    let info_stx = lean_calls::lean::elab::info_tree::basic::info_stx(info);
                    if !is_original(&info_stx) {
                        return true;
                    }
                    if ti.is_binder() {
                        let found =
                            lean_calls::lean::local_context::find_q(ti.lctx().clone(), id.clone());
                        let Some(ldecl) = found.get() else {
                            return true;
                        };
                        let user_name = lean_calls::lean::local_context::user_name(ldecl);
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
