//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/Provider.lean` (Copyright Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API, first part: the syntax and info tree searches the code
//! action providers use (`findTactic?` with its `visit`, `merge` and `go`, and
//! `findInfoTree?`), and the two builtin providers (`holeCodeActionProvider`,
//! `cmdCodeActionProvider`, `RequestM` with the context last).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, SourceInfoView, Syntax};
use lean_types::lean::elab::info_tree::types::{ContextInfo, Info, InfoTree, InfoTreeView};
use lean_types::lean::server::code_actions::provider::{FindTacticResult, FindTacticResultView};
use lean_types::lean::syntax::Range;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

type Stack = List<Prod<Syntax, Nat>>;

fn byte_idx(p: &PosRaw) -> Nat {
    p.byte_idx().clone()
}

fn pos_le(a: &PosRaw, b: &PosRaw) -> bool {
    byte_idx(a) <= byte_idx(b)
}

fn get_pos(stx: &Syntax, canonical_only: bool) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn get_tail_pos(stx: &Syntax, canonical_only: bool) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
}

fn num_args(stx: &Syntax) -> usize {
    slean_init::core_data::init::prelude::syntax_get_num_args(stx)
        .to_u64()
        .unwrap_or(u64::MAX) as usize
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

fn push(stack: &Stack, stx: &Syntax, i: usize) -> Stack {
    List::cons(Prod::new(stx.clone(), Nat::small(i)), stack.clone())
}

fn dotted(s: &str) -> Name {
    s.split('.').fold(Name::anonymous(), |n, p| {
        Name::str(n, lean_obj::LString::new(p))
    })
}

/// `findTactic?.visit range stx prev?`.
pub fn visit(range: &Range, stx: &Syntax, prev: Option<&PosRaw>) -> Option<bool> {
    let left = get_pos(stx, true)?;
    if !pos_le(prev.unwrap_or(&left), range.start()) {
        return None;
    }
    let info = slean_init::core_data::init::meta::defs::syntax_get_tail_info(stx);
    let SourceInfoView::Original {
        trailing,
        end_pos: right,
        ..
    } = info.view()
    else {
        return None;
    };
    let trailing_size = slean_init::core_data::init::prelude::substring_raw_bsize(trailing);
    if byte_idx(right).add(&trailing_size) < byte_idx(range.stop()) {
        return None;
    }
    Some(pos_le(&left, range.start()) && pos_le(range.stop(), right))
}

/// `findTactic?.merge r₁ r₂`.
pub fn merge(r1: Option<&FindTacticResult>, r2: &FindTacticResult) -> FindTacticResult {
    if let Some(r1) = r1
        && let (
            FindTacticResultView::TacticSeq {
                preferred: true, ..
            },
            FindTacticResultView::TacticSeq {
                preferred: false, ..
            },
        ) = (r1.view(), r2.view())
    {
        return r1.clone();
    }
    r2.clone()
}

/// `findTactic?.go preferred range stack stx prev?`: `None` is the search's `failure` (an
/// ambiguous match), `Some(None)` no match below `stx`.
pub fn go(
    preferred: &dyn Fn(&PosRaw) -> bool,
    range: &Range,
    stack: &Stack,
    stx: &Syntax,
    prev: Option<&PosRaw>,
) -> Option<Option<FindTacticResult>> {
    if kind(stx) == dotted("Lean.Parser.Tactic.tacticSeq") {
        let s0 = arg(stx, 0);
        let bracket = kind(&s0) == dotted("Lean.Parser.Tactic.tacticSeqBracketed");
        let arg_idx = if bracket { 1 } else { 0 };
        let stack = push(&push(stack, stx, 0), &s0, arg_idx);
        let stx = arg(&s0, arg_idx);
        let n = num_args(&stx);
        let main_res = get_pos(&arg(&stx, 0), false).map(|pos| {
            let mut i = n.div_ceil(2);
            for j in 0..n {
                if let Some(pos2) = get_pos(&arg(&stx, 2 * j), false)
                    && byte_idx(range.stop()) < byte_idx(&pos2)
                {
                    i = j;
                    break;
                }
            }
            FindTacticResult::tactic_seq(
                bracket || preferred(&pos),
                Nat::small(i),
                push(&stack, &stx, 0),
            )
        });
        let mut child_res: Option<FindTacticResult> = None;
        let mut i = 0;
        while i < n {
            let si = arg(&stx, i);
            if let Some(inner) = visit(range, &si, None) {
                let stack = push(&stack, &stx, i);
                let below = go(preferred, range, &stack, &si, None)?;
                let child = below.or_else(|| {
                    if inner {
                        Some(FindTacticResult::tactic(push(&stack, &si, 0)))
                    } else {
                        None
                    }
                });
                if let Some(child) = child {
                    if child_res.is_some() {
                        return None;
                    }
                    child_res = Some(merge(main_res.as_ref(), &child));
                }
            }
            i += 2;
        }
        Some(child_res.or(main_res))
    } else {
        let mut child_res: Option<FindTacticResult> = None;
        let mut prev: Option<PosRaw> = prev.cloned();
        for i in 0..num_args(stx) {
            let si = arg(stx, i);
            if visit(range, &si, prev.as_ref()).is_some()
                && let Some(child) = go(preferred, range, &push(stack, stx, i), &si, prev.as_ref())?
            {
                if child_res.is_some() {
                    return None;
                }
                child_res = Some(child);
            }
            prev = get_tail_pos(&si, true).or(prev);
        }
        Some(child_res)
    }
}

/// `findTactic? preferred range root`.
pub fn find_tactic_q(
    preferred: &dyn Fn(&PosRaw) -> bool,
    range: &Range,
    root: &Syntax,
) -> Option<FindTacticResult> {
    visit(range, root, None)?;
    go(preferred, range, &List::nil(), root, None)?
}

/// `findInfoTree? kind tgtRange ctx? t f canonicalOnly`.
pub fn find_info_tree_q(
    kind_name: &Name,
    tgt_range: &Range,
    ctx: Option<ContextInfo>,
    t: &InfoTree,
    f: &dyn Fn(&ContextInfo, &Info) -> bool,
    canonical_only: bool,
) -> Option<(ContextInfo, InfoTree)> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = crate::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                LOption::from_option(ctx),
            )
            .get()
            .cloned();
            find_info_tree_q(kind_name, tgt_range, ctx, t, f, canonical_only)
        }
        InfoTreeView::Node { i, children } => {
            if let Some(c) = &ctx {
                let stx = crate::elab::info_tree::basic::info_stx(i);
                if let Some(range) =
                    crate::data::vocab::syntax::get_range_q(&stx, canonical_only).get()
                    && kind(&stx) == *kind_name
                    && byte_idx(range.start()) == byte_idx(tgt_range.start())
                    && byte_idx(range.stop()) == byte_idx(tgt_range.stop())
                    && f(c, i)
                {
                    return Some((c.clone(), t.clone()));
                }
            }
            let child_ctx = crate::elab::info_tree::basic::update_context_q(
                LOption::from_option(ctx.clone()),
                i,
            )
            .get()
            .cloned();
            use slean_rt::containers::PersistentArrayExt as _;
            children.foldl(None, |found, c| {
                found.or_else(|| {
                    find_info_tree_q(
                        kind_name,
                        tgt_range,
                        child_ctx.clone(),
                        c,
                        f,
                        canonical_only,
                    )
                })
            })
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The builtin providers

use lean_types::lean::data::lsp::code_actions::CodeActionParams;
use lean_types::lean::server::code_actions::basic::LazyCodeAction;
use lean_types::lean::server::requests::{RequestContext, RequestError};
use lean_types::lean::server::snapshots::Snapshot;

/// `doc.meta.text.lspPosToUtf8Pos params.range.start` and `.end`.
fn params_range(params: &CodeActionParams, rc: &RequestContext) -> (u64, u64) {
    use lean_types::lean::server::file_worker::utils::EditableDocumentApi as _;
    use lean_types::lean::server::file_worker::utils::EditableDocumentCoreApi as _;
    use lean_types::lean::server::utils::DocumentMetaApi as _;
    let text = rc.doc().to_editable_document_core().meta().text().clone();
    let start =
        crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, params.range().start().clone());
    let end =
        crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, params.range().end().clone());
    (
        byte_idx(&start).to_u64().unwrap_or(u64::MAX),
        byte_idx(&end).to_u64().unwrap_or(u64::MAX),
    )
}

/// Whether `stx`'s canonical range overlaps `[start, end]`.
fn overlaps(stx: &Syntax, start: u64, end: u64) -> bool {
    match (get_pos(stx, true), get_tail_pos(stx, true)) {
        (Some(head), Some(tail)) => {
            byte_idx(&head).to_u64().unwrap_or(u64::MAX) <= end
                && start <= byte_idx(&tail).to_u64().unwrap_or(u64::MAX)
        }
        _ => false,
    }
}

/// `(acts.flatMapM (· args…))`: each action run in `rc`, their results appended.
fn flat_map_actions(
    acts: &[Obj],
    args: Vec<Obj>,
    rc: &RequestContext,
) -> Result<Vec<LazyCodeAction>, RequestError> {
    let mut out = Vec::new();
    for act in acts {
        let r = crate::server::server::requests::run_request(act, args.clone(), rc)?;
        out.extend(
            lean_obj::LArray::<LazyCodeAction>::from_obj(r)
                .iter()
                .cloned(),
        );
    }
    Ok(out)
}

/// `holeCodeActionProvider params snap`.
pub fn hole_code_action_provider(
    params: CodeActionParams,
    snap: Snapshot,
    rc: &RequestContext,
) -> Result<Vec<LazyCodeAction>, RequestError> {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, TermInfo, TermInfoApi as _};
    let (start, end) = params_range(&params, rc);
    // The elaborator names are the closure's capture (spec 003 FR13).
    let holes_elabs = lean_obj::LArray::from_vec(vec![
        dotted("Lean.Elab.Term.elabHole"),
        dotted("Lean.Elab.Term.elabSyntheticHole"),
        dotted("Lean.Elab.Term.elabSorry"),
    ]);
    let f = Closure::from_fn_with(vec![holes_elabs.into_obj()], 3, move |caps, mut args| {
        let holes_elabs = lean_obj::LArray::<Name>::cast_ref(&caps[0]);
        let result: lean_obj::LArray<Prod<ContextInfo, TermInfo>> = Value::from_obj(args.remove(2));
        let info = Info::from_obj(args.remove(1));
        let ctx = ContextInfo::from_obj(args.remove(0));
        let lean_types::lean::elab::info_tree::types::InfoView::OfTermInfo { i } = info.view()
        else {
            return result.into_obj();
        };
        let ei = i.to_elab_info();
        if !holes_elabs.iter().any(|n| n == ei.elaborator()) {
            return result.into_obj();
        }
        if !overlaps(ei.stx(), start, end) {
            return result.into_obj();
        }
        result.push(Prod::new(ctx, i.clone())).into_obj()
    });
    let tree = crate::server::server::snapshots::snapshot_info_tree(snap.clone());
    let holes: lean_obj::LArray<Prod<ContextInfo, TermInfo>> =
        lean_obj::Value::from_obj(crate::elab::info_tree::util::fold_info(
            f.into_obj(),
            lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
            tree,
        ));
    if holes.len() != 1 {
        return Ok(Vec::new());
    }
    let hole = holes.get(0).expect("one hole").clone();
    let (ctx, info) = (hole.fst().clone(), hole.snd().clone());
    let ext = crate::lean_globals::lean::server::code_actions::attr::HOLE_CODE_ACTION_EXT.get();
    let st = persistent_ext_state(
        ext,
        &snap,
        Prod::new(lean_obj::LArray::new(), lean_obj::LArray::new()),
    );
    let acts: Vec<Obj> = st.snd().iter().cloned().collect();
    flat_map_actions(
        &acts,
        vec![
            params.into_obj(),
            snap.into_obj(),
            ctx.into_obj(),
            info.into_obj(),
        ],
        rc,
    )
}

/// `ext.getState snap.env` (`PersistentEnvExtension.getState`, its default async mode).
fn persistent_ext_state<A: Value, B: Value, S: Value>(
    ext: &lean_types::lean::environment::PersistentEnvExtension<A, B, S>,
    snap: &Snapshot,
    default: S,
) -> S {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let env = crate::server::server::snapshots::snapshot_env(snap);
    let mode = ext.to_env_extension().async_mode().clone();
    let inh = lean_types::init::prelude::Inhabited::mk(default);
    crate::core::rt::compat::persistent_ext_get_state(
        inh,
        ext,
        env,
        &mode,
        Name::anonymous(),
        false,
    )
}

/// `cmdCodeActionProvider params snap`.
pub fn cmd_code_action_provider(
    params: CodeActionParams,
    snap: Snapshot,
    rc: &RequestContext,
) -> Result<Vec<LazyCodeAction>, RequestError> {
    use lean_types::lean::elab::info_tree::types::{CommandInfoApi as _, ElabInfoApi as _};
    use lean_types::lean::server::code_actions::attr::{
        CommandCodeActions, CommandCodeActionsApi as _,
    };
    use slean_rt::containers::TreeMapExt as _;
    let (start, end) = params_range(&params, rc);
    let f = Closure::from_fn(3, move |mut args| {
        let result: lean_obj::LArray<Prod<ContextInfo, InfoTree>> = Value::from_obj(args.remove(2));
        let node = InfoTree::from_obj(args.remove(1));
        let ctx = ContextInfo::from_obj(args.remove(0));
        let InfoTreeView::Node { i, .. } = node.view() else {
            return result.into_obj();
        };
        let lean_types::lean::elab::info_tree::types::InfoView::OfCommandInfo { i: ci } = i.view()
        else {
            return result.into_obj();
        };
        if !overlaps(ci.to_elab_info().stx(), start, end) {
            return result.into_obj();
        }
        result.push(Prod::new(ctx, node.clone())).into_obj()
    });
    let tree = crate::server::server::snapshots::snapshot_info_tree(snap.clone());
    let cmds: lean_obj::LArray<Prod<ContextInfo, InfoTree>> =
        lean_obj::Value::from_obj(crate::elab::info_tree::util::fold_info_tree(
            lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
            f.into_obj(),
            tree,
        ));
    let ext = crate::lean_globals::lean::server::code_actions::attr::CMD_CODE_ACTION_EXT.get();
    let default = Prod::new(
        lean_obj::LArray::new(),
        crate::lean_globals::lean::server::code_actions::attr::INST_INHABITED_COMMAND_CODE_ACTIONS_DEFAULT
            .get()
            .clone(),
    );
    let actions: CommandCodeActions = persistent_ext_state(ext, &snap, default).snd().clone();
    let on_cmd: lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::LArray<Obj>> =
        Value::from_obj(actions.on_cmd().clone());
    let mut out = Vec::new();
    let run = |act: &Obj,
               ctx: &ContextInfo,
               node: &InfoTree,
               out: &mut Vec<LazyCodeAction>|
     -> Result<(), RequestError> {
        let args = vec![
            params.clone().into_obj(),
            snap.clone().into_obj(),
            ctx.clone().into_obj(),
            node.clone().into_obj(),
        ];
        // `try out := out ++ (← act …) catch _ => pure ()`.
        if let Ok(r) = crate::server::server::requests::run_request(act, args, rc) {
            out.extend(
                lean_obj::LArray::<LazyCodeAction>::from_obj(r)
                    .iter()
                    .cloned(),
            );
        }
        Ok(())
    };
    for p in cmds.iter() {
        let (ctx, node) = (p.fst(), p.snd());
        let InfoTreeView::Node { i, .. } = node.view() else {
            // `unreachable!`: `cmds` only holds command info nodes.
            continue;
        };
        let lean_types::lean::elab::info_tree::types::InfoView::OfCommandInfo { i: ci } = i.view()
        else {
            continue;
        };
        let kind = kind(ci.to_elab_info().stx());
        if let Some(arr) = on_cmd.get(slean_rt::containers::name::quick_cmp, &kind) {
            for act in arr.iter() {
                run(act, ctx, node, &mut out)?;
            }
        }
        for act in actions.on_any_cmd().iter() {
            run(act, ctx, node, &mut out)?;
        }
    }
    Ok(out)
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::builtin_registrar(
        "Lean.Server.addBuiltinCodeActionProvider",
        names = "Lean.CodeAction.holeCodeActionProvider",
        arity = "4",
        decl = "Lean.CodeAction.holeCodeActionProvider",
        lean_src = "Lean/Server/CodeActions/Provider.lean:34"
    )]
    #[lean_obj::lean_export("Lean.CodeAction.holeCodeActionProvider", io, boxed)]
    pub fn hole_code_action_provider(
        params: CodeActionParams,
        snap: Snapshot,
        rc: &RequestContext,
    ) -> Result<lean_obj::LArray<LazyCodeAction>, RequestError> {
        Ok(lean_obj::LArray::from_vec(
            super::hole_code_action_provider(params, snap, rc)?,
        ))
    }
    #[lean_obj::builtin_registrar(
        "Lean.Server.addBuiltinCodeActionProvider",
        names = "Lean.CodeAction.cmdCodeActionProvider",
        arity = "4",
        decl = "Lean.CodeAction.cmdCodeActionProvider",
        lean_src = "Lean/Server/CodeActions/Provider.lean:173"
    )]
    #[lean_obj::lean_export("Lean.CodeAction.cmdCodeActionProvider", io, boxed)]
    pub fn cmd_code_action_provider(
        params: CodeActionParams,
        snap: Snapshot,
        rc: &RequestContext,
    ) -> Result<lean_obj::LArray<LazyCodeAction>, RequestError> {
        Ok(lean_obj::LArray::from_vec(super::cmd_code_action_provider(
            params, snap, rc,
        )?))
    }
    use super::*;

    fn pred(preferred: &Obj) -> impl Fn(&PosRaw) -> bool + '_ {
        move |p: &PosRaw| {
            Closure::cast_ref(preferred)
                .apply1(p.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }

    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.Provider.0.Lean.CodeAction.findTactic?.visit",
        boxed
    )]
    pub fn visit(
        range: &Range,
        stx: &Syntax,
        prev: LOption<PosRaw>,
    ) -> LOption<lean_types::Boxed<bool>> {
        LOption::from_option(super::visit(range, stx, prev.get()).map(lean_types::Boxed::new))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.Provider.0.Lean.CodeAction.findTactic?.merge",
        boxed
    )]
    pub fn merge(r1: &LOption<FindTacticResult>, r2: &FindTacticResult) -> FindTacticResult {
        super::merge(r1.get(), r2)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.Provider.0.Lean.CodeAction.findTactic?.go"
    )]
    pub fn go(
        preferred: Obj,
        range: Range,
        stack: Stack,
        stx: Syntax,
        prev: LOption<PosRaw>,
    ) -> LOption<LOption<FindTacticResult>> {
        let p = pred(&preferred);
        LOption::from_option(
            super::go(&p, &range, &stack, &stx, prev.get()).map(LOption::from_option),
        )
    }
    #[lean_obj::lean_export("Lean.CodeAction.findTactic?")]
    pub fn find_tactic_q(preferred: Obj, range: Range, root: Syntax) -> LOption<FindTacticResult> {
        let p = pred(&preferred);
        LOption::from_option(super::find_tactic_q(&p, &range, &root))
    }
    #[lean_obj::lean_export("Lean.CodeAction.findInfoTree?", boxed)]
    pub fn find_info_tree_q(
        kind: &Name,
        tgt_range: &Range,
        ctx: LOption<ContextInfo>,
        t: InfoTree,
        f: Obj,
        canonical_only: bool,
    ) -> LOption<Prod<ContextInfo, InfoTree>> {
        let g = |c: &ContextInfo, i: &Info| {
            Closure::cast_ref(&f)
                .apply2(c.clone().into_obj(), i.clone().into_obj())
                .unbox()
                == Some(1)
        };
        LOption::from_option(
            super::find_info_tree_q(kind, tgt_range, ctx.get().cloned(), &t, &g, canonical_only)
                .map(|(c, t)| Prod::new(c, t)),
        )
    }
}
