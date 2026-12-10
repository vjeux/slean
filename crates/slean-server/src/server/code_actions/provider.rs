//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/Provider.lean` (Copyright Lean FRO,
//! Apache 2.0) on SAFETY.md's safe API, first part: the syntax and info tree searches the code
//! action providers use (`findTactic?` with its `visit`, `merge` and `go`, and
//! `findInfoTree?`). The two builtin providers (`holeCodeActionProvider`,
//! `cmdCodeActionProvider`) stay compiled.

#![forbid(unsafe_code)]

use lean_calls::init::prelude as prelude_calls;
use lean_calls::lean::elab::info_tree::basic as info_calls;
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
    prelude_calls::syntax_get_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn get_tail_pos(stx: &Syntax, canonical_only: bool) -> Option<PosRaw> {
    prelude_calls::syntax_get_tail_pos_q(stx, canonical_only)
        .get()
        .cloned()
}

fn kind(stx: &Syntax) -> Name {
    prelude_calls::get_kind(stx.clone())
}

fn num_args(stx: &Syntax) -> usize {
    prelude_calls::get_num_args(stx)
        .to_u64()
        .unwrap_or(u64::MAX) as usize
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    prelude_calls::get_arg(stx, &Nat::small(i))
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
    let info = lean_calls::init::meta::defs::get_tail_info(stx);
    let SourceInfoView::Original {
        trailing,
        end_pos: right,
        ..
    } = info.view()
    else {
        return None;
    };
    let trailing_size = prelude_calls::bsize(trailing);
    if byte_idx(right).add(&trailing_size) < byte_idx(range.stop()) {
        return None;
    }
    Some(pos_le(&left, range.start()) && pos_le(range.stop(), right))
}

/// `findTactic?.merge r₁ r₂`.
pub fn merge(r1: Option<&FindTacticResult>, r2: &FindTacticResult) -> FindTacticResult {
    if let Some(r1) = r1 {
        if let (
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
            let mut i = (n + 1) / 2;
            for j in 0..n {
                if let Some(pos2) = get_pos(&arg(&stx, 2 * j), false) {
                    if byte_idx(range.stop()) < byte_idx(&pos2) {
                        i = j;
                        break;
                    }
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
            if visit(range, &si, prev.as_ref()).is_some() {
                if let Some(child) = go(preferred, range, &push(stack, stx, i), &si, prev.as_ref())?
                {
                    if child_res.is_some() {
                        return None;
                    }
                    child_res = Some(child);
                }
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
            let ctx = info_calls::merge_into_outer_q(i.clone(), LOption::from_option(ctx))
                .get()
                .cloned();
            find_info_tree_q(kind_name, tgt_range, ctx, t, f, canonical_only)
        }
        InfoTreeView::Node { i, children } => {
            if let Some(c) = &ctx {
                let stx = info_calls::info_stx(i);
                if let Some(range) =
                    lean_calls::lean::syntax::syntax_get_range_q(&stx, canonical_only).get()
                {
                    if kind(&stx) == *kind_name
                        && byte_idx(range.start()) == byte_idx(tgt_range.start())
                        && byte_idx(range.stop()) == byte_idx(tgt_range.stop())
                        && f(c, i)
                    {
                        return Some((c.clone(), t.clone()));
                    }
                }
            }
            let child_ctx = info_calls::update_context_q(LOption::from_option(ctx.clone()), i)
                .get()
                .cloned();
            use lean_containers::PersistentArrayExt as _;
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

/// The compiled entries.
pub mod exports {
    use super::*;

    fn pred(preferred: &Obj) -> impl Fn(&PosRaw) -> bool + '_ {
        move |p: &PosRaw| {
            Closure::cast_ref(preferred)
                .apply1(p.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }

    pub fn visit(
        range: &Range,
        stx: &Syntax,
        prev: LOption<PosRaw>,
    ) -> LOption<lean_types::Boxed<bool>> {
        LOption::from_option(super::visit(range, stx, prev.get()).map(lean_types::Boxed::new))
    }
    pub fn merge(r1: &LOption<FindTacticResult>, r2: &FindTacticResult) -> FindTacticResult {
        super::merge(r1.get(), r2)
    }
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
    pub fn find_tactic_q(preferred: Obj, range: Range, root: Syntax) -> LOption<FindTacticResult> {
        let p = pred(&preferred);
        LOption::from_option(super::find_tactic_q(&p, &range, &root))
    }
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
