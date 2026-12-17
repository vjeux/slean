//! Port of `Lean.Server.Completion.CompletionInfoSelection`
//! (`src/Lean/Server/Completion/CompletionInfoSelection.lean`): the completion infos at a
//! position. The prioritization (`computePrioritizedCompletionPartitions`,
//! `findPrioritizedCompletionPartitionsAt`) stays compiled: it orders the groups of a
//! `Std.HashMap`.

use crate::server::support;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    CompletionInfo, CompletionInfoView, ContextInfo, Info, InfoTree, InfoView,
};
use lean_types::lean::server::completion::completion_utils::{
    ContextualizedCompletionInfo, HoverInfo,
};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

fn eq_with_info(a: &Syntax, b: &Syntax) -> bool {
    crate::data::vocab::syntax::eq_with_info(a.clone(), b.clone())
}

/// `Lean.Server.Completion.filterDuplicateCompletionInfos.eq i₁ i₂`: whether two completion infos
/// are the same completion (syntax with its source info, and the identifiers).
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionInfoSelection.0.Lean.Server.Completion.filterDuplicateCompletionInfos.eq",
    boxed
)]
pub fn filter_duplicate_completion_infos_eq(a: CompletionInfo, b: CompletionInfo) -> bool {
    match (a.view(), b.view()) {
        (
            CompletionInfoView::Dot { term_info: t1, .. },
            CompletionInfoView::Dot { term_info: t2, .. },
        ) => {
            eq_with_info(t1.to_elab_info().stx(), t2.to_elab_info().stx())
                && slean_leanobj::expr_eq::expr_eqv(t1.expr(), t2.expr())
        }
        (
            CompletionInfoView::Id {
                stx: s1, id: i1, ..
            },
            CompletionInfoView::Id {
                stx: s2, id: i2, ..
            },
        )
        | (
            CompletionInfoView::DotId {
                stx: s1, id: i1, ..
            },
            CompletionInfoView::Id {
                stx: s2, id: i2, ..
            },
        ) => eq_with_info(s1, s2) && i1 == i2,
        (
            CompletionInfoView::FieldId {
                stx: s1,
                id: i1,
                struct_name: n1,
                ..
            },
            CompletionInfoView::FieldId {
                stx: s2,
                id: i2,
                struct_name: n2,
                ..
            },
        ) => eq_with_info(s1, s2) && i1.get() == i2.get() && n1 == n2,
        (
            CompletionInfoView::NamespaceId { stx: s1 },
            CompletionInfoView::NamespaceId { stx: s2 },
        )
        | (CompletionInfoView::Option { stx: s1 }, CompletionInfoView::Option { stx: s2 })
        | (
            CompletionInfoView::ErrorName { stx: s1, .. },
            CompletionInfoView::ErrorName { stx: s2, .. },
        )
        | (
            CompletionInfoView::EndSection { stx: s1, .. },
            CompletionInfoView::EndSection { stx: s2, .. },
        )
        | (CompletionInfoView::Tactic { stx: s1 }, CompletionInfoView::Tactic { stx: s2 }) => {
            eq_with_info(s1, s2)
        }
        _ => false,
    }
}

/// `Lean.Server.Completion.filterDuplicateCompletionInfos infos`: the first of each group of
/// equal completion infos.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionInfoSelection.0.Lean.Server.Completion.filterDuplicateCompletionInfos",
    boxed
)]
pub fn filter_duplicate_completion_infos(
    infos: &LArray<ContextualizedCompletionInfo>,
) -> LArray<ContextualizedCompletionInfo> {
    let mut deduplicated: Vec<ContextualizedCompletionInfo> = Vec::new();
    for i in infos.iter() {
        if deduplicated
            .iter()
            .any(|di| filter_duplicate_completion_infos_eq(di.info().clone(), i.info().clone()))
        {
            continue;
        }
        deduplicated.push(i.clone());
    }
    LArray::from_vec(deduplicated)
}

/// `o.get!` of a position.
fn get_bang(o: lean_types::Option<PosRaw>) -> PosRaw {
    match o.get() {
        Some(p) => p.clone(),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                Nat::small(22),
                Nat::small(14),
                &LString::new("value is none"),
            );
            lean_types::externs::init::prelude::panic_core::<PosRaw>(
                &lean_types::init::prelude::Inhabited::from_obj(
                    PosRaw::mk(Nat::small(0)).into_obj(),
                ),
                msg,
            )
        }
    }
}

/// `Lean.Server.Completion.findCompletionInfosAt fileMap hoverPos cmdStx infoTree`: the
/// completion infos on the hover position's line containing it (synthetic ones when there are
/// none, then incomplete), duplicates removed.
#[lean_obj::lean_export("Lean.Server.Completion.findCompletionInfosAt")]
pub fn find_completion_infos_at(
    file_map: FileMap,
    hover_pos: PosRaw,
    cmd_stx: Syntax,
    info_tree: InfoTree,
) -> Prod<LArray<ContextualizedCompletionInfo>, Boxed<bool>> {
    let hover_line = crate::data::data::position::to_position(file_map.clone(), &hover_pos)
        .line()
        .clone();
    let mut is_complete = true;
    let (fm, hp, hl) = (
        Shared::new(file_map.clone()),
        Shared::new(hover_pos.clone()),
        Shared::new(hover_line),
    );
    let go = Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let (ctx, info, best) = (
            ContextInfo::from_obj(a.next().unwrap()),
            Info::from_obj(a.next().unwrap()),
            LArray::<ContextualizedCompletionInfo>::from_obj(a.next().unwrap()),
        );
        find_completion_infos_at_go(fm.get().clone(), hp.get(), hl.get(), ctx, info, best)
            .into_obj()
    });
    let mut candidates: LArray<ContextualizedCompletionInfo> =
        lean_obj::Value::from_obj(crate::elab::info_tree::util::fold_info(
            go.into_obj(),
            LArray::<lean_obj::Obj>::new().into_obj(),
            info_tree.clone(),
        ));
    if candidates.is_empty() {
        candidates =
            crate::server::server::completion::synthetic_completion::exports::find_synthetic_completions(
                file_map, hover_pos, cmd_stx, info_tree,
            );
        is_complete = false;
    }
    Prod::new(
        filter_duplicate_completion_infos(&candidates),
        Boxed::new(is_complete),
    )
}

/// `Lean.Server.Completion.findCompletionInfosAt.go hoverLine ctx info best`: `best` with the
/// node's completion info when it contains the hover position on its line.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionInfoSelection.0.Lean.Server.Completion.findCompletionInfosAt.go",
    boxed
)]
pub fn find_completion_infos_at_go(
    file_map: FileMap,
    hover_pos: &PosRaw,
    hover_line: &Nat,
    ctx: ContextInfo,
    info: Info,
    best: LArray<ContextualizedCompletionInfo>,
) -> LArray<ContextualizedCompletionInfo> {
    let InfoView::OfCompletionInfo { i: completion_info } = info.view() else {
        return best;
    };
    if !find_completion_infos_at_contains_hover_pos(hover_pos, completion_info.clone()) {
        return best;
    }
    let head_pos = get_bang(crate::elab::info_tree::util::pos_q(&info));
    let tail_pos = get_bang(crate::elab::info_tree::util::tail_pos_q(&info));
    let hover_info = if hover_pos.byte_idx() < tail_pos.byte_idx() {
        HoverInfo::inside(hover_pos.byte_idx().sub(head_pos.byte_idx()))
    } else {
        HoverInfo::after()
    };
    let head_line = crate::data::data::position::to_position(file_map.clone(), &head_pos)
        .line()
        .clone();
    let tail_line = crate::data::data::position::to_position(
        file_map,
        &get_bang(crate::elab::info_tree::util::tail_pos_q(&info)),
    )
    .line()
    .clone();
    if head_line != *hover_line || head_line != tail_line {
        return best;
    }
    best.push(ContextualizedCompletionInfo::mk(
        hover_info,
        ctx,
        completion_info.clone(),
    ))
}

/// `Lean.Server.Completion.findCompletionInfosAt.containsHoverPos i`: an option without a value
/// or an `end` without a name counts its trailing whitespace.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionInfoSelection.0.Lean.Server.Completion.findCompletionInfosAt.containsHoverPos",
    boxed
)]
pub fn find_completion_infos_at_contains_hover_pos(hover_pos: &PosRaw, i: CompletionInfo) -> bool {
    match i.view() {
        CompletionInfoView::Option { stx }
            if slean_init::core_data::init::prelude::syntax_is_missing(
                &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1)),
            ) =>
        {
            let Some(range) = crate::data::vocab::syntax::get_range_with_trailing_q(stx, true)
                .get()
                .cloned()
            else {
                return false;
            };
            return crate::data::vocab::syntax::range_contains(&range, hover_pos, false);
        }
        CompletionInfoView::EndSection { stx, id_q, .. } if id_q.get().is_none() => {
            let Some(range) = crate::data::vocab::syntax::get_range_with_trailing_q(stx, true)
                .get()
                .cloned()
            else {
                return false;
            };
            return crate::data::vocab::syntax::range_contains(&range, hover_pos, false);
        }
        _ => {}
    }
    crate::elab::info_tree::util::occurs_in_or_on_boundary(&Info::of_completion_info(i), hover_pos)
}

#[allow(dead_code)]
fn _unused(_: Obj) {
    let _ = support::world;
}

/// `computePrioritizedCompletionPartitions items` (inlined into its caller by Lean's compiler):
/// the items grouped by (identifier completion?, size of the info's range), the groups ordered
/// non-identifier first, ranged before unranged, smaller ranges first.
fn compute_prioritized_completion_partitions(
    items: Vec<Prod<ContextualizedCompletionInfo, Nat>>,
) -> LArray<LArray<Prod<ContextualizedCompletionInfo, Nat>>> {
    use lean_types::lean::elab::info_tree::types::InfoApi as _;
    // `items.groupByKey`: every key's items in order. The keys are distinct and the order below
    // is total on distinct keys, so the hash map's iteration order does not show.
    let mut partitions: Vec<(
        (bool, Option<Nat>),
        Vec<Prod<ContextualizedCompletionInfo, Nat>>,
    )> = Vec::new();
    for item in items {
        let info = item.fst().info().clone();
        let is_id = matches!(info.view(), CompletionInfoView::Id { .. });
        let size_q = crate::elab::info_tree::util::size_q(&Info::of_completion_info(info))
            .get()
            .map(|p| p.byte_idx().clone());
        let key = (is_id, size_q);
        match partitions.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => v.push(item),
            None => partitions.push((key, vec![item])),
        }
    }
    let mut lt = |a: &(
        (bool, Option<Nat>),
        Vec<Prod<ContextualizedCompletionInfo, Nat>>,
    ),
                  b: &(
        (bool, Option<Nat>),
        Vec<Prod<ContextualizedCompletionInfo, Nat>>,
    )| {
        let ((id1, size1), (id2, size2)) = (&a.0, &b.0);
        match (size1, size2) {
            (Some(_), None) => true,
            (None, Some(_)) => false,
            _ => match (id1, id2) {
                (false, true) => true,
                (true, false) => false,
                _ => match (size1, size2) {
                    (Some(s1), Some(s2)) => s1 < s2,
                    _ => false,
                },
            },
        }
    };
    support::qsort(&mut partitions, &mut lt);
    LArray::from_vec(
        partitions
            .into_iter()
            .map(|(_, v)| LArray::from_vec(v))
            .collect(),
    )
}

/// `Lean.Server.Completion.findPrioritizedCompletionPartitionsAt fileMap hoverPos cmdStx
/// infoTree`: the completion infos (tagged with their index in `findCompletionInfosAt`'s
/// result) in partitions of equal priority, highest first, and whether they are complete.
#[lean_obj::lean_export("Lean.Server.Completion.findPrioritizedCompletionPartitionsAt")]
pub fn find_prioritized_completion_partitions_at(
    file_map: FileMap,
    hover_pos: PosRaw,
    cmd_stx: Syntax,
    info_tree: InfoTree,
) -> Prod<LArray<LArray<Prod<ContextualizedCompletionInfo, Nat>>>, Boxed<bool>> {
    let r = find_completion_infos_at(file_map, hover_pos, cmd_stx, info_tree);
    let items = r
        .fst()
        .iter()
        .enumerate()
        .map(|(i, info)| Prod::new(info.clone(), Nat::small(i)))
        .collect();
    Prod::new(
        compute_prioritized_completion_partitions(items),
        r.snd().clone(),
    )
}
