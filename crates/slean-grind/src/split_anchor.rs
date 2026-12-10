//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Split.lean`, the anchors of case-split
//! candidates (`getSplitCandidateAnchors`, `mkSplitAnchorRefInfo`), with `Anchor.lean`'s
//! `getNumDigitsForAnchors`. `SplitAnchorRefInfo.toSyntax` (a syntax quotation) stays Lean's.
//!
//! Safe code over the `GoalM` handle and lean-types views; entries from export!.

use crate::handles::Res;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::split::{
    SplitAnchorRefInfo, SplitAnchorRefInfoApi, SplitCandidateAnchors, SplitCandidateAnchorsApi,
    SplitCandidateWithAnchor, SplitCandidateWithAnchorApi, SplitStatusView,
};
use lean_types::lean::meta::tactic::grind::types::{
    GoalApi, GoalStateApi, SplitInfo, SplitStateApi,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

/// `getNumDigitsForAnchors es` (`Anchor.lean`): the fewest hexadecimal digits (from 4) that tell
/// the anchors apart (anchors equal in full never are).
pub fn num_digits_for_anchors(anchors: &[u64]) -> usize {
    let mut num_digits = 4usize;
    loop {
        if 4 * num_digits >= 64 {
            return num_digits;
        }
        let shift = 64 - 4 * num_digits;
        let mut found: std::collections::HashMap<u64, u64> = std::collections::HashMap::new();
        let mut clash = false;
        for &a in anchors {
            let a2 = a >> shift;
            match found.get(&a2) {
                Some(&b) => {
                    if b != a {
                        clash = true;
                        break;
                    }
                }
                None => {
                    found.insert(a2, a);
                }
            }
        }
        if !clash {
            return num_digits;
        }
        num_digits += 1;
    }
}

/// `getSplitCandidateAnchors filter candidates?`: the ready candidates (of `candidates?`, else
/// the goal's) that pass `filter`, with their anchors and the digits telling them apart.
pub fn get_split_candidate_anchors(
    g: &mut GoalM<'_>,
    filter: &mut dyn FnMut(&mut GoalM<'_>, &Expr) -> Res<bool>,
    candidates: Option<List<SplitInfo>>,
) -> Res<(Vec<SplitCandidateWithAnchor>, usize)> {
    let candidates = match candidates {
        Some(cs) => cs,
        None => g.with_state(|goal| goal.to_goal_state().split().candidates().clone()),
    };
    let mut out = Vec::new();
    for c in candidates.iter() {
        let e = crate::split_info::split_info_get_expr(c);
        let anchor = crate::anchor::split_info_get_anchor(crate::handles::grind(g), c)?;
        let status = crate::split::check_split_status(g, c)?;
        match status.view() {
            SplitStatusView::Resolved | SplitStatusView::NotReady => {}
            SplitStatusView::Ready {
                num_cases, is_rec, ..
            } => {
                let (num_cases, is_rec) = (num_cases.clone(), is_rec);
                if filter(g, &e)? {
                    out.push(SplitCandidateWithAnchor::mk(
                        c.clone(),
                        num_cases,
                        is_rec,
                        e,
                        anchor,
                    ));
                }
            }
        }
    }
    let anchors: Vec<u64> = out.iter().map(|c| c.anchor()).collect();
    let num_digits = num_digits_for_anchors(&anchors);
    Ok((out, num_digits))
}

/// `mkSplitAnchorRefInfo c candidates?`: `c`'s anchor, the digits shown, and its ordinal among
/// the ready candidates sharing the displayed prefix.
pub fn mk_split_anchor_ref_info(
    g: &mut GoalM<'_>,
    c: &SplitInfo,
    candidates: Option<List<SplitInfo>>,
) -> Res<SplitAnchorRefInfo> {
    let (cands, num_digits) = get_split_candidate_anchors(g, &mut |_, _| Ok(true), candidates)?;
    let anchor = crate::anchor::split_info_get_anchor(crate::handles::grind(g), c)?;
    // `(64 - 4*numDigits).toUInt64`, and `UInt64` shifts take their amount modulo 64.
    let shift = (64usize.saturating_sub(4 * num_digits) % 64) as u32;
    let nd = Nat::from_u64(num_digits as u64);
    let mut ordinal = 0u64;
    for cand in &cands {
        if cand.anchor() >> shift == anchor >> shift {
            if crate::split_info::split_info_beq(cand.c(), c) {
                return Ok(SplitAnchorRefInfo::mk(nd, anchor, Nat::from_u64(ordinal)));
            }
            ordinal += 1;
        }
    }
    Ok(SplitAnchorRefInfo::mk(nd, anchor, Nat::small(0)))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `getSplitCandidateAnchors`'s C entry signature: `filter` a Lean `Expr → GoalM Bool`.
pub fn entry_get_split_candidate_anchors(
    g: &mut GoalM<'_>,
    filter: lean_obj::Obj,
    candidates: LOption<List<SplitInfo>>,
) -> Res<SplitCandidateAnchors> {
    let f = Closure::cast_ref(&filter).clone();
    let mut call = |g: &mut GoalM<'_>, e: &Expr| -> Res<bool> {
        let r = f
            .call(g, vec![e.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        Ok(lean_types::Boxed::<bool>::cast_ref(&r).get())
    };
    let (cands, nd) = get_split_candidate_anchors(g, &mut call, candidates.get().cloned())?;
    Ok(SplitCandidateAnchors::mk(
        LArray::from_vec(cands),
        Nat::from_u64(nd as u64),
    ))
}

/// `mkSplitAnchorRefInfo`'s C entry signature.
pub fn entry_mk_split_anchor_ref_info(
    g: &mut GoalM<'_>,
    c: SplitInfo,
    candidates: LOption<List<SplitInfo>>,
) -> Res<SplitAnchorRefInfo> {
    mk_split_anchor_ref_info(g, &c, candidates.get().cloned())
}
