//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Split.lean`, the anchors of case-split
//! candidates (`getSplitCandidateAnchors`, `mkSplitAnchorRefInfo`), with `src/Lean/Meta/Tactic/Grind/Anchor.lean`'s
//! `getNumDigitsForAnchors`, `mkAnchorSyntaxFromPrefix` and `mkAnchorSyntax`, and the quotation
//! `SplitAnchorRefInfo.toSyntax`.
//!
//! Safe code over the `GoalM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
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
        let e = crate::grind::split_info::split_info_get_expr(c);
        let anchor =
            crate::grind::anchor::split_info_get_anchor(crate::grind::handles::grind(g), c)?;
        let status = crate::grind::split::check_split_status(g, c)?;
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
    let anchor = crate::grind::anchor::split_info_get_anchor(crate::grind::handles::grind(g), c)?;
    // `(64 - 4*numDigits).toUInt64`, and `UInt64` shifts take their amount modulo 64.
    let shift = (64usize.saturating_sub(4 * num_digits) % 64) as u32;
    let nd = Nat::from_u64(num_digits as u64);
    let mut ordinal = 0u64;
    for cand in &cands {
        if cand.anchor() >> shift == anchor >> shift {
            if crate::grind::split_info::split_info_beq(cand.c(), c) {
                return Ok(SplitAnchorRefInfo::mk(nd, anchor, Nat::from_u64(ordinal)));
            }
            ordinal += 1;
        }
    }
    Ok(SplitAnchorRefInfo::mk(nd, anchor, Nat::small(0)))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `getSplitCandidateAnchors`'s C entry signature: `filter` a Lean `Expr → GoalM Bool`.
#[lean_obj::lean_export("Lean.Meta.Grind.getSplitCandidateAnchors", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.mkSplitAnchorRefInfo", boxed)]
pub fn entry_mk_split_anchor_ref_info(
    g: &mut GoalM<'_>,
    c: &SplitInfo,
    candidates: LOption<List<SplitInfo>>,
) -> Res<SplitAnchorRefInfo> {
    mk_split_anchor_ref_info(g, c, candidates.get().cloned())
}

// The syntax quotations, built as Lean elaborates them (kinds and atoms from the compiled
// quotations; the atoms' `SourceInfo.fromRef ref (canonical := false)`).

crate::name! {
    HEXNUM = "hexnum",
    ANCHOR_KIND = "Lean.Parser.Tactic.anchor",
    CASES_KIND = "Lean.Parser.Tactic.Grind.cases",
    REF_ORD_KIND = "Lean.Parser.Tactic.Grind.grind_ref__/__",
    REF_KIND = "Lean.Parser.Tactic.Grind.grind_ref_",
}

use lean_types::init::prelude::{SourceInfo, SourceInfoApi, Syntax, SyntaxApi};
use lean_types::monad::CoreM;

fn ref_info(m: &mut CoreM<'_>) -> SourceInfo {
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn node(info: &SourceInfo, kind: &lean_types::init::prelude::Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), lean_obj::LString::new(s))
}

/// `mkAnchorSyntaxFromPrefix numDigits anchorPrefix` (`Anchor.lean`): `` `(anchor| #$hexnum) ``.
pub fn mk_anchor_syntax_from_prefix(
    m: &mut CoreM<'_>,
    num_digits: &Nat,
    anchor_prefix: u64,
) -> Syntax {
    let s = crate::grind::types_misc2::anchor_prefix_to_string(num_digits, anchor_prefix);
    let none = SourceInfo::none();
    let hexnum = node(&none, HEXNUM.get(), vec![Syntax::atom(none.clone(), s)]);
    let info = ref_info(m);
    node(&info, ANCHOR_KIND.get(), vec![atom(&info, "#"), hexnum])
}

/// `mkAnchorSyntax numDigits anchor` (`Anchor.lean`): the anchor's leading `numDigits` digits.
pub fn mk_anchor_syntax(m: &mut CoreM<'_>, num_digits: &Nat, anchor: u64) -> Syntax {
    // `anchor >>> (64 - 4*numDigits.toUInt64)`: wrapping `UInt64` arithmetic, the shift modulo 64.
    let nd = num_digits.to_u64().unwrap_or_else(|| {
        let m64 = Nat::from_u64(u64::MAX).add(&Nat::small(1));
        num_digits.modulo(&m64).to_u64().unwrap_or(0)
    });
    let shift = 64u64.wrapping_sub(nd.wrapping_mul(4)) % 64;
    mk_anchor_syntax_from_prefix(m, num_digits, anchor >> shift)
}

/// `SplitAnchorRefInfo.toSyntax info`: `` `(grind| cases $anchor) ``, or
/// `` `(grind| cases $anchor/$(ordinal+1)) `` for a candidate after the first with its prefix.
pub fn split_anchor_ref_info_to_syntax(m: &mut CoreM<'_>, r: &SplitAnchorRefInfo) -> Syntax {
    let anchor_stx = mk_anchor_syntax(m, r.num_digits(), r.anchor());
    let info = ref_info(m);
    if *r.ordinal() != Nat::small(0) {
        let n = r.ordinal().add(&Nat::small(1));
        let num = slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
            lean_obj::LString::new(&n.to_string()),
            SourceInfo::none(),
        );
        let num = Syntax::from_obj(num.into_obj());
        let r = node(
            &info,
            REF_ORD_KIND.get(),
            vec![anchor_stx, atom(&info, "/"), num],
        );
        node(&info, CASES_KIND.get(), vec![atom(&info, "cases"), r])
    } else {
        let r = node(&info, REF_KIND.get(), vec![anchor_stx]);
        node(&info, CASES_KIND.get(), vec![atom(&info, "cases"), r])
    }
}

/// `mkAnchorSyntaxFromPrefix`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkAnchorSyntaxFromPrefix", boxed, red_arg(x0 borrowed, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mk_anchor_syntax_from_prefix(
    m: &mut CoreM<'_>,
    num_digits: &Nat,
    anchor_prefix: u64,
) -> Res<Syntax> {
    Ok(mk_anchor_syntax_from_prefix(m, num_digits, anchor_prefix))
}

/// `mkAnchorSyntax`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkAnchorSyntax", boxed, red_arg(x0 borrowed, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mk_anchor_syntax(m: &mut CoreM<'_>, num_digits: &Nat, anchor: u64) -> Res<Syntax> {
    Ok(mk_anchor_syntax(m, num_digits, anchor))
}

/// `SplitAnchorRefInfo.toSyntax`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitAnchorRefInfo.toSyntax", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_split_anchor_ref_info_to_syntax(
    m: &mut CoreM<'_>,
    r: &SplitAnchorRefInfo,
) -> Res<lean_types::init::prelude::TSyntax> {
    Ok(lean_types::init::prelude::TSyntax::from_obj(
        split_anchor_ref_info_to_syntax(m, r).into_obj(),
    ))
}

crate::name! {
    FALSE_ELIM = "False.elim",
    FALSE_CASES_ON = "False.casesOn",
    ID = "id",
}

/// `Action.getFalseProofEager?.go proof` (private): the proof of `False` under the subgoal's
/// leading lambdas, when it does not use them.
fn get_false_proof_go(m: &mut lean_types::monad::MetaM<'_>, proof: Expr) -> Res<Option<Expr>> {
    use crate::meta::expr_match::safe::app_args;
    use lean_types::lean::expr::ExprView;
    let mut proof = proof;
    loop {
        let d = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &proof);
        if let Some(a) = app_args(&d, FALSE_ELIM.get(), 2) {
            return Ok(Some(a[1].clone()));
        }
        if let Some(a) = app_args(&d, FALSE_CASES_ON.get(), 2) {
            return Ok(Some(a[1].clone()));
        }
        if let Some(a) = app_args(&d, ID.get(), 2) {
            return Ok(if crate::data::vocab::expr2::is_false(a[0].clone()) {
                Some(a[1].clone())
            } else {
                None
            });
        }
        let ExprView::Lam { body, .. } = proof.view() else {
            return Ok(None);
        };
        if body.loose_bvar_range() > 0 {
            return Ok(None);
        }
        let b = body.clone();
        proof = b;
    }
}

/// `Action.getFalseProofEager? mvarId` (private): the subgoal's proof of `False`, instantiated,
/// when it does not depend on its new hypotheses (none when the proof has a synthetic `sorry`).
pub fn get_false_proof_eager_q(
    m: &mut lean_types::monad::MetaM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
) -> Res<Option<Expr>> {
    use crate::meta::basic::MetaOps;
    m.with_mvar_context(mvar_id, |m| {
        let proof = m.instantiate_mvars(Expr::mvar(mvar_id.clone()));
        if crate::data::util::sorry::has_synthetic_sorry(&proof) {
            return Ok(None);
        }
        get_false_proof_go(m, proof)
    })
}

/// `Action.getFalseProofEager?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.getFalseProofEager?",
    boxed
)]
pub fn entry_get_false_proof_eager_q(
    m: &mut lean_types::monad::MetaM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(get_false_proof_eager_q(m, &mvar_id)?))
}

/// `getLocalTheoremAnchors goal` (`EMatchTheoremParam.lean`): the anchors of the goal's local
/// (non-declaration) E-matching theorems, one per origin, active theorems first.
pub fn get_local_theorem_anchors(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<Vec<lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchor>> {
    use lean_types::lean::meta::tactic::grind::anchor::{ExprWithAnchor, ExprWithAnchorApi};
    use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    use lean_types::lean::meta::tactic::grind::types::{EMatchStateApi, GoalApi, GoalStateApi};
    use slean_rt::containers::PersistentArrayExt;
    let em = goal.to_goal_state().ematch().clone();
    let mut found: Vec<lean_types::lean::meta::tactic::grind::theorems::Origin> = Vec::new();
    let mut result = Vec::new();
    for arr in [em.thms(), em.new_thms()] {
        let thms: Vec<EMatchTheorem> = lean_types::lean::data::persistent_array::PersistentArray::<
            EMatchTheorem,
        >::cast_ref(arr)
        .foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        });
        for thm in thms {
            if matches!(thm.origin().view(), OriginView::Decl { .. }) {
                continue;
            }
            let k = crate::grind::theorems::key(thm.origin());
            if found.iter().any(|o| crate::grind::theorems::key(o) == k) {
                continue;
            }
            found.push(thm.origin().clone());
            let meta = m.inner_mut().inner_mut().inner_mut();
            let ty = crate::grind::meta_calls::infer_type(meta, thm.proof().clone())?;
            let anchor = crate::grind::anchor::get_anchor(m, ty.clone())?;
            result.push(ExprWithAnchor::mk(ty, anchor));
        }
    }
    Ok(result)
}

/// `getNumDigitsForLocalTheoremAnchors goal`.
pub fn get_num_digits_for_local_theorem_anchors(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<Nat> {
    use lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchorApi;
    let anchors: Vec<u64> = get_local_theorem_anchors(m, goal)?
        .iter()
        .map(|a| a.anchor())
        .collect();
    Ok(Nat::from_u64(num_digits_for_anchors(&anchors) as u64))
}

/// `getLocalTheoremAnchors`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getLocalTheoremAnchors", boxed)]
pub fn entry_get_local_theorem_anchors(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<LArray<lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchor>> {
    Ok(LArray::from_vec(get_local_theorem_anchors(m, goal)?))
}

/// `getNumDigitsForLocalTheoremAnchors`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getNumDigitsForLocalTheoremAnchors", boxed)]
pub fn entry_get_num_digits_for_local_theorem_anchors(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<Nat> {
    get_num_digits_for_local_theorem_anchors(m, goal)
}

/// `getNumDigitsForAnchors es` at a `HasAnchor` instance (the one-field class is its
/// `getAnchor`): the anchors read through the instance, then [`num_digits_for_anchors`].
#[lean_obj::lean_export("Lean.Meta.Grind.getNumDigitsForAnchors", erased = [0], red_arg(x1, x2))]
pub fn entry_get_num_digits_for_anchors(
    inst: lean_types::lean::meta::tactic::grind::anchor::HasAnchor<lean_obj::Obj>,
    es: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Nat {
    use lean_obj::Value;
    use lean_types::containers::BoxedApi;
    let inst = inst.into_obj();
    let get = lean_obj::closure::Closure::cast_ref(&inst);
    let anchors: Vec<u64> = es
        .iter()
        .map(|e| lean_types::Boxed::<u64>::from_obj(get.apply(vec![e.clone()])).get())
        .collect();
    lean_obj::Nat::from_u64(num_digits_for_anchors(&anchors) as u64)
}

lean_obj::import! {
    pap fn split_candidate_anchor_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0___boxed" / 1;
}

/// `instHasAnchorSplitCandidateWithAnchor`'s `getAnchor e := e.anchor`.
#[lean_obj::lean_export("Lean.Meta.Grind.instHasAnchorSplitCandidateWithAnchor._lam_0", boxed)]
pub fn split_candidate_get_anchor_lam(e: &lean_obj::Obj) -> u64 {
    use lean_obj::Value;
    use lean_types::lean::meta::tactic::grind::split::{
        SplitCandidateWithAnchor, SplitCandidateWithAnchorApi,
    };
    SplitCandidateWithAnchor::cast_ref(e).anchor()
}

/// `instHasAnchorSplitCandidateWithAnchor` (a one-field class: the closure).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instHasAnchorSplitCandidateWithAnchor",
    module = "Lean.Meta.Tactic.Grind.Split"
)]
pub fn inst_has_anchor_split_candidate_with_anchor() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(split_candidate_anchor_closure()));
    V.get().clone()
}
