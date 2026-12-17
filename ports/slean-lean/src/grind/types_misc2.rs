//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, part four: the diagnostics
//! counters (`incCounter`, `saveEMatchTheorem`, `saveAppOf`, `saveSplitDiagInfo`,
//! `saveEMatchDiagInfo`, `getEMatchTheoremNumInstances`), `isMatchEqLikeDeclName`,
//! `Goal.getActiveMatchEqTheorems`, `resetAnchors`, the anchor printers. `abstractNestedProofs` stays Lean's.
//!
//! Safe code over the grind handles, lean-types views and lean-containers; entries from export!.

use crate::grind::handles::Res;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::{HeadIndex, HeadIndexView};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginView};
use lean_types::lean::meta::tactic::grind::types::{
    AnchorRef, AnchorRefApi, Counters, CountersApi, EMatchDiagInfo, EMatchDiagInfoApi,
    EMatchDiagNode, EMatchStateApi, GoalApi, GoalStateApi, GrindStateApi, SplitDiagInfo,
    SplitDiagInfoApi, SplitSource,
};
use lean_types::monad::{CoreM, GrindM};
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::persistent_array::PersistentArrayExt;
use slean_rt::containers::phash_map::PersistentHashMapExt;

/// `Origin`'s `Hashable`/`BEq`: by `key`.
struct OriginOps;

impl KeyOps for OriginOps {
    fn hash(&self, k: &Obj) -> u64 {
        slean_rt::containers::key::Key::key_hash(&crate::grind::theorems::key(Origin::cast_ref(k)))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        crate::grind::theorems::key(Origin::cast_ref(a))
            == crate::grind::theorems::key(Origin::cast_ref(b))
    }
}

/// `incCounter s k` on a counter keyed by `Origin`.
fn inc_counter_origin(s: Obj, k: &Origin) -> Obj {
    let h = OriginOps.hash(k.obj());
    let found = slean_rt::containers::phash_map::raw::find_entry_aux(&OriginOps, &s, h, k.obj())
        .map(|(_, v)| Nat::cast_ref(v).clone());
    let n = match found {
        Some(n) => n.add(&Nat::small(1)),
        None => Nat::small(1),
    };
    slean_rt::containers::phash_map::raw::insert_aux(
        &OriginOps,
        s,
        h,
        1,
        k.clone().into_obj(),
        n.into_obj(),
    )
}

/// `incCounter s k` on a counter keyed by `Name`.
fn inc_counter_name(s: PersistentHashMap<Name, Nat>, k: Name) -> PersistentHashMap<Name, Nat> {
    let n = match s.find(&k) {
        Some(n) => n.add(&Nat::small(1)),
        None => Nat::small(1),
    };
    s.insert(k, n)
}

fn update_counters(m: &mut GrindM<'_>, f: impl FnOnce(Counters) -> Counters) {
    m.inner_mut().state().update(|s| {
        let c = s.counters().clone();
        let s = s.with_counters(Counters::from_obj(Obj::boxed(0)));
        s.with_counters(f(c))
    });
}

/// `saveEMatchTheorem thm` (private): the theorem's instance counted (and an `fvar` origin's user
/// name recorded).
pub fn save_ematch_theorem(m: &mut GrindM<'_>, thm: &EMatchTheorem) -> Res<()> {
    if let OriginView::Fvar { fvar_id } = thm.origin().view() {
        let fvar_id = fvar_id.clone();
        let names = m
            .inner()
            .with_state(|s| s.counters().fvar_user_names().clone());
        let names = PersistentHashMap::<lean_types::lean::expr::FVarId, Name>::from_obj(names);
        if !names.contains(&fvar_id) {
            let meta: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
            let user_name = crate::meta::basic::MetaOps::get_fvar_decl(meta, &fvar_id)?;
            let user_name = crate::data::vocab::local_context::user_name(&user_name);
            update_counters(m, move |c| {
                let names = PersistentHashMap::<lean_types::lean::expr::FVarId, Name>::from_obj(
                    c.fvar_user_names().clone(),
                );
                let c = c.with_fvar_user_names(Obj::boxed(0));
                c.with_fvar_user_names(names.insert(fvar_id, user_name).into_obj())
            });
        }
    }
    let origin = thm.origin().clone();
    update_counters(m, move |c| {
        let thm = c.thm().clone();
        let c = c.with_thm(Obj::boxed(0));
        c.with_thm(inc_counter_origin(thm, &origin))
    });
    Ok(())
}

fn diagnostics_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    let core: &mut CoreM<'_> = m.inner_mut().inner_mut().inner_mut().inner_mut();
    crate::env::core_m_ops::is_diagnostics_enabled(core)
}

/// `saveAppOf h`: under `diagnostics`, an application of the constant `h` counted.
pub fn save_app_of(m: &mut GrindM<'_>, h: &HeadIndex) -> Res<()> {
    if diagnostics_enabled(m)? {
        let HeadIndexView::Const { const_name } = h.view() else {
            return Ok(());
        };
        let name = const_name.clone();
        update_counters(m, move |c| {
            let apps = PersistentHashMap::<Name, Nat>::from_obj(c.apps().clone());
            let c = c.with_apps(Obj::boxed(0));
            c.with_apps(inc_counter_name(apps, name).into_obj())
        });
    }
    Ok(())
}

fn lctx(m: &mut GrindM<'_>) -> lean_types::lean::local_context::LocalContext {
    let meta: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
    crate::meta::basic::MetaOps::lctx(meta).clone()
}

/// `saveSplitDiagInfo c gen numCases splitSource`: under `diagnostics`, a case split recorded.
#[lean_obj::lean_export("Lean.Meta.Grind.saveSplitDiagInfo", boxed, red_arg(x0, x1, x2, x3, x6 borrowed, x9 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn save_split_diag_info(
    m: &mut GrindM<'_>,
    c: Expr,
    generation: Nat,
    num_cases: Nat,
    split_source: SplitSource,
) -> Res<()> {
    if diagnostics_enabled(m)? {
        let info = SplitDiagInfo::mk(lctx(m), c, generation, num_cases, split_source);
        m.inner_mut().state().update(move |s| {
            let a = PersistentArray::<SplitDiagInfo>::from_obj(s.split_diags().clone());
            let s = s.with_split_diags(Obj::boxed(0));
            s.with_split_diags(a.push(info).into_obj())
        });
    }
    Ok(())
}

/// `saveEMatchDiagInfo sources target`: under `grind.ematch` diagnostics, an instance recorded.
#[lean_obj::lean_export("Lean.Meta.Grind.saveEMatchDiagInfo", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn save_ematch_diag_info(
    m: &mut GrindM<'_>,
    sources: List<EMatchDiagNode>,
    target: EMatchDiagNode,
) -> Res<()> {
    if crate::grind::types_misc::is_ematch_diag_enabled(m)? {
        let info = EMatchDiagInfo::mk(lctx(m), sources, target);
        m.inner_mut().state().update(move |s| {
            let a = PersistentArray::<EMatchDiagInfo>::from_obj(s.ematch_diags().clone());
            let s = s.with_ematch_diags(Obj::boxed(0));
            s.with_ematch_diags(a.push(info).into_obj())
        });
    }
    Ok(())
}

/// `getEMatchTheoremNumInstances thm`.
pub fn get_ematch_theorem_num_instances(m: &mut GrindM<'_>, thm: &EMatchTheorem) -> Nat {
    let k = thm.origin().clone();
    m.inner().with_state(|s| {
        let h = OriginOps.hash(k.obj());
        slean_rt::containers::phash_map::raw::find_entry_aux(
            &OriginOps,
            s.counters().thm(),
            h,
            k.obj(),
        )
        .map(|(_, v)| Nat::cast_ref(v).clone())
        .unwrap_or_else(|| Nat::small(0))
    })
}

/// `isMatchEqLikeDeclName declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.isMatchEqLikeDeclName", boxed)]
pub fn is_match_eq_like_decl_name(m: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
    if crate::grind::emt_misc::entry_is_match_congr_eq_decl_name(m, decl_name.clone())? {
        return Ok(true);
    }
    let env = crate::core::rt::core_m::CoreOps::env(m);
    Ok(crate::meta_match::match_::match_eqs_ext::exports::is_match_eqn_theorem(env, decl_name))
}

/// `Goal.getActiveMatchEqTheorems goal`: the active E-matching theorems from `match` equations.
pub fn goal_get_active_match_eq_theorems(
    m: &mut CoreM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<LArray<EMatchTheorem>> {
    let em = goal.to_goal_state().ematch().clone();
    let mut out = Vec::new();
    for arr in [em.new_thms(), em.thms()] {
        let a = PersistentArray::<EMatchTheorem>::cast_ref(arr);
        for i in 0..PersistentArrayExt::size(a) {
            let Some(thm) = a.get(i) else { continue };
            let k = crate::grind::theorems::key(thm.origin());
            if is_match_eq_like_decl_name(m, k)? {
                out.push(thm.clone());
            }
        }
    }
    Ok(LArray::from_vec(out))
}

/// `resetAnchors`.
#[lean_obj::lean_export("Lean.Meta.Grind.resetAnchors", boxed, red_arg(x2 borrowed, void), red_arg_boxed)]
pub fn reset_anchors(m: &mut GrindM<'_>) -> Res<()> {
    m.inner_mut().state().update(|s| {
        let s = s.with_anchors(Obj::boxed(0));
        s.with_anchors(
            PersistentHashMap::<
                lean_types::lean::meta::sym::expr_ptr::ExprPtr,
                lean_types::Boxed<u64>,
            >::empty()
            .into_obj(),
        )
    });
    Ok(())
}

/// `anchorPrefixToString numDigits anchorPrefix`: hexadecimal, zero-padded to `numDigits`.
#[lean_obj::lean_export("Lean.Meta.Grind.anchorPrefixToString", boxed)]
pub fn anchor_prefix_to_string(num_digits: &Nat, anchor_prefix: u64) -> lean_obj::LString {
    let cs = format!("{anchor_prefix:x}");
    let width = num_digits.to_u64().unwrap_or(u64::MAX);
    let pad = width.saturating_sub(cs.len() as u64);
    let mut s = String::with_capacity(pad.min(64) as usize + cs.len());
    for _ in 0..pad {
        s.push('0');
    }
    s.push_str(&cs);
    lean_obj::LString::new(&s)
}

/// `anchorToString numDigits anchor`: the anchor's leading `numDigits` hexadecimal digits.
#[lean_obj::lean_export("Lean.Meta.Grind.anchorToString", boxed)]
pub fn anchor_to_string(num_digits: &Nat, anchor: u64) -> lean_obj::LString {
    // `numDigits.toUInt64` wraps, and `UInt64` shifts take their amount modulo 64.
    let nd = num_digits.to_u64().unwrap_or_else(|| {
        let m = Nat::from_u64(u64::MAX).add(&Nat::small(1));
        num_digits.modulo(&m).to_u64().unwrap_or(0)
    });
    let shift = 64u64.wrapping_sub(nd.wrapping_mul(4)) % 64;
    anchor_prefix_to_string(num_digits, anchor >> shift)
}

/// `AnchorRef.toString anchorRef`.
#[lean_obj::lean_export("Lean.Meta.Grind.AnchorRef.toString", boxed)]
pub fn anchor_ref_to_string(r: &AnchorRef) -> lean_obj::LString {
    anchor_prefix_to_string(r.num_digits(), r.anchor_prefix())
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `getEMatchTheoremNumInstances`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getEMatchTheoremNumInstances", boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn entry_get_ematch_theorem_num_instances(m: &mut GrindM<'_>, thm: &EMatchTheorem) -> Res<Nat> {
    Ok(get_ematch_theorem_num_instances(m, thm))
}

/// `saveEMatchTheorem`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.saveEMatchTheorem", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_save_ematch_theorem(m: &mut GrindM<'_>, thm: EMatchTheorem) -> Res<()> {
    save_ematch_theorem(m, &thm)
}

/// `saveAppOf`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.saveAppOf", boxed, red_arg(x0, x3 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_save_app_of(m: &mut GrindM<'_>, h: HeadIndex) -> Res<()> {
    save_app_of(m, &h)
}

/// `Goal.getActiveMatchEqTheorems`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getActiveMatchEqTheorems", boxed)]
pub fn entry_goal_get_active_match_eq_theorems(
    m: &mut CoreM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<LArray<EMatchTheorem>> {
    goal_get_active_match_eq_theorems(m, &goal)
}

#[allow(dead_code)]
fn _unused(_: &ExprView<'_>) {}

/// `abstractNestedProofs e` (`Types.lean`): `Meta.abstractNestedProofs e` (cached).
#[lean_obj::lean_export("Lean.Meta.Grind.abstractNestedProofs", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn grind_abstract_nested_proofs(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::meta::abstract_nested_proofs::abstract_nested_proofs(
        m.inner_mut().inner_mut().inner_mut(),
        &e,
        true,
    )
}
