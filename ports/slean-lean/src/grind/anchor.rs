//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Anchor.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0), part one: the anchors (stable hashes) grind uses to name terms, cached in the
//! grind state, and `AnchorRef.matches`. `getNumDigitsForAnchors` (over a `HasAnchor` instance)
//! and the anchor syntax builders stay Lean's.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use lean_obj::{Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{AnchorRef, SplitInfo};
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Option as LOption};
use slean_rt::containers::{Key, PersistentHashMapExt};

type Anchors = PersistentHashMap<ExprPtr, Boxed<u64>>;

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
pub(crate) use slean_base::hash::mix_hash;

/// `hashName n`: `0` for names that are not stable (macro scopes, inaccessible, implementation
/// details, internal names); a private name hashes as its user name.
pub fn hash_name(n: &Name) -> u64 {
    if slean_init::core_data::init::prelude::name_has_macro_scopes(n)
        || slean_init::core_data::init::meta::defs::name_is_inaccessible_user_name(n.clone())
        || crate::data::data::name::is_implementation_detail(n)
    {
        0
    } else if crate::core::private_name::is_private_name(n) {
        crate::core::private_name::private_to_user_name(n.clone()).key_hash()
    } else if crate::data::data::name::is_internal(n) {
        0
    } else {
        n.key_hash()
    }
}

/// `mix a b`: `mixHash` that ignores a `0` side.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Anchor.0.Lean.Meta.Grind.mix", boxed)]
pub fn mix(a: u64, b: u64) -> u64 {
    if a == 0 {
        b
    } else if b == 0 {
        a
    } else {
        mix_hash(a, b)
    }
}

fn meta_of<'b, 'a>(g: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

/// `getAnchor e`: `e`'s anchor, cached in the grind state. From v4.37, `0` when anchors are
/// disabled (`Context.anchors`).
#[lean_obj::lean_export("Lean.Meta.Grind.getAnchor", boxed)]
pub fn get_anchor(g: &mut GrindM<'_>, e: Expr) -> Res<u64> {
    use lean_types::lean::meta::tactic::grind::types::ContextApi as _;
    if !g.inner().ctx().anchors() {
        return Ok(0);
    }

    get_anchor_core(g, e)
}

/// `getAnchorCore e` (v4.37's name; v4.36's `getAnchor` body).
fn get_anchor_core(g: &mut GrindM<'_>, e: Expr) -> Res<u64> {
    let key = ExprPtr::mk(e.clone());
    let cached = g
        .inner_mut()
        .with_state(|s| Anchors::cast_ref(s.anchors()).find(&key).map(|b| b.get()));
    if let Some(a) = cached {
        return Ok(a);
    }
    let a = match e.view() {
        ExprView::Const { decl_name, .. } => {
            let env = crate::core::rt::core_m::CoreOps::env(meta_of(g).inner_mut());
            if crate::meta_match::match_::matcher_info::exports::is_matcher_core(
                env,
                decl_name.clone(),
            ) {
                0
            } else {
                hash_name(decl_name)
            }
        }
        ExprView::Fvar { fvar_id } => {
            let decl = meta_of(g).get_fvar_decl(fvar_id)?;
            hash_name(&crate::data::vocab::local_context::user_name(&decl))
        }
        ExprView::Mdata { expr, .. } => get_anchor_core(g, expr.clone())?,
        // `.letE n v t b _`: the binder pattern names the type `v` and the value `t`.
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            ..
        } => {
            let at = get_anchor_core(g, value.clone())?;
            let av = get_anchor_core(g, r#type.clone())?;
            let ab = get_anchor_core(g, body.clone())?;
            mix(hash_name(decl_name), mix(at, mix(av, ab)))
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        }
        | ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } => {
            let ad = get_anchor_core(g, binder_type.clone())?;
            let ab = get_anchor_core(g, body.clone())?;
            mix(hash_name(binder_name), mix(ad, ab))
        }
        ExprView::Proj { idx, r#struct, .. } => {
            let s = get_anchor_core(g, r#struct.clone())?;
            mix(nat_hash(idx), s)
        }
        ExprView::Bvar { de_bruijn_index } => nat_hash(de_bruijn_index),
        ExprView::Lit { a0 } => crate::data::vocab::expr_odb::entries::literal_hash(a0),
        ExprView::App { .. } => {
            let mut args = Vec::new();
            let mut f = &e;
            while let ExprView::App { r#fn, arg } = f.view() {
                args.push(arg.clone());
                f = r#fn;
            }
            args.reverse();
            let f = f.clone();
            if crate::grind::mark_nested_subsingletons::is_marked_subsingleton_const(&f)
                && args.len() == 2
            {
                get_anchor_core(g, args[0].clone())?
            } else {
                let pinfos = if f.loose_bvar_range() > 0 {
                    Vec::new()
                } else {
                    crate::meta::fun_info::exports::get_fun_info_ported(
                        meta_of(g),
                        f.clone(),
                        LOption::none(),
                    )?
                    .param_info()
                    .iter()
                    .cloned()
                    .collect()
                };
                let mut r = get_anchor_core(g, f)?;
                for (i, arg) in args.into_iter().enumerate() {
                    match pinfos.get(i) {
                        Some(info)
                            if crate::meta::basic_state::exports::param_info_is_implicit(info) => {}
                        _ => r = mix(r, get_anchor_core(g, arg)?),
                    }
                }
                r
            }
        }
        ExprView::Sort { .. } | ExprView::Mvar { .. } => 0,
    };
    g.inner_mut().state().update(|s| {
        let m = Anchors::from_obj(s.anchors().clone()).insert(key, Boxed::new(a));
        s.with_anchors(m.into_obj())
    });
    Ok(a)
}

/// `instance : Hashable Nat` (`UInt64.ofNat n`).
fn nat_hash(n: &Nat) -> u64 {
    n.key_hash()
}

/// `anchorRef.matches anchor`: the anchor starts with the reference's prefix.
#[lean_obj::lean_export("Lean.Meta.Grind.AnchorRef.matches", boxed)]
pub fn anchor_ref_matches(anchor_ref: &AnchorRef, anchor: u64) -> bool {
    let digits = anchor_ref.num_digits().to_u64().unwrap_or(0);
    // `UInt64` arithmetic: `64 - numDigits.toUInt64*4` wraps, and `>>>` shifts modulo 64.
    let shift = 64u64.wrapping_sub(digits.wrapping_mul(4));
    anchor_ref.anchor_prefix() == anchor.wrapping_shr((shift % 64) as u32)
}

/// `SplitInfo.getAnchor s`.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.getAnchor", boxed)]
pub fn split_info_get_anchor(g: &mut GrindM<'_>, s: &SplitInfo) -> Res<u64> {
    get_anchor(g, crate::grind::split_info::split_info_get_expr(s))
}

/// `hashName`'s C entry signature (`n` owned).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Anchor.0.Lean.Meta.Grind.hashName",
    boxed
)]
pub fn entry_hash_name(n: Name) -> u64 {
    hash_name(&n)
}

/// `instHasAnchorExprWithAnchor`'s lambda (`Anchor.lean`): `fun e => e.anchor`.
#[lean_obj::lean_export("Lean.Meta.Grind.instHasAnchorExprWithAnchor._lam_0", boxed)]
pub fn inst_has_anchor_expr_with_anchor_lam(e: &lean_obj::Obj) -> u64 {
    use lean_types::lean::meta::tactic::grind::anchor::{ExprWithAnchor, ExprWithAnchorApi};
    ExprWithAnchor::cast_ref(e).anchor()
}

mod anchor_paps {
    lean_obj::import! {
        pub pap fn has_anchor_lam() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHasAnchorExprWithAnchor___lam__0___boxed" / 1;
    }
}

/// `instHasAnchorExprWithAnchor` (a one-field class: its closure), built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instHasAnchorExprWithAnchor",
    module = "Lean.Meta.Tactic.Grind.Anchor"
)]
pub fn inst_has_anchor_expr_with_anchor() -> lean_obj::Obj {
    use lean_obj::Value;
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| anchor_paps::has_anchor_lam().into_obj());
    V.get().clone()
}

/// `registerFVarAnchor fvarId` (Types.lean, v4.37): the anchor of a local variable just
/// introduced in the current goal, `mixHash introBase (hash numIntros)` (when anchors are enabled).
pub fn register_fvar_anchor(
    g: &mut lean_types::monad::GoalM<'_>,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::{
        ContextApi as _, GoalApi as _, GoalStateApi as _,
    };
    if !crate::grind::handles::grind_ctx(g).anchors() {
        return Ok(());
    }
    let (intro_base, num_intros) = g.with_state(|goal| {
        let gs = goal.to_goal_state();
        (gs.intro_base(), gs.num_intros().clone())
    });
    let anchor = mix_hash(intro_base, nat_hash(&num_intros));
    let next = num_intros.add(&Nat::small(1));
    crate::grind::goal_types::modify_goal_state(g, |gs| gs.update(|s| s.with_num_intros(next)));
    let key = fvar_id.clone();
    g.inner_mut().inner_mut().state().update(|s| {
        let m = PersistentHashMap::<lean_types::lean::expr::FVarId, Boxed<u64>>::from_obj(
            s.fvar_anchors().clone(),
        )
        .insert(key, Boxed::new(anchor));
        s.with_fvar_anchors(m.into_obj())
    });
    Ok(())
}

/// `Goal.setIntroBase goal base` (v4.37): the provenance of the variables introduced next.
pub fn goal_set_intro_base(
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    base: u64,
) -> lean_types::lean::meta::tactic::grind::types::Goal {
    use lean_types::lean::meta::tactic::grind::types::{GoalApi as _, GoalStateApi as _};
    let gs = goal
        .to_goal_state()
        .clone()
        .with_intro_base(base)
        .with_num_intros(Nat::small(0));
    goal.with_to_goal_state(gs)
}
