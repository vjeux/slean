//! `Lean.Elab.Tactic.VCGen.Context` (`Lean/Elab/Tactic/VCGen/Context.lean`): `vcgen`'s `VCGenM`,
//! its scope of local specs, its fuel and its simp runs.

use super::handles::{meta_v, with_mvar_context_v};
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do::do_::attr::mk_spec_theorem_from_local;
use lean_obj::Nat;
use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem;
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{Fuel, FuelApi, FuelView};
use lean_types::lean::elab::tactic::vc_gen::context::{Scope, ScopeApi, StateApi};
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;

/// `eval_prio low`.
const PRIO_LOW: usize = 100;

crate::tactic_do_name! {
    TRIPLE_INTRO = "Std.WP.Triple.intro",
    LE_OF_FORALL_LE = "Lean.Order.le_of_forall_le",
    LE_OF_IMP_TOP_LE = "Lean.Order.le_of_imp_top_le",
    I_SUP_LE = "Lean.Order.iSup_le",
    TRUE_LE_OF_TOP_LE = "Lean.Order.true_le_of_top_le",
    TOP_LE_PROP = "Lean.Order.top_le_prop",
    AND_INTRO = "And.intro",
    REL_REFL = "Lean.Order.PartialOrder.rel_refl",
    MEET_TOP_LE_OF_LE = "Lean.Order.meet_top_le_of_le",
    LE_FORALL = "Lean.Order.le_forall",
}

crate::tactic_do_name! {
    OF_PROP_LE = "Lean.Order.CompleteLattice.ofProp_le",
    OF_PROP_MEET_LE = "Lean.Order.CompleteLattice.ofProp_meet_le",
}

/// `mkBackwardRules`: the backward rules `solve` uses, built from their lemmas.
pub fn mk_backward_rules(
    m: &mut lean_types::monad::MetaM<'_>,
) -> MetaResult<lean_types::lean::elab::tactic::vc_gen::context::BackwardRules> {
    use super::rule_construction::mk_backward_rule_from_decl as r;
    use lean_types::lean::elab::tactic::vc_gen::context::{BackwardRules, BackwardRulesApi};
    let triple_intro = r(m, TRIPLE_INTRO.get())?;
    let state_arg_intro = r(m, LE_OF_FORALL_LE.get())?;
    let prop_pre_intro = r(m, LE_OF_IMP_TOP_LE.get())?;
    let of_prop_pre_intro = r(m, OF_PROP_LE.get())?;
    let of_prop_meet_pre_intro = r(m, OF_PROP_MEET_LE.get())?;
    let i_sup_pre_intro = r(m, I_SUP_LE.get())?;
    let true_pre_intro = r(m, TRUE_LE_OF_TOP_LE.get())?;
    let elim_pre = r(m, TOP_LE_PROP.get())?;
    let and_intro = r(m, AND_INTRO.get())?;
    let refl = r(m, REL_REFL.get())?;
    let meet_top = r(m, MEET_TOP_LE_OF_LE.get())?;
    let forall_intro = r(m, LE_FORALL.get())?;
    Ok(BackwardRules::mk(
        triple_intro,
        state_arg_intro,
        prop_pre_intro,
        of_prop_pre_intro,
        of_prop_meet_pre_intro,
        i_sup_pre_intro,
        true_pre_intro,
        elim_pre,
        and_intro,
        refl,
        meet_top,
        forall_intro,
    ))
}

/// `Scope.insertSpec s thm`.
pub fn scope_insert_spec(s: &Scope, thm: VCGenSpecAttrSpecTheorem) -> Scope {
    let specs = crate::tactic_do::do_::attr::spec_theorems_insert(s.specs().clone(), thm);
    s.clone().with_specs(specs)
}

/// `Scope.collectLocalSpecs scope goal`: the spec-shaped hypotheses of `goal`'s local context
/// from `scope.nextDeclIdx` on registered as local specs.
pub fn scope_collect_local_specs(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
) -> MetaResult<Scope> {
    with_mvar_context_v(v, goal, |v| {
        let lctx = meta_v(v).lctx().clone();
        let decls = crate::data::data::persistent_array::to_array(lctx.decls());
        let size = decls.len();
        let start = scope.next_decl_idx().to_small().unwrap_or(usize::MAX);
        if start == size {
            return Ok(scope.clone());
        }
        let mut scope = scope.clone();
        for d in decls.iter().skip(start) {
            let Some(decl) = d.get() else { continue };
            if crate::data::vocab::local_context::is_implementation_detail(decl) {
                continue;
            }
            let fvar_id = match decl.view() {
                LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                    fvar_id.clone()
                }
                _ => unreachable!(),
            };
            let r = lean_obj::except::try_catch(
                meta_v(v),
                |m| mk_spec_theorem_from_local(m, &fvar_id, &Nat::small(PRIO_LOW)),
                |_, _| Ok(None),
            )?;
            if let Some(thm) = r {
                scope = scope_insert_spec(&scope, thm);
            }
        }
        Ok(scope.with_next_decl_idx(Nat::small(size)))
    })
}

/// `outOfFuel`: whether the fuel is exhausted (`Fuel.limited 0`).
pub fn out_of_fuel(v: &VCGenM<'_>) -> bool {
    v.with_state(|s| matches!(s.fuel().view(), FuelView::Limited { n } if n.to_small() == Some(0)))
}

/// `burnOne`: one step of fuel spent (a no-op when unlimited or exhausted).
pub fn burn_one(v: &mut VCGenM<'_>) {
    v.state().update(|s| {
        let f = match s.fuel().view() {
            FuelView::Limited { n } if n.to_small() != Some(0) => {
                Some(Fuel::limited(Nat::sub(n, &Nat::small(1))))
            }
            _ => None,
        };
        match f {
            Some(f) => s.with_fuel(f),
            None => s,
        }
    });
}

/// `Sym.Simp.State`'s `{}`: no steps, empty caches.
pub fn sym_simp_state_empty() -> lean_types::lean::meta::sym::simp::simp_m::State {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::simp::simp_m::{State as SState, StateApi as SStateApi};
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    let empty = || -> lean_obj::Obj {
        // The empty map's layout does not depend on its key type.
        let m: PersistentHashMap<lean_types::init::prelude::Name, lean_obj::Obj> =
            PersistentHashMap::empty();
        lean_obj::Value::into_obj(m)
    };
    SState::mk(lean_obj::Nat::small(0), empty(), empty(), empty())
}

/// `runSimp methods k`: `k` with `methods` and `Context.simpConfig` on the persistent simp state
/// `State.simpState`, which is taken out of `VCGenM`'s state for the run so that `k` updates it in
/// place.
pub fn run_simp<T>(
    v: &mut VCGenM<'_>,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    k: impl for<'b> FnOnce(&mut lean_types::monad::SimpM<'b>) -> crate::sym::simp::simp_m::Res<T>,
) -> MetaResult<T> {
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi as _;
    let st = v.state().simp_state().clone();
    v.state()
        .update(|s| s.with_simp_state(sym_simp_state_empty()));
    let config = v.ctx().simp_config().clone();
    let (a, st) =
        crate::sym::simp::simp_m::simp_m_run(super::handles::sym_v(v), methods, config, st, k)?;
    v.state().update(|s| s.with_simp_state(st));
    Ok(a)
}

static INST_INHABITED_FRAME_DB_V: lean_obj::LeanLazy<
    lean_types::lean::elab::tactic::vc_gen::context::FrameDB,
> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::elab::tactic::vc_gen::context::{FrameDB, FrameDBApi};
    FrameDB::mk(
        ::lean_obj::retype(crate::meta::discr_tree::basic::exports::empty()),
        lean_obj::LArray::new(),
    )
});

/// `instInhabitedFrameDB`: `⟨{}⟩` (a closed term, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedFrameDB",
    module = "Lean.Elab.Tactic.VCGen.Context"
)]
pub fn inst_inhabited_frame_db() -> lean_types::lean::elab::tactic::vc_gen::context::FrameDB {
    INST_INHABITED_FRAME_DB_V.get().clone()
}

/// `instInhabitedJoinPoint.default`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedJoinPoint.default",
    module = "Lean.Elab.Tactic.VCGen.Context"
)]
pub fn inst_inhabited_join_point_default()
-> lean_types::lean::elab::tactic::vc_gen::context::JoinPoint {
    <lean_types::lean::elab::tactic::vc_gen::context::JoinPoint as lean_types::derive::Inhabited>::default_value()
}

/// `instInhabitedJoinPoint`: `⟨default⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedJoinPoint",
    module = "Lean.Elab.Tactic.VCGen.Context"
)]
pub fn inst_inhabited_join_point() -> lean_types::lean::elab::tactic::vc_gen::context::JoinPoint {
    inst_inhabited_join_point_default()
}

/// `instInhabitedJump.default`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedJump.default",
    module = "Lean.Elab.Tactic.VCGen.Context"
)]
pub fn inst_inhabited_jump_default() -> lean_types::lean::elab::tactic::vc_gen::context::Jump {
    <lean_types::lean::elab::tactic::vc_gen::context::Jump as lean_types::derive::Inhabited>::default_value()
}

/// `instInhabitedJump`: `⟨default⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedJump",
    module = "Lean.Elab.Tactic.VCGen.Context"
)]
pub fn inst_inhabited_jump() -> lean_types::lean::elab::tactic::vc_gen::context::Jump {
    inst_inhabited_jump_default()
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.Scope.insertSpec")]
    pub fn scope_insert_spec(s: Scope, thm: VCGenSpecAttrSpecTheorem) -> Scope {
        super::scope_insert_spec(&s, thm)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.Scope.collectLocalSpecs", boxed)]
    pub fn scope_collect_local_specs(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
    ) -> MetaResult<Scope> {
        crate::tactic_do::util::init();
        super::scope_collect_local_specs(v, &scope, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkBackwardRules", boxed)]
    pub fn mk_backward_rules(
        m: &mut lean_types::monad::MetaM<'_>,
    ) -> MetaResult<lean_types::lean::elab::tactic::vc_gen::context::BackwardRules> {
        super::mk_backward_rules(m)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.outOfFuel", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn out_of_fuel(v: &mut VCGenM<'_>) -> MetaResult<bool> {
        Ok(super::out_of_fuel(v))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.burnOne", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn burn_one(v: &mut VCGenM<'_>) -> MetaResult<()> {
        super::burn_one(v);
        Ok(())
    }
}
