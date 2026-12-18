//! `Lean.Elab.Tactic.Do.Internal.VCGen.Context` (`Lean/Elab/Tactic/Do/Internal/VCGen/Context.lean`): `vcgen`'s `VCGenM`,
//! its scope of local specs and its fuel.
//!
//! Stays compiled: the structures' derived instances, and the join-point map accessors
//! `Scope.registerJP`/`Scope.knownJP?` (over an `FVarIdMap`).

use super::handles::{meta_v, with_mvar_context_v};
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do::do_::attr::mk_spec_theorem_from_local;
use lean_obj::Nat;
use lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{Scope, ScopeApi, StateApi};
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{Fuel, FuelApi, FuelView};
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;

/// `eval_prio low`.
const PRIO_LOW: usize = 100;

crate::tactic_do_name! {
    TRIPLE_INTRO = "Std.Internal.Do.Triple.intro",
    LE_OF_FORALL_LE = "Lean.Order.le_of_forall_le",
    LE_OF_IMP_TOP_LE = "Lean.Order.le_of_imp_top_le",
    I_SUP_LE = "Lean.Order.iSup_le",
    TRUE_LE_OF_TOP_LE = "Lean.Order.true_le_of_top_le",
    TOP_LE_PROP = "Lean.Order.top_le_prop",
    AND_INTRO = "And.intro",
    REL_REFL = "Lean.Order.PartialOrder.rel_refl",
    MEET_TOP_LE_OF_LE = "Std.Internal.Do.CompleteLattice.meet_top_le_of_le",
    LE_FORALL = "Lean.Order.le_forall",
}

crate::tactic_do_name! {
    OF_PROP_LE = "Lean.Order.ofProp_le",
    OF_PROP_MEET_LE = "Lean.Order.ofProp_meet_le",
}

/// `mkBackwardRules`: the backward rules `solve` uses, built from their lemmas.
pub fn mk_backward_rules(
    m: &mut lean_types::monad::MetaM<'_>,
) -> MetaResult<lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::BackwardRules> {
    use super::rule_construction::mk_backward_rule_from_decl as r;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{
        BackwardRules, BackwardRulesApi,
    };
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
pub fn scope_insert_spec(s: &Scope, thm: InternalSpecAttrSpecTheorem) -> Scope {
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
            if crate::data::vocab::local_context::is_aux_decl(decl) {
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

/// `Scope.registerJP s fv info`: `info` registered for the join point `fv`.
pub fn scope_register_jp(
    s: Scope,
    fv: lean_types::lean::expr::FVarId,
    info: lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo,
) -> Scope {
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo;
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::tree_map::TreeMapExt;
    let jps: TreeMap<lean_types::lean::expr::FVarId, JumpSiteInfo> =
        lean_obj::Value::from_obj(s.jps().clone());
    let jps = jps.insert(
        |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
            slean_rt::containers::name::quick_cmp(a.name(), b.name())
        },
        fv,
        info,
    );
    s.with_jps(lean_obj::Value::into_obj(jps))
}

/// `Scope.knownJP? s fv`: the jump-site information registered for the join point `fv`.
pub fn scope_known_jp_q(
    s: &Scope,
    fv: &lean_types::lean::expr::FVarId,
) -> Option<lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo> {
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo;
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::tree_map::TreeMapExt;
    let jps: TreeMap<lean_types::lean::expr::FVarId, JumpSiteInfo> =
        lean_obj::Value::from_obj(s.jps().clone());
    jps.get(
        |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
            slean_rt::containers::name::quick_cmp(a.name(), b.name())
        },
        fv,
    )
    .cloned()
}

static INST_INHABITED_FRAME_DB_V: lean_obj::LeanLazy<
    lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::FrameDB,
> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{FrameDB, FrameDBApi};
    FrameDB::mk(
        ::lean_obj::retype(crate::meta::discr_tree::basic::exports::empty()),
        lean_obj::LArray::new(),
    )
});

/// `instInhabitedFrameDB`: `⟨{}⟩` (a closed term, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.instInhabitedFrameDB",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.Context"
)]
pub fn inst_inhabited_frame_db()
-> lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::FrameDB {
    INST_INHABITED_FRAME_DB_V.get().clone()
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.Scope.registerJP")]
    pub fn scope_register_jp(
        s: Scope,
        fv: lean_types::lean::expr::FVarId,
        info: lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo,
    ) -> Scope {
        crate::tactic_do::util::init();
        super::scope_register_jp(s, fv, info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.Scope.knownJP?", boxed)]
    pub fn scope_known_jp_q(
        s: &Scope,
        fv: &lean_types::lean::expr::FVarId,
    ) -> lean_types::Option<lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo> {
        crate::tactic_do::util::init();
        lean_types::Option::from_option(super::scope_known_jp_q(s, fv))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.Scope.insertSpec")]
    pub fn scope_insert_spec(s: Scope, thm: InternalSpecAttrSpecTheorem) -> Scope {
        super::scope_insert_spec(&s, thm)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.Scope.collectLocalSpecs", boxed)]
    pub fn scope_collect_local_specs(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
    ) -> MetaResult<Scope> {
        crate::tactic_do::util::init();
        super::scope_collect_local_specs(v, &scope, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkBackwardRules", boxed)]
    pub fn mk_backward_rules(
        m: &mut lean_types::monad::MetaM<'_>,
    ) -> MetaResult<lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::BackwardRules>
    {
        super::mk_backward_rules(m)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.outOfFuel", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn out_of_fuel(v: &mut VCGenM<'_>) -> MetaResult<bool> {
        Ok(super::out_of_fuel(v))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.burnOne", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn burn_one(v: &mut VCGenM<'_>) -> MetaResult<()> {
        super::burn_one(v);
        Ok(())
    }
}
