//! `Lean.Elab.Tactic.VCGen.RuleCache` (`Lean/Elab/Tactic/VCGen/RuleCache.lean`): the `VCGenM`-level
//! caches around the `SymM` rule constructors of `VCGen.RuleConstruction`.

use super::handles::{meta_v, sym_v};
use super::util::backward_rule_share_common;
use super::wp_app::inst_wp;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do_name;
use lean_obj::Nat;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::{
    VCGenSpecAttrSpecTheorem, VCGenSpecAttrSpecTheoremApi,
};
use lean_types::lean::elab::tactic::r#do::vc_gen::split::{SplitInfo, SplitInfoView};
use lean_types::lean::elab::tactic::vc_gen::context::StateApi;
use lean_types::lean::elab::tactic::vc_gen::frame_proc::{
    FrameBackwardRule, FrameBackwardRuleApi, FrameProc,
};
use lean_types::lean::elab::tactic::vc_gen::lattice_op::{LatticeOp, LatticeOpApi};
use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
use lean_types::lean::meta::sym::apply::BackwardRule;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

tactic_do_name! {
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
}

/// `ExprPtr.mk e`: the expression, compared and hashed by address.
fn expr_ptr(e: &Expr) -> ExprPtr {
    ExprPtr::from_obj(e.clone().into_obj())
}

/// The `(instWP, excessArgs.size)` part of the spec, split and frame keys.
fn wp_key(info: &WPApp) -> Prod<ExprPtr, Nat> {
    Prod::new(
        expr_ptr(&inst_wp(info)),
        Nat::small(info.excess_args().len()),
    )
}

/// `mkBackwardRuleFromSpecCached specThm info`: `tryMkBackwardRuleFromSpec` (in a fresh metavariable
/// context depth), its rule shared and cached under `(proof key, instWP, excessArgs.size)`; `none`
/// when the spec does not give a rule.
pub fn mk_backward_rule_from_spec_cached(
    v: &mut VCGenM<'_>,
    spec_thm: &VCGenSpecAttrSpecTheorem,
    info: &WPApp,
) -> MetaResult<Option<BackwardRule>> {
    let key = Prod::new(
        crate::tactic_do::do_::attr::spec_proof_key(spec_thm.proof()),
        wp_key(info),
    );
    if let Some(rule) = v.with_state(|s| s.spec_backward_rule_cache().get(&key).cloned()) {
        return Ok(Some(rule));
    }
    let Some(rule) = meta_v(v).with_new_mctx_depth(false, |m| {
        super::rule_construction::try_mk_backward_rule_from_spec(m, spec_thm, info, &[])
    })?
    else {
        return Ok(None);
    };
    let rule = backward_rule_share_common(sym_v(v), &rule)?;
    let r2 = rule.clone();
    v.state().update(|st| {
        // In place: the cache (a `Std.HashMap`, field 0) taken out of the exclusive state.
        crate::core::rt::fields::modify_field_as(
            st,
            0,
            |st| st.spec_backward_rule_cache(),
            |c| c.insert(key, r2),
        )
    });
    Ok(Some(rule))
}

/// `mkBackwardRuleForSplitCached splitInfo info`: `mkBackwardRuleForSplit`, its rule shared and
/// cached under `(splitter name, instWP, excessArgs.size)`.
pub fn mk_backward_rule_for_split_cached(
    v: &mut VCGenM<'_>,
    split_info: &SplitInfo,
    info: &WPApp,
) -> MetaResult<BackwardRule> {
    let cache_key: Name = match split_info.view() {
        SplitInfoView::Ite { .. } => ITE.get().clone(),
        SplitInfoView::Dite { .. } => DITE.get().clone(),
        SplitInfoView::Cond { .. } => COND.get().clone(),
        SplitInfoView::Matcher { matcher_app } => matcher_app.matcher_name().clone(),
        _ => unreachable!(),
    };
    let key = Prod::new(cache_key, wp_key(info));
    if let Some(rule) = v.with_state(|s| s.wp_split_backward_rule_cache().get(&key).cloned()) {
        return Ok(rule);
    }
    let rule = super::rule_construction::mk_backward_rule_for_split(meta_v(v), split_info, info)?;
    let rule = backward_rule_share_common(sym_v(v), &rule)?;
    let r2 = rule.clone();
    v.state().update(|st| {
        // In place: the cache (a `Std.HashMap`, field 1) taken out of the exclusive state.
        crate::core::rt::fields::modify_field_as(
            st,
            1,
            |st| st.wp_split_backward_rule_cache(),
            |c| c.insert(key, r2),
        )
    });
    Ok(rule)
}

/// `mkBackwardRuleForAssertionSplitCached splitInfo rel numStates inPre` (Lean v4.38
/// `VCGen/RuleCache.lean`): cached under `(splitter name, inPre, inst, numStates)` in field 2.
pub fn mk_backward_rule_for_assertion_split_cached(
    v: &mut VCGenM<'_>,
    split_info: &SplitInfo,
    rel: &Expr,
    num_states: usize,
    in_pre: bool,
) -> MetaResult<BackwardRule> {
    let cache_key: Name = match split_info.view() {
        SplitInfoView::Ite { .. } => ITE.get().clone(),
        SplitInfoView::Dite { .. } => DITE.get().clone(),
        SplitInfoView::Cond { .. } => COND.get().clone(),
        SplitInfoView::Matcher { matcher_app } => matcher_app.matcher_name().clone(),
        _ => unreachable!(),
    };
    let inst = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
        rel,
        &Nat::small(1),
        &crate::data::vocab::expr::get_app_num_args(rel),
    );
    let key = Prod::new(
        cache_key,
        Prod::new(
            lean_types::Boxed::new(in_pre),
            Prod::new(expr_ptr(&inst), Nat::small(num_states)),
        ),
    );
    if let Some(rule) = v.with_state(|s| s.assertion_split_backward_rule_cache().get(&key).cloned())
    {
        return Ok(rule);
    }
    let rule = super::rule_construction::mk_backward_rule_for_assertion_split(
        meta_v(v),
        split_info,
        rel,
        num_states,
        in_pre,
    )?;
    let rule = backward_rule_share_common(sym_v(v), &rule)?;
    let r2 = rule.clone();
    v.state().update(|st| {
        // In place: the cache (a `Std.HashMap`, field 2) taken out of the exclusive state.
        crate::core::rt::fields::modify_field_as(
            st,
            2,
            |st| st.assertion_split_backward_rule_cache(),
            |c| c.insert(key, r2),
        )
    });
    Ok(rule)
}

/// `mkLatticeOpRuleCached rhs op`: the lattice split's backward rule for the operator heading
/// `rhs`, cached under the `head … cₙ` prefix of its constant arguments (which the rule bakes in) and
/// the argument count.
pub fn mk_lattice_op_rule_cached(
    v: &mut VCGenM<'_>,
    rhs: &Expr,
    op: &LatticeOp,
) -> MetaResult<BackwardRule> {
    let prefix = crate::data::vocab::expr::get_app_prefix(rhs, op.num_const());
    let key = Prod::new(
        expr_ptr(&prefix),
        crate::data::vocab::expr::get_app_num_args(rhs),
    );
    if let Some(rule) = v.with_state(|s| s.lattice_backward_rule_cache().get(&key).cloned()) {
        return Ok(rule);
    }
    let rule = super::lattice_op::mk_lattice_op_rule(sym_v(v), rhs, op)?;
    let rule = backward_rule_share_common(sym_v(v), &rule)?;
    let r2 = rule.clone();
    v.state().update(|st| {
        // In place: the cache (a `Std.HashMap`, field 3) taken out of the exclusive state.
        crate::core::rt::fields::modify_field_as(
            st,
            3,
            |st| st.lattice_backward_rule_cache(),
            |c| c.insert(key, r2),
        )
    });
    Ok(rule)
}

/// `mkFrameBackwardRuleCached fp info`: `mkFrameBackwardRule`, its rule shared and cached under
/// `(instWP, excessArgs.size)` (the operator is determined by the monad).
pub fn mk_frame_backward_rule_cached(
    v: &mut VCGenM<'_>,
    fp: &FrameProc,
    info: &WPApp,
) -> MetaResult<FrameBackwardRule> {
    let key = wp_key(info);
    if let Some(rule) = v.with_state(|s| s.frame_backward_rule_cache().get(&key).cloned()) {
        return Ok(rule);
    }
    let frule = super::rule_construction::mk_frame_backward_rule(meta_v(v), fp, info)?;
    let shared = backward_rule_share_common(sym_v(v), frule.rule())?;
    let frule = frule.with_rule(shared);
    let r2 = frule.clone();
    v.state().update(|st| {
        // In place: the cache (a `Std.HashMap`, field 4) taken out of the exclusive state.
        crate::core::rt::fields::modify_field_as(
            st,
            4,
            |st| st.frame_backward_rule_cache(),
            |c| c.insert(key, r2),
        )
    });
    Ok(frule)
}

/// `mkBackwardRuleForRIntroCached e`: the backward rule of the `@[vcgen_rintro]` rule `e`, which
/// abstracts its `e.numPremises` premises and matches its conclusion, shared and cached under
/// `e.declName`.
pub fn mk_backward_rule_for_rintro_cached(
    v: &mut VCGenM<'_>,
    e: &lean_types::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntry,
) -> MetaResult<BackwardRule> {
    use lean_types::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntryApi as _;
    use slean_rt::containers::hash_map::HashMapExt as _;
    if let Some(rule) = v.with_state(|s| s.rintro_backward_rule_cache().get(e.decl_name()).cloned())
    {
        return Ok(rule);
    }
    let num = e.num_premises().to_small();
    let rule =
        super::rule_construction::mk_backward_rule_from_decl_num(meta_v(v), e.decl_name(), num)?;
    let rule = backward_rule_share_common(sym_v(v), &rule)?;
    let (k, r2) = (e.decl_name().clone(), rule.clone());
    v.state().update(|st| {
        let cache = st.rintro_backward_rule_cache().clone().insert(k, r2);
        st.with_rintro_backward_rule_cache(cache)
    });
    Ok(rule)
}

pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkBackwardRuleFromSpecCached", boxed)]
    pub fn mk_backward_rule_from_spec_cached(
        v: &mut VCGenM<'_>,
        spec_thm: VCGenSpecAttrSpecTheorem,
        info: WPApp,
    ) -> MetaResult<LOption<BackwardRule>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::mk_backward_rule_from_spec_cached(v, &spec_thm, &info)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkBackwardRuleForSplitCached", boxed, red_arg(x0, x1, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn mk_backward_rule_for_split_cached(
        v: &mut VCGenM<'_>,
        split_info: SplitInfo,
        info: WPApp,
    ) -> MetaResult<BackwardRule> {
        crate::tactic_do::util::init();
        super::mk_backward_rule_for_split_cached(v, &split_info, &info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkLatticeOpRuleCached", boxed, red_arg(x0, x1, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn mk_lattice_op_rule_cached(
        v: &mut VCGenM<'_>,
        rhs: Expr,
        op: LatticeOp,
    ) -> MetaResult<BackwardRule> {
        crate::tactic_do::util::init();
        super::mk_lattice_op_rule_cached(v, &rhs, &op)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkFrameBackwardRuleCached", boxed, red_arg(x0, x1, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn mk_frame_backward_rule_cached(
        v: &mut VCGenM<'_>,
        fp: FrameProc,
        info: WPApp,
    ) -> MetaResult<FrameBackwardRule> {
        crate::tactic_do::util::init();
        super::mk_frame_backward_rule_cached(v, &fp, &info)
    }
}
