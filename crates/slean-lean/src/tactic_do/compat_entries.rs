//! Multi-version C-ABI compatibility entry trampolines for `slean-tactic-do` (spec 036 FR2, FR4).

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::LArray;
    use lean_types::init::prelude::Name;
    use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem;
    use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi as _};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::{Expr, MVarId};
    use lean_types::lean::meta::basic::AbstractMVarsResult;
    use lean_types::lean::meta::sym::apply::BackwardRule;
    use lean_types::monad::MetaM;
    use lean_types::Option as LOption;

    type MetaResult<T> = Result<T, Exception>;

    pub fn is_conjunctive_in(qs: LArray<MVarId>, e: Expr) -> bool {
        crate::tactic_do::util::init();
        let qs: Vec<MVarId> = qs.iter().cloned().collect();
        crate::tactic_do::do_::conjunctive_pre::is_conjunctive_in_opt_env(None, &qs, &e)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn mk_spec_backward_proof(
        m: &mut MetaM<'_>,
        wp_expr: Expr,
        pre: Expr,
        prog: Expr,
        post_spec: Expr,
        eposts_spec: Expr,
        spec_proof: &Expr,
        ss: LArray<Expr>,
        ss_types: LArray<Expr>,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<AbstractMVarsResult> {
        let head = crate::tactic_do::util::get_app_fn(&wp_expr).clone();
        let args = LArray::from_vec(crate::tactic_do::util::get_app_args(&wp_expr));
        let info = WPApp::mk(wp_expr, head, args, LArray::new());
        crate::tactic_do::vc_gen::rule_construction::exports::mk_spec_backward_proof(
            m,
            info,
            pre,
            prog,
            post_spec,
            eposts_spec,
            spec_proof.clone(),
            ss,
            ss_types,
            state_arg_names,
        )
    }

    pub fn try_mk_backward_rule_from_spec(
        m: &mut MetaM<'_>,
        spec_thm: VCGenSpecAttrSpecTheorem,
        info: &WPApp,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<LOption<BackwardRule>> {
        crate::tactic_do::vc_gen::rule_construction::exports::try_mk_backward_rule_from_spec(
            m,
            spec_thm,
            info.clone(),
            state_arg_names,
        )
    }
}
