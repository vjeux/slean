//! Version-adapter C-ABI entry-point trampolines for `slean-meta` (spec 036 FR4).

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, Nat, Obj};
    use lean_types::Prod;
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::data::pp_context::PPContext;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::basic::SavedState;
    use lean_types::lean::meta::discr_tree::types::{Key, Trie};
    use lean_types::lean::meta::infer_type::ArrowPropResult;
    use lean_types::monad::MetaM;
    use crate::meta::imports::MetaResult;

    #[inline]
    pub fn saved_state_restore(m: &mut MetaM<'_>, b: &SavedState) -> MetaResult<()> {
        crate::meta::basic_state::saved_state_restore(m, b)
    }

    #[inline]
    pub fn pp_context_run_core_m(ctx: &PPContext, x: Obj) -> Result<Obj, IoError> {
        crate::meta::basic_misc::exports::pp_context_run_core_m(ctx.clone(), x)
    }

    #[inline]
    pub fn pp_context_run_meta_m(ctx: &PPContext, x: Obj) -> Result<Obj, IoError> {
        crate::meta::basic_misc::exports::pp_context_run_meta_m(ctx.clone(), x)
    }

    #[inline]
    pub fn trie_node_children(t: &Trie<Obj>) -> LArray<Prod<Key, Trie<Obj>>> {
        crate::meta::discr_tree_util::node_children(t)
    }

    #[inline]
    pub fn instantiate_beta_rev_range(
        e: Expr,
        begin: &Nat,
        end: Nat,
        subst: &LArray<Expr>,
    ) -> Expr {
        crate::meta::infer_type::exports::instantiate_beta_rev_range(e, begin, &end, subst)
    }

    #[inline]
    pub fn check_prop(e: &Expr) -> ArrowPropResult {
        crate::meta::infer_type::exports::check_prop(e, Nat::small(0))
    }

    /// v4.35's `throwApplyError` (no `useAnnotations` flag; v4.33 has its v4.35 form): moved from
    /// slean-tactic with Lean.Meta.Tactic.Apply.
    pub fn throw_apply_error(
        m: &mut MetaM<'_>,
        mvar_id: lean_types::lean::expr::MVarId,
        e_type: Expr,
        conclusion: lean_types::Option<Expr>,
        target: Expr,
        term: lean_types::Option<lean_types::lean::message::MessageData>,
    ) -> MetaResult<Obj> {
        crate::meta::meta_tactic::apply::exports::throw_apply_error(
            m, mvar_id, e_type, conclusion, target, term, false,
        )
    }
}
