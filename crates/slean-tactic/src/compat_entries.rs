//! Multi-version C-ABI compatibility entry trampolines for `slean-tactic` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-tactic/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use crate::runtime::TacticResult;
    use lean_obj::{LArray, Nat, Obj};
    use lean_types::Option as LOption;
    use lean_types::init::prelude::{Name, NameApi as _, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    use lean_types::lean::expr::{Expr, MVarId};
    use lean_types::lean::message::MessageData;
    use lean_types::monad::{MetaM, TacticM};
    use slean_meta::imports::MetaResult;

    // v4.35's bvCheck (BVDecide on SymM); v4.33/v4.34 hold the bv_decide frontend.
    slean_version::if_ge_4_35! {
        pub fn bv_check(
            s: &mut lean_types::monad::SymM<'_>,
            goal: MVarId,
            hypotheses: LArray<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp>,
            ctx: lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
        ) -> TacticResult<()> {
            crate::init_ports();
            crate::elab::tactic::bv_decide::bv_check_sym(s, goal, hypotheses, ctx)
        }
    }

    pub fn eval_choice_aux(
        t: &mut TacticM<'_>,
        alts: &LArray<Syntax>,
        i: Nat,
    ) -> TacticResult<()> {
        let choice_stx = Syntax::node(SourceInfo::none(), Name::anonymous(), alts.clone());
        crate::elab::tactic::builtin_tactic::exports::eval_choice_aux(t, choice_stx, i)
    }

    pub fn eval_choice(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::elab::tactic::builtin_tactic::exports::eval_choice(t, stx.clone())
    }

    pub fn throw_apply_error(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e_type: Expr,
        conclusion: LOption<Expr>,
        target: Expr,
        term: LOption<MessageData>,
    ) -> MetaResult<Obj> {
        crate::meta::tactic::apply::exports::throw_apply_error(
            m,
            mvar_id,
            e_type,
            conclusion,
            target,
            term,
            false,
        )
    }
}
