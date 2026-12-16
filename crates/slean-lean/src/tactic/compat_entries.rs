//! Multi-version C-ABI compatibility entry trampolines for `slean-tactic` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-tactic/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use crate::tactic::runtime::TacticResult;
    use lean_obj::{LArray, Nat};
    use lean_types::init::prelude::{Name, NameApi as _, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    use lean_types::lean::expr::MVarId;
    use lean_types::monad::TacticM;

    // v4.35's bvCheck (BVDecide on SymM); v4.33/v4.34 hold the bv_decide frontend.
    slean_version::if_ge_4_35! {
        pub fn bv_check(
            s: &mut lean_types::monad::SymM<'_>,
            goal: MVarId,
            hypotheses: LArray<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp>,
            ctx: lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
        ) -> TacticResult<()> {
            crate::tactic::init_ports();
            crate::tactic::elab::tactic::bv_decide::bv_check_sym(s, goal, hypotheses, ctx)
        }
    }

    pub fn eval_choice_aux(
        t: &mut TacticM<'_>,
        alts: &LArray<Syntax>,
        i: Nat,
    ) -> TacticResult<()> {
        let choice_stx = Syntax::node(SourceInfo::none(), Name::anonymous(), alts.clone());
        crate::tactic::elab::tactic::builtin_tactic::exports::eval_choice_aux(t, choice_stx, i)
    }

    pub fn eval_choice(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::elab::tactic::builtin_tactic::exports::eval_choice(t, stx.clone())
    }
}
