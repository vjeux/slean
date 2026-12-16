//! Multi-version C-ABI compatibility entry trampolines for grind's tactic frontend (spec 036 FR2, FR4).

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use crate::tactic_meta::grind_elab::runtime::Res;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::Option as LOption;
    use lean_types::init::grind::config::Config;
    use lean_types::init::prelude::{Name, Syntax, TSepArray, TSyntax};
    use lean_types::lean::elab::tactic::grind::basic::DSimpArgs;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::{Expr, MVarId};
    use lean_types::lean::meta::sym::d_simp::d_simp_m::Result as DResult;
    use lean_types::lean::meta::sym::simp::simp_m::Methods as SimpMethods;
    use lean_types::lean::meta::sym::simp::theorems::Theorem;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionState;
    use lean_types::lean::meta::tactic::grind::main::Params;
    use lean_types::monad::{DSimpM, GrindTacticM, TacticM, TermM};
    use lean_types::prelude::*;

    pub fn mk_eval_tactic_prime(
        m: &mut TermM<'_>,
        elaborator: Name,
        params: Params,
    ) -> Res<Obj> {
        crate::tactic_meta::grind_elab::basic::entry_mk_eval_tactic_prime(m, elaborator, params, false)
    }

    pub fn mk_eval_tactic(t: &mut TacticM<'_>, params: Params) -> Res<Obj> {
        crate::tactic_meta::grind_elab::basic::entry_mk_eval_tactic(t, params, false)
    }

    pub fn add_d_simp_args(
        d: &mut DSimpM<'_>,
        pre: Obj,
        args: &DSimpArgs,
        e: Expr,
    ) -> Res<DResult> {
        use crate::tactic_meta::grind_elab::d_simproc_dsl_builtin as b;
        let mut p = pre;
        if args.zeta_delta_all() {
            p = b::d_simproc_and_then(p, b::zeta_delta_all_pap().into_obj());
        }
        if !args.fvar_ids().is_empty() {
            let s = crate::data::vocab::expr_odb::fvar_id_set_of_array(args.fvar_ids());
            p = b::d_simproc_and_then(p, b::zeta_delta_pap(s.into_obj()).into_obj());
        }
        Closure::cast_ref(&p)
            .call(d, vec![e.into_obj()])
            .map(DResult::from_obj)
            .map_err(Exception::from_obj)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn grind(
        t: &mut TacticM<'_>,
        mvar_id: MVarId,
        config: Config,
        only: bool,
        ps: Obj,
        seq: LOption<TSyntax>,
        extensions: LOption<LArray<ExtensionState>>,
    ) -> Res<()> {
        crate::tactic_meta::grind_elab::main_::grind(t, mvar_id, config, only, ps, seq, extensions, LOption::none())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn eval_grind_core(
        t: &mut TacticM<'_>,
        r: &Syntax,
        config: Config,
        only: &LOption<Syntax>,
        params: &LOption<TSepArray>,
        seq: LOption<TSyntax>,
        extensions: LOption<LArray<ExtensionState>>,
    ) -> Res<()> {
        crate::tactic_meta::grind_elab::main_::eval_grind_core(
            t,
            r,
            config,
            only,
            params,
            seq,
            extensions,
            LOption::none(),
        )
    }

    pub fn add_extra_theorems(
        t: &mut GrindTacticM<'_>,
        post: Obj,
        extra_thms: &LArray<Theorem>,
    ) -> Res<Obj> {
        let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
        let d = crate::tactic_meta::grind_elab::basic::lift_grind_m(t, move |g| crate::tactic_meta::grind_elab::sym::mk_default_discharger(g, goal))?;
        crate::tactic_meta::grind_elab::sym::entry_add_extra_theorems(t, post, extra_thms, d)
    }

    pub fn mk_simp_default_methods(
        t: &mut GrindTacticM<'_>,
        extra_thms: &LArray<Theorem>,
    ) -> Res<SimpMethods> {
        let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
        let d = crate::tactic_meta::grind_elab::basic::lift_grind_m(t, move |g| crate::tactic_meta::grind_elab::sym::mk_default_discharger(g, goal))?;
        crate::tactic_meta::grind_elab::sym::mk_simp_default_methods(t, extra_thms, d)
    }
}
