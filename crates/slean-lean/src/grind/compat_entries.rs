//! Multi-version C-ABI compatibility entry trampolines for `slean-grind` (spec 036 FR2, FR4).

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use crate::grind::handles::Res;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, LString, Nat, Obj, Value as _};
    use lean_types::init::grind::config::Config;
    use lean_types::init::grind::ordered::linarith::Expr as LinExpr;
    use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
    use lean_types::init::prelude::{Monad, MonadLiftT, Name, TSyntax};
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::message::MessageData;
    use lean_types::lean::meta::sym::arith::monad_canon::MonadCanon;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::monad_ring::MonadRing as GrindMonadRing;
    use lean_obj::monad::{MonadHandle as _, ReaderLayer};
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
    use lean_types::lean::meta::tactic::grind::types::Goal;
    use lean_types::monad::{
        CoreM, GoalFamily, GoalM, LinearM, MetaM, NonCommRingM, RingM, SemiringM,
    };
    use lean_types::{List, Option as LOption};

    pub fn comm_ring_get_one(
        _inst_monad: Monad<Obj>,
        _inst_canon: MonadCanon<Obj>,
        _inst_ring: GrindMonadRing<Obj>,
        _inst_lift: MonadLiftT<Obj, Obj>,
    ) -> Obj {
        Closure::from_monadic_fn::<GoalFamily>(1, |g, mut args| {
            let ctx = RingContext::from_obj(args.pop().expect("ring context"));
            let mut r = ReaderLayer::new(&ctx, g.reborrow());
            crate::grind::arith::comm_ring::ring_m::get_one(&mut r)
                .map(|e| e.into_obj())
                .map_err(|e| e.into_obj())
        })
        .into_obj()
    }

    pub fn comm_ring_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<LOption<MessageData>> {
        let rings = LArray::new();
        crate::grind::arith::comm_ring::pp::pp_q(m, goal, &rings)
    }

    pub fn comm_ring_reify_q(
        m: &mut RingM<'_>,
        e: Expr,
        skip_var: bool,
        _r_gen: Nat,
    ) -> Res<LOption<RingExpr>> {
        crate::grind::arith::comm_ring::reify::reify_q(m, e, skip_var)
    }

    pub fn comm_ring_ncreify_q(
        m: &mut NonCommRingM<'_>,
        e: Expr,
        skip_var: bool,
        _r_gen: Nat,
    ) -> Res<LOption<RingExpr>> {
        crate::grind::arith::comm_ring::reify::ncreify_q(m, e, skip_var)
    }

    pub fn comm_ring_nonzero_char_q(
        monad: Monad<Obj>,
        monad_ring: GrindMonadRing<Obj>,
    ) -> Obj {
        crate::grind::arith::comm_ring::ring_m::nonzero_char_q_red_arg(
            monad.into_obj(),
            monad_ring.into_obj(),
        )
    }

    pub fn expr_denote_as_ring_expr(m: &mut SemiringM<'_>, e: RingExpr) -> Res<Expr> {
        crate::grind::arith::comm_ring::semiring_m::expr_denote_as_ring_expr(m, e, Nat::small(0))
    }

    pub fn denote_as_ring_expr_go(m: &mut SemiringM<'_>, e: RingExpr) -> Res<Expr> {
        crate::grind::arith::comm_ring::semiring_m::entry_denote_as_ring_expr_go(m, Nat::small(0), e)
    }

    pub fn linear_reify_q(
        m: &mut LinearM<'_>,
        e: Expr,
        skip_var: bool,
        _gen: Nat,
    ) -> Res<LOption<LinExpr>> {
        crate::grind::arith::linear::reify::reify_q(m, e, skip_var)
    }

    pub fn mk_finish_tactic(m: &mut CoreM<'_>, seq: List<TSyntax>) -> Res<TSyntax> {
        let extra = LArray::new();
        crate::grind::collect_params::mk_finish_tactic(m, seq, &extra)
    }

    pub fn add_homo_attr(
        m: &mut MetaM<'_>,
        decl_name: Name,
        attr_kind: AttributeKind,
    ) -> Res<()> {
        crate::grind::homomorphism::add_homo_attr(m, decl_name, attr_kind, false)
    }

    pub fn goal_diag_to_message_data(
        m: &mut MetaM<'_>,
        goal: &Goal,
        config: Config,
        header: LString,
        collapsed_main: bool,
    ) -> Res<MessageData> {
        let rings = LArray::new();
        crate::grind::pp::entry_goal_diag_to_message_data(m, goal, config, &rings, header, collapsed_main)
    }

    pub fn goal_to_message_data(
        m: &mut MetaM<'_>,
        goal: Goal,
        config: Config,
    ) -> Res<MessageData> {
        let rings = LArray::new();
        crate::grind::pp::entry_goal_to_message_data(m, goal, config, rings)
    }

    pub fn propagate_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: Expr, rhs: Expr) -> Res<()> {
        crate::grind::types_solvers::entry_propagate_diseq_of(g, id.clone(), lhs, rhs)
    }
}
