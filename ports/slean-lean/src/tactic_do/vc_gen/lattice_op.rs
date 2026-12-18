//! Port of Lean v4.33.1's `Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp`
//! (`Lean/Elab/Tactic/Do/Internal/VCGen/LatticeOp.lean`): the lattice connective splits of `vcgen`.
//!
//! Stays compiled: the `LatticeOp` constants and tables (closed terms), `mkLatticeTerminals`
//! (over a `Std.HashMap`), `saturateLatticeOp` (`isDefEq` rewriting) and `mkLatticeOpRule`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::util::{get_app_args, get_app_fn, mk_app_n};
use crate::tactic_do_name;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    EQ_MP = "Eq.mp",
    OF_PROP = "Lean.Order.CompleteLattice.ofProp",
    MEET_C = "Lean.Order.meet",
    LE_APPLY_OF_POINT_MEET_LE = "Lean.Order.le_apply_of_point_meet_le",
    U = "u",
    EQ = "Eq",
}

/// `mkPointFrameApply introThm opAs pre ss`: the state chain `ss` of `pre ⊑ opAs s₁ … sₙ`
/// point-framed (the innermost argument peeled through `le_apply_of_point_meet_le`, the
/// precondition gated to `fun u => ⌜u = sₙ⌝ ⊓ pre`) down to `gate ⊑ opAs`, where the terminal
/// `introThm` applies, its operand subgoals left as premises.
pub fn mk_point_frame_apply(
    m: &mut MetaM<'_>,
    intro_thm: &Name,
    op_as: &Expr,
    pre: &Expr,
    ss: &[Expr],
) -> MetaResult<Expr> {
    let Some((s, init)) = ss.split_last() else {
        let intro_rule = calls::mk_const_with_fresh_mvar_levels(m, intro_thm.clone())?;
        let ty = m.infer_type(intro_rule.clone())?;
        let (xs, _, body) = calls::forall_meta_telescope(m, ty)?;
        let target = calls::mk_app_m(m, PARTIAL_ORDER_REL.get(), &[pre.clone(), op_as.clone()])?;
        if !m.is_def_eq(body, target.clone())? {
            return throw_error(
                m,
                m!(
                    "lattice terminal ",
                    intro_thm.clone(),
                    " does not conclude ",
                    target
                ),
            );
        }
        return Ok(mk_app_n(intro_rule, &xs));
    };
    let q = mk_app_n(op_as.clone(), init);
    let pre_ty = m.infer_type(pre.clone())?;
    let s_ty = m.infer_type(s.clone())?;
    let gate = crate::tactic_do::util::with_local_decl_d(m, U.get().clone(), s_ty, |m, u| {
        let eq = calls::mk_eq(m, u.clone(), s.clone())?;
        let ofp = crate::meta::app_builder::exports::mk_app_opt_m(
            m,
            OF_PROP.get().clone(),
            lean_obj::LArray::from_vec(vec![
                lean_types::Option::some(pre_ty.clone()),
                lean_types::Option::none(),
                lean_types::Option::some(eq),
            ]),
        )?;
        let meet = calls::mk_app_m(m, MEET_C.get(), &[ofp, pre.clone()])?;
        calls::mk_lambda_fvars(m, std::slice::from_ref(&u), meet)
    })?;
    let h = mk_point_frame_apply(m, intro_thm, op_as, &gate, init)?;
    calls::mk_app_m(
        m,
        LE_APPLY_OF_POINT_MEET_LE.get(),
        &[s.clone(), pre.clone(), q, h],
    )
}

/// `mkLatticeTerminals names`: the terminal lemmas keyed by the head constant of their
/// conclusion's right-hand side, with that side's argument count.
pub fn mk_lattice_terminals(
    m: &mut MetaM<'_>,
    names: &[Name],
) -> MetaResult<Vec<(Name, (Name, usize))>> {
    use lean_types::ProdApi;
    let mut out: Vec<(Name, (Name, usize))> = Vec::new();
    for n in names {
        let c = calls::mk_const_with_fresh_mvar_levels(m, n.clone())?;
        let ty = m.infer_type(c)?;
        let (_, _, concl) = calls::forall_meta_telescope_reducing(m, ty, None)?;
        let concl = m.instantiate_mvars(concl);
        let r = crate::data::util::recognizers::app4_q(&concl, PARTIAL_ORDER_REL.get());
        let Some(p) = r.get() else {
            return throw_error(
                m,
                m!(
                    "lattice terminal ",
                    n.clone(),
                    " does not conclude a `⊑` relation"
                ),
            );
        };
        let rhs = p.snd().snd().snd().clone();
        let ExprView::Const { decl_name: h, .. } = get_app_fn(&rhs).view() else {
            return throw_error(
                m,
                m!(
                    "lattice terminal ",
                    n.clone(),
                    " has no head constant on its conclusion right-hand side"
                ),
            );
        };
        let h = h.clone();
        let entry = (n.clone(), get_app_args(&rhs).len());
        // `HashMap.insert`: a later terminal for the same head replaces the earlier one.
        if let Some(slot) = out
            .iter_mut()
            .find(|(k, _)| crate::tactic_do::util::name_eq(k, &h))
        {
            slot.1 = entry;
        } else {
            out.push((h, entry));
        }
    }
    Ok(out)
}

/// `saturateLatticeOp rewrites e fuel`: `e` rewritten at the root with the first applicable
/// equation of `rewrites` (unification drives the match, so schematic operands are supported;
/// over-application lifted with `congrFun`) until none applies, with the proof `e = reduced` when a
/// rewrite fired; an error when `fuel` runs out.
pub fn saturate_lattice_op(
    m: &mut MetaM<'_>,
    rewrites: &[Name],
    e: Expr,
    fuel: usize,
) -> MetaResult<(Expr, Option<Expr>)> {
    if fuel == 0 {
        return throw_error(
            m,
            m!(
                "lattice saturation did not terminate; a registered `@[frameproc]` rewrite set is likely non-terminating on",
                crate::data::vocab::message_format::indent_expr_port(e)
            ),
        );
    }
    for n in rewrites {
        let saved = crate::meta::imports::save_state(m)?;
        let lem_const = calls::mk_const_with_fresh_mvar_levels(m, n.clone())?;
        let lem_ty = m.infer_type(lem_const.clone())?;
        let (mvars, _, eq_ty) = calls::forall_meta_telescope_reducing(m, lem_ty, None)?;
        let eq_ty = m.instantiate_mvars(eq_ty);
        if let Some((_, lhs, rhs)) = crate::tactic_do::util::app3_q(&eq_ty, EQ.get()) {
            let k = crate::tactic_do::util::get_app_num_args(&lhs);
            let e_args = get_app_args(&e);
            if k <= e_args.len() {
                let e_prefix = mk_app_n(get_app_fn(&e).clone(), &e_args[..k]);
                let extra = &e_args[k..];
                if m.is_def_eq(lhs, e_prefix)? {
                    // Lift the equation `lhs = rhs` across the over-application `extra` with
                    // iterated `congrFun`.
                    let mut step_proof = mk_app_n(lem_const, &mvars);
                    for a in extra {
                        step_proof =
                            crate::meta::app_builder::mk_congr_fun(m, step_proof, a.clone())?;
                    }
                    let (reduced, rest_q) =
                        saturate_lattice_op(m, rewrites, mk_app_n(rhs, extra), fuel - 1)?;
                    let proof = match rest_q {
                        None => step_proof,
                        Some(rest_proof) => {
                            crate::meta::app_builder::mk_eq_trans(m, step_proof, rest_proof)?
                        }
                    };
                    return Ok((reduced, Some(proof)));
                }
            }
        }
        crate::meta::imports::saved_state_restore(m, saved)?;
    }
    Ok((e, None))
}

/// `mkLatticeOpRule rhs op`: the reusable backward rule decomposing `pre ⊑ op … s⃗` (operands and
/// state arguments schematic): saturate through the rewrites, fire the terminal keyed by the
/// reduced head (state arguments it leaves over-applied framed onto the precondition), or hand
/// back the saturated entailment as the subgoal.
pub fn mk_lattice_op_rule(
    m: &mut MetaM<'_>,
    rhs: &Expr,
    op: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOp,
) -> MetaResult<lean_types::lean::meta::sym::apply::BackwardRule> {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOpApi;
    use lean_types::lean::meta::basic::AbstractMVarsResultApi;
    let builtin = builtin_lattice_ops();
    let mut rewrites: Vec<Name> = op.rewrites().iter().cloned().collect();
    for b in builtin.iter() {
        rewrites.extend(b.rewrites().iter().cloned());
    }
    let mut terminal_names: Vec<Name> = Vec::new();
    for b in builtin.iter() {
        if let Some(t) = b.terminal_q().get() {
            terminal_names.push(t.clone());
        }
    }
    if let Some(t) = op.terminal_q().get() {
        terminal_names.push(t.clone());
    }
    let terminals = mk_lattice_terminals(m, &terminal_names)?;
    let head = get_app_fn(rhs);
    let args = get_app_args(rhs);
    let num_const = op
        .num_const()
        .to_small()
        .unwrap_or(usize::MAX)
        .min(args.len());
    let mut vars = Vec::new();
    for a in &args[num_const..] {
        let ty = m.infer_type(a.clone())?;
        vars.push(crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(m, ty)?);
    }
    let mut new_args: Vec<Expr> = args[..num_const].to_vec();
    new_args.extend(vars);
    let rhs2 = mk_app_n(head.clone(), &new_args);
    let (reduced, eq_proof_q) = saturate_lattice_op(m, &rewrites, rhs2.clone(), 256)?;
    let pre_ty = m.infer_type(rhs2.clone())?;
    let pre = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(m, pre_ty)?;
    let red_head = match get_app_fn(&reduced).view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    };
    let term_proof_q = match terminals
        .iter()
        .find(|(k, _)| crate::tactic_do::util::name_eq(k, &red_head))
    {
        Some((_, (term_lemma, rhs_arg_count))) => {
            let rargs = get_app_args(&reduced);
            let n = (*rhs_arg_count).min(rargs.len());
            let op_as = mk_app_n(get_app_fn(&reduced).clone(), &rargs[..n]);
            Some(mk_point_frame_apply(
                m,
                term_lemma,
                &op_as,
                &pre,
                &rargs[n..],
            )?)
        }
        None => None,
    };
    let prf = match (term_proof_q, eq_proof_q) {
        (None, None) => {
            return throw_error(
                m,
                m!(
                    "frame operator `",
                    op.head().clone(),
                    "` neither reduces nor has a registered terminal; its lattice split rule would be the identity"
                ),
            );
        }
        (Some(term_proof), None) => term_proof,
        (term_proof_q, Some(eq_proof)) => {
            let term_proof = match term_proof_q {
                Some(p) => p,
                None => {
                    let ty = crate::meta::app_builder::mk_app_m(
                        m,
                        PARTIAL_ORDER_REL.get(),
                        &[pre.clone(), reduced.clone()],
                    )?;
                    crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(m, ty)?
                }
            };
            let rel_pre =
                crate::meta::app_builder::mk_app_m(m, PARTIAL_ORDER_REL.get(), &[pre.clone()])?;
            let congr = crate::meta::app_builder::mk_congr_arg(m, rel_pre, eq_proof)?;
            let symm = crate::meta::app_builder::mk_eq_symm(m, congr)?;
            let eq_mp = crate::meta::app_builder::mk_app_m(m, EQ_MP.get(), &[symm])?;
            crate::data::vocab::expr::mk_app(eq_mp, term_proof)
        }
    };
    let res = crate::meta::imports::abstract_mvars(m, prf, true)?;
    crate::sym::apply::mk_backward_rule_from_expr(
        m,
        res.expr().clone(),
        lean_types::List::from_vec(res.param_names().iter().cloned().collect()),
        &lean_types::Option::none(),
    )
}

// The built-in lattice splits (`LatticeOp.lean`): closed terms built once per process (spec 002
// FR16), shared as Lean's closed-term cache shares them.

fn mk_lattice_op(
    head: &str,
    num_const: usize,
    rewrites: &[&str],
    terminal_q: Option<&str>,
) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOp {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        LatticeOp, LatticeOpApi,
    };
    let n = |s: &str| crate::tactic_do::util::make_name(s);
    LatticeOp::mk(
        n(head),
        lean_obj::Nat::small(num_const),
        lean_obj::LArray::from_vec(rewrites.iter().map(|r| n(r)).collect()),
        lean_types::Option::from_option(terminal_q.map(n)),
    )
}

type LOp = lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOp;

static LATTICE_OP_MEET: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.meet",
        2,
        &["Lean.Order.meet_apply"],
        Some("Lean.Order.le_meet"),
    )
});
static LATTICE_OP_HIMP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.himp",
        2,
        &["Lean.Order.himp_apply"],
        Some("Lean.Order.le_himp"),
    )
});
static LATTICE_OP_OF_PROP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.CompleteLattice.ofProp",
        2,
        &["Lean.Order.CompleteLattice.ofProp_apply"],
        Some("Lean.Order.top_le_ofProp"),
    )
});
static LATTICE_OP_TOP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.top",
        2,
        &["Lean.Order.top_apply"],
        Some("Lean.Order.le_top"),
    )
});
static LATTICE_OP_UPPER_ADJOINT: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.PreservesSup.upperAdjoint",
        2,
        &[],
        Some("Lean.Order.PreservesSup.le_upperAdjoint"),
    )
});
/// `LatticeOp.meet`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.meet",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn lattice_op_meet() -> LOp {
    LATTICE_OP_MEET.get().clone()
}
/// `LatticeOp.himp`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.himp",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn lattice_op_himp() -> LOp {
    LATTICE_OP_HIMP.get().clone()
}
/// `LatticeOp.ofProp`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.ofProp",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn lattice_op_of_prop() -> LOp {
    LATTICE_OP_OF_PROP.get().clone()
}
/// `LatticeOp.top`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.top",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn lattice_op_top() -> LOp {
    LATTICE_OP_TOP.get().clone()
}
/// `LatticeOp.upperAdjoint`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.upperAdjoint",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn lattice_op_upper_adjoint() -> LOp {
    LATTICE_OP_UPPER_ADJOINT.get().clone()
}
static BUILTIN_LATTICE_OPS_V: lean_obj::LeanLazy<lean_obj::LArray<LOp>> =
    lean_obj::LeanLazy::new(|| {
        lean_obj::LArray::from_vec(vec![
            lattice_op_meet(),
            lattice_op_himp(),
            lattice_op_of_prop(),
            lattice_op_top(),
            lattice_op_upper_adjoint(),
        ])
    });

/// `builtinLatticeOps`: the built-in connective splits.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.builtinLatticeOps",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp"
)]
pub fn builtin_lattice_ops() -> lean_obj::LArray<LOp> {
    BUILTIN_LATTICE_OPS_V.get().clone()
}

/// `mkLatticeOpTable frameSplits`: the lattice-split table keyed by operator head, the built-in
/// connectives inserted over the registered frame operators' splits.
pub fn mk_lattice_op_table(
    frame_splits: lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp>,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp> {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOpApi;
    use slean_rt::containers::hash_map::HashMapExt;
    let mut t = frame_splits;
    for s in builtin_lattice_ops().iter() {
        t = t.insert(s.head().clone(), s.clone());
    }
    t
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.0.Lean.Elab.Tactic.Do.Internal.VCGen.mkLatticeTerminals",
        boxed
    )]
    pub fn mk_lattice_terminals(
        m: &mut MetaM<'_>,
        names: &lean_obj::LArray<Name>,
    ) -> MetaResult<
        lean_types::lean_std::data::hash_map::basic::HashMap<
            Name,
            lean_types::Prod<Name, lean_obj::Nat>,
        >,
    > {
        use lean_types::ProdApi;
        use slean_rt::containers::hash_map::HashMapExt;
        crate::tactic_do::util::init();
        let names: Vec<Name> = names.iter().cloned().collect();
        let entries = super::mk_lattice_terminals(m, &names)?;
        let mut out = lean_types::lean_std::data::hash_map::basic::HashMap::empty();
        for (h, (n, c)) in entries {
            out = out.insert(h, lean_types::Prod::new(n, lean_obj::Nat::small(c)));
        }
        Ok(out)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.0.Lean.Elab.Tactic.Do.Internal.VCGen.saturateLatticeOp",
        boxed
    )]
    pub fn saturate_lattice_op(
        m: &mut MetaM<'_>,
        rewrites: &lean_obj::LArray<Name>,
        e: Expr,
        fuel: &lean_obj::Nat,
    ) -> MetaResult<lean_types::Prod<Expr, lean_types::Option<Expr>>> {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let rewrites: Vec<Name> = rewrites.iter().cloned().collect();
        let fuel = fuel.to_small().unwrap_or(usize::MAX);
        let (r, p) = super::saturate_lattice_op(m, &rewrites, e, fuel)?;
        Ok(lean_types::Prod::new(r, lean_types::Option::from_option(p)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkLatticeOpRule", boxed)]
    pub fn mk_lattice_op_rule(
        m: &mut MetaM<'_>,
        rhs: Expr,
        op: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::LatticeOp,
    ) -> MetaResult<lean_types::lean::meta::sym::apply::BackwardRule> {
        crate::tactic_do::util::init();
        super::mk_lattice_op_rule(m, &rhs, &op)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkLatticeOpTable")]
    pub fn mk_lattice_op_table(
        frame_splits: lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp>,
    ) -> lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp> {
        super::mk_lattice_op_table(frame_splits)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp.0.Lean.Elab.Tactic.Do.Internal.VCGen.mkPointFrameApply",
        boxed
    )]
    pub fn mk_point_frame_apply(
        m: &mut MetaM<'_>,
        intro_thm: Name,
        op_as: Expr,
        pre: Expr,
        ss: lean_types::List<Expr>,
    ) -> MetaResult<Expr> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::mk_point_frame_apply(m, &intro_thm, &op_as, &pre, &ss)
    }
}
