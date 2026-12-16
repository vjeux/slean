//! `Lean.Elab.Tactic.VCGen.LatticeOp` (`Lean/Elab/Tactic/VCGen/LatticeOp.lean`): the lattice
//! connective splits of `vcgen`.
//!
//! Stays compiled: the `LatticeOp` constants and tables (closed terms), `mkLatticeTerminals`
//! (over a `Std.HashMap`), `saturateLatticeOp` (`Sym.Simp` rewriting) and `mkLatticeOpRule`.

use super::excess_args_frame as eaf;
use crate::name;
use crate::util::{get_app_args, get_app_fn, is_app_of, mk_app_n};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::throw_error;

name! {
    BOT = "Lean.Order.bot",
    TOP = "Lean.Order.top",
    FRAME_OP_PROD = "Lean.Order.FrameOp.prod",
    UPPER_ADJOINT = "Lean.Order.PreservesSup.upperAdjoint",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    EQ_MP = "Eq.mp",
}

/// `projectsRewritableOperand rhs`: whether the `fst`/`snd` rewrites decompose the projected
/// operand.
pub fn projects_rewritable_operand(rhs: &Expr) -> bool {
    let Some(eposts) = get_app_args(rhs).get(2).cloned() else {
        return false;
    };
    match get_app_fn(&eposts).view() {
        ExprView::Const { decl_name, .. } => {
            let n = decl_name;
            if crate::util::name_eq(n, BOT.get())
                || crate::util::name_eq(n, TOP.get())
                || crate::util::name_eq(n, FRAME_OP_PROD.get())
            {
                true
            } else if crate::util::name_eq(n, UPPER_ADJOINT.get()) {
                get_app_args(&eposts)
                    .get(2)
                    .is_some_and(|a| is_app_of(a, FRAME_OP_PROD.get()))
            } else {
                false
            }
        }
        _ => false,
    }
}

/// v4.35's `projectsBotOrTop rhs` (`LatticeOp.lean`): whether a projection application
/// `@Prod.fst/snd eh et epost x₁ … xₙ` projects a `⊥`/`⊤` tuple.
pub fn projects_bot_or_top(rhs: &Expr) -> bool {
    get_app_args(rhs)
        .get(2)
        .is_some_and(|epost| is_app_of(epost, BOT.get()) || is_app_of(epost, TOP.get()))
}

/// `mkExcessArgsFrameApply introThm opAs pre ss`: the terminal `introThm` applied to
/// `frame ⊑ opAs`, turned into a proof of `pre ⊑ opAs s₁ … sₙ`.
pub fn mk_excess_args_frame_apply(
    m: &mut MetaM<'_>,
    intro_thm: &Name,
    op_as: &Expr,
    pre: &Expr,
    ss: &[Expr],
) -> MetaResult<Expr> {
    let info = eaf::new(m, pre, ss)?;
    let intro_rule = calls::mk_const_with_fresh_mvar_levels(m, intro_thm.clone())?;
    let ty = m.infer_type(intro_rule.clone())?;
    let (xs, _, body) = calls::forall_meta_telescope(m, ty)?;
    let target = calls::mk_app_m(
        m,
        PARTIAL_ORDER_REL.get(),
        &[eaf::frame(&info), op_as.clone()],
    )?;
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
    eaf::instantiate(m, &info, op_as, ss, &mk_app_n(intro_rule, &xs))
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
        let (_, _, concl) = calls::forall_meta_telescope(m, ty)?;
        let concl = m.instantiate_mvars(concl);
        let r = slean_data::util::recognizers::app4_q(&concl, PARTIAL_ORDER_REL.get());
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
        if let Some(slot) = out.iter_mut().find(|(k, _)| crate::util::name_eq(k, &h)) {
            slot.1 = entry;
        } else {
            out.push((h, entry));
        }
    }
    Ok(out)
}

/// `saturateLatticeOp rewrites e fuel`: `e` rewritten at the root with the equations `rewrites`
/// (over-application handled by `Sym.Simp` matching) until none applies, with the proof
/// `e = reduced` when a rewrite fired; an error when `fuel` runs out.
pub fn saturate_lattice_op(
    s: &mut lean_types::monad::SymM<'_>,
    rewrites: &[Name],
    e: Expr,
    fuel: usize,
) -> MetaResult<(Expr, Option<Expr>)> {
    use lean_obj::Value;
    use lean_types::lean::meta::discr_tree::types::{DiscrTree, DiscrTreeApi};
    use lean_types::lean::meta::sym::simp::simp_m::{
        Methods, MethodsApi, Result as SResult, ResultView,
    };
    use lean_types::lean::meta::sym::simp::theorems::{Theorems, TheoremsApi};
    let empty_tree = || -> DiscrTree<lean_types::lean::meta::sym::simp::theorems::Theorem> {
        use lean_containers::phash_map::PersistentHashMapExt;
        // The empty map's layout does not depend on its key type.
        let root: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            Name,
            lean_obj::Obj,
        > = lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
        DiscrTree::mk(Value::from_obj(root.into_obj()))
    };
    let mut thms = slean_version::if_else_ge_4_36!({
        Theorems::mk(empty_tree(), empty_tree())
    } else {
        Theorems::mk(empty_tree())
    });
    for n in rewrites {
        let thm = slean_sym::simp::theorems::mk_theorem_from_decl(super::handles::meta_s(s), n)?;
        thms = slean_sym::simp::theorems::theorems_insert(thms, thm);
    }
    let e0 = slean_sym::sym_m::share_common(s, e)?;
    // `Simp.Theorems.rewrite thms` (discharger `dischargeNone`) as the step simproc.
    let thms2 = thms.clone();
    let step = move |cur: Expr| {
        let thms3 = thms2.clone();
        lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::SimpFamily>(
            0,
            move |d, _| {
                let discharge = lean_obj::closure::Closure::from_monadic_fn::<
                    lean_types::monad::SimpFamily,
                >(1, |d, args| {
                    slean_sym::simp::discharger::discharge_none(
                        d,
                        &<Expr as Value>::from_obj(args[0].clone()),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                });
                slean_sym::simp::rewrite::entry_theorems_rewrite(
                    d,
                    &thms3,
                    discharge.into_obj(),
                    cur.clone(),
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            },
        )
    };
    // The `{}` methods: `pre`/`post` return `.rfl`.
    let rfl = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::SimpFamily>(
        1,
        |_d, _args| Ok(SResult::rfl(false, false).into_obj()),
    );
    let methods = Methods::mk(rfl.clone().into_obj(), rfl.into_obj());
    let config =
        slean_sym::lean_globals::lean::meta::sym::simp::simp_m::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone();
    let mut cur = e0.clone();
    let mut proof_q: Option<Expr> = None;
    let mut fuel = fuel;
    loop {
        if fuel == 0 {
            return throw_error(
                super::handles::meta_s(s),
                m!(
                    "lattice saturation did not terminate; the rewrite set is likely non-terminating on",
                    slean_data::vocab::message_format::indent_expr_port(cur)
                ),
            );
        }
        fuel -= 1;
        let r = slean_sym::simp::simp_m::entry_simp_m_run_prime(
            s,
            step(cur.clone()).into_obj(),
            methods.clone(),
            config.clone(),
        )
        .map(SResult::from_obj)?;
        match r.view() {
            ResultView::Step { e_prime, proof, .. } => {
                let (next, h) = (e_prime.clone(), proof.clone());
                let proof = match &proof_q {
                    None => h,
                    Some(p) => slean_sym::simp::result::mk_eq_trans(
                        s,
                        e0.clone(),
                        cur.clone(),
                        p.clone(),
                        next.clone(),
                        h,
                    )?,
                };
                cur = next;
                proof_q = Some(proof);
            }
            _ => return Ok((cur, proof_q)),
        }
    }
}

/// `mkLatticeOpRule rhs op`: the reusable backward rule decomposing `pre ⊑ op … s⃗` (operands and
/// state arguments schematic): saturate through the rewrites, fire the terminal keyed by the
/// reduced head (state arguments it leaves over-applied framed onto the precondition), or hand
/// back the saturated entailment as the subgoal.
pub fn mk_lattice_op_rule(
    s: &mut lean_types::monad::SymM<'_>,
    rhs: &Expr,
    op: &lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOp,
) -> MetaResult<lean_types::lean::meta::sym::apply::BackwardRule> {
    use lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOpApi;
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
    let terminals = mk_lattice_terminals(super::handles::meta_s(s), &terminal_names)?;
    let head = get_app_fn(rhs);
    let args = get_app_args(rhs);
    let num_const = op
        .num_const()
        .to_small()
        .unwrap_or(usize::MAX)
        .min(args.len());
    let mut vars = Vec::new();
    for a in &args[num_const..] {
        let m = super::handles::meta_s(s);
        let ty = m.infer_type(a.clone())?;
        vars.push(crate::do_::proof_mode::basic::mk_fresh_expr_mvar(m, ty)?);
    }
    let mut new_args: Vec<Expr> = args[..num_const].to_vec();
    new_args.extend(vars);
    let rhs2 = mk_app_n(head.clone(), &new_args);
    let (reduced, eq_proof_q) = saturate_lattice_op(s, &rewrites, rhs2.clone(), 256)?;
    let m = super::handles::meta_s(s);
    let pre_ty = m.infer_type(rhs2.clone())?;
    let pre = crate::do_::proof_mode::basic::mk_fresh_expr_mvar(m, pre_ty)?;
    let red_head = match get_app_fn(&reduced).view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    };
    let term_proof_q = match terminals
        .iter()
        .find(|(k, _)| crate::util::name_eq(k, &red_head))
    {
        Some((_, (term_lemma, rhs_arg_count))) => {
            let rargs = get_app_args(&reduced);
            let n = (*rhs_arg_count).min(rargs.len());
            let op_as = mk_app_n(get_app_fn(&reduced).clone(), &rargs[..n]);
            Some(mk_excess_args_frame_apply(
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
                    "lattice operator `",
                    op.head().clone(),
                    "` neither reduces nor has a registered terminal; its split rule would be the identity"
                ),
            );
        }
        (Some(term_proof), None) => term_proof,
        (term_proof_q, Some(eq_proof)) => {
            let term_proof = match term_proof_q {
                Some(p) => p,
                None => {
                    let ty = slean_meta::app_builder::mk_app_m(
                        m,
                        PARTIAL_ORDER_REL.get(),
                        &[pre.clone(), reduced.clone()],
                    )?;
                    crate::do_::proof_mode::basic::mk_fresh_expr_mvar(m, ty)?
                }
            };
            let rel_pre =
                slean_meta::app_builder::mk_app_m(m, PARTIAL_ORDER_REL.get(), &[pre.clone()])?;
            let congr = slean_meta::app_builder::mk_congr_arg(m, rel_pre, eq_proof)?;
            let symm = slean_meta::app_builder::mk_eq_symm(m, congr)?;
            let eq_mp = slean_meta::app_builder::mk_app_m(m, EQ_MP.get(), &[symm])?;
            slean_data::vocab::expr::mk_app(eq_mp, term_proof)
        }
    };
    let res = slean_meta::imports::abstract_mvars(m, prf, true)?;
    slean_sym::apply::mk_backward_rule_from_expr(
        m,
        res.expr().clone(),
        lean_types::List::from_vec(res.param_names().iter().cloned().collect()),
        &lean_types::Option::none(),
    )
}

// The built-in lattice splits (`LatticeOp.lean`): closed terms built once per process (spec 002
// FR16), shared as Lean's closed-term cache shares them.

lean_obj::import! {
    /// `fun _ => true`, the default `LatticeOp.applies?` (its lambda is ported below, so the
    /// closure is over the Rust function: an instance's closures are compactable, PORTING.md).
    pap fn applies_always_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_LatticeOp_meet___lam__0___boxed" / 1;
}
// spec 036 FR4: v4.36 added `LatticeOp.and`, `.exists` and `.iSup` and replaced v4.35's
// `projectsBotOrTop` by `projectsRewritableOperand`: each version's own `applies?` entries.
slean_version::if_else_ge_4_36!({
lean_obj::import! {
    /// `LatticeOp.exists`'s `applies?`.
    pap fn exists_applies_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_LatticeOp_exists___lam__0___boxed" / 1;
    /// `LatticeOp.iSup`'s `applies?`.
    pap fn i_sup_applies_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_LatticeOp_iSup___lam__0___boxed" / 1;
    /// `projectsRewritableOperand`, `LatticeOp.fst`'s and `LatticeOp.snd`'s `applies?`.
    pap fn projects_rewritable_operand_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_LatticeOp_0__Lean_Elab_Tactic_VCGen_projectsRewritableOperand___boxed" / 1;
}
} else {
lean_obj::import! {
    /// v4.35's `projectsBotOrTop`, `LatticeOp.fst`'s and `LatticeOp.snd`'s `applies?`.
    pap fn projects_bot_or_top_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_LatticeOp_0__Lean_Elab_Tactic_VCGen_projectsBotOrTop___boxed" / 1;
}
});

/// `fun _ => true`, the default `LatticeOp.applies?`.
static APPLIES_ALWAYS: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(applies_always_pap()));

fn mk_lattice_op(
    head: &str,
    num_const: usize,
    rewrites: &[&str],
    terminal_q: Option<&str>,
    applies_q: lean_obj::Obj,
) -> lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOp {
    use lean_types::lean::elab::tactic::vc_gen::lattice_op::{LatticeOp, LatticeOpApi};
    let n = |s: &str| crate::util::make_name(s);
    LatticeOp::mk(
        n(head),
        lean_obj::Nat::small(num_const),
        lean_obj::LArray::from_vec(rewrites.iter().map(|r| n(r)).collect()),
        lean_types::Option::from_option(terminal_q.map(n)),
        applies_q,
    )
}

/// `LatticeOp.exists`'s `applies?`: an existential over a proposition (`Exists.{0}`).
fn exists_applies(rhs: &Expr) -> bool {
    match crate::util::get_app_fn(rhs).view() {
        ExprView::Const { us, .. } => {
            let us: Vec<_> = us.iter().collect();
            us.len() == 1 && matches!(us[0].view(), lean_types::lean::level::LevelView::Zero)
        }
        _ => false,
    }
}

/// `LatticeOp.iSup`'s `applies?`: a supremum indexed by a proposition (`iSup.{_, 0}`).
fn i_sup_applies(rhs: &Expr) -> bool {
    match crate::util::get_app_fn(rhs).view() {
        ExprView::Const { us, .. } => {
            let us: Vec<_> = us.iter().collect();
            us.len() == 2 && matches!(us[1].view(), lean_types::lean::level::LevelView::Zero)
        }
        _ => false,
    }
}

type LOp = lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOp;

static LATTICE_OP_MEET: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.meet",
        2,
        &["Lean.Order.meet_apply"],
        Some("Lean.Order.le_meet"),
        APPLIES_ALWAYS.get().clone(),
    )
});
static LATTICE_OP_HIMP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.himp",
        2,
        &["Lean.Order.himp_apply"],
        Some(slean_version::if_else_ge_4_36!({ "Lean.Order.le_himp_of_meet_le_left" } else { "Lean.Order.le_himp" })),
        APPLIES_ALWAYS.get().clone(),
    )
});
static LATTICE_OP_OF_PROP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.CompleteLattice.ofProp",
        2,
        &["Lean.Order.CompleteLattice.ofProp_apply"],
        Some(slean_version::if_else_ge_4_36!({ "Lean.Order.CompleteLattice.top_le_ofProp" } else { "Lean.Order.top_le_ofProp" })),
        APPLIES_ALWAYS.get().clone(),
    )
});
static LATTICE_OP_TOP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.top",
        2,
        &["Lean.Order.top_apply"],
        Some("Lean.Order.le_top"),
        APPLIES_ALWAYS.get().clone(),
    )
});
static LATTICE_OP_AND: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "And",
        0,
        &[],
        Some("Lean.Order.le_and"),
        APPLIES_ALWAYS.get().clone(),
    )
});
slean_version::if_ge_4_36! {
static LATTICE_OP_EXISTS: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Exists",
        1,
        &[],
        Some("Lean.Order.le_exists_prop"),
        lean_obj::Value::into_obj(exists_applies_pap()),
    )
});
}
static LATTICE_OP_UPPER_ADJOINT: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.PreservesSup.upperAdjoint",
        2,
        slean_version::if_else_ge_4_36!({
            &[
                "Lean.Order.FrameOp.upperAdjoint_pointwise_apply",
                "Lean.Order.FrameOp.upperAdjoint_ignore",
            ]
        } else {
            &[]
        }),
        Some("Lean.Order.PreservesSup.le_upperAdjoint"),
        APPLIES_ALWAYS.get().clone(),
    )
});
static LATTICE_OP_I_INF: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.iInf",
        3,
        &["Lean.Order.iInf_apply"],
        Some("Lean.Order.le_iInf"),
        APPLIES_ALWAYS.get().clone(),
    )
});
slean_version::if_ge_4_36! {
static LATTICE_OP_I_SUP: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Lean.Order.iSup",
        3,
        &["Lean.Order.iSup_apply"],
        Some("Lean.Order.le_iSup_prop"),
        lean_obj::Value::into_obj(i_sup_applies_pap()),
    )
});
}
/// `LatticeOp.fst`'s and `LatticeOp.snd`'s `applies?`: v4.36's `projectsRewritableOperand`,
/// v4.35's `projectsBotOrTop`.
static PROJECTS_REWRITABLE_OPERAND: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| {
        slean_version::if_else_ge_4_36!({
            lean_obj::Value::into_obj(projects_rewritable_operand_pap())
        } else {
            lean_obj::Value::into_obj(projects_bot_or_top_pap())
        })
    });
static LATTICE_OP_FST: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Prod.fst",
        3,
        slean_version::if_else_ge_4_36!({
            &[
                "Lean.Order.Prod.fst_bot",
                "Lean.Order.Prod.fst_top",
                "Lean.Order.bot_apply",
                "Lean.Order.top_apply",
                "Lean.Order.FrameOp.prod_fst",
                "Lean.Order.FrameOp.pointwise_apply",
                "Lean.Order.FrameOp.ignore_apply",
                "Lean.Order.FrameOp.upperAdjoint_prod_fst",
            ]
        } else {
            &[
                "Lean.Order.Prod.fst_bot",
                "Lean.Order.Prod.fst_top",
                "Lean.Order.bot_apply",
                "Lean.Order.top_apply",
            ]
        }),
        None,
        PROJECTS_REWRITABLE_OPERAND.get().clone(),
    )
});
static LATTICE_OP_SND: lean_obj::LeanLazy<LOp> = lean_obj::LeanLazy::new(|| {
    mk_lattice_op(
        "Prod.snd",
        3,
        slean_version::if_else_ge_4_36!({
            &[
                "Lean.Order.Prod.snd_bot",
                "Lean.Order.Prod.snd_top",
                "Lean.Order.bot_apply",
                "Lean.Order.top_apply",
                "Lean.Order.FrameOp.prod_snd",
                "Lean.Order.FrameOp.pointwise_apply",
                "Lean.Order.FrameOp.ignore_apply",
                "Lean.Order.FrameOp.upperAdjoint_prod_snd",
            ]
        } else {
            &[
                "Lean.Order.Prod.snd_bot",
                "Lean.Order.Prod.snd_top",
                "Lean.Order.bot_apply",
                "Lean.Order.top_apply",
            ]
        }),
        None,
        PROJECTS_REWRITABLE_OPERAND.get().clone(),
    )
});

/// `LatticeOp.meet`.
pub fn lattice_op_meet() -> LOp {
    LATTICE_OP_MEET.get().clone()
}
/// `LatticeOp.himp`.
pub fn lattice_op_himp() -> LOp {
    LATTICE_OP_HIMP.get().clone()
}
/// `LatticeOp.ofProp`.
pub fn lattice_op_of_prop() -> LOp {
    LATTICE_OP_OF_PROP.get().clone()
}
/// `LatticeOp.top`.
pub fn lattice_op_top() -> LOp {
    LATTICE_OP_TOP.get().clone()
}
/// `LatticeOp.and`.
pub fn lattice_op_and() -> LOp {
    LATTICE_OP_AND.get().clone()
}
/// `LatticeOp.exists`.
slean_version::if_ge_4_36! {
pub fn lattice_op_exists() -> LOp {
    LATTICE_OP_EXISTS.get().clone()
}
}
/// `LatticeOp.upperAdjoint`.
pub fn lattice_op_upper_adjoint() -> LOp {
    LATTICE_OP_UPPER_ADJOINT.get().clone()
}
/// `LatticeOp.iInf`.
pub fn lattice_op_i_inf() -> LOp {
    LATTICE_OP_I_INF.get().clone()
}
/// `LatticeOp.iSup`.
slean_version::if_ge_4_36! {
pub fn lattice_op_i_sup() -> LOp {
    LATTICE_OP_I_SUP.get().clone()
}
}
/// `LatticeOp.fst`.
pub fn lattice_op_fst() -> LOp {
    LATTICE_OP_FST.get().clone()
}
/// `LatticeOp.snd`.
pub fn lattice_op_snd() -> LOp {
    LATTICE_OP_SND.get().clone()
}

static BUILTIN_LATTICE_OPS_V: lean_obj::LeanLazy<lean_obj::LArray<LOp>> =
    lean_obj::LeanLazy::new(|| {
        // v4.35's `#[.meet, .himp, .ofProp, .top, .upperAdjoint, .iInf, .fst, .snd]`: v4.36 added
        // `.and`, `.exists` and `.iSup`.
        slean_version::if_else_ge_4_36!({
            lean_obj::LArray::from_vec(vec![
                lattice_op_meet(),
                lattice_op_himp(),
                lattice_op_of_prop(),
                lattice_op_top(),
                lattice_op_and(),
                lattice_op_exists(),
                lattice_op_upper_adjoint(),
                lattice_op_i_inf(),
                lattice_op_i_sup(),
                lattice_op_fst(),
                lattice_op_snd(),
            ])
        } else {
            lean_obj::LArray::from_vec(vec![
                lattice_op_meet(),
                lattice_op_himp(),
                lattice_op_of_prop(),
                lattice_op_top(),
                lattice_op_upper_adjoint(),
                lattice_op_i_inf(),
                lattice_op_fst(),
                lattice_op_snd(),
            ])
        })
    });

/// `builtinLatticeOps`: the built-in connective splits.
pub fn builtin_lattice_ops() -> lean_obj::LArray<LOp> {
    BUILTIN_LATTICE_OPS_V.get().clone()
}

static LATTICE_OPS_V: lean_obj::LeanLazy<
    lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp>,
> = lean_obj::LeanLazy::new(|| {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOpApi;
    let mut t = lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    for s in builtin_lattice_ops().iter() {
        t = t.insert(s.head().clone(), s.clone());
    }
    t
});

/// `latticeOps`: the built-in splits keyed by operator head.
pub fn lattice_ops() -> lean_types::lean_std::data::hash_map::basic::HashMap<Name, LOp> {
    LATTICE_OPS_V.get().clone()
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    /// `LatticeOp.meet._lam_0`: `fun _ => true`.
    pub fn applies_always(_rhs: &lean_obj::Obj) -> u8 {
        1
    }

    /// `LatticeOp.exists._lam_0`.
    pub fn exists_applies(rhs: &lean_obj::Obj) -> u8 {
        u8::from(super::exists_applies(&<Expr as lean_obj::Value>::from_obj(
            rhs.clone(),
        )))
    }

    /// `LatticeOp.iSup._lam_0`.
    pub fn i_sup_applies(rhs: &lean_obj::Obj) -> u8 {
        u8::from(super::i_sup_applies(&<Expr as lean_obj::Value>::from_obj(
            rhs.clone(),
        )))
    }

    pub fn mk_lattice_terminals(
        m: &mut MetaM<'_>,
        names: &lean_obj::LArray<Name>,
    ) -> MetaResult<
        lean_types::lean_std::data::hash_map::basic::HashMap<
            Name,
            lean_types::Prod<Name, lean_obj::Nat>,
        >,
    > {
        use lean_containers::hash_map::HashMapExt;
        use lean_types::ProdApi;
        crate::util::init();
        let names: Vec<Name> = names.iter().cloned().collect();
        let entries = super::mk_lattice_terminals(m, &names)?;
        let mut out = lean_types::lean_std::data::hash_map::basic::HashMap::empty();
        for (h, (n, c)) in entries {
            out = out.insert(h, lean_types::Prod::new(n, lean_obj::Nat::small(c)));
        }
        Ok(out)
    }

    pub fn saturate_lattice_op(
        s: &mut lean_types::monad::SymM<'_>,
        rewrites: &lean_obj::LArray<Name>,
        e: Expr,
        fuel: lean_obj::Nat,
    ) -> MetaResult<lean_types::Prod<Expr, lean_types::Option<Expr>>> {
        use lean_types::ProdApi;
        crate::util::init();
        let rewrites: Vec<Name> = rewrites.iter().cloned().collect();
        let fuel = fuel.to_small().unwrap_or(usize::MAX);
        let (r, p) = super::saturate_lattice_op(s, &rewrites, e, fuel)?;
        Ok(lean_types::Prod::new(r, lean_types::Option::from_option(p)))
    }

    pub fn mk_lattice_op_rule(
        s: &mut lean_types::monad::SymM<'_>,
        rhs: Expr,
        op: lean_types::lean::elab::tactic::vc_gen::lattice_op::LatticeOp,
    ) -> MetaResult<lean_types::lean::meta::sym::apply::BackwardRule> {
        crate::util::init();
        super::mk_lattice_op_rule(s, &rhs, &op)
    }

    pub fn projects_rewritable_operand(rhs: Expr) -> bool {
        super::projects_rewritable_operand(&rhs)
    }

    pub fn projects_bot_or_top(rhs: Expr) -> bool {
        super::projects_bot_or_top(&rhs)
    }

    pub fn mk_excess_args_frame_apply(
        m: &mut MetaM<'_>,
        intro_thm: Name,
        op_as: Expr,
        pre: Expr,
        ss: lean_types::List<Expr>,
    ) -> MetaResult<Expr> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::mk_excess_args_frame_apply(m, &intro_thm, &op_as, &pre, &ss)
    }
}
