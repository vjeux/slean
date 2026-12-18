//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Internalize.lean`, in part: the
//! internalization of terms into the E-graph (`internalizeImpl`, Lean's `lean_grind_internalize`,
//! with its argument walk and the function-congruence traversal), the application index
//! (`updateIndicesFound`, `updateAppMap`), case-split candidates (`checkAndAddSplitCandidate`,
//! the extensionality candidates of `addSplitCandidatesForExt`), cast congruences, eta, literals,
//! and the constants' theorem activation walk (`activateTheoremsForConstsIn`). `addCongrTable` and
//! `isMorallyIff` are in `core.rs`. Theorem activation itself (`activateTheorems`,
//! `activateTheorem`, `preprocessTheorem`, `internalizePattern`), `addMatchEqns`,
//! `internalizeMatchCond`, `propagateEtaStruct` and `useFunCongrAtDecl` stay Lean's.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::core::add_congr_table_port as add_congr_table;
use crate::grind::goal_types::{
    already_internalized, mk_enode, mk_enode_core, push_eq, push_eq_true, push_heq,
    push_propagate_up, register_parent,
};
use crate::grind::grind_m::is_split;
use crate::grind::handles::{
    Res, config, core, grind, grind_ctx, is_tracing_enabled, meta, report_issue, sym, throw_error,
    trace_goal, with_inc_rec_depth,
};
use crate::grind::meta_calls::mk_eq_refl;
use crate::grind::meta_calls::{get_level, is_prop, type_former_type_level};
use crate::grind::meta_calls::{infer_type, is_def_eq_d, whnf};
use crate::grind::split_info::{add_lookahead_candidate, add_split_candidate};
use crate::grind::types_solvers::solvers_internalize;
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::{HeadIndex, HeadIndexApi};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::types::{SplitArg, SplitInfo, SplitInfoApi};
use lean_types::lean::meta::whnf::ReduceMatcherResultView;
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::Key;
use slean_rt::containers::key::KeyOps;

name! {
    CLS_INTERNALIZE = "grind.internalize",
    CLS_DEBUG_INTERNALIZE = "grind.debug.internalize",
    CLS_DEBUG_APP_MAP = "grind.debug.appMap",
    CLS_DEBUG_EXT = "grind.debug.ext",
    CLS_EXT_CANDIDATE = "grind.ext.candidate",
    EQ = "Eq",
    HEQ = "HEq",
    TRUE = "True",
    FALSE = "False",
    DITE = "dite",
    ITE = "ite",
    EXISTS = "Exists",
    SUBTYPE = "Subtype",
    CAST = "cast",
    CAST_HEQ = "cast_heq",
    EQ_REC = "Eq.rec",
    EQ_NDREC = "Eq.ndrec",
    EQ_REC_ON = "Eq.recOn",
    GRIND_EQ_REC_HEQ = "Lean.Grind.eqRec_heq",
    GRIND_EQ_NDREC_HEQ = "Lean.Grind.eqNDRec_heq",
    GRIND_EQ_REC_ON_HEQ = "Lean.Grind.eqRecOn_heq",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    BIT_VEC = "BitVec",
    FIN = "Fin",
    MATCH_COND = "Lean.Grind.MatchCond",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    EQ_TRUE = "eq_true",
}

/// `HeadIndex` keys, hashed and compared by Lean's compiled instances.
pub(crate) struct HeadIndexOps;

impl KeyOps for HeadIndexOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::core::head_index::hash(HeadIndex::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        ::lean_types::lean::head_index::lean_inst_beq_head_index_beq::<crate::data::derive_rt::Rt>(
            HeadIndex::cast_ref(a),
            HeadIndex::cast_ref(b),
        )
    }
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k == arity && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `updateIndicesFound k`.
#[lean_obj::lean_export("Lean.Meta.Grind.updateIndicesFound", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn update_indices_found(g: &mut GoalM<'_>, k: HeadIndex) -> Res<()> {
    let h = HeadIndexOps.hash(k.obj());
    let found = g.with_state(|goal| {
        slean_rt::containers::phash_map::raw::find_entry_aux(
            &HeadIndexOps,
            goal.to_goal_state().indices_found(),
            h,
            k.obj(),
        )
        .is_some()
    });
    if found {
        return Ok(());
    }
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
        gsm.modify_field(
            crate::grind::goal_types::gs_field::INDICES_FOUND,
            <GoalState as GoalStateApi>::indices_found,
            |set| {
                slean_rt::containers::phash_map::raw::insert_aux(
                    &HeadIndexOps,
                    set,
                    h,
                    1,
                    k.into_obj(),
                    Obj::boxed(0),
                )
            },
        )
    });
    Ok(())
}

/// `updateAppMap e` (private): `e` recorded under its head index.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.updateAppMap",
    boxed
)]
pub fn update_app_map(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let key = crate::core::head_index::to_head_index(e.clone());
    update_indices_found(g, key.clone())?;
    if is_tracing_enabled(g, CLS_DEBUG_APP_MAP.get()) {
        let r = slean_init::core_data::init::data::repr::repr(
            ::lean_obj::retype(
                crate::lean_globals::lean::head_index::INST_REPR_HEAD_INDEX
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(key.clone()),
        );
        let e2 = e.clone();
        trace_goal(g, CLS_DEBUG_APP_MAP.get(), |_| {
            Ok(m!(
                e2.clone(),
                " => ",
                crate::core::rt::message::of_format(r.clone())
            ))
        })?;
    }
    let h = HeadIndexOps.hash(key.obj());
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
        gsm.modify_field(
            crate::grind::goal_types::gs_field::APP_MAP,
            <GoalState as GoalStateApi>::app_map,
            |map| {
                let es = slean_rt::containers::phash_map::raw::find_entry_aux(
                    &HeadIndexOps,
                    &map,
                    h,
                    key.obj(),
                )
                .map(|(_, v)| List::<Expr>::cast_ref(v).clone());
                let v = match es {
                    Some(es) => List::cons(e, es),
                    None => List::cons(e, List::nil()),
                };
                slean_rt::containers::phash_map::raw::insert_aux(
                    &HeadIndexOps,
                    map,
                    h,
                    1,
                    key.clone().into_obj(),
                    v.into_obj(),
                )
            },
        )
    });
    crate::grind::types_misc2::entry_save_app_of(grind(g), key)?;
    Ok(())
}

/// `addDefaultSplitCandidate e` (private): a default split with the context's split source.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.addDefaultSplitCandidate",
    boxed
)]
pub fn add_default_split_candidate(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let source = grind_ctx(g).split_source().clone();
    add_split_candidate(g, <SplitInfo as SplitInfoApi>::default(e, source))
}

/// `checkAndAddSplitCandidate e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.checkAndAddSplitCandidate",
    boxed
)]
pub fn check_and_add_split_candidate(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    match e.view() {
        ExprView::App { .. } => {
            let cfg = config(g);
            if cfg.split_ite()
                && (crate::grind::util::is_ite(&e) || crate::grind::util::is_dite(&e))
            {
                return add_default_split_candidate(g, e);
            }
            if crate::grind::core::is_morally_iff(&e) {
                return add_default_split_candidate(g, e);
            }
            if cfg.split_match() {
                let env = crate::core::rt::core_m::CoreOps::env(core(g));
                if crate::meta_match::match_::matcher_info::exports::is_matcher_app_core(env, &e) {
                    let r = crate::meta::whnf::exports::reduce_matcher_q(meta(g), &e)?;
                    if matches!(r.view(), ReduceMatcherResultView::Reduced { .. }) {
                        return Ok(());
                    }
                    return add_default_split_candidate(g, e);
                }
            }
            let ExprView::Const { decl_name, .. } = app_fn(&e).view() else {
                return Ok(());
            };
            let decl_name = decl_name.clone();
            if [EQ.get(), HEQ.get(), TRUE.get(), FALSE.get()].contains(&&decl_name) {
                return Ok(());
            }
            if !crate::meta::basic_misc::exports::is_inductive_predicate(
                meta(g),
                decl_name.clone(),
            )? {
                return Ok(());
            }
            if is_split(grind(g), &decl_name)? || cfg.split_ind_pred() {
                add_default_split_candidate(g, e)?;
            }
            Ok(())
        }
        ExprView::Fvar { .. } => {
            let ty = infer_type(meta(g), e.clone())?;
            let ty = whnf(meta(g), ty)?;
            let ExprView::Const { decl_name, .. } = app_fn(&ty).view() else {
                return Ok(());
            };
            let decl_name = decl_name.clone();
            if is_split(grind(g), &decl_name)? {
                add_default_split_candidate(g, e)?;
            }
            Ok(())
        }
        ExprView::ForallE { binder_type: d, .. } => {
            let d = d.clone();
            let source = grind_ctx(g).split_source().clone();
            let cfg = config(g);
            if cfg.split_imp() {
                if is_prop(meta(g), d)? {
                    add_split_candidate(g, <SplitInfo as SplitInfoApi>::imp(e, source))?;
                }
            } else if crate::grind::arith::is_relevant::is_relevant_pred(g, d.clone())? {
                if cfg.lookahead() {
                    add_lookahead_candidate(
                        g,
                        <SplitInfo as SplitInfoApi>::imp(e.clone(), source.clone()),
                    )?;
                }
                add_split_candidate(g, <SplitInfo as SplitInfoApi>::imp(e, source))?;
            } else if let ExprView::ForallE { body, .. } = d.view()
                && body.loose_bvar_range() > 0
                && is_prop(meta(g), d.clone())?
            {
                add_split_candidate(g, <SplitInfo as SplitInfoApi>::imp(e, source))?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn const_levels(f: &Expr) -> List<Level> {
    match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

/// `pushCastHEqs e` (private): `cast`/`Eq.rec`-like terms heterogeneously equal to their value.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.pushCastHEqs", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn push_cast_heqs(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (h, a) = spine(&e);
    if let Some([alpha, beta, hh, x]) = app_of(&h, &a, CAST.get(), 4) {
        let pf = mk_app_n(
            Expr::r#const(CAST_HEQ.get().clone(), const_levels(&h)),
            &[alpha.clone(), beta.clone(), hh.clone(), x.clone()],
        );
        let x = x.clone();
        return push_heq(g, e, x, pf);
    }
    if let Some([alpha, x, motive, v, b, hh]) = app_of(&h, &a, EQ_REC.get(), 6) {
        let pf = mk_app_n(
            Expr::r#const(GRIND_EQ_REC_HEQ.get().clone(), const_levels(&h)),
            &[
                alpha.clone(),
                x.clone(),
                motive.clone(),
                v.clone(),
                b.clone(),
                hh.clone(),
            ],
        );
        let v = v.clone();
        return push_heq(g, e, v, pf);
    }
    if let Some([alpha, x, motive, v, b, hh]) = app_of(&h, &a, EQ_NDREC.get(), 6) {
        let pf = mk_app_n(
            Expr::r#const(GRIND_EQ_NDREC_HEQ.get().clone(), const_levels(&h)),
            &[
                alpha.clone(),
                x.clone(),
                motive.clone(),
                v.clone(),
                b.clone(),
                hh.clone(),
            ],
        );
        let v = v.clone();
        return push_heq(g, e, v, pf);
    }
    if let Some([alpha, x, motive, b, hh, v]) = app_of(&h, &a, EQ_REC_ON.get(), 6) {
        let pf = mk_app_n(
            Expr::r#const(GRIND_EQ_REC_ON_HEQ.get().clone(), const_levels(&h)),
            &[
                alpha.clone(),
                x.clone(),
                motive.clone(),
                b.clone(),
                hh.clone(),
                v.clone(),
            ],
        );
        let v = v.clone();
        return push_heq(g, e, v, pf);
    }
    Ok(())
}

/// `mkENode' e generation funCC` (private): an uninterpreted, non-constructor node.
pub fn mk_enode_prime(g: &mut GoalM<'_>, e: Expr, generation: &Nat, fun_cc: bool) -> Res<()> {
    mk_enode_core(g, e, false, false, generation.clone(), fun_cc)
}

/// `tryEta e generation` (private): `e` equated with its eta-reduced form.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.tryEta",
    boxed
)]
pub fn try_eta(g: &mut GoalM<'_>, e: Expr, generation: Nat) -> Res<()> {
    let e2 = crate::data::vocab::expr3::eta(e.clone());
    if lean_glue::instances::lean_expr_eqv(e.obj(), e2.obj()) {
        return Ok(());
    }
    let e2 = crate::sym::sym_m::share_common(sym(g), e2)?;
    crate::grind::internalize::internalize_impl(g, e2.clone(), generation, LOption::none())?;
    let pf = mk_eq_refl(meta(g), e.clone())?;
    push_eq(g, e, e2, pf)
}

/// `useFunCongrAtFn f` (private, in `GrindM`).
pub fn use_fun_congr_at_fn_grind(m: &mut GrindM<'_>, f: &Expr) -> Res<bool> {
    if !m.inner().ctx().config().fun_cc() {
        return Ok(false);
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(true);
    };
    let n = decl_name.clone();
    use_fun_congr_at_decl(m, n)
}

/// `useFunCongrAtFn f` from `GoalM`.
pub fn use_fun_congr_at_fn(g: &mut GoalM<'_>, f: &Expr) -> Res<bool> {
    use_fun_congr_at_fn_grind(grind(g), f)
}

/// `isNonParametricLitValue e` (private): a `Nat`, `Int`, `String`, `Char` or fixed-width
/// unsigned literal.
pub fn is_non_parametric_lit_value(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    if crate::meta::lit_values::exports::get_nat_value_q(m, e)?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_int_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_string_value_q_e(e.clone())
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_char_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_uint8_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_uint16_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_uint32_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_uint64_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    Ok(false)
}

/// `isOfNatFinBitVecLiteral e` (private): an `OfNat.ofNat` literal of `BitVec n` or `Fin n`.
pub fn is_of_nat_fin_bit_vec_literal(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let (h, a) = spine(e);
    let Some([alpha, _, _]) = app_of(&h, &a, OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    let (ah, aa) = spine(alpha);
    if app_of(&ah, &aa, BIT_VEC.get(), 1).is_some() {
        return Ok(
            crate::meta::lit_values::exports::get_bit_vec_value_q_e(m, e.clone())?
                .get()
                .is_some(),
        );
    }
    if app_of(&ah, &aa, FIN.get(), 1).is_some() {
        return Ok(
            crate::meta::lit_values::exports::get_fin_value_q_e(m, e.clone())?
                .get()
                .is_some(),
        );
    }
    Ok(false)
}

/// `activateTheoremsForConstsIn e generation` (private): the theorems of every constant in `e`
/// (`Expr.forEach'`: each structurally distinct subterm once, in pre-order, without entering an
/// application whose head is opaque for indexing).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremsForConstsIn",
    boxed
)]
pub fn activate_theorems_for_consts_in(g: &mut GoalM<'_>, e: Expr, generation: Nat) -> Res<()> {
    struct Key(Expr);
    impl PartialEq for Key {
        fn eq(&self, o: &Self) -> bool {
            lean_glue::instances::lean_expr_eqv(self.0.obj(), o.0.obj())
        }
    }
    impl Eq for Key {}
    impl std::hash::Hash for Key {
        fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
            h.write_u64(self.0.key_hash());
        }
    }
    fn visit(
        g: &mut GoalM<'_>,
        e: &Expr,
        generation: &Nat,
        seen: &mut std::collections::HashSet<Key>,
    ) -> Res<()> {
        if seen.contains(&Key(e.clone())) {
            return Ok(());
        }
        let go_on = match e.view() {
            ExprView::Const { decl_name, .. } => {
                let n = decl_name.clone();
                update_indices_found(g, HeadIndex::r#const(n.clone()))?;
                crate::grind::internalize_thms::activate_theorems(g, n, generation.clone())?;
                false
            }
            ExprView::App { .. } => match app_fn(e).view() {
                ExprView::Const { decl_name, .. } => {
                    !crate::grind::e_match_theorem::is_opaque_for_indexing(decl_name)
                }
                _ => true,
            },
            _ => true,
        };
        if go_on {
            match e.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    let (d, b) = (binder_type.clone(), body.clone());
                    visit(g, &d, generation, seen)?;
                    visit(g, &b, generation, seen)?;
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                    visit(g, &t, generation, seen)?;
                    visit(g, &v, generation, seen)?;
                    visit(g, &b, generation, seen)?;
                }
                ExprView::App { r#fn, arg } => {
                    let (f, a) = (r#fn.clone(), arg.clone());
                    visit(g, &f, generation, seen)?;
                    visit(g, &a, generation, seen)?;
                }
                ExprView::Mdata { expr, .. } => {
                    let b = expr.clone();
                    visit(g, &b, generation, seen)?;
                }
                ExprView::Proj { r#struct, .. } => {
                    let b = r#struct.clone();
                    visit(g, &b, generation, seen)?;
                }
                _ => {}
            }
        }
        seen.insert(Key(e.clone()));
        Ok(())
    }
    let mut seen = std::collections::HashSet::new();
    visit(g, &e, &generation, &mut seen)
}

/// `internalizeNonParametricLiteral e generation parent?` (private).
pub fn internalize_non_parametric_literal(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: &Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    mk_enode(g, e.clone(), generation.clone(), false)?;
    activate_theorems_for_consts_in(g, e.clone(), generation.clone())?;
    solvers_internalize(g, e, parent)?;
    Ok(())
}

/// `internalizeOfNatFinBitVecLiteral e generation parent?` (private).
pub fn internalize_of_nat_fin_bit_vec_literal(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: &Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    mk_enode(g, e.clone(), generation.clone(), false)?;
    solvers_internalize(g, e.clone(), parent)?;
    let (h, a) = spine(&e);
    let Some([alpha, _, inst]) = app_of(&h, &a, OF_NAT_OF_NAT.get(), 3) else {
        return Ok(());
    };
    let (alpha, inst) = (alpha.clone(), inst.clone());
    crate::grind::internalize::internalize_impl(
        g,
        alpha.clone(),
        generation.clone(),
        LOption::some(e.clone()),
    )?;
    crate::grind::internalize::internalize_impl(
        g,
        inst.clone(),
        generation.clone(),
        LOption::some(e.clone()),
    )?;
    register_parent(g, e.clone(), &alpha)?;
    register_parent(g, e, &inst)?;
    update_indices_found(g, HeadIndex::r#const(OF_NAT_OF_NAT.get().clone()))?;
    crate::grind::internalize_thms::activate_theorems(
        g,
        OF_NAT_OF_NAT.get().clone(),
        generation.clone(),
    )?;
    Ok(())
}

/// `extParentsToIgnore declName` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.extParentsToIgnore",
    boxed
)]
pub fn ext_parents_to_ignore(decl_name: &Name) -> bool {
    [
        EQ.get(),
        HEQ.get(),
        DITE.get(),
        ITE.get(),
        EXISTS.get(),
        SUBTYPE.get(),
    ]
    .contains(&decl_name)
}

/// `addSplitCandidatesForExt arg generation parent?` (private): for each argument position of
/// `parent` holding `arg`, an equality with the arguments of the same type recorded at that
/// position of the same function, as an argument split.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.addSplitCandidatesForExt",
    boxed
)]
pub fn add_split_candidates_for_ext(
    g: &mut GoalM<'_>,
    arg: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    // v4.37's one-candidate-set-per-`(f, i)` check is gated in
    // `add_split_candidates_for_ext_found` (`if_lt_4_37!`).
    let Some(parent) = parent.get().cloned() else {
        return Ok(());
    };
    if !matches!(parent.view(), ExprView::App { .. }) {
        return Ok(());
    }
    let f = app_fn(&parent).clone();
    if let ExprView::Const { decl_name, .. } = f.view()
        && ext_parents_to_ignore(decl_name)
    {
        return Ok(());
    }
    let ty = infer_type(meta(g), arg.clone())?;
    let u = type_former_type_level(meta(g), ty.clone())?;
    if let Some(u) = u.get()
        && *u != Level::zero()
    {
        return Ok(());
    }
    let mut i = app_args(&parent).len();
    let mut it = parent.clone();
    loop {
        let ExprView::App { r#fn, arg: a } = it.view() else {
            return Ok(());
        };
        let (next, a) = (r#fn.clone(), a.clone());
        i -= 1;
        if arg.ptr_eq(&a) {
            add_split_candidates_for_ext_found(g, &arg, &f, i, &ty, &parent, &generation)?;
        }
        it = next;
    }
}

/// `addSplitCandidatesForExt.found`.
fn add_split_candidates_for_ext_found(
    g: &mut GoalM<'_>,
    arg: &Expr,
    f: &Expr,
    i: usize,
    ty: &Expr,
    parent: &Expr,
    generation: &Nat,
) -> Res<()> {
    let trace = |g: &mut GoalM<'_>| -> Res<()> {
        let (f2, a2) = (f.clone(), arg.clone());
        let si = i.to_string();
        trace_goal(g, CLS_DEBUG_EXT.get(), |_| {
            Ok(m!(f2.clone(), ", ", si.clone(), ", ", a2.clone()))
        })
    };

    trace(g)?;

    let key = Prod::new(f.clone(), Nat::small(i));
    let others: Vec<SplitArg> = g.with_state(|goal| {
        let map = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            Prod<Expr, Nat>,
            List<SplitArg>,
        >::cast_ref(goal.to_goal_state().split().args_at());
        slean_rt::containers::PersistentHashMapExt::find(map, &key)
            .map(|l| l.iter().cloned().collect())
            .unwrap_or_default()
    });
    // v4.37: `arg` is recorded once per `(f, i)`; its candidates were created when it was first
    // found there.

    if others.iter().any(|other| arg.ptr_eq(other.arg())) {
        return Ok(());
    }
    trace(g)?;

    for other in &others {
        if is_def_eq_d(meta(g), ty.clone(), other.r#type().clone())? {
            let u = get_level(meta(g), ty.clone())?;
            let eq = mk_app_n(
                Expr::r#const(EQ.get().clone(), List::from_vec(vec![u])),
                &[ty.clone(), arg.clone(), other.arg().clone()],
            );
            let eq = crate::sym::sym_m::share_common(sym(g), eq)?;
            crate::grind::internalize::internalize_impl(
                g,
                eq.clone(),
                generation.clone(),
                LOption::none(),
            )?;
            let eq2 = eq.clone();
            trace_goal(g, CLS_EXT_CANDIDATE.get(), |_| Ok(m!(eq2.clone())))?;
            let source = grind_ctx(g).split_source().clone();
            add_split_candidate(
                g,
                <SplitInfo as SplitInfoApi>::arg(
                    other.app().clone(),
                    parent.clone(),
                    Nat::small(i),
                    eq,
                    source,
                ),
            )?;
        }
    }
    let entry = SplitArg::mk(arg.clone(), ty.clone(), parent.clone());
    let new_list = List::cons(entry, List::from_vec(others));
    // The split state taken out of the goal state and its map out of it, so the insertion
    // updates the map in place.
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::SPLIT,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.split(),
            |sp| {
                let map = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                    Prod<Expr, Nat>,
                    List<SplitArg>,
                >::cast_ref(sp.args_at())
                .clone();
                let sp = sp.with_args_at(Obj::boxed(0));
                let map = slean_rt::containers::PersistentHashMapExt::insert(map, key, new_list);
                sp.with_args_at(map.into_obj())
            },
        )
    });
    Ok(())
}

/// `addSplitCandidatesForFunext arg generation parent?` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.addSplitCandidatesForFunext",
    boxed
)]
pub fn add_split_candidates_for_funext(
    g: &mut GoalM<'_>,
    arg: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    if !config(g).funext() {
        return Ok(());
    }
    add_split_candidates_for_ext(g, arg, generation, parent)
}

/// `internalizeImpl e generation parent?` (private, `lean_grind_internalize`): `e` and its
/// subterms entered in the E-graph.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeImpl", symbol = "lean_grind_internalize", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn internalize_impl(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    with_inc_rec_depth(g, |g| {
        if already_internalized(g, &e)? {
            let e2 = e.clone();
            trace_goal(g, CLS_DEBUG_INTERNALIZE.get(), |_| {
                Ok(m!("already internalized: ", e2.clone()))
            })?;

            if grind_ctx(g).debug() {
                let inside = g.with_state(|goal| {
                    goal.to_goal_state()
                        .internalizing()
                        .iter()
                        .any(|x| x.ptr_eq(&e))
                });
                if inside {
                    return throw_error(
                        g,
                        m!(
                            "`grind` internal error, `internalize` reached an application whose arguments are still being internalized",
                            indent_expr(&e)
                        ),
                    );
                }
            }

            solvers_internalize(g, e.clone(), parent.clone())?;
            // v4.37: a lambda that occurs as the argument of a second application is also recorded
            // under that application (function extensionality candidates are indexed by the parent
            // function symbol and argument position).

            if matches!(e.view(), ExprView::Lam { .. }) {
                add_split_candidates_for_funext(g, e, generation, parent)?;
            }

            return Ok(());
        }
        internalize_go(g, &e, &generation, &parent)?;
        propagate_eta_struct(g, e, generation)?;
        Ok(())
    })
}

/// `internalizeImpl.go`.
fn internalize_go(
    g: &mut GoalM<'_>,
    e: &Expr,
    generation: &Nat,
    parent: &LOption<Expr>,
) -> Res<()> {
    {
        let (gen_, e2) = (generation.to_string(), e.clone());
        trace_goal(g, CLS_INTERNALIZE.get(), |_| {
            Ok(m!("[", gen_.clone(), "] ", e2.clone()))
        })?;
    }
    let p = || parent.clone();
    match e.view() {
        ExprView::Bvar { .. } => crate::grind::handles::panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeImpl.go Lean.Meta.Tactic.Grind.Internalize:626:18: unreachable code has been reached",
        ),
        ExprView::Sort { .. } => {
            mk_enode_prime(g, e.clone(), generation, false)?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Fvar { .. } => {
            mk_enode_prime(g, e.clone(), generation, false)?;
            check_and_add_split_candidate(g, e.clone())?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::LetE { .. } => {
            mk_enode_prime(g, e.clone(), generation, false)?;
            activate_theorems_for_consts_in(g, e.clone(), generation.clone())?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Lam { .. } => {
            add_split_candidates_for_funext(g, e.clone(), generation.clone(), p())?;
            mk_enode_prime(g, e.clone(), generation, false)?;
            activate_theorems_for_consts_in(g, e.clone(), generation.clone())?;
            try_eta(g, e.clone(), generation.clone())?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            mk_enode_prime(g, e.clone(), generation, false)?;
            internalize_impl(g, d.clone(), generation.clone(), LOption::some(e.clone()))?;
            register_parent(g, e.clone(), &d)?;
            if b.loose_bvar_range() > 0 {
                activate_theorems_for_consts_in(g, b, generation.clone())?;
            } else {
                internalize_impl(g, b.clone(), generation.clone(), LOption::some(e.clone()))?;
                register_parent(g, e.clone(), &b)?;
                add_congr_table(g, e.clone())?;
            }
            if is_prop(meta(g), d)? && is_prop(meta(g), e.clone())? {
                push_propagate_up(g, e.clone())?;
                check_and_add_split_candidate(g, e.clone())?;
            }
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Lit { .. } => {
            mk_enode(g, e.clone(), generation.clone(), false)?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Const { decl_name, .. } => {
            let n = decl_name.clone();
            update_indices_found(g, HeadIndex::r#const(n.clone()))?;
            mk_enode(g, e.clone(), generation.clone(), false)?;
            crate::grind::internalize_thms::activate_theorems(g, n, generation.clone())?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Mvar { .. } => {
            mk_enode_prime(g, e.clone(), generation, false)?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Mdata { .. } => {
            report_issue(
                g,
                m!(
                    "unexpected metadata found during internalization",
                    indent_expr(e),
                    "\n`grind` uses a pre-processing step that eliminates metadata"
                ),
            )?;
            mk_enode_prime(g, e.clone(), generation, false)?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::Proj { .. } => {
            report_issue(
                g,
                m!(
                    "unexpected kernel projection term during internalization",
                    indent_expr(e),
                    "\n`grind` uses a pre-processing step that folds them as projection applications, the pre-processor failed to fold this term"
                ),
            )?;
            mk_enode_prime(g, e.clone(), generation, false)?;
            solvers_internalize(g, e.clone(), p())?;
            Ok(())
        }
        ExprView::App { .. } => {
            {
                use crate::grind::lit_kind_v437::LitKind;
                match crate::grind::lit_kind_v437::get_lit_kind(meta(g), e)? {
                    LitKind::NonParametric => {
                        return internalize_non_parametric_literal(g, e.clone(), generation, p());
                    }
                    LitKind::OfNatFinBitVec => {
                        return internalize_of_nat_fin_bit_vec_literal(
                            g,
                            e.clone(),
                            generation,
                            p(),
                        );
                    }
                    LitKind::NotLit => {}
                }
            };
            if is_app_of_arity(e, MATCH_COND.get(), 1) {
                internalize_match_cond(g, e.clone(), generation.clone())?;
                return Ok(());
            }
            let f = app_fn(e).clone();
            let args = app_args(e);
            let fun_cc = use_fun_congr_at_fn(g, &f)?;
            mk_enode(g, e.clone(), generation.clone(), fun_cc)?;
            update_app_map(g, e.clone())?;
            check_and_add_split_candidate(g, e.clone())?;
            add_match_eqns(g, f.clone(), generation.clone())?;
            if grind_ctx(g).debug() {
                modify_internalizing(g, |a| a.push(e.clone()));
                let r = internalize_args(g, e, &f, &args, fun_cc, generation);
                modify_internalizing(g, |mut a| {
                    a.make_mut().pop();
                    a
                });
                r?;
            } else {
                internalize_args(g, e, &f, &args, fun_cc, generation)?;
            }
            push_cast_heqs(g, e.clone())?;
            add_congr_table(g, e.clone())?;
            solvers_internalize(g, e.clone(), p())?;
            push_propagate_up(g, e.clone())?;
            crate::grind::beta::propagate_beta_for_new_app(g, e.clone())?;
            crate::grind::propagate_inj::mk_inj_eq(g, e.clone())?;

            propagate_subtype_mk(g, e)?;

            Ok(())
        }
        _ => Ok(()),
    }
}

fn modify_internalizing(g: &mut GoalM<'_>, f: impl FnOnce(LArray<Expr>) -> LArray<Expr>) {
    {
        crate::grind::goal_types::modify_goal_state(g, |gsm| {
            gsm.modify_struct(
                crate::grind::goal_types::gs_field::INTERNALIZING,
                |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.internalizing(),
                f,
            )
        });
    }
}

/// `internalizeImpl.internalizeArgs f args funCC`.
fn internalize_args(
    g: &mut GoalM<'_>,
    e: &Expr,
    f: &Expr,
    args: &[Expr],
    fun_cc: bool,
    generation: &Nat,
) -> Res<()> {
    let pe = || LOption::some(e.clone());
    if args.len() == 2 && is_const_of(f, NESTED_PROOF.get()) {
        let c = args[0].clone();
        internalize_impl(g, c.clone(), generation.clone(), pe())?;
        register_parent(g, e.clone(), &c)?;
        let pf = mk_app_n(
            Expr::r#const(EQ_TRUE.get().clone(), List::nil()),
            &[c.clone(), args[1].clone()],
        );
        return push_eq_true(g, c, pf);
    }
    if args.len() == 2 && is_const_of(f, NESTED_DECIDABLE.get()) {
        let c = args[0].clone();
        internalize_impl(g, c.clone(), generation.clone(), pe())?;
        return register_parent(g, e.clone(), &c);
    }
    if is_const_of(f, ITE.get()) && args.len() == 5 {
        let c = args[1].clone();
        internalize_impl(g, c, generation.clone(), pe())?;
        for arg in args {
            register_parent(g, e.clone(), arg)?;
        }
        return Ok(());
    }
    if let ExprView::Const { decl_name, .. } = f.view() {
        let n = decl_name.clone();
        crate::grind::internalize_thms::activate_theorems(g, n, generation.clone())?;
        if fun_cc {
            internalize_impl(g, f.clone(), generation.clone(), pe())?;
        }
    } else {
        internalize_impl(g, f.clone(), generation.clone(), pe())?;
    }
    register_parent(g, e.clone(), f)?;
    if fun_cc {
        let ExprView::App { r#fn: curr, arg: a } = e.view() else {
            return crate::grind::handles::panic_m(
                "PANIC at _private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeImpl.internalizeArgs Lean.Meta.Tactic.Grind.Internalize:749:31: unreachable code has been reached",
            );
        };
        let (curr, a) = (curr.clone(), a.clone());
        internalize_impl(g, a.clone(), generation.clone(), pe())?;
        traverse(g, e, &curr, generation)?;
        register_parent(g, e.clone(), &a)?;
        register_parent(g, e.clone(), &curr)?;
    } else {
        for arg in args {
            internalize_impl(g, arg.clone(), generation.clone(), pe())?;
            register_parent(g, e.clone(), arg)?;
        }
    }
    Ok(())
}

/// `internalizeImpl.internalizeArgs.traverse curr`: each partial application of the spine as a
/// function-congruence node.
fn traverse(g: &mut GoalM<'_>, e: &Expr, curr: &Expr, generation: &Nat) -> Res<()> {
    let ExprView::App { r#fn: f, arg: a } = curr.view() else {
        return Ok(());
    };
    let (f, a) = (f.clone(), a.clone());
    mk_enode(g, curr.clone(), generation.clone(), true)?;
    internalize_impl(g, a.clone(), generation.clone(), LOption::some(e.clone()))?;
    traverse(g, e, &f, generation)?;
    register_parent(g, curr.clone(), &a)?;
    register_parent(g, curr.clone(), &f)?;
    add_congr_table(g, curr.clone())?;
    Ok(())
}

/// `internalizeImpl`'s C entry signature (`lean_grind_internalize`).
pub fn entry_internalize_impl(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    internalize_impl(g, e, generation, parent)
}

/// `updateAppMap`'s C entry signature.
pub fn entry_update_app_map(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    update_app_map(g, e)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `mkENode'`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.mkENode'", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn entry_mk_enode_prime(g: &mut GoalM<'_>, e: Expr, generation: Nat, fun_cc: bool) -> Res<()> {
    mk_enode_prime(g, e, &generation, fun_cc)
}
/// `useFunCongrAtFn`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.useFunCongrAtFn",
    boxed
)]
pub fn entry_use_fun_congr_at_fn(m: &mut GrindM<'_>, f: Expr) -> Res<bool> {
    use_fun_congr_at_fn_grind(m, &f)
}
/// `isNonParametricLitValue`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.isNonParametricLitValue",
    boxed
)]
pub fn entry_is_non_parametric_lit_value(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    is_non_parametric_lit_value(m, &e)
}
/// `isOfNatFinBitVecLiteral`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.isOfNatFinBitVecLiteral",
    boxed
)]
pub fn entry_is_of_nat_fin_bit_vec_literal(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    is_of_nat_fin_bit_vec_literal(m, &e)
}
/// `internalizeNonParametricLiteral`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeNonParametricLiteral",
    boxed
)]
pub fn entry_internalize_non_parametric_literal(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    internalize_non_parametric_literal(g, e, &generation, parent)
}
/// `internalizeOfNatFinBitVecLiteral`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeOfNatFinBitVecLiteral",
    boxed
)]
pub fn entry_internalize_of_nat_fin_bit_vec_literal(
    g: &mut GoalM<'_>,
    e: Expr,
    generation: Nat,
    parent: LOption<Expr>,
) -> Res<()> {
    internalize_of_nat_fin_bit_vec_literal(g, e, &generation, parent)
}

/// `mkDefaultSplitInfo e` (private): a default split with the context's split source.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.mkDefaultSplitInfo", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mk_default_split_info(m: &mut GrindM<'_>, e: Expr) -> Res<SplitInfo> {
    let source = m.inner().ctx().split_source().clone();
    Ok(<SplitInfo as SplitInfoApi>::default(e, source))
}

/// `forbiddenSplitTypes` (private): ``[``Eq, ``HEq, ``True, ``False]``, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.forbiddenSplitTypes",
    module = "Lean.Meta.Tactic.Grind.Internalize"
)]
pub fn forbidden_split_types() -> List<Name> {
    static V: lean_obj::LeanLazy<List<Name>> = lean_obj::LeanLazy::new(|| {
        List::from_vec(vec![
            EQ.get().clone(),
            HEQ.get().clone(),
            TRUE.get().clone(),
            FALSE.get().clone(),
        ])
    });
    V.get().clone()
}

name! {
    CLS_MATCH_COND_LAMBDA = "grind.debug.matchCond.lambda",
}

/// `internalizeMatchCond matchCond generation` (private): the `MatchCond` gadget's E-node
/// (no `funCC`), its closed left-hand sides internalized as its children, the condition as a
/// function applied to them internalized and equated to the gadget, then the simple
/// implication case.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.internalizeMatchCond",
    boxed
)]
pub fn internalize_match_cond(g: &mut GoalM<'_>, match_cond: Expr, generation: Nat) -> Res<()> {
    mk_enode_prime(g, match_cond.clone(), &generation, false)?;
    let r = crate::grind::match_cond::collect_match_cond_lhss_and_abstract(g, match_cond.clone())?;
    let (lhss, e2) = (r.fst().clone(), r.snd().clone());
    for lhs in lhss.iter() {
        internalize_impl(g, lhs.clone(), generation.clone(), LOption::none())?;
        register_parent(g, match_cond.clone(), lhs)?;
    }
    push_propagate_up(g, match_cond.clone())?;
    internalize_impl(g, e2.clone(), generation.clone(), LOption::none())?;
    {
        let f = crate::data::vocab::expr::get_app_fn(&e2);
        trace_goal(g, CLS_MATCH_COND_LAMBDA.get(), |g| {
            use lean_types::lean::meta::tactic::grind::types::ENodeApi as _;
            let idx = crate::grind::handles::get_enode(g, f.clone())?
                .idx()
                .clone();
            Ok(m!(
                "(idx := ",
                crate::core::rt::message::of_text(&idx.to_string()),
                ") ",
                f
            ))
        })?;
    }
    trace_goal(g, CLS_MATCH_COND_LAMBDA.get(), |_| {
        Ok(m!("auxiliary application", indent_expr(&e2)))
    })?;
    let h = mk_eq_refl(meta(g), match_cond.clone())?;
    push_eq(g, match_cond.clone(), e2, h)?;
    internalize_simple_match_cond_imp(g, &match_cond, &generation)
}

/// `internalizeMatchCond.internalizeSimpleMatchCondImp`: a `MatchCond` over a non-dependent
/// implication `d → b` equated to the implication, internalized when `d` is a proposition.
fn internalize_simple_match_cond_imp(
    g: &mut GoalM<'_>,
    match_cond: &Expr,
    generation: &Nat,
) -> Res<()> {
    // `let_expr`: the scrutinee's metavariable head instantiated, its annotations removed.
    let mc = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), match_cond);
    let mc = crate::meta::basic::cleanup_annotations(mc);
    let (head, args) = spine(&mc);
    let Some([e]) = app_of(&head, &args, MATCH_COND.get(), 1) else {
        return Ok(());
    };
    let e = e.clone();
    let ExprView::ForallE {
        binder_type: d,
        body: b,
        ..
    } = e.view()
    else {
        return Ok(());
    };
    if crate::data::vocab::expr::has_loose_bvars(b) {
        return Ok(());
    }
    let d = d.clone();
    if is_prop(meta(g), d)? {
        internalize_impl(g, e.clone(), generation.clone(), LOption::none())?;
    }
    let h = mk_eq_refl(meta(g), match_cond.clone())?;
    push_eq(g, match_cond.clone(), e, h)
}

/// `addMatchEqns f generation` (private): with `matchEqs`, a matcher's congruence equations
/// activated as E-matching theorems (pattern normalization off), once per matcher.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.addMatchEqns",
    boxed
)]
pub fn add_match_eqns(g: &mut GoalM<'_>, f: Expr, generation: Nat) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::tactic::grind::types::{
        EMatchStateApi as _, GoalApi as _, GoalStateApi as _,
    };
    use slean_rt::containers::phash_set::PersistentHashSetExt as _;
    if !config(g).match_eqs() {
        return Ok(());
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(());
    };
    let decl_name = decl_name.clone();
    let env = crate::core::rt::core_m::CoreOps::env(core(g));
    if !crate::meta_match::match_::matcher_info::exports::is_matcher_core(env, decl_name.clone()) {
        return Ok(());
    }
    let names = g.with_state(|goal| goal.to_goal_state().ematch().match_eq_names().clone());
    if PersistentHashSet::<Name>::cast_ref(&names).contains(&decl_name) {
        return Ok(());
    }
    {
        let decl_name = decl_name.clone();
        crate::grind::goal_types::modify_goal_state(g, |gsm| {
            gsm.modify_struct(
                crate::grind::goal_types::gs_field::EMATCH,
                |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.ematch(),
                |em| {
                    let set = PersistentHashSet::<Name>::from_obj(em.match_eq_names().clone());
                    let em = em.with_match_eq_names(Obj::boxed(0));
                    em.with_match_eq_names(set.insert(decl_name).into_obj())
                },
            )
        });
    }
    let eqns = crate::meta_match::match_::match_eqs::exports::gen_match_congr_eqns_impl(
        meta(g),
        decl_name,
    )?;
    for eqn in eqns.iter() {
        let thm = crate::grind::emt_eq::mk_ematch_eq_theorem(
            meta(g),
            eqn.clone(),
            false,
            true,
            false,
            false,
        )?;
        crate::grind::internalize_thms::activate_theorem(g, thm, generation.clone())?;
    }
    Ok(())
}

/// `useFunCongrAtDecl declName` (private): `funCC` for applications of the constant when it
/// has the `funCC` modifier; not for instances or class fields; for a structure field when its
/// type is a function type; otherwise not.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.useFunCongrAtDecl",
    boxed
)]
pub fn use_fun_congr_at_decl(m: &mut GrindM<'_>, decl_name: Name) -> Res<bool> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    if crate::grind::grind_m::has_fun_cc_modifier(m, &decl_name)? {
        return Ok(true);
    }
    let env =
        crate::core::rt::core_m::CoreOps::env(m.inner_mut().inner_mut().inner_mut().inner_mut());
    if crate::env::reducibility_attrs::is_instance_reducible_core(env.clone(), decl_name.clone()) {
        return Ok(false);
    }
    let Some(proj_info) =
        crate::core::proj_fns::get_projection_fn_info_q(env.clone(), decl_name.clone())
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    if proj_info.from_class() {
        return Ok(false);
    }
    let meta = m.inner_mut().inner_mut().inner_mut();
    // `getConstInfo declName`: a projection function is a constant of the environment.
    let info = crate::core::rt::monad_env::get_const_info(meta, decl_name.clone())?;
    let ty = crate::grind::ctor::const_type(&info);
    let n = proj_info.num_params().to_u64().unwrap_or(0) as usize + 1;
    meta.forall_telescope_reducing_aux(ty, Some(n), false, false, |m, _, ty| {
        let ty = whnf(m, ty)?;
        Ok(matches!(ty.view(), ExprView::ForallE { .. }))
    })
}

name! {
    EQ_REFL_ETA = "Eq.refl",
}

/// `matchConstNonRecStructure e` (`Lean/MonadEnv.lean`): the inductive type, its universe levels
/// and its one constructor when `e` is the constant of a non-recursive structure-like type without
/// indices.
fn match_const_non_rec_structure(
    g: &mut GoalM<'_>,
    e: &Expr,
) -> Res<
    Option<(
        lean_types::lean::declaration::InductiveVal,
        List<Level>,
        lean_types::lean::declaration::ConstructorVal,
    )>,
> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    let ExprView::Const { decl_name, us } = e.view() else {
        return Ok(None);
    };
    let env = crate::core::rt::core_m::CoreOps::env(core(g));
    let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(None);
    };
    let val = val.clone();
    if val.is_rec() || val.num_indices().to_u64() != Some(0) {
        return Ok(None);
    }
    let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
    let [ctor] = ctors.as_slice() else {
        return Ok(None);
    };
    // `getConstInfo ctor`: a constructor of an inductive type of the environment.
    let cinfo =
        crate::core::rt::monad_env::get_const_info(crate::grind::handles::meta(g), ctor.clone())?;
    match cinfo.view() {
        ConstantInfoView::CtorInfo { val: cval } => Ok(Some((val, us.clone(), cval.clone()))),
        _ => Ok(None),
    }
}

/// `propagateEtaStruct a generation` (private): with `etaStruct`, when `a`'s type is a
/// non-recursive structure tagged `[grind ext]` (or without fields) and `a` is not a constructor
/// application, `a = ⟨a.1, …, a.n⟩` (proofs among the projections marked), the constructor
/// application preprocessed and internalized.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.propagateEtaStruct",
    boxed
)]
pub fn propagate_eta_struct(g: &mut GoalM<'_>, a: Expr, generation: Nat) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::declaration::{
        ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    if !config(g).eta_struct() {
        return Ok(());
    }
    let ty = infer_type(meta(g), a.clone())?;
    let a_type = whnf(meta(g), ty)?;
    let Some((induct_val, us, ctor_val)) = match_const_non_rec_structure(g, app_fn(&a_type))?
    else {
        return Ok(());
    };
    let ctor_name = ctor_val.to_constant_val().name().clone();
    if let ExprView::Const { decl_name, .. } = app_fn(&a).view() {
        if *decl_name == ctor_name {
            return Ok(());
        }
    }
    let induct_name = induct_val.to_constant_val().name().clone();
    let num_fields = ctor_val.num_fields().to_u64().unwrap_or(0) as usize;
    if !(crate::grind::grind_m::is_ext_theorem(grind(g), &induct_name)? || num_fields == 0) {
        return Ok(());
    }
    let num_params = induct_val.num_params().to_u64().unwrap_or(0) as usize;
    let params: Vec<Expr> = app_args(&a_type).into_iter().take(num_params).collect();
    let mut ctor_app = params
        .iter()
        .fold(Expr::r#const(ctor_name, us.clone()), |f, p| {
            Expr::app(f, p.clone())
        });
    for j in 0..num_fields {
        let mut proj = crate::meta::whnf::mk_proj_fn(meta(g), &ctor_val, &us, &params, j, &a);
        if crate::meta::infer_type::is_proof(meta(g), &proj)? {
            proj = crate::grind::mark_nested_subsingletons::mark_proof(grind(g), proj)?;
        }
        ctor_app = Expr::app(ctor_app, proj);
    }
    let ctor_app = crate::grind::simp::preprocess_light(g, ctor_app)?;
    // v4.37 (#16101): `ctorApp` is not internalized here (its projections may be strict ancestors of
    // `a`, still in progress); it is queued with the equality below.

    internalize_impl(g, ctor_app.clone(), generation.clone(), LOption::none())?;

    let u = get_level(meta(g), a_type.clone())?;
    let expected_prop = Expr::app(
        Expr::app(
            Expr::app(
                Expr::r#const(EQ.get().clone(), List::from_vec(vec![u.clone()])),
                a_type.clone(),
            ),
            a.clone(),
        ),
        ctor_app.clone(),
    );
    let refl = Expr::app(
        Expr::app(
            Expr::r#const(EQ_REFL_ETA.get().clone(), List::from_vec(vec![u])),
            a_type,
        ),
        a.clone(),
    );
    let proof = crate::meta::app_builder::mk_expected_prop_hint(refl, expected_prop);

    {
        // `pushInternalizeRhsAddEq a ctorApp proof generation`
        use lean_types::lean::meta::tactic::grind::types::{
            ToProcessElement, ToProcessElementApi as _,
        };
        let el = ToProcessElement::internalize_rhs_add_eq(a, ctor_app, proof, generation);
        crate::grind::goal_types::modify_goal_state(g, |gsm| {
            gsm.modify_field(
                crate::grind::goal_types::gs_field::TO_PROCESS,
                |s: &lean_types::lean::meta::tactic::grind::types::GoalState| {
                    lean_obj::Value::as_obj(s.to_process())
                },
                |tp| {
                    let tp = <LArray<ToProcessElement> as lean_obj::Value>::from_obj(tp);
                    lean_obj::Value::into_obj(tp.push(el))
                },
            )
        });
        Ok(())
    }
}

name! {
    SUBTYPE_MK = "Subtype.mk",
}

/// `propagateSubtypeMk e` (private, v4.37): for `e = ⟨v, h⟩ : {x // p x}`, the fact `p v`
/// (`h`'s inferred type may be only definitionally equal to it).
fn propagate_subtype_mk(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (h, args) = crate::sym::expr_match::safe::spine(e);
    let Some([_, p, v, hp]) = crate::sym::expr_match::safe::app_of(&h, &args, SUBTYPE_MK.get(), 4)
    else {
        return Ok(());
    };
    let prop = crate::data::vocab::expr2::beta(p.clone(), LArray::from_vec(vec![v.clone()]));
    let proof = crate::meta::app_builder::mk_expected_prop_hint(hp.clone(), prop.clone());
    let gen_ = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::simp::push_new_fact_prime(g, prop, proof, gen_)
}
