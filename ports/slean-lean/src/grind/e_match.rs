//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/EMatch.lean`, the matching engine: the
//! choice operations (`assign?`, `matchArg?`, `matchArgs?`, `matchArgsPrefix?`), the candidate
//! walks over equivalence classes (`processMatch`, `processOffset`, `processContinue`), the
//! choice stack (`processChoices`), the entry points per pattern (`main`, `matchEqBwdPat`) and per
//! theorem (`ematchTheorem`, `ematchTheorems`), and theorem-instance proof marks. Instantiation
//! itself (`instantiateTheorem`, `addNewInstance` and their helpers) is in `e_match_add.rs`, the
//! `GoalM` round drivers (`ematch'`, `ematch`, `ematchOnly`) in `ematch_round.rs`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::e_match_theorem::{
    ground_pattern_q, is_eq_bwd_pattern, is_gen_pattern_q, is_offset_pattern_q,
    is_pattern_dont_care,
};
use crate::grind::goal_limits::check_max_instances_exceeded;
use crate::grind::goal_types::{already_internalized, get_enode, get_next, is_eqv};
use crate::grind::handles::{Res, panic_m};
use crate::name;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::e_match::{
    Choice, ChoiceApi, Cnstr, CnstrApi, CnstrView, Context, ContextApi, SearchState, SearchStateApi,
};
use lean_types::lean::meta::tactic::grind::e_match_theorem::{GenPatternInfo, GenPatternInfoApi};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::theorems::OriginView;
use lean_types::lean::meta::tactic::grind::types::ENode;
use lean_types::monad::{EMatchM, GoalM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    UNASSIGNED_NAME = "[grind_unassigned]",
    DELAYED_EQ_PROOF_NAME = "[grind_delayed_eq_proof]",
    THM_INSTANCE_KEY = "_grind_thm_instance",
    EQ = "Eq",
    EQ_BWD_PATTERN = "Lean.Grind.eqBwdPattern",
}

/// `unassigned` (private): the placeholder of an unassigned pattern variable. Compared by pointer
/// (`isSameExpr`): Rust and Lean share this object through the global port.
pub(crate) fn unassigned() -> Expr {
    unassigned_value()
}

/// `delayedEqProof` (private): the placeholder of a generalized pattern's delayed proof (shared
/// like `unassigned`).
pub(crate) fn delayed_eq_proof() -> Expr {
    delayed_eq_proof_value()
}

/// `unassigned`'s value built in Rust (`mkConst (Name.mkSimple "[grind_unassigned]")`), for its
/// global port.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.unassigned",
    module = "Lean.Meta.Tactic.Grind.EMatch"
)]
pub fn unassigned_value() -> Expr {
    UNASSIGNED_EXPR.get().clone()
}

/// `delayedEqProof`'s value built in Rust, for its global port.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.delayedEqProof",
    module = "Lean.Meta.Tactic.Grind.EMatch"
)]
pub fn delayed_eq_proof_value() -> Expr {
    DELAYED_EQ_PROOF_EXPR.get().clone()
}

fn goal<'b, 'a>(m: &'b mut EMatchM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

fn ctx<'a>(m: &EMatchM<'a>) -> &'a Context {
    m.ctx()
}

/// `assign? c bidx e` (private): `e` for the pattern variable `bidx`, or a check that its value
/// is equivalent to `e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assign?",
    boxed
)]
pub fn assign_q(g: &mut GoalM<'_>, c: Choice, bidx: &Nat, e: Expr) -> Res<LOption<Choice>> {
    let i = bidx.to_u64().map_or(usize::MAX, |v| v as usize);
    let Some(v) = c.assignment().get(i).cloned() else {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assign? Lean.Meta.Tactic.Grind.EMatch:136:4: unreachable code has been reached",
        );
    };
    if v.ptr_eq(&unassigned()) {
        drop(v);
        let c = crate::core::rt::fields::modify_field(
            c,
            2,
            |ch: &Choice| ch.assignment().as_obj(),
            |obj| {
                let mut a = LArray::<Expr>::from_obj(obj);
                a.make_mut().set(i, e);
                a.into_obj()
            },
        );
        return Ok(LOption::some(c));
    }
    if is_eqv(g, &v, &e)? {
        Ok(LOption::some(c))
    } else {
        Ok(LOption::none())
    }
}

/// `assignDelayedEqProof? c bidx` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assignDelayedEqProof?",
    boxed
)]
pub fn assign_delayed_eq_proof_q(
    _g: &mut GoalM<'_>,
    c: Choice,
    bidx: &Nat,
) -> Res<LOption<Choice>> {
    let i = bidx.to_u64().map_or(usize::MAX, |v| v as usize);
    let Some(v) = c.assignment().get(i).cloned() else {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assignDelayedEqProof? Lean.Meta.Tactic.Grind.EMatch:151:4: unreachable code has been reached",
        );
    };
    if v.ptr_eq(&unassigned()) {
        drop(v);
        let c = crate::core::rt::fields::modify_field(
            c,
            2,
            |ch: &Choice| ch.assignment().as_obj(),
            |obj| {
                let mut a = LArray::<Expr>::from_obj(obj);
                a.make_mut().set(i, delayed_eq_proof());
                a.into_obj()
            },
        );
        return Ok(LOption::some(c));
    }
    Ok(LOption::some(c))
}

/// `saveSource c e` (private): with E-matching diagnostics on, the E-match source of `e`'s node.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.saveSource", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn save_source(g: &mut GoalM<'_>, c: Choice, e: &Expr) -> Res<Choice> {
    if !crate::grind::handles::grind_ctx(g).ematch_diag() {
        return Ok(c);
    }
    use lean_types::lean::meta::tactic::grind::types::{
        EMatchDiagNode, EMatchDiagNodeApi, EMatchDiagSourceView, ENodeApi,
    };
    let Some(n) = crate::grind::goal_types::get_enode_q(g, e)?.get().cloned() else {
        return Ok(c);
    };
    let EMatchDiagSourceView::Ematch { origin, inst } = n.ematch_diag_source().view() else {
        return Ok(c);
    };
    // `c.sources.insert { origin := o, proof := p }` (the derived `Hashable`/`BEq` instances).
    let node = EMatchDiagNode::mk(origin.clone(), inst.clone());
    let ops = crate::grind::e_match_diagnostics::NodeOps;
    let h = slean_rt::containers::key::KeyOps::hash(&ops, node.obj());
    let sources = slean_rt::containers::phash_map::raw::insert_aux(
        &ops,
        c.sources().clone(),
        h,
        1,
        node.into_obj(),
        lean_obj::Obj::boxed(0),
    );
    Ok(c.with_sources(sources))
}

/// `unassign c bidx` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.unassign",
    boxed
)]
pub fn unassign(c: Choice, bidx: &Nat) -> Choice {
    let i = bidx.to_u64().map_or(usize::MAX, |v| v as usize);
    if i >= c.assignment().len() {
        return c;
    }
    let mut a = c.assignment().clone();
    a.make_mut().set(i, unassigned());
    c.with_assignment(a)
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_num_args(e: &Expr) -> usize {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k
}

/// `eqvFunctions pFn eFn` (private): the same free variable, or constants of the same name.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.eqvFunctions",
    boxed
)]
pub fn eqv_functions(p_fn: &Expr, e_fn: &Expr) -> bool {
    match (p_fn.view(), e_fn.view()) {
        (ExprView::Fvar { .. }, _) => lean_glue::instances::lean_expr_eqv(p_fn.obj(), e_fn.obj()),
        (ExprView::Const { decl_name: a, .. }, ExprView::Const { decl_name: b, .. }) => a == b,
        _ => false,
    }
}

/// `GenPatternInfo.assign? genInfo c x`.
#[lean_obj::lean_export("Lean.Meta.Grind.GenPatternInfo.assign?", boxed)]
pub fn gen_pattern_info_assign_q(
    g: &mut GoalM<'_>,
    gen_info: &GenPatternInfo,
    c: Choice,
    x: Expr,
) -> Res<LOption<Choice>> {
    let Some(c) = assign_q(g, c, gen_info.x_idx(), x)?.get().cloned() else {
        return Ok(LOption::none());
    };
    assign_delayed_eq_proof_q(g, c, gen_info.h_idx())
}

/// `matchGroundPattern pArg eArg` (private): the ground pattern argument equal to the term (in its
/// class, else definitionally at instances transparency); with universe metavariables, by
/// `isDefEq` alone without assigning them (`withoutModifyingMCtx`).
///
/// `isDefEq` runs even on two distinct interpreted values (upstream's lean4#16989 skips it after
/// v4.36.0): it draws fresh names on some (`1 =?= -6` draws three), and the names a proof draws
/// shift the auxiliary names the compiler gives its definition (spec 001 FR3).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchGroundPattern",
    boxed
)]
pub fn match_ground_pattern(g: &mut GoalM<'_>, p_arg: Expr, e_arg: Expr) -> Res<bool> {
    use crate::meta::basic::MetaOps;
    use lean_types::init::meta_types::TransparencyMode;
    if p_arg.has_level_mvar() {
        // `withoutModifyingMCtx`: the metavariable context and the cache put back (the cache
        // too, or what `isDefEq` cached here is found later where Lean computes it again, fresh
        // names included).
        let meta = crate::grind::handles::meta(g);
        let saved = meta.mctx();
        let saved_cache = meta.with_state(|s| s.cache().clone());
        let r = meta.with_transparency(TransparencyMode::Instances, |m| {
            crate::grind::meta_calls::is_def_eq(m, p_arg, e_arg)
        });
        meta.state()
            .update(|s| s.with_cache(saved_cache).with_mctx(saved));
        return r;
    }
    if crate::grind::goal_types::is_eqv(g, &p_arg, &e_arg)? {
        return Ok(true);
    }
    // `EMatch.lean:204`: `withReducibleAndInstances (isDefEq pArg eArg)` uses `.instances`
    // transparency, NOT `Sym.isDefEqI` (`.implicit` from v4.36, which unfolds `[implicit_reducible]`
    // `Nat.sub` 2048 times in `Batteries.Data.Fin.Coding.encodeChar` and blows `maxRecDepth`).
    crate::grind::handles::meta(g).with_transparency(TransparencyMode::Instances, |m| {
        crate::grind::meta_calls::is_def_eq(m, p_arg, e_arg)
    })
}

/// `matchArg? c pArg eArg` (private): the pattern argument matched against the term, assigned,
/// checked, or queued as a constraint.
pub fn match_arg_q(
    g: &mut GoalM<'_>,
    c: Choice,
    p_arg: &Expr,
    e_arg: &Expr,
) -> Res<LOption<Choice>> {
    if is_pattern_dont_care(p_arg) {
        return Ok(LOption::some(c));
    }
    let c = save_source(g, c, e_arg)?;
    if let ExprView::Bvar { de_bruijn_index } = p_arg.view() {
        let i = de_bruijn_index.clone();
        return assign_q(g, c, &i, e_arg.clone());
    }
    if let Some(p) = ground_pattern_q(p_arg).get().cloned() {
        if !match_ground_pattern(g, p, e_arg.clone())? {
            return Ok(LOption::none());
        }
        return Ok(LOption::some(c));
    }
    if let Some(pk) = is_offset_pattern_q(p_arg).get().cloned() {
        let (p, k) = (pk.fst().clone(), pk.snd().clone());
        let cn = List::cons(
            Cnstr::offset(LOption::none(), p, k, e_arg.clone()),
            c.cnstrs().clone(),
        );
        return Ok(LOption::some(c.with_cnstrs(cn)));
    }
    if let Some(gp) = is_gen_pattern_q(p_arg).get().cloned() {
        let (gen_info, p) = (gp.fst().clone(), gp.snd().clone());
        if let ExprView::Bvar { de_bruijn_index } = p.view() {
            let i = de_bruijn_index.clone();
            let Some(c) = assign_q(g, c, &i, e_arg.clone())?.get().cloned() else {
                return Ok(LOption::none());
            };
            return gen_pattern_info_assign_q(g, &gen_info, c, e_arg.clone());
        }
        if let Some(p2) = ground_pattern_q(&p).get().cloned() {
            if !match_ground_pattern(g, p2, e_arg.clone())? {
                return Ok(LOption::none());
            }
            return gen_pattern_info_assign_q(g, &gen_info, c, e_arg.clone());
        }
        if let Some(pk) = is_offset_pattern_q(&p).get().cloned() {
            let (p, k) = (pk.fst().clone(), pk.snd().clone());
            let cn = List::cons(
                Cnstr::offset(LOption::some(gen_info), p, k, e_arg.clone()),
                c.cnstrs().clone(),
            );
            return Ok(LOption::some(c.with_cnstrs(cn)));
        }
        let cn = List::cons(
            Cnstr::r#match(LOption::some(gen_info), p, e_arg.clone()),
            c.cnstrs().clone(),
        );
        return Ok(LOption::some(c.with_cnstrs(cn)));
    }
    let cn = List::cons(
        Cnstr::r#match(LOption::none(), p_arg.clone(), e_arg.clone()),
        c.cnstrs().clone(),
    );
    Ok(LOption::some(c.with_cnstrs(cn)))
}

/// `Choice.updateGen c gen` (private).
pub fn choice_update_gen(c: Choice, r#gen: &Nat) -> Choice {
    let m = if *r#gen > *c.r#gen() {
        r#gen.clone()
    } else {
        c.r#gen().clone()
    };
    c.with_gen(m)
}

/// `pushChoice c` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.pushChoice", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn push_choice(m: &mut EMatchM<'_>, c: Choice) -> Res<()> {
    m.inner_mut().state().update(|s| {
        let st = List::cons(c, s.choice_stack().clone());
        s.with_choice_stack(st)
    });
    Ok(())
}

/// `matchArgs? c p e` (private): the arguments of `p` matched against those of `e`, last first.
pub fn match_args_q(
    g: &mut GoalM<'_>,
    mut c: Choice,
    mut p: &Expr,
    mut e: &Expr,
) -> Res<LOption<Choice>> {
    loop {
        let ExprView::App { r#fn: pf, arg: pa } = p.view() else {
            return Ok(LOption::some(c));
        };
        let (ef, ea) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn, arg),
            // `e.appArg!` on a non-application: Lean's panic, then the default `Expr`.
            _ => {
                return panic_m(
                    "PANIC at Lean.Expr.appArg! Lean.Expr:978:15: application expected",
                );
            }
        };
        let Some(c2) = match_arg_q(g, c, pa, ea)?.get().cloned() else {
            return Ok(LOption::none());
        };
        c = c2;
        p = pf;
        e = ef;
    }
}

/// `matchArgsPrefix? c p e` (private): `p`'s arguments matched against `e`'s prefix of the same
/// length.
pub fn match_args_prefix_q(
    g: &mut GoalM<'_>,
    c: Choice,
    p: &Expr,
    e: &Expr,
) -> Res<LOption<Choice>> {
    let pn = app_num_args(p);
    let en = app_num_args(e);
    if pn > en {
        return Ok(LOption::none());
    }
    let c = save_source(g, c, e)?;
    if pn == en {
        return match_args_q(g, c, p, e);
    }
    let mut pre = e;
    for _ in 0..(en - pn) {
        let ExprView::App { r#fn, .. } = pre.view() else {
            break;
        };
        pre = r#fn;
    }
    match_args_q(g, c, p, pre)
}

/// `isCandidate n pFn pNumArgs maxGeneration` (private).
pub fn is_candidate(n: &ENode, p_fn: &Expr, p_num_args: usize, max_generation: &Nat) -> bool {
    *n.generation() < *max_generation
        && (n.heq_proofs() || n.self_().ptr_eq(n.congr()))
        && eqv_functions(p_fn, app_fn(n.self_()))
        && app_num_args(n.self_()) == p_num_args
}

/// `assignGenInfo? genInfo? c x` (private).
pub fn assign_gen_info_q(
    g: &mut GoalM<'_>,
    gen_info: &LOption<GenPatternInfo>,
    c: Choice,
    x: &Expr,
) -> Res<LOption<Choice>> {
    let Some(gi) = gen_info.get() else {
        return Ok(LOption::some(c));
    };
    let c = save_source(g, c, x)?;
    gen_pattern_info_assign_q(g, gi, c, x.clone())
}

/// `getMaxGeneration` (private): `gen` for a theorem of a declaration or of syntax, `genLocal`
/// otherwise.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.getMaxGeneration", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_max_generation(m: &mut EMatchM<'_>) -> Res<Nat> {
    let cfg = crate::grind::handles::config(goal(m));
    match ctx(m).thm().origin().view() {
        OriginView::Stx { .. } | OriginView::Decl { .. } => Ok(cfg.r#gen().clone()),
        _ => Ok(cfg.gen_local().clone()),
    }
}

/// `processMatch c genInfo? p e` (private): `p` matched against each candidate of `e`'s class.
pub fn process_match(
    m: &mut EMatchM<'_>,
    c: Choice,
    gen_info: &LOption<GenPatternInfo>,
    p: &Expr,
    e: &Expr,
) -> Res<()> {
    let max_generation = get_max_generation(m)?;
    let p_fn = app_fn(p).clone();
    let num_args = app_num_args(p);
    if let Some(max_gen_u32) = max_generation
        .to_u64()
        .map(|v| v.min(u32::MAX as u64) as u32)
        && let Some(cands) = crate::grind::egraph_store::ematch_eqc_candidates(
            goal(m),
            e,
            &p_fn,
            num_args,
            max_gen_u32,
        )
    {
        for (curr, g_u32) in cands {
            if let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                .get()
                .cloned()
                && let Some(c2) = match_args_q(goal(m), c1, p, &curr)?.get().cloned()
            {
                let g_nat = Nat::from_u64(g_u32 as u64);
                push_choice(m, choice_update_gen(c2, &g_nat))?;
            }
        }
        return Ok(());
    }
    let mut curr = e.clone();
    loop {
        let n = get_enode(goal(m), &curr)?;
        if is_candidate(&n, &p_fn, num_args, &max_generation)
            && let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                .get()
                .cloned()
            && let Some(c2) = match_args_q(goal(m), c1, p, &curr)?.get().cloned()
        {
            push_choice(m, choice_update_gen(c2, n.generation()))?;
        }
        curr = get_next(goal(m), &curr)?;
        if curr.ptr_eq(e) {
            return Ok(());
        }
    }
}

/// `processOffset c genInfo? pArg k e` (private): `pArg + k` matched against the offsets and
/// numerals of `e`'s class.
pub fn process_offset(
    m: &mut EMatchM<'_>,
    c: Choice,
    gen_info: &LOption<GenPatternInfo>,
    p_arg: &Expr,
    k: &Nat,
    e: &Expr,
) -> Res<()> {
    let max_generation = get_max_generation(m)?;
    if let Some(max_gen_u32) = max_generation
        .to_u64()
        .map(|v| v.min(u32::MAX as u64) as u32)
        && let Some(cands) =
            crate::grind::egraph_store::ematch_offset_candidates(goal(m), e, max_gen_u32)
    {
        for (curr, g_u32) in cands {
            let n_gen = Nat::from_u64(g_u32 as u64);
            let sym = crate::grind::handles::sym(goal(m));
            if let Some(ok) = crate::sym::arith::eval_num::entry_is_offset_q(sym, curr.clone())?
                .get()
                .cloned()
            {
                let (e_arg, k2) = (ok.fst().clone(), ok.snd().clone());
                if let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                    .get()
                    .cloned()
                {
                    if k2 < *k {
                        let c1 = choice_update_gen(c1, &n_gen);
                        let cn = List::cons(
                            Cnstr::offset(LOption::none(), p_arg.clone(), k.sub(&k2), e_arg),
                            c1.cnstrs().clone(),
                        );
                        push_choice(m, c1.with_cnstrs(cn))?;
                    } else if k2 == *k {
                        if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e_arg)?.get().cloned() {
                            push_choice(m, choice_update_gen(c2, &n_gen))?;
                        }
                    } else {
                        let e2 = crate::data::vocab::expr3::mk_nat_add(
                            e_arg,
                            crate::data::vocab::expr::mk_nat_lit(k2.sub(k)),
                        );
                        let e2 =
                            crate::sym::canon::sym_canon(crate::grind::handles::sym(goal(m)), e2)?;
                        let e2 = crate::sym::sym_m::share_common(
                            crate::grind::handles::sym(goal(m)),
                            e2,
                        )?;
                        crate::grind::internalize::internalize_impl(
                            goal(m),
                            e2.clone(),
                            n_gen.add(&Nat::small(1)),
                            LOption::none(),
                        )?;
                        if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e2)?.get().cloned() {
                            push_choice(m, choice_update_gen(c2, &n_gen))?;
                        }
                    }
                }
            } else if let Some(k2) = crate::sym::arith::eval_num::entry_eval_nat_q(
                crate::grind::handles::sym(goal(m)),
                curr.clone(),
            )?
            .get()
            .cloned()
                && let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                    .get()
                    .cloned()
                && k2 >= *k
            {
                let e2 = crate::data::vocab::expr::mk_nat_lit(k2.sub(k));
                let e2 = crate::sym::canon::sym_canon(crate::grind::handles::sym(goal(m)), e2)?;
                let e2 = crate::sym::sym_m::share_common(crate::grind::handles::sym(goal(m)), e2)?;
                crate::grind::internalize::internalize_impl(
                    goal(m),
                    e2.clone(),
                    n_gen.add(&Nat::small(1)),
                    LOption::none(),
                )?;
                if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e2)?.get().cloned() {
                    push_choice(m, choice_update_gen(c2, &n_gen))?;
                }
            }
        }
        return Ok(());
    }
    let mut curr = e.clone();
    loop {
        let n = get_enode(goal(m), &curr)?;
        if *n.generation() < max_generation {
            let sym = crate::grind::handles::sym(goal(m));
            if let Some(ok) = crate::sym::arith::eval_num::entry_is_offset_q(sym, curr.clone())?
                .get()
                .cloned()
            {
                let (e_arg, k2) = (ok.fst().clone(), ok.snd().clone());
                if let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                    .get()
                    .cloned()
                {
                    if k2 < *k {
                        let c1 = choice_update_gen(c1, n.generation());
                        let cn = List::cons(
                            Cnstr::offset(LOption::none(), p_arg.clone(), k.sub(&k2), e_arg),
                            c1.cnstrs().clone(),
                        );
                        push_choice(m, c1.with_cnstrs(cn))?;
                    } else if k2 == *k {
                        if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e_arg)?.get().cloned() {
                            push_choice(m, choice_update_gen(c2, n.generation()))?;
                        }
                    } else {
                        let e2 = crate::data::vocab::expr3::mk_nat_add(
                            e_arg,
                            crate::data::vocab::expr::mk_nat_lit(k2.sub(k)),
                        );
                        let e2 =
                            crate::sym::canon::sym_canon(crate::grind::handles::sym(goal(m)), e2)?;
                        let e2 = crate::sym::sym_m::share_common(
                            crate::grind::handles::sym(goal(m)),
                            e2,
                        )?;
                        crate::grind::internalize::internalize_impl(
                            goal(m),
                            e2.clone(),
                            n.generation().add(&Nat::small(1)),
                            LOption::none(),
                        )?;
                        if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e2)?.get().cloned() {
                            push_choice(m, choice_update_gen(c2, n.generation()))?;
                        }
                    }
                }
            } else if let Some(k2) = crate::sym::arith::eval_num::entry_eval_nat_q(
                crate::grind::handles::sym(goal(m)),
                curr.clone(),
            )?
            .get()
            .cloned()
                && let Some(c1) = assign_gen_info_q(goal(m), gen_info, c.clone(), e)?
                    .get()
                    .cloned()
                && k2 >= *k
            {
                let e2 = crate::data::vocab::expr::mk_nat_lit(k2.sub(k));
                let e2 = crate::sym::canon::sym_canon(crate::grind::handles::sym(goal(m)), e2)?;
                let e2 = crate::sym::sym_m::share_common(crate::grind::handles::sym(goal(m)), e2)?;
                crate::grind::internalize::internalize_impl(
                    goal(m),
                    e2.clone(),
                    n.generation().add(&Nat::small(1)),
                    LOption::none(),
                )?;
                if let Some(c2) = match_arg_q(goal(m), c1, p_arg, &e2)?.get().cloned() {
                    push_choice(m, choice_update_gen(c2, n.generation()))?;
                }
            }
        }
        curr = get_next(goal(m), &curr)?;
        if curr.ptr_eq(e) {
            return Ok(());
        }
    }
}

/// `getAppsOf p` (private): the internalized applications with `p`'s head.
pub fn get_apps_of(g: &mut GoalM<'_>, p: &Expr) -> Res<LOption<List<Expr>>> {
    if matches!(p.view(), ExprView::Const { .. }) {
        if already_internalized(g, p)? {
            return Ok(LOption::some(List::cons(p.clone(), List::nil())));
        }
        return Ok(LOption::none());
    }
    let key = crate::core::head_index::to_head_index(p.clone());
    Ok(crate::grind::egraph_store::app_map_list(g, &key)
        .flatten()
        .map_or_else(LOption::none, LOption::some))
}

/// `processContinue c p` (private): a multi-pattern's next pattern matched against each
/// application with its head.
pub fn process_continue(m: &mut EMatchM<'_>, c: Choice, p: &Expr) -> Res<()> {
    let max_generation = get_max_generation(m)?;
    if let Some(max_gen_u32) = max_generation
        .to_u64()
        .map(|v| v.min(u32::MAX as u64) as u32)
        && let Some(cands) =
            crate::grind::egraph_store::ematch_continue_candidates(goal(m), p, max_gen_u32)
    {
        for (app, g_u32) in cands {
            if let Some(c2) = match_args_prefix_q(goal(m), c.clone(), p, &app)?
                .get()
                .cloned()
            {
                let g_nat = Nat::from_u64(g_u32 as u64);
                push_choice(m, choice_update_gen(c2, &g_nat))?;
            }
        }
        return Ok(());
    }
    let Some(apps) = get_apps_of(goal(m), p)?.get().cloned() else {
        return Ok(());
    };
    for app in apps.iter() {
        let n = get_enode(goal(m), app)?;
        if *n.generation() < max_generation
            && (n.heq_proofs() || n.self_().ptr_eq(n.congr()))
            && let Some(c2) = match_args_prefix_q(goal(m), c.clone(), p, app)?
                .get()
                .cloned()
        {
            push_choice(m, choice_update_gen(c2, n.generation()))?;
        }
    }
    Ok(())
}

/// `processChoices` (private): the choice stack drained, each choice's next constraint
/// processed, a fully matched choice instantiated.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.processChoices",
    boxed
)]
pub fn process_choices(m: &mut EMatchM<'_>) -> Res<()> {
    let max_generation = get_max_generation(m)?;
    loop {
        let empty = m.inner().with_state(|s| s.choice_stack().is_nil());
        if empty {
            return Ok(());
        }
        crate::env::core_m_ops::check_system(
            crate::grind::handles::core(goal(m)),
            LString::new("ematch"),
        )?;
        if check_max_instances_exceeded(goal(m))? {
            return Ok(());
        }
        let popped = m.inner().with_state(|s| match s.choice_stack().view() {
            lean_types::containers::ListView::Cons { head, tail } => {
                Some((head.clone(), tail.clone()))
            }
            _ => None,
        });
        // `s.choiceStack.head!` on an empty stack cannot happen: the loop checked it.
        let Some((c, rest)) = popped else {
            return Ok(());
        };
        m.inner_mut().state().update(|s| s.with_choice_stack(rest));
        if *c.r#gen() < max_generation {
            let cnstrs = c.cnstrs().clone();
            let first_rest = match cnstrs.view() {
                lean_types::containers::ListView::Cons { head, tail } => {
                    Some((head.clone(), tail.clone()))
                }
                _ => None,
            };
            match first_rest {
                None => {
                    crate::grind::e_match_inst::instantiate_theorem(m, c)?;
                }
                Some((first, rest)) => {
                    let c = c.with_cnstrs(rest);
                    match first.view() {
                        CnstrView::Match { gen_q, pat, e } => {
                            let (gq, p, e) = (gen_q.clone(), pat.clone(), e.clone());
                            process_match(m, c, &gq, &p, &e)?;
                        }
                        CnstrView::Offset { gen_q, pat, k, e } => {
                            let (gq, p, k, e) = (gen_q.clone(), pat.clone(), k.clone(), e.clone());
                            process_offset(m, c, &gq, &p, &k, &e)?;
                        }
                        CnstrView::Continue { pat } => {
                            let p = pat.clone();
                            process_continue(m, c, &p)?;
                        }
                        _ => {}
                    }
                }
            }
        }
    }
}

fn replicate_unassigned(n: &Nat) -> LArray<Expr> {
    let k = n.to_u64().map_or(0, |v| v as usize);
    (0..k).map(|_| unassigned()).collect()
}

fn with_init_app<R>(
    m: &mut EMatchM<'_>,
    app: &Expr,
    f: impl FnOnce(&mut EMatchM<'_>) -> Res<R>,
) -> Res<R> {
    let c = ctx(m).clone().with_init_app(app.clone());
    m.with_ctx(&c, |m| f(m))
}

/// `main p cnstrs` (private): the first pattern matched against each application with its head
/// (modified since the last round when `useMT`), each match's choices processed.
pub fn main(m: &mut EMatchM<'_>, p: &Expr, cnstrs: List<Cnstr>) -> Res<()> {
    let use_mt = ctx(m).use_mt();
    let gmt = goal(m).with_state(|goal| goal.to_goal_state().ematch().gmt().clone());
    if let Some(gmt_u32) = gmt.to_u64().map(|v| v.min(u32::MAX as u64) as u32)
        && let Some(cands) =
            crate::grind::egraph_store::ematch_main_candidates(goal(m), p, use_mt, gmt_u32)
    {
        if cands.is_empty() {
            return Ok(());
        }
        let num_params = ctx(m).thm().num_params().clone();
        let assignment = replicate_unassigned(&num_params);
        for (app, g_u32) in cands {
            if check_max_instances_exceeded(goal(m))? {
                return Ok(());
            }
            let gen0 = Nat::from_u64(g_u32 as u64);
            let (cn, asg) = (cnstrs.clone(), assignment.clone());
            with_init_app(m, &app, |m| {
                let c0 = Choice::mk(
                    cn,
                    gen0,
                    asg,
                    slean_rt::containers::phash_map::raw::mk_empty_entries(),
                );
                if let Some(c) = match_args_prefix_q(goal(m), c0, p, &app)?.get().cloned() {
                    m.inner_mut()
                        .state()
                        .update(|s| s.with_choice_stack(List::cons(c, List::nil())));
                    process_choices(m)?;
                }
                Ok(())
            })?;
        }
        return Ok(());
    }
    let Some(apps) = get_apps_of(goal(m), p)?.get().cloned() else {
        return Ok(());
    };
    let num_params = ctx(m).thm().num_params().clone();
    let assignment = replicate_unassigned(&num_params);
    for app in apps.iter() {
        if check_max_instances_exceeded(goal(m))? {
            return Ok(());
        }
        let n = get_enode(goal(m), app)?;
        if (n.heq_proofs() || n.self_().ptr_eq(n.congr())) && (!use_mt || *n.mt() == gmt) {
            let gen0 = n.generation().clone();
            let (cn, asg) = (cnstrs.clone(), assignment.clone());
            with_init_app(m, app, |m| {
                let c0 = Choice::mk(
                    cn,
                    gen0,
                    asg,
                    slean_rt::containers::phash_map::raw::mk_empty_entries(),
                );
                if let Some(c) = match_args_prefix_q(goal(m), c0, p, app)?.get().cloned() {
                    m.inner_mut()
                        .state()
                        .update(|s| s.with_choice_stack(List::cons(c, List::nil())));
                    process_choices(m)?;
                }
                Ok(())
            })?;
        }
    }
    Ok(())
}

/// `matchEqBwdPat p` (private): a backward equality pattern matched against each equality known
/// false.
pub fn match_eq_bwd_pat(m: &mut EMatchM<'_>, p: &Expr) -> Res<()> {
    let (h, a) = crate::sym::expr_match::safe::spine(p);
    let Some([p_alpha, p_lhs, p_rhs]) =
        crate::sym::expr_match::safe::app_of(&h, &a, EQ_BWD_PATTERN.get(), 3)
    else {
        return Ok(());
    };
    let (p_alpha, p_lhs, p_rhs) = (p_alpha.clone(), p_lhs.clone(), p_rhs.clone());
    let num_params = ctx(m).thm().num_params().clone();
    let assignment = replicate_unassigned(&num_params);
    let use_mt = ctx(m).use_mt();
    let gmt = goal(m).with_state(|goal| goal.to_goal_state().ematch().gmt().clone());
    let false_e = crate::sym::sym_m::get_false_expr(crate::grind::handles::sym(goal(m)))?;
    if let Some(gmt_u32) = gmt.to_u64().map(|v| v.min(u32::MAX as u64) as u32)
        && let Some(cands) =
            crate::grind::egraph_store::ematch_bwd_eq_candidates(goal(m), &false_e, use_mt, gmt_u32)
    {
        for (expr, g_u32) in cands {
            if check_max_instances_exceeded(goal(m))? {
                return Ok(());
            }
            let (h, a) = crate::sym::expr_match::safe::spine(&expr);
            if let Some([alpha, lhs, rhs]) =
                crate::sym::expr_match::safe::app_of(&h, &a, EQ.get(), 3)
            {
                let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
                let c00 = Choice::mk(
                    List::nil(),
                    Nat::from_u64(g_u32 as u64),
                    assignment.clone(),
                    slean_rt::containers::phash_map::raw::mk_empty_entries(),
                );
                if let Some(c0) = match_arg_q(goal(m), c00, &p_alpha, &alpha)?.get().cloned() {
                    for (l, r) in [(&lhs, &rhs), (&rhs, &lhs)] {
                        let Some(c1) = match_arg_q(goal(m), c0.clone(), &p_lhs, l)?.get().cloned()
                        else {
                            continue;
                        };
                        let Some(c2) = match_arg_q(goal(m), c1, &p_rhs, r)?.get().cloned() else {
                            continue;
                        };
                        m.inner_mut()
                            .state()
                            .update(|s| s.with_choice_stack(List::cons(c2, List::nil())));
                        process_choices(m)?;
                    }
                }
            }
        }
        return Ok(());
    }
    let mut curr = false_e.clone();
    loop {
        if check_max_instances_exceeded(goal(m))? {
            return Ok(());
        }
        let n = get_enode(goal(m), &curr)?;
        if (n.heq_proofs() || n.self_().ptr_eq(n.congr())) && (!use_mt || *n.mt() == gmt) {
            let (h, a) = crate::sym::expr_match::safe::spine(n.self_());
            if let Some([alpha, lhs, rhs]) =
                crate::sym::expr_match::safe::app_of(&h, &a, EQ.get(), 3)
            {
                let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
                let c00 = Choice::mk(
                    List::nil(),
                    n.generation().clone(),
                    assignment.clone(),
                    slean_rt::containers::phash_map::raw::mk_empty_entries(),
                );
                if let Some(c0) = match_arg_q(goal(m), c00, &p_alpha, &alpha)?.get().cloned() {
                    for (l, r) in [(&lhs, &rhs), (&rhs, &lhs)] {
                        let Some(c1) = match_arg_q(goal(m), c0.clone(), &p_lhs, l)?.get().cloned()
                        else {
                            continue;
                        };
                        let Some(c2) = match_arg_q(goal(m), c1, &p_rhs, r)?.get().cloned() else {
                            continue;
                        };
                        m.inner_mut()
                            .state()
                            .update(|s| s.with_choice_stack(List::cons(c2, List::nil())));
                        process_choices(m)?;
                    }
                }
            }
        }
        if n.next().ptr_eq(&false_e) {
            return Ok(());
        }
        curr = n.next().clone();
    }
}

/// `instantiateGroundTheorem thm`.
pub fn instantiate_ground_theorem(m: &mut EMatchM<'_>, thm: &EMatchTheorem) -> Res<()> {
    if crate::grind::types_ematch::mark_theorem_instance(
        goal(m),
        thm.proof().clone(),
        LArray::new(),
    )? {
        let proof = crate::grind::emt_misc::ematch_theorem_get_proof_with_fresh_mvar_levels(
            crate::grind::handles::meta(goal(m)),
            thm,
        )?;
        crate::grind::e_match_add::add_new_instance(
            m,
            thm.clone(),
            proof,
            &Nat::small(0),
            List::nil(),
            &slean_rt::containers::phash_map::raw::mk_empty_entries(),
        )?;
    }
    Ok(())
}

/// `ematchTheorem thm`: the theorem's patterns matched (a single pattern, a multi-pattern in
/// order, or with `useMT` each pattern first in turn).
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.ematchTheorem", boxed)]
pub fn ematch_theorem(m: &mut EMatchM<'_>, thm: EMatchTheorem) -> Res<()> {
    if check_max_instances_exceeded(goal(m))? {
        return Ok(());
    }
    if thm.num_params().is_zero() {
        return instantiate_ground_theorem(m, &thm);
    }
    let c = ctx(m).clone().with_thm(thm.clone());
    m.with_ctx(&c, |m| {
        let ps: Vec<Expr> = thm.patterns().iter().cloned().collect();
        let use_mt = ctx(m).use_mt();
        match (ps.as_slice(), use_mt) {
            ([p], _) => {
                if is_eq_bwd_pattern(p) {
                    match_eq_bwd_pat(m, p)
                } else {
                    main(m, p, List::nil())
                }
            }
            ([p, rest @ ..], false) => {
                let cs = List::from_vec(rest.iter().map(|q| Cnstr::r#continue(q.clone())).collect());
                main(m, p, cs)
            }
            ([_, ..], true) => {
                // `tryAll ps []`
                let mut done: Vec<Cnstr> = Vec::new();
                for (i, p) in ps.iter().enumerate() {
                    let mut cs: Vec<Cnstr> = done.iter().rev().cloned().collect();
                    cs.extend(ps[i + 1..].iter().map(|q| Cnstr::r#continue(q.clone())));
                    main(m, p, List::from_vec(cs))?;
                    done.insert(0, Cnstr::r#continue(p.clone()));
                }
                Ok(())
            }
            _ => panic_m(
                "PANIC at Lean.Meta.Grind.EMatch.ematchTheorem Lean.Meta.Tactic.Grind.EMatch:942:22: unreachable code has been reached",
            ),
        }
    })
}

/// `ematchTheorems thms`.
pub fn ematch_theorems(m: &mut EMatchM<'_>, thms: &lean_obj::Obj) -> Res<()> {
    let thms: Vec<EMatchTheorem> = slean_rt::containers::PersistentArrayExt::foldl(
        lean_types::lean::data::persistent_array::PersistentArray::<EMatchTheorem>::cast_ref(thms),
        Vec::new(),
        |mut v, t| {
            v.push(t.clone());
            v
        },
    );
    for t in thms {
        ematch_theorem(m, t)?;
    }
    Ok(())
}

/// `markTheoremInstanceProof proof uniqueId` (private): the proof under the instance's mark
/// (`Expr.mdata (KVMap.empty.insert thmInstanceKey uniqueId) proof`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.markTheoremInstanceProof"
)]
pub fn mark_theorem_instance_proof(proof: Expr, unique_id: Name) -> Expr {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi, KVMap, KVMapApi};
    let empty = KVMap::mk(lean_types::List::nil());
    let d = crate::data::data::kv_map::insert(
        empty,
        THM_INSTANCE_KEY.get().clone(),
        DataValue::of_name(unique_id),
    );
    Expr::mdata(d, proof)
}

/// `isTheoremInstanceProof? proof`: the instance's mark.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.isTheoremInstanceProof?", boxed)]
pub fn is_theorem_instance_proof_q(proof: &Expr) -> LOption<Name> {
    let ExprView::Mdata { data_0: data, .. } = proof.view() else {
        return LOption::none();
    };
    match crate::data::data::kv_map::find(data, THM_INSTANCE_KEY.get()).get() {
        Some(v) => match v.view() {
            lean_types::lean::data::kv_map::DataValueView::OfName { v } => LOption::some(v.clone()),
            _ => LOption::none(),
        },
        None => LOption::none(),
    }
}

#[allow(dead_code)]
fn _assert_types(_: SearchState) {}

/// `isCandidate`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.isCandidate",
    boxed
)]
pub fn entry_is_candidate(n: &ENode, p_fn: &Expr, p_num_args: &Nat, max_generation: &Nat) -> bool {
    is_candidate(
        n,
        p_fn,
        p_num_args.to_u64().map_or(usize::MAX, |v| v as usize),
        max_generation,
    )
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `matchArg?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?",
    boxed
)]
pub fn entry_match_arg_q(
    g: &mut GoalM<'_>,
    c: Choice,
    p_arg: Expr,
    e_arg: Expr,
) -> Res<LOption<Choice>> {
    match_arg_q(g, c, &p_arg, &e_arg)
}
/// `Choice.updateGen`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.Choice.updateGen"
)]
pub fn entry_choice_update_gen(c: Choice, r#gen: Nat) -> Choice {
    choice_update_gen(c, &r#gen)
}
/// `matchArgs?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?",
    boxed
)]
pub fn entry_match_args_q(g: &mut GoalM<'_>, c: Choice, p: Expr, e: Expr) -> Res<LOption<Choice>> {
    match_args_q(g, c, &p, &e)
}
/// `matchArgsPrefix?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgsPrefix?",
    boxed
)]
pub fn entry_match_args_prefix_q(
    g: &mut GoalM<'_>,
    c: Choice,
    p: Expr,
    e: Expr,
) -> Res<LOption<Choice>> {
    match_args_prefix_q(g, c, &p, &e)
}
/// `assignGenInfo?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assignGenInfo?",
    boxed
)]
pub fn entry_assign_gen_info_q(
    g: &mut GoalM<'_>,
    gen_info: &LOption<GenPatternInfo>,
    c: Choice,
    x: Expr,
) -> Res<LOption<Choice>> {
    assign_gen_info_q(g, gen_info, c, &x)
}
/// `processMatch`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.processMatch",
    boxed
)]
pub fn entry_process_match(
    m: &mut EMatchM<'_>,
    c: Choice,
    gen_info: &LOption<GenPatternInfo>,
    p: Expr,
    e: Expr,
) -> Res<()> {
    process_match(m, c, gen_info, &p, &e)
}
/// `processOffset`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.processOffset",
    boxed
)]
pub fn entry_process_offset(
    m: &mut EMatchM<'_>,
    c: Choice,
    gen_info: &LOption<GenPatternInfo>,
    p_arg: Expr,
    k: &Nat,
    e: Expr,
) -> Res<()> {
    process_offset(m, c, gen_info, &p_arg, k, &e)
}
/// `getAppsOf`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.getAppsOf", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_get_apps_of(g: &mut GoalM<'_>, p: Expr) -> Res<LOption<List<Expr>>> {
    get_apps_of(g, &p)
}
/// `processContinue`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.processContinue",
    boxed
)]
pub fn entry_process_continue(m: &mut EMatchM<'_>, c: Choice, p: Expr) -> Res<()> {
    process_continue(m, c, &p)
}
/// `main`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.main",
    boxed
)]
pub fn entry_main(m: &mut EMatchM<'_>, p: Expr, cnstrs: List<Cnstr>) -> Res<()> {
    main(m, &p, cnstrs)
}
/// `matchEqBwdPat`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchEqBwdPat",
    boxed
)]
pub fn entry_match_eq_bwd_pat(m: &mut EMatchM<'_>, p: &Expr) -> Res<()> {
    match_eq_bwd_pat(m, p)
}
/// `instantiateGroundTheorem`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.instantiateGroundTheorem", boxed)]
pub fn entry_instantiate_ground_theorem(m: &mut EMatchM<'_>, thm: EMatchTheorem) -> Res<()> {
    instantiate_ground_theorem(m, &thm)
}
/// `ematchTheorems`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.ematchTheorems", boxed)]
pub fn entry_ematch_theorems(m: &mut EMatchM<'_>, thms: lean_obj::Obj) -> Res<()> {
    ematch_theorems(m, &thms)
}

/// `assignmentToMessageData assignment` (private): the assignment last-first, `_` for the
/// unassigned slots.
pub fn assignment_to_message_data(
    assignment: &LArray<Expr>,
) -> Vec<lean_types::lean::message::MessageData> {
    let u = unassigned();
    let v: Vec<&Expr> = assignment.iter().collect();
    v.into_iter()
        .rev()
        .map(|e| {
            if e.ptr_eq(&u) {
                crate::m!("_")
            } else {
                crate::m!(e.clone())
            }
        })
        .collect()
}

/// `assignmentToMessageData`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assignmentToMessageData"
)]
pub fn entry_assignment_to_message_data(
    assignment: LArray<Expr>,
) -> LArray<lean_types::lean::message::MessageData> {
    let assignment = &assignment;
    LArray::from_vec(assignment_to_message_data(assignment))
}

static UNASSIGNED_EXPR: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(UNASSIGNED_NAME.get().clone(), List::nil()));
static DELAYED_EQ_PROOF_EXPR: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(DELAYED_EQ_PROOF_NAME.get().clone(), List::nil()));

/// `thmInstanceKey` (private, `EMatch.lean`): `` `_grind_thm_instance ``, for its global port.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.thmInstanceKey",
    module = "Lean.Meta.Tactic.Grind.EMatch"
)]
pub fn thm_instance_key() -> lean_types::init::prelude::Name {
    THM_INSTANCE_KEY.get().clone()
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__", module = "Lean.Meta.Tactic.Grind.EMatch")] pub c_l_lean_meta_grind_ematch_doelemreportematchissue_x21 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_18();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_0 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_0" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_1 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_1" = {
        let x_1 = s("EMatch");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_10 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_10" = {
        let x_1 = s("interpolatedStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_11 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_11" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_10();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_12 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_12" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_13 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_13" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_12();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_14 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_13();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_15 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_15" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_14();
        let x_2 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_11();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_16 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_16" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_14();
        let x_2 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_15();
        let x_3 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_9();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_17 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_17" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_16();
        let x_2 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_7();
        let x_3 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_18 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_18" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_17();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_3();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_2 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_2" = {
        let x_1 = s("doElemReportEMatchIssue!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_3 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_3" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_2();
        let x_2 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_1();
        let x_3 = c_l_private_lean_meta_tactic_grind_ematch_0_lean_meta_grind_ematch_annotatematcheqntype_lam_0_closed_3();
        let x_4 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_0();
        let x_5 = c_l_private_lean_meta_tactic_grind_ematch_0_lean_meta_grind_ematch_annotatematcheqntype_lam_0_closed_2();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_4 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_5 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_5" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_6 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_6" = {
        let x_1 = s("reportEMatchIssue!");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_7 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_7" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_8 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_8" = {
        let x_1 = s("orelse");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_9 "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__._closed_9" = {
        let x_1 = c_l_lean_meta_grind_ematch_doelemreportematchissue_x21_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ematch_0_lean_meta_grind_ematch_annotatematcheqntype_lam_0_closed_2 "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.annotateMatchEqnType._lam_0._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ematch_0_lean_meta_grind_ematch_annotatematcheqntype_lam_0_closed_3 "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.annotateMatchEqnType._lam_0._closed_3" = {
        let x_1 = s("Grind");
        x_1
    } }
}
