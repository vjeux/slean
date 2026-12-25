//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Proof.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the proof of `a = b` (or `a ≍ b`) for two terms of one equivalence
//! class, read off the E-graph's proof forest, with the congruence proofs its placeholder edges
//! stand for.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::core::rt::core_m::one_deeper;
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, core, get_enode, grind, meta, panic_goal, throw_error, with_core_ctx,
};
use crate::grind::meta_calls::infer_type;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::FunInfo;
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List, Option as LOption};
use slean_base::hash::table::FxHashMap;
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::node_flag;
use slean_meta_arena::grind::proof::{Part, Plan, Rule};

names! {
    EQ = "Eq";
    NESTED_PROOF = "Lean.Grind.nestedProof";
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable";
    NESTED_PROOF_CONGR = "Lean.Grind.nestedProof_congr";
    NESTED_DECIDABLE_CONGR = "Lean.Grind.nestedDecidable_congr";
    HEQ_CONGR = "Lean.Grind.heq_congr";
    EQ_CONGR = "Lean.Grind.eq_congr";
    HEQ_CONGR_SYMM = "Lean.Grind.heq_congr'";
    EQ_CONGR_SYMM = "Lean.Grind.eq_congr'";
    X = "x";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Proof";

fn app_parts(e: &Expr) -> Option<(&Expr, &Expr)> {
    match e.view() {
        ExprView::App { r#fn, arg } => Some((r#fn, arg)),
        _ => None,
    }
}

fn app_fn_arg(e: &Expr) -> (Expr, Expr) {
    let (f, a) = app_parts(e).expect("an application");
    (f.clone(), a.clone())
}

/// `e.getAppFn` and `e.getAppNumArgs`.
fn app_fn_num_args(e: &Expr) -> (Expr, usize) {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    (f.clone(), n)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// v4.37's Proof.lean has one more line from line 241 on (`mkCongrProofFunCC.go`'s comment): the
/// panic positions after it, one further down.
const DL: u32 = 0;

/// `GoalM` while it reads a proof off the E-graph. The engine makes the steps found, in one question ([`Plan`]): at the end,
/// where there are many, and before code runs in between that asks `Meta` or ends the proof.
struct ProofM<'g, 'a> {
    g: &'g mut GoalM<'a>,
    found: &'g mut Found,
}

#[derive(Default)]
struct Found {
    plan: Plan,
    /// The terms that the steps name, and those that they made.
    terms: Vec<Expr>,
    /// The places of the first ones, by address.
    at: FxHashMap<usize, u32>,
    /// Whether each step is made where it's found: what `Meta` traces shows them in turn.
    traced: bool,
}

impl<'a> ProofM<'_, 'a> {
    /// The term `e`, for a step.
    fn given(&mut self, e: &Expr) -> Part {
        let terms = &mut self.found.terms;
        let at = self.found.at.entry(e.as_obj().addr());
        Part::Given(*at.or_insert_with(|| {
            terms.push(e.clone());
            terms.len() as u32 - 1
        }))
    }

    /// What the step `rule` makes.
    fn step(&mut self, rule: Rule) -> Res<Part> {
        let part = self.found.plan.add(rule);
        if self.found.traced || self.found.plan.is_full() {
            self.lean()?;
        }
        Ok(part)
    }

    /// `f args…`
    fn apply(&mut self, f: Expr, args: impl IntoIterator<Item = Part>) -> Res<Part> {
        let f = self.given(&f);
        self.step(Rule::Apply(f, args.into_iter().collect()))
    }

    /// `GoalM` once every step found is made, as Lean's code has it there.
    fn lean(&mut self) -> Res<&mut GoalM<'a>> {
        let Found { plan, terms, .. } = &mut *self.found;
        if !plan.is_made() {
            let made = crate::meta::arena::make_proofs(meta(self.g), plan, terms)?;
            plan.made(terms.len() as u32);
            terms.extend(made);
        }
        Ok(self.g)
    }

    /// `r`, whose exception comes after those of the steps found.
    fn after_the_steps<T>(&mut self, r: Res<T>) -> Res<T> {
        if r.is_err() {
            self.lean()?;
        }
        r
    }

    /// `withIncRecDepth f`
    fn deeper(&mut self, f: impl FnOnce(&mut ProofM<'_, '_>) -> Res<Part>) -> Res<Part> {
        let deeper = one_deeper(core(self.g).ctx());
        let deeper = self.after_the_steps(deeper)?;
        let found = &mut *self.found;
        with_core_ctx(self.g, &deeper, |g| {
            found.plan.deeper += 1;
            let mut g = ProofM { g, found };
            let r = f(&mut g);
            g.found.plan.deeper -= 1;
            r
        })
    }

    /// `getFunInfo f`
    fn fun_info(&mut self, f: &Expr) -> Res<FunInfo> {
        match crate::meta::fun_info::known_fun_info(meta(self.g), f) {
            Some(info) => Ok(info),
            None => crate::meta::fun_info::get_fun_info(meta(self.lean()?), f, None),
        }
    }

    /// `mkHCongrWithArity f numArgs`
    fn hcongr(&mut self, f: &Expr, num_args: usize) -> Res<CongrTheorem> {
        use crate::grind::types_misc::{known_hcongr, mk_hcongr_with_arity};
        let num_args = Nat::small(num_args);
        match known_hcongr(grind(self.g), f, &num_args) {
            Some(thm) => Ok(thm),
            None => mk_hcongr_with_arity(grind(self.lean()?), f.clone(), num_args),
        }
    }
}

/// The proof that `f` reads off the E-graph.
fn read_proof(g: &mut GoalM<'_>, f: impl FnOnce(&mut ProofM<'_, '_>) -> Res<Part>) -> Res<Expr> {
    let found = &mut Found {
        traced: crate::meta::arena::is_traced(meta(g)),
        ..Found::default()
    };
    let mut g = ProofM { g, found };
    let part = f(&mut g)?;
    g.lean()?;
    Ok(found.terms.swap_remove(found.plan.place(part) as usize))
}

fn panics<T>(g: &mut ProofM<'_, '_>, report: &str) -> Res<T> {
    panic_goal(g.lean()?, report)
}

fn unreachable_at<T>(g: &mut ProofM<'_, '_>, decl: &str, line: u32, col: u32) -> Res<T> {
    let report =
        format!("PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached");
    panics(g, &report)
}

/// `findCommonPrefix a b` (private).
fn find_common_prefix(a: &Expr, b: &Expr) -> Option<(Expr, usize)> {
    if a.ptr_eq(b) {
        return Some((a.clone(), 0));
    }
    match (app_parts(a), app_parts(b)) {
        (Some((fa, _)), Some((fb, _))) => find_common_prefix(fa, fb).map(|(f, n)| (f, n + 1)),
        _ => None,
    }
}

/// `flipProof h flipped heq` (private).
fn flip_proof(g: &mut ProofM<'_, '_>, h: Expr, flipped: bool, heq: bool) -> Res<Part> {
    let h = g.given(&h);
    match flipped || heq {
        true => g.step(Rule::Flip(h, flipped, heq)),
        false => Ok(h),
    }
}

/// `mkTrans' h₁ h₂ heq` (private).
fn mk_trans_opt(g: &mut ProofM<'_, '_>, h1: Option<Part>, h2: Part, heq: bool) -> Res<Part> {
    match h1 {
        None => Ok(h2),
        Some(h1) => g.step(Rule::Trans(h1, h2, heq)),
    }
}

/// `mkEqOfHEqIfNeeded h heq` (private).
fn mk_eq_of_heq_if_needed(g: &mut ProofM<'_, '_>, h: Part, heq: bool) -> Res<Part> {
    match heq {
        true => Ok(h),
        false => g.step(Rule::EqOfHEq(h)),
    }
}

/// `if heq then mkHEqOfEq h else return h`
fn mk_heq_of_eq_if(g: &mut ProofM<'_, '_>, h: Part, heq: bool) -> Res<Part> {
    match heq {
        true => g.step(Rule::HEqOfEq(h)),
        false => Ok(h),
    }
}

/// `getENode e`, which throws for a term that has no node.
fn no_enode<T>(g: &mut ProofM<'_, '_>, terms: [&Expr; 2]) -> Res<T> {
    let g = g.lean()?;
    for e in terms {
        get_enode(g, e.clone())?;
    }
    unreachable!("one of them has no node")
}

/// `isCongrDefaultProofTarget lhs rhs f g numArgs` (private).
fn is_congr_default_proof_target(
    g: &mut ProofM<'_, '_>,
    lhs: &Expr,
    rhs: &Expr,
    (f, gf): (&Expr, &Expr),
    num_args: usize,
) -> Res<bool> {
    if !f.ptr_eq(gf) {
        return Ok(false);
    }
    let info = g.fun_info(f)?;
    let params = info.param_info();
    let (mut l, mut r, mut i) = (lhs, rhs, num_args);
    while let Some((lf, la)) = app_parts(l) {
        let (rf, ra) = app_parts(r).expect("as many arguments");
        i = i.saturating_sub(1);
        // (A parameter that others depend on can't be changed by `congrArg`, nor one that nothing is known of.)
        if !la.ptr_eq(ra) && params.get(i).is_none_or(|p| p.has_fwd_deps()) {
            return Ok(false);
        }
        (l, r) = (lf, rf);
    }
    Ok(true)
}

/// `mkNestedProofCongr`/`mkNestedDecidableCongr` (private), of `nestedProof p hp` and `nestedProof q hq`.
fn mk_nested_congr(
    g: &mut ProofM<'_, '_>,
    lhs: &Expr,
    rhs: &Expr,
    heq: bool,
    thm: &Name,
) -> Res<Part> {
    let parts = |e: &Expr| {
        let (f, h) = app_fn_arg(e);
        (app_fn_arg(&f).1, h)
    };
    let ((p, hp), (q, hq)) = (parts(lhs), parts(rhs));
    let hpq = mk_eq_proof_core(g, &p, &q, false)?;
    let [p, q, hp, hq] = [p, q, hp, hq].map(|e| g.given(&e));
    let h = g.apply(Expr::r#const(thm.clone(), List::nil()), [p, q, hpq, hp, hq])?;
    mk_eq_of_heq_if_needed(g, h, heq)
}

/// The parts of `f@Eq α a b`.
fn eq_parts(e: &Expr) -> Option<(List<Level>, Expr, Expr, Expr)> {
    let (head, args) = spine(e);
    let [alpha, a, b] = app_of(&head, &args, EQ.get(), 3)? else {
        return None;
    };
    let ExprView::Const { us, .. } = head.view() else {
        return None;
    };
    Some((us.clone(), alpha.clone(), a.clone(), b.clone()))
}

/// `mkEqCongrProof lhs rhs`: `(a₁ = b₁) = (a₂ = b₂)` from `a₁ = a₂` and `b₁ = b₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqCongrProof", boxed)]
pub fn mk_eq_congr_proof(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<Expr> {
    read_proof(g, |g| mk_eq_congr_proof_core(g, &lhs, &rhs, false))
}

/// `mkEqCongrSymmProof lhs rhs`: `(a₁ = b₁) = (a₂ = b₂)` from `a₁ = b₂` and `b₁ = a₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqCongrSymmProof", boxed)]
pub fn mk_eq_congr_symm_proof(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<Expr> {
    read_proof(g, |g| mk_eq_congr_proof_core(g, &lhs, &rhs, true))
}

fn mk_eq_congr_proof_core(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, symm: bool) -> Res<Part> {
    g.deeper(|g| {
        let (decl, line1, line2) = match symm {
            true => ("Lean.Meta.Grind.mkEqCongrSymmProof", 153, 154),
            false => ("Lean.Meta.Grind.mkEqCongrProof", 143, 144),
        };
        let Some((us, a1t, a1, b1)) = eq_parts(lhs) else {
            return unreachable_at(g, decl, line1, 36);
        };
        let Some((_, a2t, a2, b2)) = eq_parts(rhs) else {
            return unreachable_at(g, decl, line2, 34);
        };
        let (x, y) = if symm { (&b2, &a2) } else { (&a2, &b2) };
        let ok = crate::grind::goal_types::is_eqv(g.g, &a1, x)?
            && crate::grind::goal_types::is_eqv(g.g, &b1, y)?;
        if !ok {
            let msg = if symm {
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.0 ).hasSameRoot a₁ b₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.1 ).hasSameRoot b₁ a₂\n    "
            } else {
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.0 ).hasSameRoot a₁ a₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.1 ).hasSameRoot b₁ b₂\n    "
            };
            let line = line2 + 1;
            let report = format!("PANIC at {decl} {MODULE}:{line}:4: assertion violation: {msg}");
            return panics(g, &report);
        }
        let heq = !a1t.ptr_eq(&a2t);
        let h1 = mk_eq_proof_core(g, &a1, x, heq)?;
        let h2 = mk_eq_proof_core(g, &b1, y, heq)?;
        let thm = match (heq, symm) {
            (true, true) => HEQ_CONGR_SYMM.get(),
            (true, false) => HEQ_CONGR.get(),
            (false, true) => EQ_CONGR_SYMM.get(),
            (false, false) => EQ_CONGR.get(),
        };
        let types = [&a1t, &a2t].into_iter().take(1 + usize::from(heq));
        let args = types.chain([&a1, &b1, &a2, &b2]).map(|e| g.given(e));
        let args: Vec<Part> = args.chain([h1, h2]).collect();
        g.apply(Expr::r#const(thm.clone(), us), args)
    })
}

/// `mkCongrDefaultProof lhs rhs heq` (private): `congr`, `congrFun` and `congrArg`.
fn mk_congr_default_proof(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Part> {
    fn go(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr) -> Res<Option<Part>> {
        let Some((lf, a1)) = app_parts(lhs) else {
            return Ok(None);
        };
        let (rf, a2) = app_parts(rhs).expect("as many arguments");
        let of_f = go(g, lf, rf)?;
        let rule = match (of_f, a1.ptr_eq(a2)) {
            (None, true) => return Ok(None),
            (Some(proof), true) => Rule::CongrFun(proof, g.given(a1)),
            (Some(proof), false) => Rule::Congr(proof, mk_eq_proof_core(g, a1, a2, false)?),
            (None, false) => {
                let h = mk_eq_proof_core(g, a1, a2, false)?;
                Rule::CongrArg(g.given(lf), h)
            }
        };
        g.step(rule).map(Some)
    }
    let r = match go(g, lhs, rhs)? {
        Some(r) => r,
        None => {
            g.lean()?;
            g.given(&crate::data::panic::option_expr(&LOption::none()))
        }
    };
    mk_heq_of_eq_if(g, r, heq)
}

/// `mkHCongrProofHelper thm lhs rhs i` (private).
fn mk_hcongr_proof_helper(
    g: &mut ProofM<'_, '_>,
    thm: &CongrTheorem,
    lhs: &Expr,
    rhs: &Expr,
    i: usize,
) -> Res<Part> {
    if i == 0 {
        return Ok(g.given(thm.proof()));
    }
    let i = i - 1;
    let (lf, a1) = app_fn_arg(lhs);
    let (rf, a2) = app_fn_arg(rhs);
    let proof = mk_hcongr_proof_helper(g, thm, &lf, &rf, i)?;
    let kind = thm.arg_kinds().get(i).map(|k| k.get());
    let h = mk_eq_proof_core(g, &a1, &a2, kind == Some(CongrArgKind::Heq))?;
    let args = [g.given(&a1), g.given(&a2), h];
    g.step(Rule::Apply(proof, args.into_iter().collect()))
}

/// `mkHCongrProof' f g numArgs lhs rhs heq` (private).
fn mk_hcongr_proof_prime(
    g: &mut ProofM<'_, '_>,
    (f, gf): (&Expr, &Expr),
    num_args: usize,
    lhs: &Expr,
    rhs: &Expr,
    heq: bool,
) -> Res<Part> {
    let thm = g.hcongr(f, num_args)?;
    if thm.arg_kinds().len() != num_args {
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkHCongrProof' {MODULE}:198:4: assertion violation: thm.argKinds.size == numArgs\n    "
        );
        return panics(g, &report);
    }
    let proof = mk_hcongr_proof_helper(g, &thm, lhs, rhs, num_args)?;
    if f.ptr_eq(gf) {
        return mk_eq_of_heq_if_needed(g, proof, heq);
    }
    let motive = {
        let g = g.lean()?;
        let x_name = crate::env::core_m_ops::mk_fresh_user_name(
            crate::grind::handles::core(g),
            X.get().clone(),
        )?;
        let f_ty = infer_type(meta(g), f.clone())?;
        let rhs_args = crate::data::vocab::expr_odb::entries::get_app_args_n(
            rhs.clone(),
            Nat::small(num_args),
        );
        meta(g).with_local_decl(x_name, BinderInfo::Default, f_ty, |m, x| {
            let body = crate::meta::app_builder::exports::mk_heq(
                m,
                lhs.clone(),
                rhs_args.iter().cloned().fold(x.clone(), Expr::app),
            )?;
            crate::meta::binding::exports::mk_lambda_fvars(
                m,
                &LArray::from_vec(vec![x]),
                body,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )
        })?
    };
    let f_eq = mk_eq_proof_core(g, f, gf, false)?;
    let motive = g.given(&motive);
    let proof = g.step(Rule::NdRec(motive, proof, f_eq))?;
    mk_eq_of_heq_if_needed(g, proof, heq)
}

/// `mkHCongrProof lhs rhs heq` (private).
fn mk_hcongr_proof(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Part> {
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkHCongrProof {MODULE}:219:4: assertion violation: rhs.getAppNumArgs == numArgs\n    "
        );
        return panics(g, &report);
    }
    let info = g.fun_info(&f)?;
    if info.param_info().len() < num_args {
        let unsupported = |g: &mut ProofM<'_, '_>| {
            throw_error(
                g.lean()?,
                m!(
                    "`grind` currently cannot build congruence proofs for over-applied terms such as",
                    indent_expr(lhs),
                    "\nand",
                    indent_expr(rhs)
                ),
            )
        };
        let Some((f2, n2)) = find_common_prefix(lhs, rhs) else {
            return unsupported(g);
        };
        // (What the steps throw isn't caught.)
        g.lean()?;
        let thm = match g.hcongr(&f2, n2) {
            Ok(thm) => thm,
            Err(ex)
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone()) =>
            {
                return Err(ex);
            }
            Err(_) => return unsupported(g),
        };
        let proof = mk_hcongr_proof_helper(g, &thm, lhs, rhs, n2)?;
        return mk_eq_of_heq_if_needed(g, proof, heq);
    }
    mk_hcongr_proof_prime(g, (&f, &gf), num_args, lhs, rhs, heq)
}

/// `mkCongrProofFunCC lhs rhs heq` (private).
fn mk_congr_proof_fun_cc(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Part> {
    const DECL: &str =
        "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProofFunCC.go";
    let (mut e1, mut e2, mut num_args) = (lhs, rhs, 0usize);
    loop {
        let Some((f, _)) = app_parts(e1) else {
            return unreachable_at(g, DECL, 236, 27);
        };
        let Some((gf, _)) = app_parts(e2) else {
            return unreachable_at(g, DECL, 237, 27);
        };
        num_args += 1;
        // From v4.37 `hasSameTypeI`: the same choices as `isCongruentCheck.go`, which accepted this
        // congruence.
        let same = f.ptr_eq(gf)
            || crate::grind::goal_types::has_same_type(meta(g.lean()?), f.clone(), gf.clone())?;
        if same {
            return mk_hcongr_proof_prime(g, (f, gf), num_args, lhs, rhs, heq);
        }
        (e1, e2) = (f, gf);
    }
}

/// `mkCongrProof lhs rhs heq` (private).
fn mk_congr_proof(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Part> {
    if let ExprView::ForallE {
        binder_type: p1,
        body: q1,
        ..
    } = lhs.view()
    {
        let ExprView::ForallE {
            binder_type: p2,
            body: q2,
            ..
        } = rhs.view()
        else {
            return unreachable_at(
                g,
                "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProof",
                250 + DL,
                38,
            );
        };
        let terms = [p1, p2, q1, q2].map(|e| g.given(e));
        let u = g.step(Rule::Level(terms[0]))?;
        let v = g.step(Rule::Level(terms[2]))?;
        let hp = mk_eq_proof_core(g, p1, p2, false)?;
        let hq = mk_eq_proof_core(g, q1, q2, false)?;
        let [p1, p2, q1, q2] = terms;
        return g.step(Rule::Implies([u, v], [p1, p2, q1, q2, hp, hq]));
    }
    let use_fun_cc = crate::grind::goal_types::use_fun_cc(g.g, lhs);
    if g.after_the_steps(use_fun_cc)? {
        return mk_congr_proof_fun_cc(g, lhs, rhs, heq);
    }
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        let line = 260 + DL;
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkCongrProof {MODULE}:{line}:6: assertion violation: rhs.getAppNumArgs == numArgs\n      "
        );
        return panics(g, &report);
    }
    let both = |n, c: &Name| num_args == n && is_const_of(&f, c) && is_const_of(&gf, c);
    if both(2, NESTED_PROOF.get()) {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_PROOF_CONGR.get())
    } else if both(2, NESTED_DECIDABLE.get()) {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_DECIDABLE_CONGR.get())
    } else if both(3, EQ.get()) {
        let r = mk_eq_congr_proof_core(g, lhs, rhs, false)?;
        mk_heq_of_eq_if(g, r, heq)
    } else if is_congr_default_proof_target(g, lhs, rhs, (&f, &gf), num_args)? {
        mk_congr_default_proof(g, lhs, rhs, heq)
    } else {
        mk_hcongr_proof(g, lhs, rhs, heq)
    }
}

/// `realizeEqProof lhs rhs h flipped heq` (private): a placeholder edge's congruence proof, or
/// the stored proof oriented.
fn realize_eq_proof(
    g: &mut ProofM<'_, '_>,
    lhs: &Expr,
    rhs: &Expr,
    h: Expr,
    flipped: bool,
    heq: bool,
) -> Res<Part> {
    use crate::grind::types_misc::{congr_placeholder_proof, eq_congr_symm_placeholder_proof};
    let eqv = |a: &Expr, b: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), b.obj());
    if eqv(&h, &congr_placeholder_proof()) {
        mk_congr_proof(g, lhs, rhs, heq)
    } else if eqv(&h, &eq_congr_symm_placeholder_proof()) {
        let r = mk_eq_congr_proof_core(g, lhs, rhs, true)?;
        mk_heq_of_eq_if(g, r, heq)
    } else {
        flip_proof(g, h, flipped, heq)
    }
}

/// The next term on `e`'s path to the root, the proof of the edge to it, and whether that is flipped. `decl` and `lines`: who asks
/// and where it expects the two (private).
fn proof_edge(
    g: &mut ProofM<'_, '_>,
    e: &Expr,
    decl: &str,
    lines: [u32; 2],
) -> Res<(Expr, Expr, bool)> {
    let Some((target, proof, flipped)) = crate::grind::egraph_store::proof_step(g.g, e) else {
        return no_enode(g, [e, e]);
    };
    let Some(target) = target else {
        return unreachable_at(g, decl, lines[0] + DL, 35);
    };
    let Some(proof) = proof else {
        return unreachable_at(g, decl, lines[1] + DL, 29);
    };
    Ok((target, proof, flipped))
}

/// `mkProofTo lhs common acc heq` (private): `acc : lhs₀ = lhs` extended to `lhs₀ = common`.
fn mk_proof_to(g: &mut ProofM<'_, '_>, lhs: &Expr, common: &Expr, heq: bool) -> Res<Option<Part>> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofTo";
    let (mut lhs, mut acc) = (lhs.clone(), None);
    while !lhs.ptr_eq(common) {
        let (target, h, flipped) = proof_edge(g, &lhs, DECL, [287, 288])?;
        let h = realize_eq_proof(g, &lhs, &target, h, flipped, heq)?;
        acc = Some(mk_trans_opt(g, acc, h, heq)?);
        lhs = target;
    }
    Ok(acc)
}

/// `mkProofFrom rhs common lhsEqCommon? heq` (private): `lhs = common` extended to `lhs = rhs`.
fn mk_proof_from(
    g: &mut ProofM<'_, '_>,
    rhs: &Expr,
    common: &Expr,
    lhs_eq_common: Option<Part>,
    heq: bool,
) -> Res<Option<Part>> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofFrom";
    // (Lean's calls itself for the rest of the path before it adds an edge: the edges' proofs come first.)
    let (mut rhs, mut edges) = (rhs.clone(), Vec::new());
    while !rhs.ptr_eq(common) {
        let (target, h, flipped) = proof_edge(g, &rhs, DECL, [299, 300])?;
        edges.push(realize_eq_proof(g, &target, &rhs, h, !flipped, heq)?);
        rhs = target;
    }
    let mut acc = lhs_eq_common;
    for h in edges.into_iter().rev() {
        acc = Some(mk_trans_opt(g, acc, h, heq)?);
    }
    Ok(acc)
}

/// `mkEqProofCore lhs rhs heq` (private): `lhs = rhs` (`lhs ≍ rhs` when `heq`).
fn mk_eq_proof_core(g: &mut ProofM<'_, '_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Part> {
    if lhs.ptr_eq(rhs) {
        let a = g.given(lhs);
        return g.step(Rule::Refl(a, heq));
    }
    let info = crate::grind::egraph_store::with_goal_egraph_ref(g.g, |eg| {
        let l = eg.core.find(lhs.as_obj().addr())?;
        let r = eg.core.find(rhs.as_obj().addr())?;
        let root = eg.core.root_of(l);
        let common = (root == eg.core.root_of(r)).then(|| eg.core.common(l, r));
        let term = |id: NodeId| eg.exprs[id.0 as usize].clone();
        let heq_proofs = eg.core.node(root).has_flag(node_flag::HEQ_PROOFS);
        Some((heq_proofs, common.map(|c| c.map(term))))
    });
    let Some((heq_proofs, common)) = info else {
        return no_enode(g, [lhs, rhs]);
    };
    let Some(common) = common else {
        let line = 318 + DL;
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkEqProofCore {MODULE}:{line}:4: assertion violation: isSameExpr n₁.root n₂.root\n    "
        );
        return panics(g, &report);
    };
    let Some(common) = common else {
        const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.findCommon";
        return unreachable_at(g, DECL, 87, 35);
    };
    let lhs_eq_common = mk_proof_to(g, lhs, &common, heq_proofs)?;
    let Some(lhs_eq_rhs) = mk_proof_from(g, rhs, &common, lhs_eq_common, heq_proofs)? else {
        return unreachable_at(
            g,
            "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkEqProofCore",
            321 + DL,
            72,
        );
    };
    match (heq, heq_proofs) {
        (true, false) => g.step(Rule::HEqOfEq(lhs_eq_rhs)),
        (false, true) => g.step(Rule::EqOfHEq(lhs_eq_rhs)),
        _ => Ok(lhs_eq_rhs),
    }
}

/// `mkEqProof a b` (`mkEqProofImpl`, exported as `lean_grind_mk_eq_proof`).
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqProofImpl", symbol = "lean_grind_mk_eq_proof", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_eq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if !crate::grind::goal_types::has_same_type(meta(g), a.clone(), b.clone())? {
        let ta = infer_type(meta(g), a.clone())?;
        let tb = infer_type(meta(g), b.clone())?;
        return throw_error(
            g,
            m!(
                "internal `grind` error, `mkEqProof` invoked with terms of different types",
                indent_expr(&a),
                "\nhas type",
                indent_expr(&ta),
                "\nbut",
                indent_expr(&b),
                "\nhas type",
                indent_expr(&tb)
            ),
        );
    }
    read_proof(g, |g| mk_eq_proof_core(g, &a, &b, false))
}

/// `mkHEqProof a b` (`mkHEqProofImpl`, exported as `lean_grind_mk_heq_proof`).
#[lean_obj::lean_export("Lean.Meta.Grind.mkHEqProofImpl", symbol = "lean_grind_mk_heq_proof", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_heq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    read_proof(g, |g| mk_eq_proof_core(g, &a, &b, true))
}
