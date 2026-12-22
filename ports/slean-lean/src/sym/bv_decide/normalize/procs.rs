//! Ports of the first-order simprocs and helpers of Lean v4.36.0's bv_decide normalizer passes
//! (Copyright (c) 2024-2025 Lean FRO, LLC, Apache 2.0), one section per Lean file:
//! `Normalize/ShortCircuit.lean` (`shortCircuitProc`), `Normalize/IntToBitVec.lean`
//! (`toBitVecOfNatProc`), `Normalize/Reduction.lean` (`dsimpProj'`),
//! `Normalize/ApplyControlFlow.lean` (`applyIteSimproc`, `applyCondSimproc`),
//! `Normalize/Structures.lean` (`projCtorProc`) and `Normalize/TypeAnalysis.lean`
//! (`isSupportedMatch`). The passes themselves (`Pass` closures over `PreProcessM`, `withContext`
//! continuations, method combinators) stay Lean's.

use crate::core::rt::trace::MetaStack;
use crate::meta::basic::MetaOps;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::lit_values::get_nat_value;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{DSimpM, MetaM, SimpM};
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;
use slean_rt::containers::HashSetExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    BEQ_BEQ = "BEq.beq",
    BITVEC = "BitVec",
    BITVEC_OF_NAT = "BitVec.ofNat",
    BOOL_AND = "Bool.and",
    BOOL_NOT = "Bool.not",
    BOOL_APPLY_COND = "Bool.apply_cond",
    COND = "cond",
    ITE = "ite",
    APPLY_ITE = "apply_ite",
    HMUL = "HMul.hMul",
    MUL_BEQ_MUL_SC_RIGHT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_right",
    MUL_BEQ_MUL_SC_LEFT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_left",
    UINT8_TO_BV = "UInt8.toBitVec",
    UINT16_TO_BV = "UInt16.toBitVec",
    UINT32_TO_BV = "UInt32.toBitVec",
    UINT64_TO_BV = "UInt64.toBitVec",
    USIZE_TO_BV32 = "USize.toBitVec32",
    USIZE_TO_BV64 = "USize.toBitVec64",
    INT8_TO_BV = "Int8.toBitVec",
    INT16_TO_BV = "Int16.toBitVec",
    INT32_TO_BV = "Int32.toBitVec",
    INT64_TO_BV = "Int64.toBitVec",
    ISIZE_TO_BV32 = "ISize.toBitVec32",
    ISIZE_TO_BV64 = "ISize.toBitVec64",
    UINT8_TO_BV_OF_NAT = "UInt8.toBitVec_ofNat",
    UINT16_TO_BV_OF_NAT = "UInt16.toBitVec_ofNat",
    UINT32_TO_BV_OF_NAT = "UInt32.toBitVec_ofNat",
    UINT64_TO_BV_OF_NAT = "UInt64.toBitVec_ofNat",
    USIZE_TO_BV32_OF_NAT = "USize.toBitVec32_ofNat",
    USIZE_TO_BV64_OF_NAT = "USize.toBitVec64_ofNat",
    INT8_TO_BV_OF_NAT = "Int8.toBitVec_ofNat",
    INT16_TO_BV_OF_NAT = "Int16.toBitVec_ofNat",
    INT32_TO_BV_OF_NAT = "Int32.toBitVec_ofNat",
    INT64_TO_BV_OF_NAT = "Int64.toBitVec_ofNat",
    ISIZE_TO_BV32_OF_NAT = "ISize.toBitVec32_ofNat",
    ISIZE_TO_BV64_OF_NAT = "ISize.toBitVec64_ofNat",
    UNIT = "Unit",
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn le(e: &Expr, f: &Name, n: usize) -> Option<Vec<Expr>> {
    let (h, args) = spine(e);
    app_of(&h, &args, f, n).map(|a| a.to_vec())
}

/// The `SymM` layer of a `SimpM` handle.
fn sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut lean_types::monad::SymM<'a> {
    d.inner_mut().inner_mut()
}

/// A do-block `match_expr e with`: `instantiateMVarsIfMVarApp e`.
fn match_discr(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    if matches!(
        crate::data::vocab::expr::get_app_fn(e).view(),
        ExprView::Mvar { .. }
    ) {
        m.instantiate_mvars(e.clone())
    } else {
        e.clone()
    }
}

fn expr_default() -> Expr {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

// ----- ShortCircuit.lean

/// `shortCircuitProc e`: `(a * b == a * c) = !(!(b == c) && !(a * b == a * c))` and its mirror,
/// every result marked done (`withDoneResult`).
pub fn short_circuit_proc(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    Ok(super::basic::with_done_result(short_circuit_core(d, e)?))
}

fn short_circuit_core(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let Some(a) = le(e, BEQ_BEQ.get(), 4) else {
        return Ok(rfl());
    };
    let (alpha, inst, lhs, rhs) = (&a[0], &a[1], &a[2], &a[3]);
    let Some(b) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w = &b[0];
    let Some(l) = le(lhs, HMUL.get(), 6) else {
        return Ok(rfl());
    };
    let Some(r) = le(rhs, HMUL.get(), 6) else {
        return Ok(rfl());
    };
    let (llhs, lrhs, rlhs, rrhs) = (&l[4], &l[5], &r[4], &r[5]);
    let beq = |x: &Expr, y: &Expr| {
        app(
            Expr::r#const(
                BEQ_BEQ.get().clone(),
                lean_types::List::cons(Level::zero(), lean_types::List::nil()),
            ),
            &[alpha, inst, x, y],
        )
    };
    let not = |x: Expr| Expr::app(c(BOOL_NOT.get()), x);
    let (cmp, lemma, args): (Expr, &Name, [&Expr; 3]) =
        if crate::sym::expr_ptr::is_same_expr(llhs, rlhs) {
            (
                beq(lrhs, rrhs),
                MUL_BEQ_MUL_SC_RIGHT.get(),
                [llhs, lrhs, rrhs],
            )
        } else if crate::sym::expr_ptr::is_same_expr(lrhs, rrhs) {
            (
                beq(llhs, rlhs),
                MUL_BEQ_MUL_SC_LEFT.get(),
                [llhs, rlhs, lrhs],
            )
        } else {
            return Ok(rfl());
        };
    let condition1 = not(cmp);
    let condition2 = not(e.clone());
    let condition = crate::sym::sym_m::share(
        sym(d),
        not(app(c(BOOL_AND.get()), &[&condition1, &condition2])),
    )?;
    let proof = app(c(lemma), &[w, args[0], args[1], args[2]]);
    Ok(R::step(condition, proof, false, false))
}

// ----- IntToBitVec.lean

/// `toBitVecOfNatProc e`: `T.toBitVec (OfNat n)` as the bitvector literal.
pub fn to_bit_vec_of_nat_proc(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    let t = match_discr(d.meta_m_mut(), e);
    let plain: [(&Name, u64, &Name); 8] = [
        (UINT8_TO_BV.get(), 8, UINT8_TO_BV_OF_NAT.get()),
        (UINT16_TO_BV.get(), 16, UINT16_TO_BV_OF_NAT.get()),
        (UINT32_TO_BV.get(), 32, UINT32_TO_BV_OF_NAT.get()),
        (UINT64_TO_BV.get(), 64, UINT64_TO_BV_OF_NAT.get()),
        (INT8_TO_BV.get(), 8, INT8_TO_BV_OF_NAT.get()),
        (INT16_TO_BV.get(), 16, INT16_TO_BV_OF_NAT.get()),
        (INT32_TO_BV.get(), 32, INT32_TO_BV_OF_NAT.get()),
        (INT64_TO_BV.get(), 64, INT64_TO_BV_OF_NAT.get()),
    ];
    // The arms in their `match_expr` order.
    let arms: [(&Name, usize, u64, &Name); 12] = [
        (plain[0].0, 1, 8, plain[0].2),
        (plain[1].0, 1, 16, plain[1].2),
        (plain[2].0, 1, 32, plain[2].2),
        (plain[3].0, 1, 64, plain[3].2),
        (USIZE_TO_BV32.get(), 2, 32, USIZE_TO_BV32_OF_NAT.get()),
        (USIZE_TO_BV64.get(), 2, 64, USIZE_TO_BV64_OF_NAT.get()),
        (plain[4].0, 1, 8, plain[4].2),
        (plain[5].0, 1, 16, plain[5].2),
        (plain[6].0, 1, 32, plain[6].2),
        (plain[7].0, 1, 64, plain[7].2),
        (ISIZE_TO_BV32.get(), 2, 32, ISIZE_TO_BV32_OF_NAT.get()),
        (ISIZE_TO_BV64.get(), 2, 64, ISIZE_TO_BV64_OF_NAT.get()),
    ];
    for (f, n, width, thm) in arms {
        if let Some(a) = le(&t, f, n) {
            let thm = if n == 2 {
                Expr::app(c(thm), a[1].clone())
            } else {
                c(thm)
            };
            return run_proc(d, &a[0], width, thm);
        }
    }
    Ok(R::rfl(false, false))
}

/// `toBitVecOfNatProc.runProc expr width thm`.
fn run_proc(d: &mut SimpM<'_>, expr: &Expr, width: u64, thm: Expr) -> Res<R> {
    let Some(value) = get_nat_value(expr) else {
        return Ok(R::rfl(false, false));
    };
    let w = Nat::from_u64(width);
    let v = value.modulo(&slean_rt::nat::pow(&Nat::small(2), &w));
    let lit = app(
        c(BITVEC_OF_NAT.get()),
        &[
            &crate::data::vocab::expr::mk_nat_lit(w),
            &crate::data::vocab::expr::mk_nat_lit(v),
        ],
    );
    let expr = crate::sym::sym_m::share(sym(d), lit)?;
    let proof = Expr::app(thm, crate::data::vocab::expr::mk_nat_lit(value));
    Ok(R::step(expr, proof, false, false))
}

// ----- Reduction.lean

/// `dsimpProj' e`: `Sym.DSimp.dsimpProj` on a projection of a constructor application.
pub fn dsimp_proj_q(
    d: &mut DSimpM<'_>,
    e: &Expr,
) -> Res<lean_types::lean::meta::sym::d_simp::d_simp_m::Result> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DR, ResultApi as _};
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(DR::rfl(false));
    };
    let env = {
        use crate::core::rt::core_m::CoreOps;
        d.meta_m().inner().env()
    };
    let info_q = crate::core::proj_fns::get_projection_fn_info_q(env, decl_name.clone());
    let Some(info) = info_q.get() else {
        return Ok(DR::rfl(false));
    };
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let np = info
        .num_params()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    if np >= args.len() {
        return Ok(DR::rfl(false));
    }
    let discr = args.get(np).cloned().expect("index checked");
    if !crate::meta::dec_level::exports::is_constructor_app(d.meta_m_mut(), discr)? {
        return Ok(DR::rfl(false));
    }
    crate::sym::d_simp::reduce::dsimp_proj(d, e.clone())
}

// ----- ApplyControlFlow.lean

/// `applyIteSimproc headSyms e` (`ite := true`) and `applyCondSimproc headSyms e`: push `f` into
/// the branches of an `ite`/`cond` last argument.
fn apply_control_flow(d: &mut SimpM<'_>, head_syms: &HashSet<Name>, e: &Expr, ite: bool) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let f = crate::data::vocab::expr::get_app_fn(e);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let Some(last) = args.iter().last().cloned() else {
        return Ok(rfl());
    };
    let (alpha, cc, inst, t, el) = if ite {
        let Some(a) = le(&last, ITE.get(), 5) else {
            return Ok(rfl());
        };
        (
            a[0].clone(),
            a[1].clone(),
            Some(a[2].clone()),
            a[3].clone(),
            a[4].clone(),
        )
    } else {
        let Some(a) = le(&last, COND.get(), 4) else {
            return Ok(rfl());
        };
        (a[0].clone(), a[1].clone(), None, a[2].clone(), a[3].clone())
    };
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(rfl());
    };
    if !head_syms.contains(decl_name) {
        return Ok(rfl());
    }
    let params: Vec<Expr> = args.iter().take(args.len() - 1).cloned().collect();
    let fn_app = params
        .iter()
        .fold(f.clone(), |g, a| Expr::app(g, a.clone()));
    let new_t = Expr::app(fn_app.clone(), t.clone());
    let new_e = Expr::app(fn_app.clone(), el.clone());
    let some = |x: &Expr| lean_types::Option::some(x.clone());
    let none = lean_types::Option::<Expr>::none;
    let (name, xs, pname, pxs) = match &inst {
        Some(inst) => (
            ITE.get(),
            vec![none(), some(&cc), some(inst), some(&new_t), some(&new_e)],
            APPLY_ITE.get(),
            vec![
                some(&alpha),
                none(),
                some(&fn_app),
                some(&cc),
                some(inst),
                some(&t),
                some(&el),
            ],
        ),
        None => (
            COND.get(),
            vec![none(), some(&cc), some(&new_t), some(&new_e)],
            BOOL_APPLY_COND.get(),
            vec![
                some(&alpha),
                none(),
                some(&fn_app),
                some(&cc),
                some(&t),
                some(&el),
            ],
        ),
    };
    let new_if = crate::meta::app_builder::exports::mk_app_opt_m(
        d.meta_m_mut(),
        name.clone(),
        LArray::from_vec(xs),
    )?;
    let new_if = crate::sym::sym_m::share(sym(d), new_if)?;
    let proof = crate::meta::app_builder::exports::mk_app_opt_m(
        d.meta_m_mut(),
        pname.clone(),
        LArray::from_vec(pxs),
    )?;
    Ok(R::step(new_if, proof, false, false))
}

/// `applyIteSimproc headSyms e`.
pub fn apply_ite_simproc(d: &mut SimpM<'_>, head_syms: &HashSet<Name>, e: &Expr) -> Res<R> {
    apply_control_flow(d, head_syms, e, true)
}

/// `applyCondSimproc headSyms e`.
pub fn apply_cond_simproc(d: &mut SimpM<'_>, head_syms: &HashSet<Name>, e: &Expr) -> Res<R> {
    apply_control_flow(d, head_syms, e, false)
}

// ----- Structures.lean

/// `projCtorProc projFns ctors e`: a projection of a full constructor application, reduced.
pub fn proj_ctor_proc(
    d: &mut SimpM<'_>,
    proj_fns: &HashMap<
        Name,
        lean_types::lean::meta::tactic::bv_decide::normalize::structures::ProjInfo,
    >,
    ctors: &HashMap<Name, Nat>,
    e: &Expr,
) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let f = crate::data::vocab::expr::get_app_fn(e);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let ExprView::Const {
        decl_name: fname, ..
    } = f.view()
    else {
        return Ok(rfl());
    };
    let Some(info) = proj_fns.get(fname) else {
        return Ok(rfl());
    };
    if Nat::from_u64(args.len() as u64) != *info.arity() {
        return Ok(rfl());
    }
    let struct_arg = match args.iter().last() {
        Some(a) => a.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            expr_default()
        }
    };
    let sf = crate::data::vocab::expr::get_app_fn(&struct_arg);
    let sargs = crate::data::vocab::expr::get_app_args(struct_arg.clone());
    let ExprView::Const {
        decl_name: sname, ..
    } = sf.view()
    else {
        return Ok(rfl());
    };
    if !lean_types::externs::init::prelude::name_beq(sname, info.ctor_name()) {
        return Ok(rfl());
    }
    let Some(ctor_arity) = ctors.get(sname) else {
        return Ok(rfl());
    };
    if *ctor_arity != Nat::from_u64(sargs.len() as u64) {
        return Ok(rfl());
    }
    let off = info.offset().to_u64().map_or(usize::MAX, |v| v as usize);
    let result = match sargs.get(off) {
        Some(r) => r.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            expr_default()
        }
    };
    let refl = crate::meta::app_builder::exports::mk_eq_refl(d.meta_m_mut(), result.clone())?;
    Ok(R::step(result, refl, false, false))
}

// ----- TypeAnalysis.lean

/// `isEnumType declName` (`Lean/MonadEnv.lean`) in `MetaM`.
pub(crate) fn is_enum_type(m: &mut MetaM<'_>, decl_name: &Name) -> Res<bool> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(false);
    };
    let ty = val.to_constant_val().r#type().clone();
    let is_prop = crate::data::vocab::expr::is_prop(&ty);
    if !(!is_prop
        && val.all().iter().count() as u64 + val.num_nested().to_u64().unwrap_or(u64::MAX) == 1
        && val.num_indices().is_zero()
        && val.num_params().is_zero()
        && val.ctors().iter().next().is_some()
        && !val.is_rec()
        && !val.is_unsafe())
    {
        return Ok(false);
    }
    let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
    for ctor in ctors {
        let ci = crate::core::rt::monad_env::get_const_info(m, ctor)?;
        let ConstantInfoView::CtorInfo { val } = ci.view() else {
            return Ok(false);
        };
        if !val.num_fields().is_zero() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `arrow? e` as `(dom, body)`.
fn arrow(e: &Expr) -> Option<(Expr, Expr)> {
    crate::data::util::recognizers::arrow_q(e)
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

/// The arm `(.const ``Unit [], (.app m (.const c ..)))` of an arm type's `arrow?`: `(m, c)`.
fn unit_arm(ty: &Expr) -> Option<(Expr, Name)> {
    let (dom, body) = arrow(ty)?;
    let ExprView::Const { decl_name, us } = dom.view() else {
        return None;
    };
    if !lean_types::externs::init::prelude::name_beq(decl_name, UNIT.get())
        || us.iter().next().is_some()
    {
        return None;
    }
    let ExprView::App { r#fn, arg } = body.view() else {
        return None;
    };
    let ExprView::Const { decl_name: cn, .. } = arg.view() else {
        return None;
    };
    Some((r#fn.clone(), cn.clone()))
}

/// `e.withApp fun fn arg => fn == motive && arg.size == 1 && arg[0]! == x`.
fn is_motive_app(e: &Expr, motive: &Expr, x: &Expr) -> bool {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    slean_leanobj::expr_eq::expr_eqv(&f, motive)
        && args.len() == 1
        && args
            .get(0)
            .is_some_and(|a| slean_leanobj::expr_eq::expr_eqv(a, x))
}

/// `isSupportedMatch declName`: the enum matcher kinds the enums pass can rewrite.
pub fn is_supported_match(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> Res<Option<lean_types::lean::meta::tactic::bv_decide::normalize::basic::MatchKind>> {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{MatchKind, MatchKindApi};
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.inner().env()
    };
    let Some(info) = crate::meta::imports::get_matcher_info_q(&env, decl_name) else {
        return Ok(None);
    };
    if info.discr_infos().len() != 1 {
        return Ok(None);
    }
    if info
        .discr_infos()
        .get(0)
        .is_some_and(|d| d.h_name_q().get().is_some())
    {
        return Ok(None);
    }
    let ci = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::DefnInfo { val: defn } = ci.view() else {
        return Ok(None);
    };
    let ty = defn.to_constant_val().r#type().clone();
    m.forall_telescope(ty, false, |m, xs, a| {
        if xs.len() < 2 {
            return Ok(None);
        }
        let discr = xs[1].clone();
        let discr_ty = m.infer_type(discr.clone())?;
        let ExprView::Const { decl_name: discr_type_name, .. } = discr_ty.view() else { return Ok(None) };
        let discr_type_name = discr_type_name.clone();
        if !is_enum_type(m, &discr_type_name)? {
            return Ok(None);
        }
        let ind = crate::core::rt::monad_env::get_const_info(m, discr_type_name.clone())?;
        let ConstantInfoView::InductInfo { val: inductive_info } = ind.view() else {
            // `unreachable!` at `MetaM`: the panic, then `MetaM`'s `default` (`throw default`).
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.Normalize.isSupportedMatch Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis:42:65: unreachable code has been reached",
            );
            return Err(crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION.get().default().clone());
        };
        let inductive_info = inductive_info.clone();
        let motive = xs[0].clone();
        let motive_ty = m.infer_type(motive.clone())?;
        let Some((dom, cod)) = arrow(&motive_ty) else { return Ok(None) };
        let ExprView::Const { decl_name: dom_type_name, .. } = dom.view() else { return Ok(None) };
        let ExprView::Sort { u } = cod.view() else { return Ok(None) };
        if !matches!(u.view(), lean_types::lean::level::LevelView::Param { .. }) {
            return Ok(None);
        }
        if !lean_types::externs::init::prelude::name_beq(dom_type_name, &discr_type_name) {
            return Ok(None);
        }
        if !is_motive_app(&a, &motive, &discr) {
            return Ok(None);
        }
        let num_ctors = inductive_info.ctors().iter().count();
        if xs.len() == num_ctors.saturating_add(2) {
            // trySimpleEnum
            let mut handled = Vec::with_capacity(num_ctors);
            let mut ok = true;
            for i in 0..num_ctors {
                let arg_ty = m.infer_type(xs[i + 2].clone())?;
                let Some((mm, cname)) = unit_arm(&arg_ty) else {
                    ok = false;
                    break;
                };
                if !slean_leanobj::expr_eq::expr_eqv(&mm, &motive) {
                    ok = false;
                    break;
                }
                let cinfo = crate::core::rt::monad_env::get_const_info(m, cname)?;
                let ConstantInfoView::CtorInfo { val } = cinfo.view() else {
                    ok = false;
                    break;
                };
                handled.push(val.clone());
            }
            if ok {
                return Ok(Some(MatchKind::simple_enum(inductive_info, LArray::from_vec(handled))));
            }
        }
        if xs.len() > 2 {
            let num_concrete = xs.len() - 3;
            let mut handled = Vec::with_capacity(xs.len() - 3);
            for i in 0..num_concrete {
                let arg_ty = m.infer_type(xs[i + 2].clone())?;
                let Some((mm, cname)) = unit_arm(&arg_ty) else { return Ok(None) };
                if !slean_leanobj::expr_eq::expr_eqv(&mm, &motive) {
                    return Ok(None);
                }
                let cinfo = crate::core::rt::monad_env::get_const_info(m, cname)?;
                let ConstantInfoView::CtorInfo { val } = cinfo.view() else { return Ok(None) };
                handled.push(val.clone());
            }
            let default_ty = m.infer_type(xs[xs.len() - 1].clone())?;
            let dtn = discr_type_name.clone();
            let motive2 = motive.clone();
            let default_ok = m.forall_telescope(default_ty, false, |m, args, dom| {
                if args.len() != 1 {
                    return Ok(false);
                }
                let input = args[0].clone();
                let it = m.infer_type(input.clone())?;
                if !crate::data::vocab::expr::is_const_of(&it, &dtn) {
                    return Ok(false);
                }
                Ok(is_motive_app(&dom, &motive2, &input))
            })?;
            if !default_ok {
                return Ok(None);
            }
            Ok(Some(MatchKind::enum_with_default(inductive_info, LArray::from_vec(handled))))
        } else {
            Ok(None)
        }
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `shortCircuitProc e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.ShortCircuit.0.Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitProc",
    boxed
)]
pub fn entry_short_circuit_proc(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    short_circuit_proc(d, &e)
}

/// `toBitVecOfNatProc e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec.0.Lean.Meta.Tactic.BVDecide.Normalize.toBitVecOfNatProc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_to_bit_vec_of_nat_proc(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    to_bit_vec_of_nat_proc(d, &e)
}

/// `dsimpProj' e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Reduction.0.Lean.Meta.Tactic.BVDecide.Normalize.dsimpProj'",
    boxed
)]
pub fn entry_dsimp_proj_q(
    d: &mut DSimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::d_simp::d_simp_m::Result> {
    dsimp_proj_q(d, &e)
}

/// `applyIteSimproc headSyms e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.applyIteSimproc", boxed)]
pub fn entry_apply_ite_simproc(d: &mut SimpM<'_>, head_syms: &HashSet<Name>, e: Expr) -> Res<R> {
    apply_ite_simproc(d, head_syms, &e)
}

/// `applyCondSimproc headSyms e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.applyCondSimproc", boxed)]
pub fn entry_apply_cond_simproc(d: &mut SimpM<'_>, head_syms: &HashSet<Name>, e: Expr) -> Res<R> {
    apply_cond_simproc(d, head_syms, &e)
}

/// `projCtorProc projFns ctors e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.projCtorProc",
    boxed
)]
pub fn entry_proj_ctor_proc(
    d: &mut SimpM<'_>,
    proj_fns: &HashMap<
        Name,
        lean_types::lean::meta::tactic::bv_decide::normalize::structures::ProjInfo,
    >,
    ctors: &HashMap<Name, Nat>,
    e: Expr,
) -> Res<R> {
    proj_ctor_proc(d, proj_fns, ctors, &e)
}

/// `isSupportedMatch declName`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.isSupportedMatch", boxed)]
pub fn entry_is_supported_match(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<lean_types::lean::meta::tactic::bv_decide::normalize::basic::MatchKind>>
{
    Ok(match is_supported_match(m, &decl_name)? {
        Some(k) => lean_types::Option::some(k),
        None => lean_types::Option::none(),
    })
}
