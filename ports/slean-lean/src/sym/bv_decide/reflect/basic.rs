//! Port of Lean v4.35.0's
//! `src/Lean/Meta/Tactic/BVDecide/Reflect/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the `ToExpr` translations of bv_decide's reflected syntax (`BVExpr`, `BVPred`,
//! `BoolExpr` and their operators), and the reflection monad `M` (lean-types' `ReifyM`,
//! `ReaderT Context (StateRefT State SymM)`): its atom table (`lookup`, `atoms`), `M.run`,
//! `atomsAssignment` (an `RArray.toExpr`), the proof combinators and `LemmaM`'s lemmas and
//! caches.

use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::Gate;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVExpr, BVExprView, BVPred, BVPredView, BVUnOp, BVUnOpView,
};
use lean_types::monad::{ReifyM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    BITVEC_OF_NAT = "BitVec.ofNat",
    EQ_REFL = "Eq.refl",
    NAT = "Nat",
    BIN_AND = "Std.Tactic.BVDecide.BVBinOp.and",
    BIN_OR = "Std.Tactic.BVDecide.BVBinOp.or",
    BIN_XOR = "Std.Tactic.BVDecide.BVBinOp.xor",
    BIN_ADD = "Std.Tactic.BVDecide.BVBinOp.add",
    BIN_MUL = "Std.Tactic.BVDecide.BVBinOp.mul",
    BIN_UDIV = "Std.Tactic.BVDecide.BVBinOp.udiv",
    BIN_UMOD = "Std.Tactic.BVDecide.BVBinOp.umod",
    UN_NOT = "Std.Tactic.BVDecide.BVUnOp.not",
    UN_ROTATE_LEFT = "Std.Tactic.BVDecide.BVUnOp.rotateLeft",
    UN_ROTATE_RIGHT = "Std.Tactic.BVDecide.BVUnOp.rotateRight",
    UN_ASR_CONST = "Std.Tactic.BVDecide.BVUnOp.arithShiftRightConst",
    UN_REVERSE = "Std.Tactic.BVDecide.BVUnOp.reverse",
    UN_CLZ = "Std.Tactic.BVDecide.BVUnOp.clz",
    UN_CPOP = "Std.Tactic.BVDecide.BVUnOp.cpop",
    E_VAR = "Std.Tactic.BVDecide.BVExpr.var",
    E_CONST = "Std.Tactic.BVDecide.BVExpr.const",
    E_BIN = "Std.Tactic.BVDecide.BVExpr.bin",
    E_UN = "Std.Tactic.BVDecide.BVExpr.un",
    E_APPEND = "Std.Tactic.BVDecide.BVExpr.append",
    E_REPLICATE = "Std.Tactic.BVDecide.BVExpr.replicate",
    E_EXTRACT = "Std.Tactic.BVDecide.BVExpr.extract",
    E_SHIFT_LEFT = "Std.Tactic.BVDecide.BVExpr.shiftLeft",
    E_SHIFT_RIGHT = "Std.Tactic.BVDecide.BVExpr.shiftRight",
    E_ARITH_SHIFT_RIGHT = "Std.Tactic.BVDecide.BVExpr.arithShiftRight",
    PRED_EQ = "Std.Tactic.BVDecide.BVBinPred.eq",
    PRED_ULT = "Std.Tactic.BVDecide.BVBinPred.ult",
    GATE_AND = "Std.Tactic.BVDecide.Gate.and",
    GATE_XOR = "Std.Tactic.BVDecide.Gate.xor",
    GATE_BEQ = "Std.Tactic.BVDecide.Gate.beq",
    GATE_OR = "Std.Tactic.BVDecide.Gate.or",
    P_BIN = "Std.Tactic.BVDecide.BVPred.bin",
    P_GET_LSBD = "Std.Tactic.BVDecide.BVPred.getLsbD",
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `toExpr n` for a `Nat`.
fn nat(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) e`.
fn nat_refl(e: &Expr) -> Expr {
    app(
        Expr::r#const(
            EQ_REFL.get().clone(),
            lean_types::List::cons(
                lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
                lean_types::List::nil(),
            ),
        ),
        &[&c(NAT.get()), e],
    )
}

/// `toExpr (op : BVBinOp)`.
pub fn to_expr_bv_bin_op(op: BVBinOp) -> Expr {
    c(match op {
        BVBinOp::And => BIN_AND.get(),
        BVBinOp::Or => BIN_OR.get(),
        BVBinOp::Xor => BIN_XOR.get(),
        BVBinOp::Add => BIN_ADD.get(),
        BVBinOp::Mul => BIN_MUL.get(),
        BVBinOp::Udiv => BIN_UDIV.get(),
        BVBinOp::Umod => BIN_UMOD.get(),
    })
}

/// `toExpr (op : BVUnOp)`.
pub fn to_expr_bv_un_op(op: &BVUnOp) -> Expr {
    match op.view() {
        BVUnOpView::Not => c(UN_NOT.get()),
        BVUnOpView::RotateLeft { n } => Expr::app(c(UN_ROTATE_LEFT.get()), nat(n)),
        BVUnOpView::RotateRight { n } => Expr::app(c(UN_ROTATE_RIGHT.get()), nat(n)),
        BVUnOpView::ArithShiftRightConst { n } => Expr::app(c(UN_ASR_CONST.get()), nat(n)),
        BVUnOpView::Reverse => c(UN_REVERSE.get()),
        BVUnOpView::Clz => c(UN_CLZ.get()),
        BVUnOpView::Cpop => c(UN_CPOP.get()),
        BVUnOpView::_Phantom(..) => unreachable!(),
    }
}

/// `instToExprBVExpr.go x`: the expression of a reflected bitvector term.
pub fn bv_expr_go(x: &BVExpr) -> Expr {
    match x.view() {
        BVExprView::Var { w, idx } => app(c(E_VAR.get()), &[&nat(w), &nat(idx)]),
        BVExprView::Const { w, val } => {
            let v = app(c(BITVEC_OF_NAT.get()), &[&nat(w), &nat(val.to_fin().val())]);
            app(c(E_CONST.get()), &[&nat(w), &v])
        }
        BVExprView::Bin { w, lhs, op, rhs } => app(
            c(E_BIN.get()),
            &[
                &nat(w),
                &bv_expr_go(lhs),
                &to_expr_bv_bin_op(op),
                &bv_expr_go(rhs),
            ],
        ),
        BVExprView::Un { w, op, operand } => app(
            c(E_UN.get()),
            &[&nat(w), &to_expr_bv_un_op(op), &bv_expr_go(operand)],
        ),
        BVExprView::Append { l, r, w, lhs, rhs } => {
            let w_expr = nat(w);
            let proof = nat_refl(&w_expr);
            app(
                c(E_APPEND.get()),
                &[
                    &nat(l),
                    &nat(r),
                    &w_expr,
                    &bv_expr_go(lhs),
                    &bv_expr_go(rhs),
                    &proof,
                ],
            )
        }
        BVExprView::Replicate {
            w,
            w_prime,
            n,
            expr,
        } => {
            let new_w = nat(w_prime);
            let proof = nat_refl(&new_w);
            app(
                c(E_REPLICATE.get()),
                &[&nat(w), &new_w, &nat(n), &bv_expr_go(expr), &proof],
            )
        }
        BVExprView::Extract {
            w,
            start,
            len,
            expr,
        } => app(
            c(E_EXTRACT.get()),
            &[&nat(w), &nat(start), &nat(len), &bv_expr_go(expr)],
        ),
        BVExprView::ShiftLeft { m, n, lhs, rhs } => app(
            c(E_SHIFT_LEFT.get()),
            &[&nat(m), &nat(n), &bv_expr_go(lhs), &bv_expr_go(rhs)],
        ),
        BVExprView::ShiftRight { m, n, lhs, rhs } => app(
            c(E_SHIFT_RIGHT.get()),
            &[&nat(m), &nat(n), &bv_expr_go(lhs), &bv_expr_go(rhs)],
        ),
        BVExprView::ArithShiftRight { m, n, lhs, rhs } => app(
            c(E_ARITH_SHIFT_RIGHT.get()),
            &[&nat(m), &nat(n), &bv_expr_go(lhs), &bv_expr_go(rhs)],
        ),
        BVExprView::_Phantom(..) => unreachable!(),
    }
}

/// `toExpr (p : BVBinPred)`.
pub fn to_expr_bv_bin_pred(p: BVBinPred) -> Expr {
    c(match p {
        BVBinPred::Eq => PRED_EQ.get(),
        BVBinPred::Ult => PRED_ULT.get(),
    })
}

/// `toExpr (g : Gate)`.
pub fn to_expr_gate(g: Gate) -> Expr {
    c(match g {
        Gate::And => GATE_AND.get(),
        Gate::Xor => GATE_XOR.get(),
        Gate::Beq => GATE_BEQ.get(),
        Gate::Or => GATE_OR.get(),
    })
}

/// `instToExprBVPred.go x`.
pub fn bv_pred_go(x: &BVPred) -> Expr {
    match x.view() {
        BVPredView::Bin { w, lhs, op, rhs } => app(
            c(P_BIN.get()),
            &[
                &nat(w),
                &bv_expr_go(lhs),
                &to_expr_bv_bin_pred(op),
                &bv_expr_go(rhs),
            ],
        ),
        BVPredView::GetLsbD { w, expr, idx } => app(
            c(P_GET_LSBD.get()),
            &[&nat(w), &bv_expr_go(expr), &nat(idx)],
        ),
        BVPredView::_Phantom(..) => unreachable!(),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `instToExprBVExpr.go x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVExpr.go")]
pub fn entry_bv_expr_go(_w: Nat, x: BVExpr) -> Expr {
    bv_expr_go(&x)
}

/// `instToExprBVPred.go x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVPred.go")]
pub fn entry_bv_pred_go(x: BVPred) -> Expr {
    bv_pred_go(&x)
}

/// The `SymM` under `M` (`ReaderT Context (StateRefT State SymM)`).
pub(crate) fn reify_sym<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut()
}

/// The `MetaM` under `M`.
pub(crate) fn reify_meta<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    reify_sym(m).inner_mut()
}

/// The `CoreM` under `M`.
pub(crate) fn reify_core<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut lean_types::monad::CoreM<'a> {
    reify_meta(m).inner_mut()
}

// ----- M's atom table

use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{Atom, AtomApi, StateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_rt::containers::HashMapExt;

/// `M.lookup e width synthetic`: the atom's number, registering a new atom.
pub fn lookup(m: &mut ReifyM<'_>, e: &Expr, width: &Nat, synthetic: bool) -> Res<Nat> {
    let key = ExprPtr::mk(e.clone());
    if let Some(atom) = m.with_state(|s| s.atoms().get(&key).cloned()) {
        if width != atom.width() {
            // `panic!` in an `M Unit` statement: the panic, then `pure ()`.
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.M.lookup Lean.Meta.Tactic.BVDecide.Reflect.Basic:318:6: The same atom occurs with different widths, this is a bug",
            );
        }
        return Ok(atom.atom_number().clone());
    }
    use crate::core::rt::message::{MessageData, of_expr, of_str, of_text};
    crate::name! { META_TACTIC_BV = "Meta.Tactic.bv" }
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        let w = of_text(&width.to_string());
        let syn = of_text(if synthetic { "true" } else { "false" });
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(of_str("New atom of width "), w),
                        of_str(", synthetic? "),
                    ),
                    syn,
                ),
                of_str(": "),
            ),
            of_expr(e),
        )
    })?;
    let ident = m.with_state(|s| Nat::from_u64(s.atoms().size() as u64));
    let n = ident.clone();
    m.state().update(|s| {
        let atom = Atom::mk(width.clone(), n, synthetic);
        // `atoms` (a `Std.HashMap`, field 0) updated in place, not cloned.
        let s =
            crate::core::rt::fields::modify_field_as(s, 0, |s| s.atoms(), |a| a.insert(key, atom));

        s.with_atoms_assignment_cache(lean_types::Option::none())
            .with_evals_at_cache(HashMap::empty())
    });
    Ok(ident)
}

/// `M.atoms`: the atoms' widths and expressions, by atom number.
pub fn atoms(m: &mut ReifyM<'_>) -> Vec<(Nat, Expr)> {
    let mut v: Vec<(Nat, Nat, Expr)> = m.with_state(|s| {
        s.atoms().fold(Vec::new(), |mut v, k, a| {
            v.push((a.atom_number().clone(), a.width().clone(), k.expr().clone()));
            v
        })
    });
    // `qsort` by atom number: the numbers are distinct, so the order is the sorted one.
    v.sort_by(|a, b| a.0.cmp(&b.0));
    v.into_iter().map(|(_, w, e)| (w, e)).collect()
}

/// `M.lookup e width synthetic`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.lookup", boxed)]
pub fn entry_lookup(m: &mut ReifyM<'_>, e: Expr, width: Nat, synthetic: bool) -> Res<Nat> {
    lookup(m, &e, &width, synthetic)
}

/// `M.atoms`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.atoms", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_atoms(m: &mut ReifyM<'_>) -> Res<LArray<lean_types::Prod<Nat, Expr>>> {
    Ok(LArray::from_vec(
        atoms(m)
            .into_iter()
            .map(|(w, e)| lean_types::Prod::new(w, e))
            .collect(),
    ))
}

// ----- LemmaM's lemma list

use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{LemmaStateApi, SatAtBVLogical};
use lean_types::monad::LemmaM;

/// `LemmaM.addLemma lemma`.
pub fn lemma_add_lemma(m: &mut LemmaM<'_>, lemma: SatAtBVLogical) {
    m.state().update(|s| {
        let lemmas = s.lemmas().clone().push(lemma);
        s.with_lemmas(lemmas)
    });
}

/// `LemmaM.addLemma lemma`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.addLemma", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_lemma_add_lemma(m: &mut LemmaM<'_>, lemma: SatAtBVLogical) -> Res<()> {
    lemma_add_lemma(m, lemma);
    Ok(())
}

// ----- Running `M` and `LemmaM`, and the atoms' assignment

crate::name! {
    PACKED_BIT_VEC = "Std.Tactic.BVDecide.BVExpr.PackedBitVec",
    PACKED_BIT_VEC_MK = "Std.Tactic.BVDecide.BVExpr.PackedBitVec.mk",
}

/// `({} : State)`: no atoms and no caches.
fn empty_state() -> lean_types::lean::meta::tactic::bv_decide::reflect::basic::State {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::State;
    State::mk(
        HashMapExt::empty(),
        lean_types::Option::none(),
        HashMapExt::empty(),
    )
}

/// `M.run x hypotheses`: `x` over the hypotheses (their types shared), from the empty state.
pub fn m_run<R>(
    s: &mut SymM<'_>,
    hypotheses: &LArray<lean_types::lean::meta::tactic::bv_decide::reflect::basic::Hyp>,
    x: impl FnOnce(&mut ReifyM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::{Layer, MonadHandle};
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::HypApi;
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{Context, ContextApi};
    let mut hyps = Vec::with_capacity(hypotheses.len());
    for hyp in hypotheses.iter() {
        let ty = crate::sym::sym_m::share_common(s, hyp.r#type().clone())?;
        hyps.push(hyp.clone().with_type(ty));
    }
    let ctx = Context::mk(LArray::from_vec(hyps));
    let (r, _) = Layer::run(&ctx, empty_state(), s.reborrow(), |l| x(&mut l.reborrow()));
    r
}

/// `LemmaM.run x state`: `x` from `state`, and the lemmas it recorded.
pub fn lemma_m_run<R>(
    m: &mut ReifyM<'_>,
    state: lean_types::lean::meta::tactic::bv_decide::reflect::basic::LemmaState,
    x: impl FnOnce(&mut lean_types::monad::LemmaM<'_>) -> Res<R>,
) -> Res<(
    R,
    LArray<lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogical>,
)> {
    use lean_obj::monad::{MonadHandle, StateLayer};
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::LemmaStateApi;
    let (r, st) = StateLayer::run(state, m.reborrow(), |l| x(&mut l.reborrow()));
    r.map(|v| (v, st.lemmas().clone()))
}

/// `M.atomsAssignment`: the atoms as an `RArray` of `PackedBitVec`s, cached until the next
/// atom.
pub fn atoms_assignment(m: &mut ReifyM<'_>) -> Res<Expr> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::StateApi;
    let cached = m.with_state(|s| s.atoms_assignment_cache().get().cloned());
    if let Some(c) = cached {
        return Ok(c);
    }
    update_atoms_assignment(m)
}

/// `M.atomsAssignment.updateAtomsAssignment`.
fn update_atoms_assignment(m: &mut ReifyM<'_>) -> Res<Expr> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::StateApi;
    let atoms: Vec<lean_types::Prod<Nat, Expr>> = atoms(m)
        .into_iter()
        .map(|(w, e)| lean_types::Prod::new(w, e))
        .collect();
    if atoms.is_empty() {
        return crate::meta::imports::throw_error_meta(
            reify_meta(m),
            crate::core::rt::message::of_str(
                "updateAtomsAssignment should only be called when there is an atom",
            ),
        );
    }
    let ras: lean_types::init::data::r_array::RArray<lean_types::Prod<Nat, Expr>> =
        lean_obj::retype(crate::data::data::rarray::of_array(lean_obj::retype(
            LArray::from_vec(atoms),
        )));
    let packed_type = c(PACKED_BIT_VEC.get());
    // `fun (width, expr) => mkApp2 (mkConst ``BVExpr.PackedBitVec.mk) (toExpr width) expr`
    let pack = lean_obj::closure::Closure::from_fn(1, |args| {
        let p = lean_types::Prod::<Nat, Expr>::from_obj(args[0].clone());
        app(
            c(PACKED_BIT_VEC_MK.get()),
            &[
                &crate::data::vocab::expr::mk_nat_lit(p.fst().clone()),
                p.snd(),
            ],
        )
        .into_obj()
    });
    let e = crate::data::data::rarray::to_expr(
        reify_meta(m),
        packed_type,
        pack.into_obj(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ras)),
    )?;
    let e = crate::sym::sym_m::share_common(reify_sym(m), e)?;
    let cached = lean_types::Option::some(e.clone());
    m.state().update(|s| s.with_atoms_assignment_cache(cached));
    Ok(e)
}

/// `M.run x hypotheses`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_m_run(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    hypotheses: LArray<lean_types::lean::meta::tactic::bv_decide::reflect::basic::Hyp>,
) -> Res<lean_obj::Obj> {
    m_run(s, &hypotheses, |m| {
        lean_obj::closure::Closure::from_obj(x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `LemmaM.run x state`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_lemma_m_run(
    m: &mut ReifyM<'_>,
    x: lean_obj::Obj,
    state: lean_types::lean::meta::tactic::bv_decide::reflect::basic::LemmaState,
) -> Res<
    lean_types::Prod<
        lean_obj::Obj,
        LArray<lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogical>,
    >,
> {
    let (r, lemmas) = lemma_m_run(m, state, |l| {
        lean_obj::closure::Closure::from_obj(x)
            .call(l, Vec::new())
            .map_err(Exception::from_obj)
    })?;
    Ok(lean_types::Prod::new(r, lemmas))
}

/// `M.atomsAssignment`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.atomsAssignment", boxed)]
pub fn entry_atoms_assignment(m: &mut ReifyM<'_>) -> Res<Expr> {
    atoms_assignment(m)
}

// ---------------------------------------------------------------------------------------------
// The `ToExpr` instances, as the compiled ones hold them: closures over the exported lambdas.

crate::name! {
    T_BIN_OP = "Std.Tactic.BVDecide.BVBinOp",
    T_UN_OP = "Std.Tactic.BVDecide.BVUnOp",
    T_BV_EXPR = "Std.Tactic.BVDecide.BVExpr",
    T_BIN_PRED = "Std.Tactic.BVDecide.BVBinPred",
    T_GATE = "Std.Tactic.BVDecide.Gate",
    T_BV_PRED = "Std.Tactic.BVDecide.BVPred",
    T_BOOL_EXPR = "Std.Tactic.BVDecide.BoolExpr",
    B_LITERAL = "Std.Tactic.BVDecide.BoolExpr.literal",
    B_CONST = "Std.Tactic.BVDecide.BoolExpr.const",
    B_NOT = "Std.Tactic.BVDecide.BoolExpr.not",
    B_GATE = "Std.Tactic.BVDecide.BoolExpr.gate",
    B_ITE = "Std.Tactic.BVDecide.BoolExpr.ite",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
}

lean_obj::import! {
    /// `instToExprBVBinOp._lam_0`.
    pap fn bin_op_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBVBinOp___lam__0___boxed" / 1;
    /// `instToExprBVUnOp._lam_0`.
    pap fn un_op_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBVUnOp___lam__0" / 1;
    /// `instToExprBVExpr._lam_0 w`.
    pap fn bv_expr_lam_pap(w: Nat) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBVExpr___lam__0" / 2;
    /// `instToExprBVBinPred._lam_0`.
    pap fn bin_pred_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBVBinPred___lam__0___boxed" / 1;
    /// `instToExprGate._lam_0`.
    pap fn gate_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprGate___lam__0___boxed" / 1;
    /// `instToExprBVPred.go`.
    pap fn bv_pred_go_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBVPred_go" / 1;
    /// `instToExprBoolExpr._redArg._lam_0 inst`.
    pap fn bool_expr_lam_pap(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_instToExprBoolExpr___redArg___lam__0" / 2;
}

type ToExprInst = lean_types::lean::to_expr::ToExpr<lean_obj::Obj>;

/// `{ toExpr, toTypeExpr }`.
fn to_expr_inst(to_expr: lean_obj::closure::Closure, type_expr: Expr) -> ToExprInst {
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    ToExpr::mk(to_expr.into_obj(), type_expr)
}

/// `instToExprBVBinOp._lam_0`: `toExpr op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVBinOp._lam_0", boxed)]
pub fn inst_to_expr_bv_bin_op_lam_0(op: u8) -> Expr {
    to_expr_bv_bin_op(BVBinOp::from_repr(op))
}

/// `instance : ToExpr BVBinOp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.instToExprBVBinOp",
    module = "Lean.Meta.Tactic.BVDecide.Reflect.Basic"
)]
pub fn inst_to_expr_bv_bin_op() -> ToExprInst {
    to_expr_inst(bin_op_lam_pap(), c(T_BIN_OP.get()))
}

/// `instToExprBVUnOp._lam_0`: `toExpr op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVUnOp._lam_0")]
pub fn inst_to_expr_bv_un_op_lam_0(op: lean_obj::Obj) -> Expr {
    to_expr_bv_un_op(&BVUnOp::from_obj(op))
}

/// `instance : ToExpr BVUnOp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.instToExprBVUnOp",
    module = "Lean.Meta.Tactic.BVDecide.Reflect.Basic"
)]
pub fn inst_to_expr_bv_un_op() -> ToExprInst {
    to_expr_inst(un_op_lam_pap(), c(T_UN_OP.get()))
}

/// `instToExprBVExpr._lam_0 w x`: `go x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVExpr._lam_0")]
pub fn inst_to_expr_bv_expr_lam_0(_w: lean_obj::Obj, x: lean_obj::Obj) -> Expr {
    bv_expr_go(&BVExpr::from_obj(x))
}

/// `instance : ToExpr (BVExpr w)`: its type `BVExpr w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVExpr")]
pub fn inst_to_expr_bv_expr(w: Nat) -> ToExprInst {
    let ty = Expr::app(c(T_BV_EXPR.get()), nat(&w));
    to_expr_inst(bv_expr_lam_pap(w), ty)
}

/// `instToExprBVBinPred._lam_0`: `toExpr p`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVBinPred._lam_0", boxed)]
pub fn inst_to_expr_bv_bin_pred_lam_0(p: u8) -> Expr {
    to_expr_bv_bin_pred(BVBinPred::from_repr(p))
}

/// `instance : ToExpr BVBinPred`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.instToExprBVBinPred",
    module = "Lean.Meta.Tactic.BVDecide.Reflect.Basic"
)]
pub fn inst_to_expr_bv_bin_pred() -> ToExprInst {
    to_expr_inst(bin_pred_lam_pap(), c(T_BIN_PRED.get()))
}

/// `instToExprGate._lam_0`: `toExpr g`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprGate._lam_0", boxed)]
pub fn inst_to_expr_gate_lam_0(g: u8) -> Expr {
    to_expr_gate(Gate::from_repr(g))
}

/// `instance : ToExpr Gate`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.instToExprGate",
    module = "Lean.Meta.Tactic.BVDecide.Reflect.Basic"
)]
pub fn inst_to_expr_gate() -> ToExprInst {
    to_expr_inst(gate_lam_pap(), c(T_GATE.get()))
}

/// `instance : ToExpr BVPred`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.instToExprBVPred",
    module = "Lean.Meta.Tactic.BVDecide.Reflect.Basic"
)]
pub fn inst_to_expr_bv_pred() -> ToExprInst {
    to_expr_inst(bv_pred_go_pap(), c(T_BV_PRED.get()))
}

/// `instToExprBoolExpr.go x` at the `ToExpr α` instance `inst`.
pub fn bool_expr_go(
    inst: &ToExprInst,
    x: &lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<
        lean_obj::Obj,
    >,
) -> Expr {
    use lean_types::lean::to_expr::ToExprApi;
    use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExprView;
    let ty = inst.to_type_expr().clone();
    match x.view() {
        BoolExprView::Literal { a0 } => {
            let lit =
                lean_obj::closure::Closure::from_obj(inst.to_expr().clone()).apply1(a0.clone());
            app(c(B_LITERAL.get()), &[&ty, &Expr::from_obj(lit)])
        }
        BoolExprView::Const { a0 } => {
            let b = c(if a0 {
                BOOL_TRUE.get()
            } else {
                BOOL_FALSE.get()
            });
            app(c(B_CONST.get()), &[&ty, &b])
        }
        BoolExprView::Not { a0 } => app(c(B_NOT.get()), &[&ty, &bool_expr_go(inst, a0)]),
        BoolExprView::Gate { a0, a1, a2 } => app(
            c(B_GATE.get()),
            &[
                &ty,
                &to_expr_gate(a0),
                &bool_expr_go(inst, a1),
                &bool_expr_go(inst, a2),
            ],
        ),
        BoolExprView::Ite { a0, a1, a2 } => app(
            c(B_ITE.get()),
            &[
                &ty,
                &bool_expr_go(inst, a0),
                &bool_expr_go(inst, a1),
                &bool_expr_go(inst, a2),
            ],
        ),
        BoolExprView::_Phantom(n, _) => match n {},
    }
}

/// `instToExprBoolExpr.go` (its type argument erased).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBoolExpr.go._redArg")]
pub fn inst_to_expr_bool_expr_go_red_arg(inst: lean_obj::Obj, x: lean_obj::Obj) -> Expr {
    bool_expr_go(&ToExprInst::from_obj(inst), &Value::from_obj(x))
}

/// `instToExprBoolExpr._redArg._lam_0 inst x`: `go x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBoolExpr._redArg._lam_0")]
pub fn inst_to_expr_bool_expr_lam_0(inst: lean_obj::Obj, x: lean_obj::Obj) -> Expr {
    bool_expr_go(&ToExprInst::from_obj(inst), &Value::from_obj(x))
}

/// `instance [ToExpr α] : ToExpr (BoolExpr α)`: its type `BoolExpr α`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBoolExpr._redArg")]
pub fn inst_to_expr_bool_expr_red_arg(inst: lean_obj::Obj) -> ToExprInst {
    let inst = ToExprInst::from_obj(inst);
    use lean_types::lean::to_expr::ToExprApi;
    let ty = Expr::app(c(T_BOOL_EXPR.get()), inst.to_type_expr().clone());
    to_expr_inst(bool_expr_lam_pap(inst.into_obj()), ty)
}

/// `instance [ToExpr α] : ToExpr (BoolExpr α)` (`α` erased).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBoolExpr", erased = [0])]
pub fn inst_to_expr_bool_expr(inst: ToExprInst) -> ToExprInst {
    inst_to_expr_bool_expr_red_arg(inst.into_obj())
}

/// `instToExprBoolExpr.go` (`α` erased).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBoolExpr.go", erased = [0])]
pub fn inst_to_expr_bool_expr_go(
    inst: ToExprInst,
    x: lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<lean_obj::Obj>,
) -> Expr {
    bool_expr_go(&inst, &x)
}

// ---------------------------------------------------------------------------------------------
// `M` and `LemmaM` helpers

use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ReifiedBVExpr, ReifiedBVLogical, ReifiedBVPred,
};

/// `M.simplifyBinaryProof' mkFRefl fst fproof mkSRefl snd sproof`.
pub(crate) fn simplify_binary_proof_q(
    mk_f_refl: impl Fn(&Expr) -> Expr,
    fst: &Expr,
    fproof: Option<Expr>,
    mk_s_refl: impl Fn(&Expr) -> Expr,
    snd: &Expr,
    sproof: Option<Expr>,
) -> Option<(Expr, Expr)> {
    match (fproof, sproof) {
        (Some(f), Some(s)) => Some((f, s)),
        (Some(f), None) => Some((f, mk_s_refl(snd))),
        (None, Some(s)) => Some((mk_f_refl(fst), s)),
        (None, None) => None,
    }
}

/// `M.simplifyBinaryProof mkRefl fst fproof snd sproof`.
pub(crate) fn simplify_binary_proof(
    mk_refl: impl Fn(&Expr) -> Expr,
    fst: &Expr,
    fproof: Option<Expr>,
    snd: &Expr,
    sproof: Option<Expr>,
) -> Option<(Expr, Expr)> {
    simplify_binary_proof_q(&mk_refl, fst, fproof, &mk_refl, snd, sproof)
}

/// `M.simplifyTernaryProof mkRefl fst fproof snd sproof thd tproof`.
pub(crate) fn simplify_ternary_proof(
    mk_refl: impl Fn(&Expr) -> Expr,
    fst: &Expr,
    fproof: Option<Expr>,
    snd: &Expr,
    sproof: Option<Expr>,
    thd: &Expr,
    tproof: Option<Expr>,
) -> Option<(Expr, Expr, Expr)> {
    match (
        fproof,
        simplify_binary_proof(&mk_refl, snd, sproof, thd, tproof),
    ) {
        (Some(f), Some((s, t))) => Some((f, s, t)),
        (Some(f), None) => Some((f, mk_refl(snd), mk_refl(thd))),
        (None, Some((s, t))) => Some((mk_refl(fst), s, t)),
        (None, None) => None,
    }
}

/// `LemmaM.withBVExprCache e f`.
pub(crate) fn with_bv_expr_cache(
    m: &mut LemmaM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut LemmaM<'_>, &Expr) -> Res<Option<ReifiedBVExpr>>,
) -> Res<Option<ReifiedBVExpr>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(hit) = m.with_state(|s| s.bv_expr_cache().get(&key).cloned()) {
        return Ok(hit.get().cloned());
    }
    let res = f(m, e)?;
    let entry = match &res {
        Some(r) => lean_types::Option::some(r.clone()),
        None => lean_types::Option::none(),
    };
    // In place: the cache (a `Std.HashMap`, field 1) taken out of the exclusive state.
    m.state().update(|s| {
        crate::core::rt::fields::modify_field_as(
            s,
            1,
            |s| s.bv_expr_cache(),
            |c| c.insert(key, entry),
        )
    });
    Ok(res)
}

/// `LemmaM.withBVPredCache e f`.
pub(crate) fn with_bv_pred_cache(
    m: &mut LemmaM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut LemmaM<'_>, &Expr) -> Res<Option<ReifiedBVPred>>,
) -> Res<Option<ReifiedBVPred>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(hit) = m.with_state(|s| s.bv_pred_cache().get(&key).cloned()) {
        return Ok(hit.get().cloned());
    }
    let res = f(m, e)?;
    let entry = match &res {
        Some(r) => lean_types::Option::some(r.clone()),
        None => lean_types::Option::none(),
    };
    // In place: the cache (a `Std.HashMap`, field 2) taken out of the exclusive state.
    m.state().update(|s| {
        crate::core::rt::fields::modify_field_as(
            s,
            2,
            |s| s.bv_pred_cache(),
            |c| c.insert(key, entry),
        )
    });
    Ok(res)
}

/// `LemmaM.withBVLogicalCache e f`.
pub(crate) fn with_bv_logical_cache(
    m: &mut LemmaM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut LemmaM<'_>, &Expr) -> Res<Option<ReifiedBVLogical>>,
) -> Res<Option<ReifiedBVLogical>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(hit) = m.with_state(|s| s.bv_logical_cache().get(&key).cloned()) {
        return Ok(hit.get().cloned());
    }
    let res = f(m, e)?;
    let entry = match &res {
        Some(r) => lean_types::Option::some(r.clone()),
        None => lean_types::Option::none(),
    };
    // In place: the cache (a `Std.HashMap`, field 3) taken out of the exclusive state.
    m.state().update(|s| {
        crate::core::rt::fields::modify_field_as(
            s,
            3,
            |s| s.bv_logical_cache(),
            |c| c.insert(key, entry),
        )
    });
    Ok(res)
}

/// `M.getHyps`: the hypotheses being reflected.
pub fn get_hyps(
    m: &mut ReifyM<'_>,
) -> LArray<lean_types::lean::meta::tactic::bv_decide::reflect::basic::Hyp> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::ContextApi;
    m.ctx().hypotheses().clone()
}

/// `M.simplifyBinaryProof' mkFRefl fst fproof mkSRefl snd sproof`, its export: both proofs when
/// either is present, the missing one `mkFRefl fst` or `mkSRefl snd`; none when both are
/// missing.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.simplifyBinaryProof'")]
pub fn entry_simplify_binary_proof_prime(
    mk_f_refl: lean_obj::Obj,
    fst: Expr,
    fproof: lean_types::Option<Expr>,
    mk_s_refl: lean_obj::Obj,
    snd: Expr,
    sproof: lean_types::Option<Expr>,
) -> lean_types::Option<lean_types::Prod<Expr, Expr>> {
    use lean_types::{Option as LOption, Prod};
    let refl = |f: lean_obj::Obj, e: Expr| {
        Expr::from_obj(lean_obj::closure::Closure::from_obj(f).apply1(e.into_obj()))
    };
    match (fproof.get().cloned(), sproof.get().cloned()) {
        (Some(f), Some(s)) => LOption::some(Prod::new(f, s)),
        (Some(f), None) => LOption::some(Prod::new(f, refl(mk_s_refl, snd))),
        (None, Some(s)) => LOption::some(Prod::new(refl(mk_f_refl, fst), s)),
        (None, None) => LOption::none(),
    }
}

/// `M.simplifyBinaryProof mkRefl fst fproof snd sproof`, its export: `simplifyBinaryProof'`
/// with `mkRefl` for both.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.M.simplifyBinaryProof")]
pub fn entry_simplify_binary_proof(
    mk_refl: lean_obj::Obj,
    fst: Expr,
    fproof: lean_types::Option<Expr>,
    snd: Expr,
    sproof: lean_types::Option<Expr>,
) -> lean_types::Option<lean_types::Prod<Expr, Expr>> {
    entry_simplify_binary_proof_prime(mk_refl.clone(), fst, fproof, mk_refl, snd, sproof)
}

// ---------------------------------------------------------------------------------------------
// v4.34.1's `Normalize.Hyp`, `HypSource` and `Target` (`Normalize/Basic.lean`), which v4.33.1's
// Normalize.Basic does not have: their instances and the bridge from v4.33.1's `bvNormalize`,
// kept for the v4.34.1 Reflect, Prover, Main, Counterexample and frontend code here until their
// v4.33.1 ports replace it.

use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    Hyp, HypApi, HypSource, HypSourceApi, HypSourceView, Target, TargetView,
};

/// `Target.mvarId target`.
pub fn target_mvar_id(t: &Target) -> lean_types::lean::expr::MVarId {
    match t.view() {
        TargetView::MvarIdTarget { mvar } => mvar.clone(),
        TargetView::GrindTarget { goal } => {
            use lean_types::lean::meta::tactic::grind::types::GoalApi;
            goal.mvar_id().clone()
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
}

/// `Target.mvarId target`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Target.mvarId", boxed)]
pub fn entry_target_mvar_id(t: &Target) -> lean_types::lean::expr::MVarId {
    target_mvar_id(t)
}

/// The propositions of `goal`'s local context as hypotheses (v4.34.1's `collectTargetHyps` for
/// an `MVarId` target): name, type (`instantiateMVars`), the free variable, `.lctx`.
pub fn goal_hyps(
    m: &mut lean_types::monad::MetaM<'_>,
    goal: &lean_types::lean::expr::MVarId,
) -> Res<LArray<Hyp>> {
    use crate::meta::basic::MetaOps;
    m.with_mvar_context(goal, |m| {
        let mut hyps = Vec::new();
        for fvar in crate::meta::tactic_util::get_prop_hyps(m)? {
            let name = crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar.clone())?;
            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar.clone())?;
            let ty = m.instantiate_mvars(ty);
            hyps.push(Hyp::mk(
                name,
                ty,
                Expr::fvar(fvar.clone()),
                HypSource::lctx(fvar),
            ));
        }
        Ok(LArray::from_vec(hyps))
    })
}

/// v4.33.1's `bvNormalize` on the target's goal: `None` when the preprocessing closed it, else
/// the new goal and its hypotheses.
pub fn normalize_target(
    m: &mut lean_types::monad::MetaM<'_>,
    target: &Target,
    cfg: &lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
) -> Res<Option<(lean_types::lean::expr::MVarId, LArray<Hyp>)>> {
    let Some(goal) =
        crate::sym::bv_decide::normalize::bv_normalize(m, target_mvar_id(target), cfg)?
    else {
        return Ok(None);
    };
    let hyps = goal_hyps(m, &goal)?;
    Ok(Some((goal, hyps)))
}

/// `instToMessageDataHypSource.stripFlatten s`.
pub fn hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    let mut s = s.clone();
    loop {
        let next = match s.view() {
            HypSourceView::AndFlattened { s: inner } => inner.clone(),
            _ => return s,
        };
        s = next;
    }
}

/// `instToMessageDataHypSource.go s`.
pub fn hyp_source_msg(s: &HypSource) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::{MessageData, of_expr, of_str};
    let c = MessageData::compose;
    match s.view() {
        HypSourceView::Lctx { fvar } => {
            c(of_str("assumption "), of_expr(&Expr::fvar(fvar.clone())))
        }
        HypSourceView::EnumDomain { n } => c(
            of_str("enum domain size lemma for "),
            crate::data::vocab::message::message_of_name(n.clone()),
        ),
        HypSourceView::StructureProjection { e } => {
            c(of_str("structure lemma projection: "), of_expr(e))
        }
        HypSourceView::AndFlattened { s } => c(
            of_str("and flattening from "),
            hyp_source_msg(&hyp_source_strip_flatten(s)),
        ),
        HypSourceView::Grind => of_str("grind state"),
        _ => unreachable!(),
    }
}

/// `instToMessageDataHypSource.go s`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.go")]
pub fn entry_hyp_source_msg(s: HypSource) -> crate::core::rt::message::MessageData {
    hyp_source_msg(&s)
}

/// `instToMessageDataHypSource.stripFlatten s`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.stripFlatten",
    boxed
)]
pub fn entry_hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    hyp_source_strip_flatten(s)
}

lean_obj::import! {
    /// `instToMessageDataHypSource.go`, as the instance holds it.
    pap fn hyp_source_go_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHypSource_go" / 1;
    /// `instBEqHyp._lam_0`.
    pap fn beq_hyp_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0___boxed" / 2;
    /// `instHashableHyp._lam_0`.
    pap fn hashable_hyp_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0___boxed" / 1;
    /// `instToMessageDataHyp._lam_0`.
    pap fn to_message_data_hyp_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHyp___lam__0" / 1;
}

/// `instance : ToMessageData HypSource`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp_source() -> lean_obj::Obj {
    hyp_source_go_pap().into_obj()
}

/// `instBEqHyp._lam_0`: hypotheses are equal when their types are.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp._lam_0", boxed)]
pub fn beq_hyp(lhs: &lean_obj::Obj, rhs: &lean_obj::Obj) -> u8 {
    let (lhs, rhs) = (Hyp::cast_ref(lhs), Hyp::cast_ref(rhs));
    slean_leanobj::expr_eq::expr_eqv(lhs.r#type(), rhs.r#type()) as u8
}

/// `instance : BEq Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_beq_hyp() -> lean_obj::Obj {
    beq_hyp_pap().into_obj()
}

/// `instHashableHyp._lam_0`: the type's hash.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp._lam_0", boxed)]
pub fn hash_hyp(hyp: &lean_obj::Obj) -> u64 {
    let hyp = Hyp::cast_ref(hyp);
    crate::data::vocab::expr::hash(hyp.r#type())
}

/// `instance : Hashable Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_hashable_hyp() -> lean_obj::Obj {
    hashable_hyp_pap().into_obj()
}

/// `instToMessageDataHyp._lam_0`: the type.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp._lam_0")]
pub fn to_message_data_hyp(hyp: lean_obj::Obj) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_expr(Hyp::from_obj(hyp).r#type())
}

/// `instance : ToMessageData Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp() -> lean_obj::Obj {
    to_message_data_hyp_pap().into_obj()
}
