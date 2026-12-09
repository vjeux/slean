//! Port of the first-order parts of Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Reflect/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the `ToExpr` translations of bv_decide's reflected syntax (`BVExpr`, `BVPred`
//! and their operators; the generic `BoolExpr` instance stays Lean's), the atom wrappers, and
//! `ReifyM`'s atom table (`isAtom`, `getAtomNumber`, `lookup`, `atoms`, `atomsAssignmentMap`).
//! `ReifyM.run`, `atomsAssignmentExpr` (an `RArray.toExpr` closure), the `evalsAtAtoms` caches
//! (they run stored `ReifyM` closures) and the proof combinators stay Lean's.

use lean_obj::{LArray, Nat};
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
    BITVEC_OF_BOOL = "BitVec.ofBool",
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
    lean_calls::lean::expr::mk_nat_lit(n.clone())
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

/// `mkBoolAtomWrapper e`: `BitVec.ofBool e`, shared.
pub fn mk_bool_atom_wrapper(s: &mut SymM<'_>, e: &Expr) -> Res<Expr> {
    crate::sym_m::share(s, Expr::app(c(BITVEC_OF_BOOL.get()), e.clone()))
}

/// `FunAtom.atomExpr funAtom`.
pub fn fun_atom_atom_expr(
    s: &mut SymM<'_>,
    fa: &lean_types::lean::meta::tactic::bv_decide::reflect::basic::FunAtom,
) -> Res<Expr> {
    if fa.is_bool_atom() {
        mk_bool_atom_wrapper(s, fa.fun_expr())
    } else {
        Ok(fa.fun_expr().clone())
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `instToExprBVExpr.go x`.
pub fn entry_bv_expr_go(_w: Nat, x: BVExpr) -> Expr {
    bv_expr_go(&x)
}

/// `instToExprBVPred.go x`.
pub fn entry_bv_pred_go(x: BVPred) -> Expr {
    bv_pred_go(&x)
}

/// `mkBoolAtomWrapper e`.
pub fn entry_mk_bool_atom_wrapper(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    mk_bool_atom_wrapper(s, &e)
}

/// `FunAtom.atomExpr funAtom`.
pub fn entry_fun_atom_atom_expr(
    s: &mut SymM<'_>,
    fa: lean_types::lean::meta::tactic::bv_decide::reflect::basic::FunAtom,
) -> Res<Expr> {
    fun_atom_atom_expr(s, &fa)
}

// ----- ReifyM's atom table

use lean_containers::HashMapExt;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{Atom, AtomApi, StateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;

/// `ReifyM.isAtom e`.
pub fn is_atom(m: &mut ReifyM<'_>, e: &Expr) -> bool {
    let key = ExprPtr::mk(e.clone());
    m.with_state(|s| s.atoms().contains(&key))
}

/// `ReifyM.getAtomNumber e`.
pub fn get_atom_number(m: &mut ReifyM<'_>, e: &Expr) -> Option<Nat> {
    let key = ExprPtr::mk(e.clone());
    m.with_state(|s| s.atoms().get(&key).map(|a| a.atom_number().clone()))
}

/// `ReifyM.lookup e width synthetic`: the atom's number, registering a new atom.
pub fn lookup(m: &mut ReifyM<'_>, e: &Expr, width: &Nat, synthetic: bool) -> Res<Nat> {
    let key = ExprPtr::mk(e.clone());
    if let Some(atom) = m.with_state(|s| s.atoms().get(&key).cloned()) {
        if width != atom.width() {
            // `panic!` in a `ReifyM Unit` statement: the panic, then `pure ()`.
            crate::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.ReifyM.lookup Lean.Meta.Tactic.BVDecide.Reflect.Basic:392:6: The same atom occurs with different widths, this is a bug",
            );
        }
        return Ok(atom.atom_number().clone());
    }
    use slean_core::rt::message::{MessageData, of_expr, of_str, of_text};
    crate::name! { META_TACTIC_BV = "Meta.Tactic.bv" }
    slean_core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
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
        let atoms = s.atoms().clone().insert(key, atom);
        s.with_atoms(atoms)
            .with_atoms_assignment_expr_cache(lean_types::Option::none())
            .with_atoms_assignment_map_cache(lean_types::Option::none())
            .with_evals_at_cache(HashMap::empty())
    });
    Ok(ident)
}

/// `ReifyM.atoms`: the atoms' widths and expressions, by atom number.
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

type AssignmentMap =
    HashMap<Nat, lean_types::Prod<Nat, lean_types::Prod<Expr, lean_types::Boxed<bool>>>>;

/// `ReifyM.atomsAssignmentMap`: atom number ↦ (width, expression, synthetic), cached.
pub fn atoms_assignment_map(m: &mut ReifyM<'_>) -> AssignmentMap {
    if let Some(cache) = m.with_state(|s| s.atoms_assignment_map_cache().get().cloned()) {
        return cache;
    }
    // updateAtomsAssignment: `HashMap.ofList` over `atoms.toList` (fold order).
    let pairs: Vec<(Nat, Nat, Expr, bool)> = m.with_state(|s| {
        s.atoms().fold(Vec::new(), |mut v, k, a| {
            v.push((
                a.atom_number().clone(),
                a.width().clone(),
                k.expr().clone(),
                a.synthetic(),
            ));
            v
        })
    });
    let mut map: AssignmentMap = HashMap::empty();
    for (n, w, e, syn) in pairs {
        map = map.insert(
            n,
            lean_types::Prod::new(w, lean_types::Prod::new(e, lean_types::Boxed::new(syn))),
        );
    }
    let map2 = map.clone();
    m.state()
        .update(|s| s.with_atoms_assignment_map_cache(lean_types::Option::some(map2)));
    map
}

/// `ReifyM.isAtom e`.
pub fn entry_is_atom(m: &mut ReifyM<'_>, e: &Expr) -> Res<bool> {
    Ok(is_atom(m, e))
}

/// `ReifyM.getAtomNumber e`.
pub fn entry_get_atom_number(m: &mut ReifyM<'_>, e: &Expr) -> Res<lean_types::Option<Nat>> {
    Ok(match get_atom_number(m, e) {
        Some(n) => lean_types::Option::some(n),
        None => lean_types::Option::none(),
    })
}

/// `ReifyM.lookup e width synthetic`.
pub fn entry_lookup(m: &mut ReifyM<'_>, e: Expr, width: Nat, synthetic: bool) -> Res<Nat> {
    lookup(m, &e, &width, synthetic)
}

/// `ReifyM.atoms`.
pub fn entry_atoms(m: &mut ReifyM<'_>) -> Res<LArray<lean_types::Prod<Nat, Expr>>> {
    Ok(LArray::from_vec(
        atoms(m)
            .into_iter()
            .map(|(w, e)| lean_types::Prod::new(w, e))
            .collect(),
    ))
}

/// `ReifyM.atomsAssignmentMap`.
pub fn entry_atoms_assignment_map(m: &mut ReifyM<'_>) -> Res<AssignmentMap> {
    Ok(atoms_assignment_map(m))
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

/// `LemmaM.resetLemmas`.
pub fn lemma_reset_lemmas(m: &mut LemmaM<'_>) {
    m.state().update(|s| s.with_lemmas(LArray::new()));
}

/// `LemmaM.getLemmas`.
pub fn lemma_get_lemmas(m: &mut LemmaM<'_>) -> LArray<SatAtBVLogical> {
    m.with_state(|s| s.lemmas().clone())
}

/// `LemmaM.addLemma lemma`.
pub fn entry_lemma_add_lemma(m: &mut LemmaM<'_>, lemma: SatAtBVLogical) -> Res<()> {
    lemma_add_lemma(m, lemma);
    Ok(())
}

/// `LemmaM.resetLemmas`.
pub fn entry_lemma_reset_lemmas(m: &mut LemmaM<'_>) -> Res<()> {
    lemma_reset_lemmas(m);
    Ok(())
}

/// `LemmaM.getLemmas`.
pub fn entry_lemma_get_lemmas(m: &mut LemmaM<'_>) -> Res<LArray<SatAtBVLogical>> {
    Ok(lemma_get_lemmas(m))
}
