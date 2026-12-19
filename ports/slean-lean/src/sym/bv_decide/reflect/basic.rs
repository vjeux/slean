//! Port of the first-order parts of Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Reflect/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the `ToExpr` translations of bv_decide's reflected syntax (`BVExpr`, `BVPred`
//! and their operators; the generic `BoolExpr` instance stays Lean's), the atom wrappers, and
//! `ReifyM`'s atom table (`isAtom`, `getAtomNumber`, `lookup`, `atoms`, `atomsAssignmentMap`).
//! `ReifyM.run`, `atomsAssignmentExpr` (an `RArray.toExpr` closure), the `evalsAtAtoms` caches
//! (they run stored `ReifyM` closures) and the proof combinators stay Lean's.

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

/// `mkBoolAtomWrapper e`: `BitVec.ofBool e`, shared.
pub fn mk_bool_atom_wrapper(s: &mut SymM<'_>, e: &Expr) -> Res<Expr> {
    crate::sym::sym_m::share(s, Expr::app(c(BITVEC_OF_BOOL.get()), e.clone()))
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
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVExpr.go")]
pub fn entry_bv_expr_go(_w: Nat, x: BVExpr) -> Expr {
    bv_expr_go(&x)
}

/// `instToExprBVPred.go x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.instToExprBVPred.go")]
pub fn entry_bv_pred_go(x: BVPred) -> Expr {
    bv_pred_go(&x)
}

/// `mkBoolAtomWrapper e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.mkBoolAtomWrapper", boxed)]
pub fn entry_mk_bool_atom_wrapper(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    mk_bool_atom_wrapper(s, &e)
}

/// `FunAtom.atomExpr funAtom`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.FunAtom.atomExpr", boxed)]
pub fn entry_fun_atom_atom_expr(
    s: &mut SymM<'_>,
    fa: lean_types::lean::meta::tactic::bv_decide::reflect::basic::FunAtom,
) -> Res<Expr> {
    fun_atom_atom_expr(s, &fa)
}

/// Version-neutral access to `SymM` inside `ReifyM` (`GrindM`-stacked in >= v4.36, `SymM`-stacked in <= v4.35).
pub(crate) fn reify_sym<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// Version-neutral access to `MetaM` inside `ReifyM`.
pub(crate) fn reify_meta<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    reify_sym(m).inner_mut()
}

/// Version-neutral access to `CoreM` inside `ReifyM`.
pub(crate) fn reify_core<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut lean_types::monad::CoreM<'a> {
    reify_meta(m).inner_mut()
}

// ----- ReifyM's atom table

use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{Atom, AtomApi, StateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_rt::containers::HashMapExt;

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
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.ReifyM.lookup Lean.Meta.Tactic.BVDecide.Reflect.Basic:392:6: The same atom occurs with different widths, this is a bug",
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

        s.with_atoms_assignment_expr_cache(lean_types::Option::none())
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
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.isAtom", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_is_atom(m: &mut ReifyM<'_>, e: &Expr) -> Res<bool> {
    Ok(is_atom(m, e))
}

/// `ReifyM.getAtomNumber e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.getAtomNumber", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_get_atom_number(m: &mut ReifyM<'_>, e: &Expr) -> Res<lean_types::Option<Nat>> {
    Ok(match get_atom_number(m, e) {
        Some(n) => lean_types::Option::some(n),
        None => lean_types::Option::none(),
    })
}

/// `ReifyM.lookup e width synthetic`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.lookup", boxed)]
pub fn entry_lookup(m: &mut ReifyM<'_>, e: Expr, width: Nat, synthetic: bool) -> Res<Nat> {
    lookup(m, &e, &width, synthetic)
}

/// `ReifyM.atoms`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.atoms", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_atoms(m: &mut ReifyM<'_>) -> Res<LArray<lean_types::Prod<Nat, Expr>>> {
    Ok(LArray::from_vec(
        atoms(m)
            .into_iter()
            .map(|(w, e)| lean_types::Prod::new(w, e))
            .collect(),
    ))
}

/// `ReifyM.atomsAssignmentMap`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.atomsAssignmentMap", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.addLemma", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_lemma_add_lemma(m: &mut LemmaM<'_>, lemma: SatAtBVLogical) -> Res<()> {
    lemma_add_lemma(m, lemma);
    Ok(())
}

/// `LemmaM.resetLemmas`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.resetLemmas", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_lemma_reset_lemmas(m: &mut LemmaM<'_>) -> Res<()> {
    lemma_reset_lemmas(m);
    Ok(())
}

/// `LemmaM.getLemmas`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.getLemmas", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_lemma_get_lemmas(m: &mut LemmaM<'_>) -> Res<LArray<SatAtBVLogical>> {
    Ok(lemma_get_lemmas(m))
}

// ----- Running `ReifyM` and `LemmaM`, and the atoms' assignment

crate::name! {
    PACKED_BIT_VEC = "Std.Tactic.BVDecide.BVExpr.PackedBitVec",
    PACKED_BIT_VEC_MK = "Std.Tactic.BVDecide.BVExpr.PackedBitVec.mk",
}

/// `({} : State)`: no atoms, no caches and an empty theory state.
fn empty_state() -> lean_types::lean::meta::tactic::bv_decide::reflect::basic::State {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{State, StateApi};
    use slean_rt::containers::HashMapExt;

    {
        use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
            FunState, FunStateApi, TheoryState, TheoryStateApi,
        };
        State::mk(
            HashMapExt::empty(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            HashMapExt::empty(),
            TheoryState::mk(FunState::mk(LArray::new(), LArray::new(), LArray::new())),
        )
    }
}

/// `ReifyM.run x hypotheses cfg`: `x` over the hypotheses (their types shared) and the
/// configuration, from the empty state.
pub fn reify_m_run<R>(
    g: &mut lean_types::monad::GrindM<'_>,
    hypotheses: &LArray<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp>,
    cfg: lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
    x: impl FnOnce(&mut ReifyM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::{Layer, MonadHandle};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::HypApi;
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{Context, ContextApi};
    let mut hyps = Vec::with_capacity(hypotheses.len());
    for hyp in hypotheses.iter() {
        let ty = crate::sym::sym_m::share_common(g.inner_mut().inner_mut(), hyp.r#type().clone())?;
        hyps.push(hyp.clone().with_type(ty));
    }
    let ctx = Context::mk(LArray::from_vec(hyps), cfg);
    let (r, _) = Layer::run(&ctx, empty_state(), g.reborrow(), |l| x(&mut l.reborrow()));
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

/// `atomsAssignmentExpr`: the atoms as an `RArray` of `PackedBitVec`s, cached until the next
/// atom.
pub fn atoms_assignment_expr(m: &mut ReifyM<'_>) -> Res<Expr> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::StateApi;
    let cached = m.with_state(|s| s.atoms_assignment_expr_cache().get().cloned());
    if let Some(c) = cached {
        return Ok(c);
    }
    update_atoms_assignment(m)
}

/// `atomsAssignmentExpr.updateAtomsAssignment`.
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
    m.state()
        .update(|s| s.with_atoms_assignment_expr_cache(cached));
    Ok(e)
}

/// `ReifyM.run x hypotheses cfg`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_reify_m_run(
    g: &mut lean_types::monad::GrindM<'_>,
    x: lean_obj::Obj,
    hypotheses: LArray<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp>,
    cfg: lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
) -> Res<lean_obj::Obj> {
    reify_m_run(g, &hypotheses, cfg, |m| {
        lean_obj::closure::Closure::from_obj(x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `LemmaM.run x state`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LemmaM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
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

/// `atomsAssignmentExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.atomsAssignmentExpr", boxed)]
pub fn entry_atoms_assignment_expr(m: &mut ReifyM<'_>) -> Res<Expr> {
    atoms_assignment_expr(m)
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
// `ReifyM` and `LemmaM` helpers

use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ReifiedBVExpr, ReifiedBVLogical, ReifiedBVPred,
};

/// `ReifyM.simplifyBinaryProof' mkFRefl fst fproof mkSRefl snd sproof`.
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

/// `ReifyM.simplifyBinaryProof mkRefl fst fproof snd sproof`.
pub(crate) fn simplify_binary_proof(
    mk_refl: impl Fn(&Expr) -> Expr,
    fst: &Expr,
    fproof: Option<Expr>,
    snd: &Expr,
    sproof: Option<Expr>,
) -> Option<(Expr, Expr)> {
    simplify_binary_proof_q(&mk_refl, fst, fproof, &mk_refl, snd, sproof)
}

/// `ReifyM.simplifyTernaryProof mkRefl fst fproof snd sproof thd tproof`.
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

/// `ReifyM.modifyTheoryState f`.
pub fn modify_theory_state(
    m: &mut ReifyM<'_>,
    f: impl FnOnce(
        lean_types::lean::meta::tactic::bv_decide::reflect::basic::TheoryState,
    ) -> lean_types::lean::meta::tactic::bv_decide::reflect::basic::TheoryState,
) {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::StateApi;
    m.state().update(|s| {
        let ts = f(s.theory_state().clone());
        s.with_theory_state(ts)
    });
}

/// `ReifyM.getHyps`: the hypotheses being reflected.
pub fn get_hyps(
    m: &mut ReifyM<'_>,
) -> LArray<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::ContextApi;
    m.ctx().hypotheses().clone()
}

/// `ReifyM.simplifyBinaryProof' mkFRefl fst fproof mkSRefl snd sproof`
/// (src/Lean/Meta/Tactic/BVDecide/Reflect/Basic.lean), its export: both proofs when either is
/// present, the missing one `mkFRefl fst` or `mkSRefl snd`; none when both are missing. (Written
/// by runtime in kernel-perf's crate, new functions only.)
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.simplifyBinaryProof'")]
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

/// `ReifyM.simplifyBinaryProof mkRefl fst fproof snd sproof`, its export: `simplifyBinaryProof'`
/// with `mkRefl` for both.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifyM.simplifyBinaryProof")]
pub fn entry_simplify_binary_proof(
    mk_refl: lean_obj::Obj,
    fst: Expr,
    fproof: lean_types::Option<Expr>,
    snd: Expr,
    sproof: lean_types::Option<Expr>,
) -> lean_types::Option<lean_types::Prod<Expr, Expr>> {
    entry_simplify_binary_proof_prime(mk_refl.clone(), fst, fproof, mk_refl, snd, sproof)
}
