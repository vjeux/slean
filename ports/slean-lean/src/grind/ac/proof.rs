//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Proof.lean`: the proof terms of the AC
//! procedure's justifications (`EqCnstr.toExprProof`, `DiseqCnstr.toExprProof`,
//! `mkExprEqSeqProof`) with the `ProofM` helpers (`caching`, the `declare!` declarations of
//! variables, expressions and sequences, the theorem prefixes and the instance getters).
//! `mkContext` and `withProofContext` bind the declarations as `let`s for `DiseqCnstr.setUnsat` and
//! `propagateEq`.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order. The declaration maps are Lean's `Std.HashMap`s, updated with the
//! instances the compiled code uses (`instHashableSeq_lean`, `instBEqSeq`, …), so `mkContext`
//! binds them in the same order.
//!
//! Safe code over the `ACProofM` handle, lean-types views and lean-containers; entries from
//! export!.

use crate::grind::handles::Res;
use crate::m;
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::List;
use lean_types::init::grind::ac::{Expr as AcExpr, Seq};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::proof::{Context, ContextApi, State, StateApi};
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr, DiseqCnstrApi, DiseqCnstrProofView, EqCnstr, EqCnstrApi, EqCnstrProofView,
    StructApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{ACM, ACProofM, GoalM};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::KeyOps;

name! {
    EQ_NORM_A = "Lean.Grind.AC.eq_norm_a",
    EQ_NORM_AI = "Lean.Grind.AC.eq_norm_ai",
    EQ_NORM_AC = "Lean.Grind.AC.eq_norm_ac",
    EQ_NORM_ACI = "Lean.Grind.AC.eq_norm_aci",
    REFL = "Lean.Grind.AC.refl",
    EQ_ERASE_DUP = "Lean.Grind.AC.eq_erase_dup",
    EQ_ERASE_DUP_RHS = "Lean.Grind.AC.eq_erase_dup_rhs",
    EQ_ERASE0 = "Lean.Grind.AC.eq_erase0",
    EQ_ERASE0_RHS = "Lean.Grind.AC.eq_erase0_rhs",
    EQ_SIMP_LHS_EXACT = "Lean.Grind.AC.eq_simp_lhs_exact",
    EQ_SIMP_RHS_EXACT = "Lean.Grind.AC.eq_simp_rhs_exact",
    EQ_SIMP_LHS_PREFIX = "Lean.Grind.AC.eq_simp_lhs_prefix",
    EQ_SIMP_RHS_PREFIX = "Lean.Grind.AC.eq_simp_rhs_prefix",
    EQ_SIMP_LHS_SUFFIX = "Lean.Grind.AC.eq_simp_lhs_suffix",
    EQ_SIMP_RHS_SUFFIX = "Lean.Grind.AC.eq_simp_rhs_suffix",
    EQ_SIMP_LHS_MIDDLE = "Lean.Grind.AC.eq_simp_lhs_middle",
    EQ_SIMP_RHS_MIDDLE = "Lean.Grind.AC.eq_simp_rhs_middle",
    EQ_SIMP_LHS_AC = "Lean.Grind.AC.eq_simp_lhs_ac",
    EQ_SIMP_RHS_AC = "Lean.Grind.AC.eq_simp_rhs_ac",
    EQ_ORIENT = "Lean.Grind.AC.eq_orient",
    SUPERPOSE_AC = "Lean.Grind.AC.superpose_ac",
    SUPERPOSE = "Lean.Grind.AC.superpose",
    SUPERPOSE_AC_IDEMPOTENT = "Lean.Grind.AC.superpose_ac_idempotent",
    SUPERPOSE_HEAD_IDEMPOTENT = "Lean.Grind.AC.superpose_head_idempotent",
    SUPERPOSE_TAIL_IDEMPOTENT = "Lean.Grind.AC.superpose_tail_idempotent",
    DISEQ_NORM_A = "Lean.Grind.AC.diseq_norm_a",
    DISEQ_NORM_AI = "Lean.Grind.AC.diseq_norm_ai",
    DISEQ_NORM_AC = "Lean.Grind.AC.diseq_norm_ac",
    DISEQ_NORM_ACI = "Lean.Grind.AC.diseq_norm_aci",
    DISEQ_ERASE_DUP = "Lean.Grind.AC.diseq_erase_dup",
    DISEQ_ERASE0 = "Lean.Grind.AC.diseq_erase0",
    DISEQ_SIMP_LHS_EXACT = "Lean.Grind.AC.diseq_simp_lhs_exact",
    DISEQ_SIMP_RHS_EXACT = "Lean.Grind.AC.diseq_simp_rhs_exact",
    DISEQ_SIMP_LHS_PREFIX = "Lean.Grind.AC.diseq_simp_lhs_prefix",
    DISEQ_SIMP_RHS_PREFIX = "Lean.Grind.AC.diseq_simp_rhs_prefix",
    DISEQ_SIMP_LHS_SUFFIX = "Lean.Grind.AC.diseq_simp_lhs_suffix",
    DISEQ_SIMP_RHS_SUFFIX = "Lean.Grind.AC.diseq_simp_rhs_suffix",
    DISEQ_SIMP_LHS_MIDDLE = "Lean.Grind.AC.diseq_simp_lhs_middle",
    DISEQ_SIMP_RHS_MIDDLE = "Lean.Grind.AC.diseq_simp_rhs_middle",
    DISEQ_SIMP_LHS_AC = "Lean.Grind.AC.diseq_simp_lhs_ac",
    DISEQ_SIMP_RHS_AC = "Lean.Grind.AC.diseq_simp_rhs_ac",
    NORM_A = "Lean.Grind.AC.norm_a",
    NORM_AI = "Lean.Grind.AC.norm_ai",
    NORM_AC = "Lean.Grind.AC.norm_ac",
    NORM_ACI = "Lean.Grind.AC.norm_aci",
    EQ_EXPR_SEQ_SEQ = "Lean.Grind.AC.eq_expr_seq_seq",
}

fn acm<'b, 'a>(m: &'b mut ACProofM<'a>) -> &'b mut ACM<'a> {
    m.inner_mut().inner_mut()
}

fn goal<'b, 'a>(m: &'b mut ACProofM<'a>) -> &'b mut GoalM<'a> {
    acm(m).inner_mut()
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn rfl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// `AC.Seq`'s map instances in `ProofM.State` (`instHashableSeq_lean`, `instBEqSeq`).
struct SeqOps;
impl KeyOps for SeqOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::derived::lean_meta_grind_ac_inst_hashable_seq_lean_hash(Seq::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<crate::data::derive_rt::Rt>(
            Seq::cast_ref(a),
            Seq::cast_ref(b),
        )
    }
}

/// `AC.Expr`'s map instances in `ProofM.State` (`instHashableExpr_lean`, `instBEqExpr`).
struct ExprOps;
impl KeyOps for ExprOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::derived::lean_meta_grind_ac_inst_hashable_expr_lean_hash(AcExpr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_expr_beq::<crate::data::derive_rt::Rt>(
            AcExpr::cast_ref(a),
            AcExpr::cast_ref(b),
        )
    }
}

/// `caching c k` (private): `k`'s proof cached by `c`'s address (`ptrAddrUnsafe c >>> 2`).
fn caching(
    m: &mut ACProofM<'_>,
    c: &Obj,
    k: impl FnOnce(&mut ACProofM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let addr = Boxed::new((c.addr() as u64) >> 2);
    if let Some(h) = m.inner().with_state(|s| s.cache().get(&addr).cloned()) {
        return Ok(h);
    }
    let h = k(m)?;
    let h2 = h.clone();
    m.inner_mut().state().update(move |s| {
        let cache = s.cache().clone();
        let s = s.with_cache(HashMap::empty());
        s.with_cache(cache.insert(addr, h2))
    });
    Ok(h)
}

fn fresh_fvar(m: &mut ACProofM<'_>) -> Expr {
    let id = crate::meta::basic::MetaOps::mk_fresh_fvar_id(crate::grind::handles::meta(goal(m)));
    Expr::fvar(id)
}

/// `mkVarDecl x` (private, `declare! varDecls x`).
fn mk_var_decl(m: &mut ACProofM<'_>, x: &Nat) -> Res<Expr> {
    if let Some(e) = m.inner().with_state(|s| s.var_decls().get(x).cloned()) {
        return Ok(e);
    }
    let v = fresh_fvar(m);
    let (k, v2) = (x.clone(), v.clone());
    m.inner_mut().state().update(move |s| {
        let map = s.var_decls().clone();
        let s = s.with_var_decls(HashMap::empty());
        s.with_var_decls(map.insert(k, v2))
    });
    Ok(v)
}

fn raw_find(ops: &impl KeyOps, map: &Obj, k: &Obj) -> Option<Expr> {
    slean_rt::containers::hash_map::raw::find_entry(ops, map, k)
        .map(|(_, v)| Expr::cast_ref(v).clone())
}

/// `mkSeqDecl s` (private, `declare! seqDecls s`).
fn mk_seq_decl(m: &mut ACProofM<'_>, s: &Seq) -> Res<Expr> {
    if let Some(e) = m
        .inner()
        .with_state(|st| raw_find(&SeqOps, st.seq_decls().obj(), s.obj()))
    {
        return Ok(e);
    }
    let v = fresh_fvar(m);
    let (k, v2) = (s.clone(), v.clone());
    m.inner_mut().state().update(move |st| {
        let map = st.seq_decls().clone().into_obj();
        let st = st.with_seq_decls(HashMap::from_obj(
            slean_rt::containers::hash_map::raw::empty(8),
        ));
        let map = slean_rt::containers::hash_map::raw::insert(
            &SeqOps,
            map,
            k.into_obj(),
            v2.into_obj(),
            true,
        );
        st.with_seq_decls(HashMap::from_obj(map))
    });
    Ok(v)
}

/// `mkExprDecl e` (private, `declare! exprDecls e`).
fn mk_expr_decl(m: &mut ACProofM<'_>, e: &AcExpr) -> Res<Expr> {
    if let Some(x) = m
        .inner()
        .with_state(|st| raw_find(&ExprOps, st.expr_decls().obj(), e.obj()))
    {
        return Ok(x);
    }
    let v = fresh_fvar(m);
    let (k, v2) = (e.clone(), v.clone());
    m.inner_mut().state().update(move |st| {
        let map = st.expr_decls().clone().into_obj();
        let st = st.with_expr_decls(HashMap::from_obj(
            slean_rt::containers::hash_map::raw::empty(8),
        ));
        let map = slean_rt::containers::hash_map::raw::insert(
            &ExprOps,
            map,
            k.into_obj(),
            v2.into_obj(),
            true,
        );
        st.with_expr_decls(HashMap::from_obj(map))
    });
    Ok(v)
}

fn get_struct(
    m: &mut ACProofM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::ac::types::Struct> {
    crate::grind::ac::util::get_struct(acm(m))
}

fn missing_inst(m: &mut ACProofM<'_>, what: &str) -> Res<Expr> {
    let s = get_struct(m)?;
    let op = s.op().clone();
    crate::grind::handles::throw_error(goal(m), m!("`grind` internal error, `", op, "` ", what))
}

/// `getCommInst` (private).
fn get_comm_inst(m: &mut ACProofM<'_>) -> Res<Expr> {
    let s = get_struct(m)?;
    match s.comm_inst_q().get() {
        Some(i) => Ok(i.clone()),
        None => missing_inst(m, "is not commutative"),
    }
}

/// `getIdempotentInst` (private).
fn get_idempotent_inst(m: &mut ACProofM<'_>) -> Res<Expr> {
    let s = get_struct(m)?;
    match s.idempotent_inst_q().get() {
        Some(i) => Ok(i.clone()),
        None => missing_inst(m, "is not idempotent"),
    }
}

/// `getNeutralInst` (private).
fn get_neutral_inst(m: &mut ACProofM<'_>) -> Res<Expr> {
    let s = get_struct(m)?;
    match s.neutral_inst_q().get() {
        Some(i) => Ok(i.clone()),
        None => missing_inst(m, "does not have a neutral element"),
    }
}

fn prefix_head(
    s: &lean_types::lean::meta::tactic::grind::ac::types::Struct,
    decl_name: &Name,
) -> Expr {
    Expr::r#const(decl_name.clone(), List::from_vec(vec![s.u().clone()]))
}

fn get_context(m: &ACProofM<'_>) -> Expr {
    m.ctx().ctx().clone()
}

/// `mkPrefix declName` (private).
fn mk_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), get_context(m)],
    ))
}

/// `mkAPrefix declName` (private).
fn mk_a_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), get_context(m), s.assoc_inst().clone()],
    ))
}

/// `mkACPrefix declName` (private).
fn mk_ac_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    let ctx = get_context(m);
    let comm = get_comm_inst(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), ctx, s.assoc_inst().clone(), comm],
    ))
}

/// `mkAIPrefix declName` (private).
fn mk_ai_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    let ctx = get_context(m);
    let neutral = get_neutral_inst(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), ctx, s.assoc_inst().clone(), neutral],
    ))
}

/// `mkACIPrefix declName` (private).
fn mk_aci_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    let ctx = get_context(m);
    let comm = get_comm_inst(m)?;
    let neutral = get_neutral_inst(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[
            s.r#type().clone(),
            ctx,
            s.assoc_inst().clone(),
            comm,
            neutral,
        ],
    ))
}

/// `mkADPrefix declName` (private).
fn mk_ad_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    let ctx = get_context(m);
    let idem = get_idempotent_inst(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), ctx, s.assoc_inst().clone(), idem],
    ))
}

/// `mkACDPrefix declName` (private).
fn mk_acd_prefix(m: &mut ACProofM<'_>, decl_name: &Name) -> Res<Expr> {
    let s = get_struct(m)?;
    let ctx = get_context(m);
    let comm = get_comm_inst(m)?;
    let idem = get_idempotent_inst(m)?;
    Ok(app_n(
        prefix_head(&s, decl_name),
        &[s.r#type().clone(), ctx, s.assoc_inst().clone(), comm, idem],
    ))
}

fn is_commutative(m: &mut ACProofM<'_>) -> Res<bool> {
    crate::grind::ac::util::is_commutative(acm(m))
}

fn has_neutral(m: &mut ACProofM<'_>) -> Res<bool> {
    crate::grind::ac::util::has_neutral(acm(m))
}

/// The `core` prefix: by commutativity and neutral element.
fn core_prefix(m: &mut ACProofM<'_>, names: [&Name; 4]) -> Res<Expr> {
    let comm = is_commutative(m)?;
    let neutral = has_neutral(m)?;
    match (comm, neutral) {
        (false, false) => mk_a_prefix(m, names[0]),
        (false, true) => mk_ai_prefix(m, names[1]),
        (true, false) => mk_ac_prefix(m, names[2]),
        (true, true) => mk_aci_prefix(m, names[3]),
    }
}

/// `mkSeqDecl` on each sequence in order.
fn seqs(m: &mut ACProofM<'_>, ss: &[&Seq]) -> Res<Vec<Expr>> {
    let mut out = Vec::with_capacity(ss.len());
    for s in ss {
        out.push(mk_seq_decl(m, s)?);
    }
    Ok(out)
}

/// `EqCnstr.toExprProof c`.
pub fn eq_cnstr_to_expr_proof(m: &mut ACProofM<'_>, c: &EqCnstr) -> Res<Expr> {
    let obj = c.obj().clone();
    caching(m, &obj, |m| eq_cnstr_to_expr_proof_core(m, c))
}

fn eq_cnstr_to_expr_proof_core(m: &mut ACProofM<'_>, c: &EqCnstr) -> Res<Expr> {
    let h = c.h().clone();
    match h.view() {
        EqCnstrProofView::Core { a, b, ea, eb } => {
            let (a, b, ea, eb) = (a.clone(), b.clone(), ea.clone(), eb.clone());
            let h = core_prefix(
                m,
                [
                    EQ_NORM_A.get(),
                    EQ_NORM_AI.get(),
                    EQ_NORM_AC.get(),
                    EQ_NORM_ACI.get(),
                ],
            )?;
            let el = mk_expr_decl(m, &ea)?;
            let er = mk_expr_decl(m, &eb)?;
            let sl = mk_seq_decl(m, c.lhs())?;
            let sr = mk_seq_decl(m, c.rhs())?;
            let p = crate::grind::proof::mk_eq_proof(goal(m), a, b)?;
            Ok(app_n(h, &[el, er, sl, sr, rfl_true(), p]))
        }
        EqCnstrProofView::Refl { s } => {
            let s = s.clone();
            let h = mk_prefix(m, REFL.get())?;
            Ok(Expr::app(h, mk_seq_decl(m, &s)?))
        }
        EqCnstrProofView::EraseDup { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ad_prefix(m, EQ_ERASE_DUP.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.lhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::EraseDupRhs { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ad_prefix(m, EQ_ERASE_DUP_RHS.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::Erase0 { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ai_prefix(m, EQ_ERASE0.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.lhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::Erase0Rhs { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ai_prefix(m, EQ_ERASE0_RHS.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SimpExact {
            lhs: is_lhs,
            c1,
            c2,
        } => {
            let (c1, c2) = (c1.clone(), c2.clone());
            let h = mk_prefix(
                m,
                if is_lhs {
                    EQ_SIMP_LHS_EXACT.get()
                } else {
                    EQ_SIMP_RHS_EXACT.get()
                },
            )?;
            let o = if is_lhs {
                c2.rhs().clone()
            } else {
                c2.lhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &o])?;
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(eq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SimpPrefix {
            lhs: is_lhs,
            s: tail,
            c1,
            c2,
        } => {
            let (tail, c1, c2) = (tail.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    EQ_SIMP_LHS_PREFIX.get()
                } else {
                    EQ_SIMP_RHS_PREFIX.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &tail, c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(eq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SimpSuffix {
            lhs: is_lhs,
            s: head,
            c1,
            c2,
        } => {
            let (head, c1, c2) = (head.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    EQ_SIMP_LHS_SUFFIX.get()
                } else {
                    EQ_SIMP_RHS_SUFFIX.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &head, c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(eq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SimpMiddle {
            lhs: is_lhs,
            s1: head,
            s2: tail,
            c1,
            c2,
        } => {
            let (head, tail, c1, c2) = (head.clone(), tail.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    EQ_SIMP_LHS_MIDDLE.get()
                } else {
                    EQ_SIMP_RHS_MIDDLE.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(
                m,
                &[c1.lhs(), c1.rhs(), &head, &tail, c2.lhs(), c2.rhs(), &s2],
            )?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(eq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SimpAc {
            lhs: is_lhs,
            s,
            c1,
            c2,
        } => {
            let (s, c1, c2) = (s.clone(), c1.clone(), c2.clone());
            let h = mk_ac_prefix(
                m,
                if is_lhs {
                    EQ_SIMP_LHS_AC.get()
                } else {
                    EQ_SIMP_RHS_AC.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[&s, c1.lhs(), c1.rhs(), c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(eq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::Swap { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_prefix(m, EQ_ORIENT.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs()])?;
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        EqCnstrProofView::SuperposeAc {
            r1,
            c: common,
            r2,
            c1,
            c2,
        } => {
            let (r1, common, r2, c1, c2) = (
                r1.clone(),
                common.clone(),
                r2.clone(),
                c1.clone(),
                c2.clone(),
            );
            let h = mk_ac_prefix(m, SUPERPOSE_AC.get())?;
            let args = seqs(
                m,
                &[
                    &r1,
                    &common,
                    &r2,
                    c1.lhs(),
                    c1.rhs(),
                    c2.lhs(),
                    c2.rhs(),
                    c.lhs(),
                    c.rhs(),
                ],
            )?;
            let h = app_n(h, &args);
            let p1 = eq_cnstr_to_expr_proof(m, &c1)?;
            let p2 = eq_cnstr_to_expr_proof(m, &c2)?;
            Ok(app_n(h, &[rfl_true(), p1, p2]))
        }
        EqCnstrProofView::Superpose {
            p,
            s: common,
            c: s,
            c1,
            c2,
        } => {
            let (p, common, s, c1, c2) =
                (p.clone(), common.clone(), s.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(m, SUPERPOSE.get())?;
            let args = seqs(
                m,
                &[
                    &p,
                    &common,
                    &s,
                    c1.lhs(),
                    c1.rhs(),
                    c2.lhs(),
                    c2.rhs(),
                    c.lhs(),
                    c.rhs(),
                ],
            )?;
            let h = app_n(h, &args);
            let p1 = eq_cnstr_to_expr_proof(m, &c1)?;
            let p2 = eq_cnstr_to_expr_proof(m, &c2)?;
            Ok(app_n(h, &[rfl_true(), p1, p2]))
        }
        EqCnstrProofView::SuperposeAcIdempotent { x, c1 } => {
            idempotent(m, c, SUPERPOSE_AC_IDEMPOTENT.get(), true, x, c1)
        }
        EqCnstrProofView::SuperposeHeadIdempotent { x, c1 } => {
            idempotent(m, c, SUPERPOSE_HEAD_IDEMPOTENT.get(), false, x, c1)
        }
        EqCnstrProofView::SuperposeTailIdempotent { x, c1 } => {
            idempotent(m, c, SUPERPOSE_TAIL_IDEMPOTENT.get(), false, x, c1)
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.AC.EqCnstr.toExprProof: unreachable",
        ),
    }
}

/// The three `superpose_*_idempotent` cases (`ac` with the commutativity prefix).
fn idempotent(
    m: &mut ACProofM<'_>,
    c: &EqCnstr,
    decl_name: &Name,
    ac: bool,
    x: &Nat,
    c1: &EqCnstr,
) -> Res<Expr> {
    let (x, c1) = (x.clone(), c1.clone());
    let h = if ac {
        mk_acd_prefix(m, decl_name)?
    } else {
        mk_ad_prefix(m, decl_name)?
    };
    let xv = mk_var_decl(m, &x)?;
    let args = seqs(m, &[c1.lhs(), c1.rhs(), c.rhs()])?;
    let h = app_n(Expr::app(h, xv), &args);
    let p1 = eq_cnstr_to_expr_proof(m, &c1)?;
    Ok(app_n(h, &[rfl_true(), p1]))
}

/// `DiseqCnstr.toExprProof c`.
pub fn diseq_cnstr_to_expr_proof(m: &mut ACProofM<'_>, c: &DiseqCnstr) -> Res<Expr> {
    let obj = c.obj().clone();
    caching(m, &obj, |m| diseq_cnstr_to_expr_proof_core(m, c))
}

fn diseq_cnstr_to_expr_proof_core(m: &mut ACProofM<'_>, c: &DiseqCnstr) -> Res<Expr> {
    let h = c.h().clone();
    match h.view() {
        DiseqCnstrProofView::Core { a, b, ea, eb } => {
            let (a, b, ea, eb) = (a.clone(), b.clone(), ea.clone(), eb.clone());
            let h = core_prefix(
                m,
                [
                    DISEQ_NORM_A.get(),
                    DISEQ_NORM_AI.get(),
                    DISEQ_NORM_AC.get(),
                    DISEQ_NORM_ACI.get(),
                ],
            )?;
            let el = mk_expr_decl(m, &ea)?;
            let er = mk_expr_decl(m, &eb)?;
            let sl = mk_seq_decl(m, c.lhs())?;
            let sr = mk_seq_decl(m, c.rhs())?;
            let p = crate::grind::diseq::mk_diseq_proof(goal(m), a, b)?;
            Ok(app_n(h, &[el, er, sl, sr, rfl_true(), p]))
        }
        DiseqCnstrProofView::EraseDup { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ad_prefix(m, DISEQ_ERASE_DUP.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.lhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(diseq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::Erase0 { c: c1 } => {
            let c1 = c1.clone();
            let h = mk_ai_prefix(m, DISEQ_ERASE0.get())?;
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), c.lhs(), c.rhs()])?;
            args.push(rfl_true());
            args.push(diseq_cnstr_to_expr_proof(m, &c1)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::SimpExact {
            lhs: is_lhs,
            c1,
            c2,
        } => {
            let (c1, c2) = (c1.clone(), c2.clone());
            let h = mk_prefix(
                m,
                if is_lhs {
                    DISEQ_SIMP_LHS_EXACT.get()
                } else {
                    DISEQ_SIMP_RHS_EXACT.get()
                },
            )?;
            let o = if is_lhs {
                c2.rhs().clone()
            } else {
                c2.lhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &o])?;
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(diseq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::SimpPrefix {
            lhs: is_lhs,
            s: tail,
            c1,
            c2,
        } => {
            let (tail, c1, c2) = (tail.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    DISEQ_SIMP_LHS_PREFIX.get()
                } else {
                    DISEQ_SIMP_RHS_PREFIX.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &tail, c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(diseq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::SimpSuffix {
            lhs: is_lhs,
            s: head,
            c1,
            c2,
        } => {
            let (head, c1, c2) = (head.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    DISEQ_SIMP_LHS_SUFFIX.get()
                } else {
                    DISEQ_SIMP_RHS_SUFFIX.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[c1.lhs(), c1.rhs(), &head, c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(diseq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::SimpMiddle {
            lhs: is_lhs,
            s1: head,
            s2: tail,
            c1,
            c2,
        } => {
            let (head, tail, c1, c2) = (head.clone(), tail.clone(), c1.clone(), c2.clone());
            let h = mk_a_prefix(
                m,
                if is_lhs {
                    DISEQ_SIMP_LHS_MIDDLE.get()
                } else {
                    DISEQ_SIMP_RHS_MIDDLE.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(
                m,
                &[c1.lhs(), c1.rhs(), &head, &tail, c2.lhs(), c2.rhs(), &s2],
            )?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(diseq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        DiseqCnstrProofView::SimpAc {
            lhs: is_lhs,
            s,
            c1,
            c2,
        } => {
            let (s, c1, c2) = (s.clone(), c1.clone(), c2.clone());
            let h = mk_ac_prefix(
                m,
                if is_lhs {
                    DISEQ_SIMP_LHS_AC.get()
                } else {
                    DISEQ_SIMP_RHS_AC.get()
                },
            )?;
            let s2 = if is_lhs {
                c.lhs().clone()
            } else {
                c.rhs().clone()
            };
            let mut args = seqs(m, &[&s, c1.lhs(), c1.rhs(), c2.lhs(), c2.rhs(), &s2])?;
            args.push(rfl_true());
            args.push(eq_cnstr_to_expr_proof(m, &c1)?);
            args.push(diseq_cnstr_to_expr_proof(m, &c2)?);
            Ok(app_n(h, &args))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.AC.DiseqCnstr.toExprProof: unreachable",
        ),
    }
}

/// `mkExprEqSeqProof e c`: `e`'s denotation equals `c.rhs`'s, through `c`.
pub fn mk_expr_eq_seq_proof(m: &mut ACProofM<'_>, e: &AcExpr, c: &EqCnstr) -> Res<Expr> {
    let h = core_prefix(
        m,
        [NORM_A.get(), NORM_AI.get(), NORM_AC.get(), NORM_ACI.get()],
    )?;
    let ed = mk_expr_decl(m, e)?;
    let sl = mk_seq_decl(m, c.lhs())?;
    let h1 = app_n(h, &[ed, sl, rfl_true()]);
    let h2 = eq_cnstr_to_expr_proof(m, c)?;
    let h = mk_prefix(m, EQ_EXPR_SEQ_SEQ.get())?;
    let ed = mk_expr_decl(m, e)?;
    let sl = mk_seq_decl(m, c.lhs())?;
    let sr = mk_seq_decl(m, c.rhs())?;
    Ok(app_n(h, &[ed, sl, sr, h1, h2]))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `EqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.EqCnstr.toExprProof", boxed)]
pub fn entry_eq_cnstr_to_expr_proof(m: &mut ACProofM<'_>, c: EqCnstr) -> Res<Expr> {
    eq_cnstr_to_expr_proof(m, &c)
}

/// `DiseqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.DiseqCnstr.toExprProof", boxed)]
pub fn entry_diseq_cnstr_to_expr_proof(m: &mut ACProofM<'_>, c: DiseqCnstr) -> Res<Expr> {
    diseq_cnstr_to_expr_proof(m, &c)
}

/// `mkExprEqSeqProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.mkExprEqSeqProof", boxed)]
pub fn entry_mk_expr_eq_seq_proof(m: &mut ACProofM<'_>, e: AcExpr, c: EqCnstr) -> Res<Expr> {
    mk_expr_eq_seq_proof(m, &e, &c)
}

#[allow(dead_code)]
fn _unused(_: Context, _: State) {}

/// `mkVarDecl`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkVarDecl",
    boxed
)]
pub fn entry_mk_var_decl(m: &mut ACProofM<'_>, x: Nat) -> Res<Expr> {
    mk_var_decl(m, &x)
}

/// `mkSeqDecl`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkSeqDecl",
    boxed
)]
pub fn entry_mk_seq_decl(m: &mut ACProofM<'_>, s: Seq) -> Res<Expr> {
    mk_seq_decl(m, &s)
}

/// `mkExprDecl`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkExprDecl",
    boxed
)]
pub fn entry_mk_expr_decl(m: &mut ACProofM<'_>, e: AcExpr) -> Res<Expr> {
    mk_expr_decl(m, &e)
}

macro_rules! prefix_entries {
    ($($(#[$entry_lean:meta])* $entry:ident => $f:ident;)*) => {$(
        /// A theorem-prefix builder's C entry signature.
        $(#[$entry_lean])* pub fn $entry(m: &mut ACProofM<'_>, decl_name: Name) -> Res<Expr> {
            $f(m, &decl_name)
        }
    )*};
}

prefix_entries! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_prefix => mk_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkAPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_a_prefix => mk_a_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ac_prefix => mk_ac_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkAIPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ai_prefix => mk_ai_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACIPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_aci_prefix => mk_aci_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkADPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_ad_prefix => mk_ad_prefix;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.mkACDPrefix", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_mk_acd_prefix => mk_acd_prefix;
}

// ---------------------------------------------------------------------------------------------
// The proof context (`mkContext`, `withProofContext`), `DiseqCnstr.setUnsat` and `propagateEq`.
// ---------------------------------------------------------------------------------------------

name! {
    C_PLIFT_UP = "PLift.up",
    C_AC_SEQ = "Lean.Grind.AC.Seq",
    C_AC_EXPR = "Lean.Grind.AC.Expr",
    C_AC_CONTEXT = "Lean.Grind.AC.Context",
    C_AC_CONTEXT_MK = "Lean.Grind.AC.Context.mk",
    C_EQ = "Eq",
    C_AC_DISEQ_UNSAT = "Lean.Grind.AC.diseq_unsat",
    C_AC_IMP_EQ = "Lean.Grind.AC.imp_eq",
    N_LET_S = "s",
    N_LET_E = "e",
    N_LET_CTX = "ctx",
}

/// `mkContext h` (private): the sequences and expressions declared as `let`s over `h`, their
/// variables renamed densely (the neutral element's variable `0` kept), and the context bound
/// when used.
fn mk_context(m: &mut ACProofM<'_>, h: Expr) -> Res<Expr> {
    use crate::grind::arith::linear::proof::{collect_map_vars, mk_let_of_map, nat_e};
    use crate::grind::var_rename::{FoundVars, collect_var, found_vars_to_array, mk_var_rename};
    use slean_rt::containers::{HashSetExt, PersistentArrayExt};
    let s = get_struct(m)?;
    let st = m.inner().with_state(|s| s.clone());
    let var_decls = st.var_decls().obj().clone();
    let seq_decls = st.seq_decls().obj().clone();
    let expr_decls = st.expr_decls().obj().clone();
    let used = collect_map_vars(&var_decls, FoundVars::empty(), |k, s| {
        collect_var(Nat::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&seq_decls, used, |k, s| {
        crate::grind::ac::var_rename::seq_collect_vars(Seq::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&expr_decls, used, |k, s| {
        crate::grind::ac::var_rename::expr_collect_vars(AcExpr::cast_ref(k).clone(), s)
    });
    let used = if has_neutral(m)? {
        collect_var(Nat::small(0), used)
    } else {
        used
    };
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let all = lean_types::lean::data::persistent_array::PersistentArray::<Expr>::cast_ref(s.vars())
        .clone();
    let vd = HashMap::<Nat, Expr>::cast_ref(&var_decls);
    let default = crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone();
    let var_fvars: lean_obj::LArray<Expr> = vars2
        .iter()
        .map(|x| vd.get(x).cloned().unwrap_or_else(|| default.clone()))
        .collect();
    let var_ids: lean_obj::LArray<Expr> = (0..vars2.len()).map(|i| nat_e(&Nat::small(i))).collect();
    let h = crate::data::vocab::expr2::replace_fvars(&h, &var_fvars, &var_ids);
    let up = Expr::app(
        Expr::r#const(
            C_PLIFT_UP.get().clone(),
            List::from_vec(vec![s.u().clone()]),
        ),
        s.r#type().clone(),
    );
    let mut vars = Vec::with_capacity(vars2.len());
    for x in vars2.iter() {
        match x.to_small().and_then(|i| all.get(i)) {
            Some(v) => vars.push(Expr::app(up.clone(), v.clone())),
            None => {
                return crate::grind::handles::panic_m("Error: index out of bounds");
            }
        }
    }
    let r = var_rename.clone();
    let h = mk_let_of_map(
        &seq_decls,
        h,
        N_LET_S.get(),
        &Expr::r#const(C_AC_SEQ.get().clone(), List::nil()),
        |p| {
            crate::grind::ac::to_expr::of_seq(crate::grind::ac::var_rename::seq_rename_vars(
                Seq::cast_ref(p).clone(),
                &r,
            ))
        },
    );
    let h = mk_let_of_map(
        &expr_decls,
        h,
        N_LET_E.get(),
        &Expr::r#const(C_AC_EXPR.get().clone(), List::nil()),
        |e| {
            crate::grind::ac::to_expr::of_expr(crate::grind::ac::var_rename::expr_rename_vars(
                AcExpr::cast_ref(e).clone(),
                &r,
            ))
        },
    );
    let ctx = m.ctx().ctx().clone();
    let h = slean_leanobj::abstract_::abstract_(&h, &lean_obj::LArray::from_vec(vec![ctx]));
    if h.loose_bvar_range() > 0 {
        let us = List::from_vec(vec![s.u().clone()]);
        let ctx_type = Expr::app(
            Expr::r#const(C_AC_CONTEXT.get().clone(), us.clone()),
            s.r#type().clone(),
        );
        let vars_e = to_context_expr(acm(m), &lean_obj::LArray::from_vec(vars))?;
        let ctx_val = app_n(
            Expr::r#const(C_AC_CONTEXT_MK.get().clone(), us),
            &[s.r#type().clone(), vars_e, s.op().clone()],
        );
        Ok(Expr::let_e(
            N_LET_CTX.get().clone(),
            ctx_type,
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `withProofContext x` (private): `x` in a fresh `ProofM` over a fresh context variable, its
/// declarations then bound by `mkContext`.
pub fn with_proof_context(
    m: &mut ACM<'_>,
    x: impl FnOnce(&mut ACProofM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
    let goal_m = m.inner_mut();
    let c = Expr::fvar(crate::meta::basic::MetaOps::mk_fresh_fvar_id(
        crate::grind::handles::meta(goal_m),
    ));
    let pctx = Context::mk(c);
    let e8 = || slean_rt::containers::hash_map::raw::empty(8);
    let init = State::mk(
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
    );
    let (r, _) = StateLayer::run(init, m.reborrow(), |sl| {
        let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
        let h = x(&mut pm)?;
        mk_context(&mut pm, h)
    });
    r
}

/// `DiseqCnstr.setUnsat c`: the goal closed by the disequality's contradiction.
pub fn diseq_cnstr_set_unsat(m: &mut ACM<'_>, c: &DiseqCnstr) -> Res<()> {
    let h = with_proof_context(m, |pm| {
        let pre = mk_prefix(pm, C_AC_DISEQ_UNSAT.get())?;
        let l = mk_seq_decl(pm, c.lhs())?;
        let r = mk_seq_decl(pm, c.rhs())?;
        let p = diseq_cnstr_to_expr_proof(pm, c)?;
        Ok(app_n(pre, &[l, r, rfl_true(), p]))
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h)
}

/// `propagateEq a b ea eb ca cb`: `a = b` from the normal forms of `ea` and `eb` reaching the same
/// sequence.
#[allow(clippy::too_many_arguments)]
pub fn propagate_eq(
    m: &mut ACM<'_>,
    a: Expr,
    b: Expr,
    ea: &AcExpr,
    eb: &AcExpr,
    ca: &EqCnstr,
    cb: &EqCnstr,
) -> Res<()> {
    // `assert! ca.rhs == cb.rhs`.
    if !::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<crate::data::derive_rt::Rt>(
        ca.rhs(),
        cb.rhs(),
    ) {
        let unit = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
        let _ = slean_init::core_data::init::prelude::panic(
            &unit,
            lean_obj::LString::new(
                "PANIC at Lean.Meta.Grind.AC.propagateEq Lean.Meta.Tactic.Grind.AC.Proof:277:2: assertion violation: ca.rhs == cb.rhs\n  ",
            ),
        );
    }
    let h = with_proof_context(m, |pm| {
        let h1 = mk_expr_eq_seq_proof(pm, ea, ca)?;
        let h2 = mk_expr_eq_seq_proof(pm, eb, cb)?;
        let pre = mk_prefix(pm, C_AC_IMP_EQ.get())?;
        let x = mk_expr_decl(pm, ea)?;
        let y = mk_expr_decl(pm, eb)?;
        let z = mk_seq_decl(pm, ca.rhs())?;
        Ok(app_n(pre, &[x, y, z, h1, h2]))
    })?;
    let s = crate::grind::ac::util::get_struct(m)?;
    let eq = app_n(
        Expr::r#const(C_EQ.get().clone(), List::from_vec(vec![s.u().clone()])),
        &[s.r#type().clone(), a.clone(), b.clone()],
    );
    let p = crate::grind::meta_calls::mk_expected_prop_hint(h, eq);
    crate::grind::goal_types::push_eq(m.inner_mut(), a, b, p)
}

/// `DiseqCnstr.setUnsat`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.DiseqCnstr.setUnsat", boxed)]
pub fn entry_diseq_cnstr_set_unsat(m: &mut ACM<'_>, c: DiseqCnstr) -> Res<()> {
    diseq_cnstr_set_unsat(m, &c)
}

/// `propagateEq`'s C entry signature.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.AC.propagateEq", boxed)]
pub fn entry_propagate_eq(
    m: &mut ACM<'_>,
    a: Expr,
    b: Expr,
    ea: AcExpr,
    eb: AcExpr,
    ca: EqCnstr,
    cb: EqCnstr,
) -> Res<()> {
    propagate_eq(m, a, b, &ea, &eb, &ca, &cb)
}

/// `toContextExpr vars` (private): the variables' `RArray` over `PLift s.type` (never empty: the
/// context is bound only when variables are used).
pub fn to_context_expr(m: &mut ACM<'_>, vars: &lean_obj::LArray<Expr>) -> Res<Expr> {
    let s = crate::grind::ac::util::get_struct(m)?;
    let v: Vec<Expr> = vars.iter().cloned().collect();
    if v.is_empty() {
        return crate::grind::handles::panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.toContextExpr Lean.Meta.Tactic.Grind.AC.Proof:104:7: unreachable code has been reached",
        );
    }
    let ty = Expr::app(
        Expr::r#const(C_PLIFT.get().clone(), List::from_vec(vec![s.u().clone()])),
        s.r#type().clone(),
    );
    let first = v[0].clone();
    crate::sym::arith::to_expr::mk_context(
        crate::grind::handles::meta(m.inner_mut()),
        &ty,
        &first,
        &v,
    )
}

/// `toContextExpr`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.toContextExpr",
    boxed
)]
pub fn entry_to_context_expr(m: &mut ACM<'_>, vars: lean_obj::LArray<Expr>) -> Res<Expr> {
    let vars = &vars;
    to_context_expr(m, vars)
}

name! {
    C_PLIFT = "PLift",
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__", module = "Lean.Meta.Tactic.Grind.AC.Proof")] pub c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_30();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_0 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_1 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_10" = {
        let x_1 = s("AC");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_11 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_12 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_12" = {
        let x_1 = s("Proof");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_13 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_14 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_15 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_16 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_17 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_18 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_18" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_19 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_19" = {
        let x_1 = s("termDeclare!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_20 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_20" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_19();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_21 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_21" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_22" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_21();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_23 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_23" = {
        let x_1 = s("declare! ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_24 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_24" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_23();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_25 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_25" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_26 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_26" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_25();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_26();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_28 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_24();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_29 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_29" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_27();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_28();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_22();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_3 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_30 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_30" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_29();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_20();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_5 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_6 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_7 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_9 "_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.termDeclare!__._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_proof_0_lean_meta_grind_ac_termdeclare_x21_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
