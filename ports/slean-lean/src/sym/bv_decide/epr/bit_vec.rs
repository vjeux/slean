//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/BitVec.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): the translation of an `EprProblem` into a `BitVec` encoded
//! `EprBvProblem`: each sort becomes a bit width with an injection `toBvAux`, each predicate a
//! `toBvPredₙ` encoding, and the facts are rewritten onto them.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as SResult, ResultApi, ResultView, State,
    StateApi,
};
use lean_types::lean::meta::sym::simp::theorems::Theorems;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvPredInfo, BvPredInfoApi, BvQuantifiedFact, BvQuantifiedFactApi, BvSortInfo, BvSortInfoApi,
    BvUniverse, BvUniverseApi, EprBvProblem, EprBvProblemApi, EprProblem, EprProblemApi,
    PredEncoding, PredInfo, PredInfoApi, QuantifiedFact, QuantifiedFactApi, SortId, SortInfo,
    SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::tactic::bv_decide::syntax::EprSymBreak;
use lean_types::monad::{SimpFamily, SimpM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

use super::basic::{bv_type, default_expr, sort_info_card, sort_info_default};

type Res<T> = Result<T, Exception>;

crate::name! {
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_OF_PROP = "Std.Tactic.BVDecide.Bool.ofProp",
    BOOL_EQ_OF_PROP_EQ_TRUE = "Std.Tactic.BVDecide.Bool.eq_ofProp_eq_true",
    EQ = "Eq",
    EQ_MP = "Eq.mp",
    EQ_MPR = "Eq.mpr",
    PROPEXT = "propext",
    EQ_IFF_IFF = "eq_iff_iff",
    TO_BV_AUX = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux",
    TO_SORT_AUX = "Std.Tactic.BVDecide.EPR.BitVec.toSortAux",
    EQ_EQ_TO_BV_AUX_EQ_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.eq_eq_toBvAux_eq_of_mem",
    MEM_IFF_TO_BV_AUX_MEM_MAP_TO_BV_AUX = "Std.Tactic.BVDecide.EPR.BitVec.mem_iff_toBvAux_mem_map_toBvAux",
    MEM_MAP_NIL = "Std.Tactic.BVDecide.EPR.BitVec.mem_map_nil",
    MEM_MAP_CONS_CONS = "Std.Tactic.BVDecide.EPR.BitVec.mem_map_cons_cons",
    MEM_MAP_SINGLETON = "Std.Tactic.BVDecide.EPR.BitVec.mem_map_singleton",
    TO_BV_AUX_LT_OF_NAT_LENGTH_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_lt_ofNat_length_of_mem",
    TO_BV_AUX_LE_OF_NAT_OF_GET_ELEM_EQ = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_le_ofNat_of_getElem_eq",
    TO_BV_AUX_NE_OF_TO_BV_AUX_LT = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_ne_of_toBvAux_lt",
    MEMBERSHIP_MEM = "Membership.mem",
    LIST_LENGTH = "List.length",
    LIST_MEM_OF_GET_ELEM = "List.mem_of_getElem",
    EAGER_REDUCE = "eagerReduce",
    BITVEC_OF_NAT = "BitVec.ofNat",
}

fn c(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::from_vec(us))
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn nat_lit(n: usize) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(Nat::from_u64(n as u64))
}

fn sym_meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    s.inner_mut()
}

/// `m[k]!` (the panic and `default` when `k` is missing).
fn get_bang<K: slean_rt::containers::Key, V: Value + Clone>(
    m: &HashMap<K, V>,
    k: &K,
    default: impl FnOnce() -> V,
) -> V {
    match m.get(k) {
        Some(v) => v.clone(),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
            );
            default()
        }
    }
}

fn default_bv_sort_info() -> BvSortInfo {
    <BvSortInfo as lean_types::derive::Inhabited>::default_value()
}

/// `toExpr (BitVec.ofNat w n)`: `BitVec.ofNat w (n % 2^w)` with `Nat` literals.
fn bv_lit(width: usize, n: usize) -> Expr {
    let w = Nat::from_u64(width as u64);
    let modulus = Nat::small(2).pow(&w);
    let v = Nat::from_u64(n as u64).modulo(&modulus);
    app(
        c(BITVEC_OF_NAT.get(), vec![]),
        &[
            &crate::data::vocab::expr::mk_nat_lit(w),
            &crate::data::vocab::expr::mk_nat_lit(v),
        ],
    )
}

#[derive(Clone)]
struct LocalVarInfo {
    sort: SortId,
    mem_elems_proof: Expr,
}

/// `TranslateCtx`.
#[derive(Clone)]
struct TranslateCtx {
    pred_info: HashMap<Expr, BvPredInfo>,
    sort_info: HashMap<SortId, BvSortInfo>,
    /// Per-sort element membership proofs (used during translation).
    elem_mem_proofs: HashMap<SortId, HashMap<Expr, Expr>>,
    /// The sort of each sort element (not of the quantified variables).
    sort_map: HashMap<Expr, SortId>,
    /// The quantified variables in scope.
    var_map: std::collections::HashMap<usize, (Expr, LocalVarInfo)>,
}

impl TranslateCtx {
    /// `TranslateCtx.getSort? e`.
    fn get_sort_q(&self, e: &Expr) -> Option<SortId> {
        if let Some(sort) = self.sort_map.get(e) {
            return Some(sort.clone());
        }
        self.var_map
            .values()
            .find(|(k, _)| lean_glue::instances::lean_expr_eqv(k.obj(), e.obj()))
            .map(|(_, info)| info.sort.clone())
    }

    /// `TranslateCtx.getMemProof? e`: a proof that `e` is in its sort's element list.
    fn get_mem_proof_q(&self, e: &Expr) -> Option<Expr> {
        if let Some((_, info)) = self
            .var_map
            .values()
            .find(|(k, _)| lean_glue::instances::lean_expr_eqv(k.obj(), e.obj()))
        {
            return Some(info.mem_elems_proof.clone());
        }
        if let Some(sort) = self.sort_map.get(e)
            && let Some(proofs) = self.elem_mem_proofs.get(sort)
        {
            return proofs.get(e).cloned();
        }
        None
    }
}

/// `translateAtom ctx e`: an atom rewritten onto the `BitVec` encoding (a sort equality to the
/// injections' equality, a predicate application to its encoding, a propositional variable to
/// `Bool.ofProp p = true`); `Bool.ofProp` atoms and `toBvAux` applications left alone.
fn translate_atom(d: &mut SimpM<'_>, ctx: &TranslateCtx, e: &Expr) -> Res<SResult> {
    use crate::core::rt::trace::MetaStack;
    use crate::meta::expr_match::safe::app_args_m;
    if app_args_m(d.meta_m_mut(), e, BOOL_OF_PROP.get(), 1).is_some() {
        return Ok(SResult::rfl(true, false));
    }
    if let Some(a) = app_args_m(d.meta_m_mut(), e, EQ.get(), 3) {
        let (alpha, lhs, rhs) = (&a[0], &a[1], &a[2]);
        if crate::data::vocab::expr::is_prop(alpha) {
            let res_expr = crate::sym::sym_m::share(
                simp_sym(d),
                crate::data::vocab::expr3::mk_iff(lhs.clone(), rhs.clone()),
            )?;
            let res_proof = app(
                c(PROPEXT.get(), vec![]),
                &[e, &res_expr, &app(c(EQ_IFF_IFF.get(), vec![]), &[lhs, rhs])],
            );
            return Ok(SResult::step(res_expr, res_proof, false, false));
        }
        let Some(sort) = ctx.get_sort_q(lhs) else {
            return Ok(SResult::rfl(false, false));
        };
        let Some(lhs_mem) = ctx.get_mem_proof_q(lhs) else {
            return Ok(SResult::rfl(false, false));
        };
        let Some(rhs_mem) = ctx.get_mem_proof_q(rhs) else {
            return Ok(SResult::rfl(false, false));
        };
        let info = get_bang(&ctx.sort_info, &sort, default_bv_sort_info);
        let u = info.to_bv_universe();
        let res_expr = crate::sym::sym_m::share(
            simp_sym(d),
            app(
                c(EQ.get(), vec![Level::succ(Level::zero())]),
                &[
                    &bv_type(u.width()),
                    &Expr::app(u.to_bv().clone(), lhs.clone()),
                    &Expr::app(u.to_bv().clone(), rhs.clone()),
                ],
            ),
        )?;
        let res_proof = app(
            c(EQ_EQ_TO_BV_AUX_EQ_OF_MEM.get(), vec![u.level().clone()]),
            &[
                alpha,
                &crate::data::vocab::expr::mk_nat_lit(u.width().clone()),
                u.elem_list(),
                u.elem_list_lt(),
                lhs,
                rhs,
                &lhs_mem,
                &rhs_mem,
            ],
        );
        return Ok(SResult::step(res_expr, res_proof, true, false));
    }
    if app_args_m(d.meta_m_mut(), e, TO_BV_AUX.get(), 5).is_some() {
        // The fast path: the membership list is not visited.
        return Ok(SResult::rfl(true, false));
    }
    if let ExprView::Fvar { fvar_id } = e.view() {
        let ty =
            crate::meta::meta_basic::exports::fvar_id_get_type(d.meta_m_mut(), fvar_id.clone())?;
        if !crate::data::vocab::expr::is_prop(&ty) {
            return Ok(SResult::rfl(false, false));
        }
        let res_expr = crate::sym::sym_m::share(
            simp_sym(d),
            app(
                c(EQ.get(), vec![Level::succ(Level::zero())]),
                &[
                    &c(BOOL.get(), vec![]),
                    &Expr::app(c(BOOL_OF_PROP.get(), vec![]), e.clone()),
                    &c(BOOL_TRUE.get(), vec![]),
                ],
            ),
        )?;
        let res_proof = Expr::app(c(BOOL_EQ_OF_PROP_EQ_TRUE.get(), vec![]), e.clone());
        return Ok(SResult::step(res_expr, res_proof, true, false));
    }
    // `e.withApp fun pred args => …`
    let pred = crate::data::vocab::expr::get_app_fn(e);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let Some(pred_info) = ctx.pred_info.get(&pred).cloned() else {
        return Ok(SResult::rfl(false, false));
    };
    let sorts = pred_info.to_pred_info().argument_sorts().clone();
    if args.len() != sorts.len() {
        return Ok(SResult::rfl(false, false));
    }
    let mut res_expr = pred_info.bv_pred().clone();
    let mut res_proof = pred_info.eq_thm().clone();
    for (arg, sort) in args.iter().zip(sorts.iter()) {
        let Some(arg_mem) = ctx.get_mem_proof_q(arg) else {
            return Ok(SResult::rfl(false, false));
        };
        let info = get_bang(&ctx.sort_info, sort, default_bv_sort_info);
        res_expr = Expr::app(
            res_expr,
            Expr::app(info.to_bv_universe().to_bv().clone(), arg.clone()),
        );
        res_proof = app(res_proof, &[arg, &arg_mem]);
    }
    if matches!(pred_info.to_pred_info().encoding(), PredEncoding::Prop) {
        res_expr = crate::sym::sym_m::share(
            simp_sym(d),
            app(
                c(EQ.get(), vec![Level::succ(Level::zero())]),
                &[
                    &c(BOOL.get(), vec![]),
                    &res_expr,
                    &c(BOOL_TRUE.get(), vec![]),
                ],
            ),
        )?;
    }
    Ok(SResult::step(res_expr, res_proof, true, false))
}

/// The `SymM` under a `SimpM`.
fn simp_sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut()
}

/// `TranslateState`.
struct TranslateState {
    /// The simplifier's persistent cache, shared by the translations.
    simp_cache: Obj,
    /// The membership rewrite rules of each sort.
    mem_hyp_thms_cache: HashMap<SortId, Theorems>,
}

/// `{}` of `Sym.Simp.Cache`.
fn empty_simp_cache() -> Obj {
    use slean_rt::containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        Expr,
    >::empty()
    .into_obj()
}

/// `{}` of `Sym.Simp.Config`.
fn default_simp_config() -> Config {
    Config::mk(Nat::from_u64(100_000), Nat::small(2))
}

/// `Sym.Simp.Methods`' default `post`: `fun _ => return .rfl`.
fn rfl_simproc() -> Obj {
    crate::sym::simp::debug::rfl_simproc_pap().into_obj()
}

/// `TranslateExprM.translateProp type value`: `type` rewritten by `translateAtom`, and `value`
/// transported along the rewrite.
fn translate_prop(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    ty: &Expr,
    value: &Expr,
) -> Res<(Expr, Expr)> {
    let ctx2 = ctx.clone();
    let pre = Closure::from_monadic_fn_local::<SimpFamily>(1, move |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        translate_atom(d, &ctx2, &e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let methods = Methods::mk(pre.into_obj(), rfl_simproc());
    // `takeSimpCache`
    let cache = std::mem::replace(&mut st.simp_cache, empty_simp_cache());
    let simp_state = State::mk(Nat::small(0), cache, empty_simp_cache(), empty_simp_cache());
    let (res, s2) = crate::sym::simp::simp_m::simp_m_run(
        s,
        &methods,
        default_simp_config(),
        simp_state,
        |d| crate::sym::simp::main::simp_impl(d, ty.clone()),
    )?;
    st.simp_cache = s2.persistent_cache().clone();
    Ok(match res.view() {
        ResultView::Rfl { .. } => (ty.clone(), value.clone()),
        ResultView::Step { e_prime, proof, .. } => {
            let ty2 = e_prime.clone();
            let v = app(
                c(EQ_MP.get(), vec![Level::zero()]),
                &[ty, &ty2, proof, value],
            );
            (ty2, v)
        }
        ResultView::_Phantom(..) => unreachable!(),
    })
}

/// `translateGround hyp`.
fn translate_ground(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    hyp: &Hyp,
) -> Res<Hyp> {
    let (ty, value) = translate_prop(s, ctx, st, hyp.r#type(), hyp.value())?;
    Ok(hyp.clone().with_type(ty).with_value(value))
}

/// `translateQuantified.mkMemHyp expr sortId`: `toBv expr = toBv e₀ ∨ … ∨ toBv expr = toBv eₙ`,
/// and a proof that it implies `expr ∈ elemList`.
fn mk_mem_hyp(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    expr: &Expr,
    sort_id: &SortId,
) -> Res<(Expr, Expr)> {
    use crate::core::rt::trace::MetaStack;
    let info = get_bang(&ctx.sort_info, sort_id, default_bv_sort_info);
    let thms = match st.mem_hyp_thms_cache.get(sort_id) {
        Some(thms) => thms.clone(),
        None => {
            let u = info.to_bv_universe();
            let thm = app(
                c(
                    MEM_IFF_TO_BV_AUX_MEM_MAP_TO_BV_AUX.get(),
                    vec![u.level().clone()],
                ),
                &[
                    u.r#type(),
                    &crate::data::vocab::expr::mk_nat_lit(u.width().clone()),
                    u.elem_list(),
                    u.elem_list_lt(),
                ],
            );
            let mut thms = <Theorems as lean_types::derive::Inhabited>::default_value();
            let t = crate::sym::simp::theorems::mk_theorem_from_expr(sym_meta(s), &thm)?;
            thms = crate::sym::simp::theorems::theorems_insert(thms, t);
            for decl in [
                MEM_MAP_NIL.get(),
                MEM_MAP_CONS_CONS.get(),
                MEM_MAP_SINGLETON.get(),
            ] {
                let t = crate::sym::simp::theorems::mk_theorem_from_decl(sym_meta(s), decl)?;
                thms = crate::sym::simp::theorems::theorems_insert(thms, t);
            }
            let cache = std::mem::replace(&mut st.mem_hyp_thms_cache, HashMap::empty());
            st.mem_hyp_thms_cache = cache.insert(sort_id.clone(), thms.clone());
            thms
        }
    };
    let mem = crate::meta::app_builder::mk_app_m(
        sym_meta(s),
        MEMBERSHIP_MEM.get(),
        &[info.to_bv_universe().elem_list().clone(), expr.clone()],
    )?;
    let mem = crate::sym::sym_m::share(s, mem)?;
    let thms2 = thms.clone();
    let pre = Closure::from_monadic_fn_local::<SimpFamily>(1, move |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let dis = crate::sym::simp::debug::discharge_none_pap().into_obj();
        crate::sym::simp::rewrite::theorems_rewrite(d, &thms2, &dis, &e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let methods = Methods::mk(pre.into_obj(), rfl_simproc());
    let r = crate::sym::simp::simp_m::sym_simp(s, mem.clone(), &methods, default_simp_config())?;
    let ResultView::Step { e_prime, proof, .. } = r.view() else {
        return crate::meta::imports::throw_error_meta(
            s.meta_m_mut(),
            crate::m!("Simplifying ", mem.clone(), " made no progress"),
        );
    };
    let (mem2, eq) = (e_prime.clone(), proof.clone());
    let proof = app(c(EQ_MPR.get(), vec![Level::zero()]), &[&mem, &mem2, &eq]);
    Ok((mem2, proof))
}

/// `translateQuantified hyp`: the bound variables opened, each with a hypothesis that it is one of
/// its sort's elements, and the body translated with them in scope.
fn translate_quantified(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    fact: &QuantifiedFact,
) -> Res<QuantifiedFact> {
    let bound = fact.bound_sorts().clone();
    super::basic::sym_forall_bounded_telescope(
        s,
        fact.hyp().r#type().clone(),
        Some(bound.len()),
        |s, args, body| {
            let body = crate::sym::sym_m::share_common(s, body)?;
            if args.len() != bound.len() {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.translateQuantified Lean.Meta.Tactic.BVDecide.EPR.BitVec:176:4: assertion violation: args.size == hyp.boundSorts.size\n    ",
                );
                return Err(
                    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone(),
                );
            }
            let mut mem_hyp_disjs = Vec::with_capacity(args.len());
            let mut mem_hyp_ofs = Vec::with_capacity(args.len());
            for (arg, sort) in args.iter().zip(bound.iter()) {
                let (disj, of) = mk_mem_hyp(s, ctx, st, arg, sort)?;
                mem_hyp_disjs.push((Name::anonymous(), disj));
                mem_hyp_ofs.push(of);
            }
            let args = args.to_vec();
            super::basic::sym_with_local_decls_dnd(s, &mem_hyp_disjs, |s, disjs| {
                let mut var_map = ctx.var_map.clone();
                for (idx_v, (((disj, of), sort), arg)) in disjs
                    .iter()
                    .zip(mem_hyp_ofs.iter())
                    .zip(bound.iter())
                    .zip(args.iter())
                    .enumerate()
                {
                    var_map.insert(
                        idx_v,
                        (
                            arg.clone(),
                            LocalVarInfo {
                                sort: sort.clone(),
                                mem_elems_proof: Expr::app(of.clone(), disj.clone()),
                            },
                        ),
                    );
                }
                let mut ctx2 = ctx.clone();
                ctx2.var_map = var_map;
                let value = args
                    .iter()
                    .fold(fact.hyp().value().clone(), |f, a| Expr::app(f, a.clone()));
                let (body, body_proof) = translate_prop(s, &ctx2, st, &body, &value)?;
                let binders: Vec<Expr> = args.iter().chain(disjs.iter()).cloned().collect();
                let binders = LArray::from_vec(binders);
                let res_expr = crate::sym::abstract_s::mk_forall_fvars_s(s, &binders, &body)?;
                let res_proof = crate::meta::binding::mk_lambda_fvars(
                    sym_meta(s),
                    &binders,
                    body_proof,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )?;
                let hyp = fact.hyp().clone().with_type(res_expr).with_value(res_proof);
                Ok(fact.clone().with_hyp(hyp))
            })
        },
    )
}

/// `translatePreds preds sortInfos`: each predicate's `toBvPredₙ` encoding over its argument
/// sorts, and the theorem that rewrites an application onto it.
fn translate_preds(
    s: &mut SymM<'_>,
    preds: &HashMap<Expr, PredInfo>,
    sort_infos: &HashMap<SortId, BvSortInfo>,
) -> Res<HashMap<Expr, BvPredInfo>> {
    use crate::core::rt::trace::MetaStack;
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let mut new_infos: HashMap<Expr, BvPredInfo> = HashMap::empty();
    let entries: Vec<(Expr, PredInfo)> = preds.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (pred, info) in entries {
        let n = info.argument_sorts().len();
        if n as u64 > eb::MAX_TO_BV_PRED_ARITY {
            return crate::meta::imports::throw_error_meta(
                s.meta_m_mut(),
                crate::m!(
                    "EPR predicates with more than ",
                    Nat::from_u64(eb::MAX_TO_BV_PRED_ARITY),
                    " arguments are not supported yet: ",
                    pred.clone()
                ),
            );
        }
        if n == 0 {
            return crate::meta::imports::throw_error_meta(
                s.meta_m_mut(),
                crate::m!("EPR predicates should not have arity 0"),
            );
        }
        let prop = matches!(info.encoding(), PredEncoding::Prop);
        let decls = if prop {
            eb::to_bv_pred_prop_decls()
        } else {
            eb::to_bv_pred_bool_decls()
        };
        let (bv_pred_base, eq_base) = {
            let p = decls.get(n - 1).expect("an arity up to maxToBvPredArity");
            (p.fst().clone(), p.snd().clone())
        };
        let levels: Vec<Level> = info
            .argument_sorts()
            .iter()
            .map(|sort| {
                get_bang(sort_infos, sort, default_bv_sort_info)
                    .to_bv_universe()
                    .level()
                    .clone()
            })
            .collect();
        let mut bv_pred = c(&bv_pred_base, levels.clone());
        let mut eq_thm = c(&eq_base, levels);
        for sort in info.argument_sorts().iter() {
            let si = get_bang(sort_infos, sort, default_bv_sort_info);
            let u = si.to_bv_universe();
            let ty = u.r#type().clone();
            let w = crate::data::vocab::expr::mk_nat_lit(u.width().clone());
            let dflt = u.default().clone();
            bv_pred = app(bv_pred, &[&ty, &w, u.elem_list(), &dflt]);
            eq_thm = app(eq_thm, &[&ty, &w, u.elem_list(), u.elem_list_lt(), &dflt]);
        }
        let bv_pred = crate::sym::sym_m::share(s, Expr::app(bv_pred, pred.clone()))?;
        let eq_thm = Expr::app(eq_thm, pred.clone());
        new_infos = new_infos.insert(pred, BvPredInfo::mk(info, bv_pred, eq_thm));
    }
    Ok(new_infos)
}

/// `Nat.log2 n`.
fn log2(n: usize) -> usize {
    if n == 0 {
        0
    } else {
        (usize::BITS - 1 - n.leading_zeros()) as usize
    }
}

/// `translateSorts sorts symBreak`: each sort's bit width (`log2 card + 1`), its element list,
/// injection and inverse, the elements' membership proofs, and the facts bounding the encoding
/// (and breaking symmetries, by `symBreak`).
fn translate_sorts(
    s: &mut SymM<'_>,
    sorts: &HashMap<SortId, SortInfo>,
    sym_break: EprSymBreak,
) -> Res<(
    HashMap<SortId, BvSortInfo>,
    HashMap<SortId, HashMap<Expr, Expr>>,
    Vec<Hyp>,
)> {
    use crate::meta::app_builder as ab;
    let mut bv_sort_info: HashMap<SortId, BvSortInfo> = HashMap::with_capacity(sorts.size());
    let mut mem_proofs_by_sort: HashMap<SortId, HashMap<Expr, Expr>> =
        HashMap::with_capacity(sorts.size());
    let mut facts: Vec<Hyp> = Vec::new();
    let entries: Vec<(SortId, SortInfo)> = sorts.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (sort_id, info) in entries {
        let card = sort_info_card(&info);
        let width = log2(card) + 1;
        let level = info.level().clone();
        let ty = info.r#type().clone();
        let elements: Vec<Expr> = info.elements().iter().cloned().collect();
        let elem_list = ab::mk_list_lit(sym_meta(s), ty.clone(), &elements)?;
        let elem_list = crate::sym::sym_m::share(s, elem_list)?;
        let len = ab::mk_app_m(sym_meta(s), LIST_LENGTH.get(), &[elem_list.clone()])?;
        let bound =
            crate::data::vocab::expr::mk_nat_lit(Nat::small(2).pow(&Nat::from_u64(width as u64)));
        let lt = ab::mk_lt(sym_meta(s), len, bound)?;
        let elem_list_lt = ab::mk_decide_proof(sym_meta(s), lt)?;
        let w = nat_lit(width);
        let to_bv = crate::sym::sym_m::share(
            s,
            app(
                c(TO_BV_AUX.get(), vec![level.clone()]),
                &[&ty, &w, &elem_list, &elem_list_lt],
            ),
        )?;
        let dflt = sort_info_default(&info);
        let to_sort = crate::sym::sym_m::share(
            s,
            app(
                c(TO_SORT_AUX.get(), vec![level.clone()]),
                &[&ty, &w, &elem_list, &dflt],
            ),
        )?;
        let mk_fact =
            |ty: Expr, value: Expr| Hyp::mk(Name::anonymous(), ty, value, HypSource::epr());
        let card_expr = nat_lit(card);
        let mut elem_list_mem_proofs: HashMap<Expr, Expr> = HashMap::empty();
        for idx in 0..card {
            let element = elements.get(idx).cloned().unwrap_or_else(|| {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                default_expr()
            });
            let idx_e = nat_lit(idx);
            let idx_lt0 = ab::mk_lt(sym_meta(s), idx_e.clone(), card_expr.clone())?;
            let idx_lt = ab::mk_decide_proof(sym_meta(s), idx_lt0)?;
            let refl = ab::mk_eq_refl(sym_meta(s), element.clone())?;
            let get_elem_eq = ab::mk_app_m(sym_meta(s), EAGER_REDUCE.get(), &[refl])?;
            let mem_proof = app(
                c(LIST_MEM_OF_GET_ELEM.get(), vec![level.clone()]),
                &[&ty, &elem_list, &idx_e, &idx_lt, &element, &get_elem_eq],
            );
            elem_list_mem_proofs = elem_list_mem_proofs.insert(element.clone(), mem_proof.clone());
            let to_bv_elem = Expr::app(to_bv.clone(), element.clone());
            if matches!(sym_break, EprSymBreak::Off) {
                let lt = ab::mk_lt(sym_meta(s), to_bv_elem.clone(), bv_lit(width, card))?;
                let ty_f = crate::sym::sym_m::share(s, lt)?;
                let proof = app(
                    c(TO_BV_AUX_LT_OF_NAT_LENGTH_OF_MEM.get(), vec![level.clone()]),
                    &[&ty, &w, &elem_list, &elem_list_lt, &element, &mem_proof],
                );
                facts.push(mk_fact(ty_f, proof));
            }
            if matches!(sym_break, EprSymBreak::Simple | EprSymBreak::Full) {
                let le = ab::mk_le(sym_meta(s), to_bv_elem.clone(), bv_lit(width, idx))?;
                let ty_f = crate::sym::sym_m::share(s, le)?;
                let proof = app(
                    c(
                        TO_BV_AUX_LE_OF_NAT_OF_GET_ELEM_EQ.get(),
                        vec![level.clone()],
                    ),
                    &[
                        &ty,
                        &w,
                        &elem_list,
                        &elem_list_lt,
                        &element,
                        &idx_e,
                        &idx_lt,
                        &get_elem_eq,
                    ],
                );
                facts.push(mk_fact(ty_f, proof));
            }
            if matches!(sym_break, EprSymBreak::Full) && idx != 0 {
                let thm = app(
                    c(TO_BV_AUX_NE_OF_TO_BV_AUX_LT.get(), vec![level.clone()]),
                    &[
                        &ty,
                        &w,
                        &elem_list,
                        &elem_list_lt,
                        &element,
                        &idx_e,
                        &idx_lt,
                        &get_elem_eq,
                    ],
                );
                let premise = ab::mk_lt(sym_meta(s), to_bv_elem.clone(), bv_lit(width, idx))?;
                for k in (idx + 1)..card {
                    let later = elements.get(k).cloned().unwrap_or_else(|| {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        default_expr()
                    });
                    let conclusion = crate::data::vocab::expr3::mk_not(app(
                        c(EQ.get(), vec![Level::succ(Level::zero())]),
                        &[
                            &bv_type(&Nat::from_u64(width as u64)),
                            &Expr::app(to_bv.clone(), later.clone()),
                            &bv_lit(width, idx),
                        ],
                    ));
                    let arrow = crate::env::core_m_ops::mk_arrow(
                        sym_meta(s).inner_mut(),
                        premise.clone(),
                        conclusion,
                    )?;
                    let ty_f = crate::sym::sym_m::share(s, arrow)?;
                    facts.push(mk_fact(ty_f, Expr::app(thm.clone(), later)));
                }
            }
        }
        let dflt = sort_info_default(&info);
        let univ = BvUniverse::mk(
            ty,
            level,
            dflt,
            Nat::from_u64(width as u64),
            to_bv,
            to_sort,
            Nat::from_u64(card as u64),
            elem_list,
            elem_list_lt,
            default_expr(),
            default_expr(),
        );
        let bv = BvSortInfo::mk(univ, LArray::new(), HashMap::empty());
        mem_proofs_by_sort = mem_proofs_by_sort.insert(sort_id.clone(), elem_list_mem_proofs);
        bv_sort_info = bv_sort_info.insert(sort_id, bv);
    }
    Ok((bv_sort_info, mem_proofs_by_sort, facts))
}

/// `epr2BitVec problem g symBreak`: the problem translated into its `BitVec` encoding, in `g`'s
/// context (the sorts' bounding facts appended to the ground facts).
pub fn epr2_bit_vec(
    s: &mut SymM<'_>,
    problem: &EprProblem,
    g: &MVarId,
    sym_break: EprSymBreak,
) -> Res<EprBvProblem> {
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), g.clone())?;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let (lctx, insts) = (decl.lctx().clone(), decl.local_instances().clone());
    use lean_types::lean::meta::basic::ContextApi;
    let meta_ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(lctx)
        .with_local_instances(insts);
    s.with_inner(
        |meta| meta.rebind(&meta_ctx),
        |s| {
            let (sort_info, elem_mem_proofs, additional) =
                translate_sorts(s, problem.sort_info(), sym_break)?;
            let pred_info = translate_preds(s, problem.pred_info(), &sort_info)?;
            let ctx = TranslateCtx {
                pred_info: pred_info.clone(),
                sort_info: sort_info.clone(),
                elem_mem_proofs,
                sort_map: problem.sort_map().clone(),
                var_map: std::collections::HashMap::new(),
            };
            let mut st = TranslateState {
                simp_cache: empty_simp_cache(),
                mem_hyp_thms_cache: HashMap::empty(),
            };
            let mut ground = Vec::with_capacity(problem.ground_facts().len() + additional.len());
            for hyp in problem.ground_facts().iter() {
                ground.push(translate_ground(s, &ctx, &mut st, hyp)?);
            }
            let mut quantified = Vec::with_capacity(problem.quantified_facts().len());
            for fact in problem.quantified_facts().iter() {
                let qf = translate_quantified(s, &ctx, &mut st, fact)?;
                quantified.push(BvQuantifiedFact::mk(qf, LArray::new()));
            }
            ground.extend(additional);
            Ok(EprBvProblem::mk(
                sort_info,
                problem.sort_map().clone(),
                pred_info,
                problem.fun_info().clone(),
                LArray::from_vec(ground),
                LArray::from_vec(quantified),
                HashMap::empty(),
            ))
        },
    )
}

/// `epr2BitVec problem g symBreak`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.epr2BitVec", boxed, repr(x2 = u8))]
pub fn entry_epr2_bit_vec(
    s: &mut SymM<'_>,
    problem: EprProblem,
    g: MVarId,
    sym_break: EprSymBreak,
) -> Res<EprBvProblem> {
    epr2_bit_vec(s, &problem, &g, sym_break)
}
