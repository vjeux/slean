//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/BitVec.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): the translation of an `EprProblem` into a `BitVec` encoded
//! `EprBvProblem`. Each sort's universe is the concatenation of its segments: its constants, then
//! the image of each function into it over the universes of its argument sorts (so the sorts are
//! built in a stratified order). `toBvAux` encodes the universe into `BitVec (log2 size + 1)`; each
//! predicate becomes a `toBvPredₙ` encoding and each function a `toBvFunₙ` one, the facts are
//! rewritten onto them, and the elements they introduce are recorded for the quantifier checks.
//!
//! The closures of `SegmentDescr` and `Segment` are Lean closures over the values they capture, as
//! the compiled code builds them, with Rust bodies.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as SResult, ResultApi, ResultView, State,
    StateApi,
};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvPredInfo, BvPredInfoApi, BvQuantifiedFact, BvQuantifiedFactApi, BvSortInfo, BvSortInfoApi,
    BvUniverse, BvUniverseApi, EncodedTerm, EncodedTermApi, EprBvProblem, EprBvProblemApi,
    EprProblem, EprProblemApi, FunInfo, FunInfoApi, IntroducedElement, IntroducedElementApi,
    IntroducedElements, IntroductionTemplate, IntroductionTemplateApi, PredEncoding, PredInfo,
    PredInfoApi, QuantifiedFact, QuantifiedFactApi, Segment, SegmentApi, SegmentDescr,
    SegmentDescrApi, SortId, SortIdApi, SortInfo, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::tactic::bv_decide::syntax::EprSymBreak;
use lean_types::monad::{SimpFamily, SimpM, SymFamily, SymM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

use super::basic::{
    app_to_bv, app_to_sort, bv_lit, bv_type, default_expr, entries, get_bang, introduce,
    introduced_contains, mk_decode_proof, mk_guard, mk_guard_proof, mk_idx_proof, mk_image_proof,
    mk_in_image, mk_list_mem, mk_mem_proof, sort_encode, sort_info_card, sort_info_default,
    univ_bv_type,
};

type Res<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;

crate::name! {
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_OF_PROP = "Std.Tactic.BVDecide.Bool.ofProp",
    BOOL_EQ_OF_PROP_EQ_TRUE = "Std.Tactic.BVDecide.Bool.eq_ofProp_eq_true",
    EQ = "Eq",
    EQ_MP = "Eq.mp",
    EQ_REFL = "Eq.refl",
    PROPEXT = "propext",
    EQ_IFF_IFF = "eq_iff_iff",
    NAT = "Nat",
    LIST_MAP = "List.map",
    LIST_FLAT_MAP = "List.flatMap",
    LIST_APPEND = "List.append",
    LIST_LENGTH = "List.length",
    LIST_MEM_OF_GET_ELEM = "List.mem_of_getElem?",
    OPTION_SOME = "Option.some",
    EAGER_REDUCE = "eagerReduce",
    TO_BV_AUX = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux",
    TO_SORT_AUX = "Std.Tactic.BVDecide.EPR.BitVec.toSortAux",
    IN_IMAGE = "Std.Tactic.BVDecide.EPR.BitVec.InImage",
    EQ_EQ_OF_TO_SORT_AUX_EQ = "Std.Tactic.BVDecide.EPR.BitVec.eq_eq_of_toSortAux_eq",
    LENGTH_MAP_EQ = "Std.Tactic.BVDecide.EPR.BitVec.length_map_eq",
    MEM_MAP_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.mem_map_of_mem'",
    LENGTH_FLAT_MAP_EQ = "Std.Tactic.BVDecide.EPR.BitVec.length_flatMap_eq",
    MEM_FLAT_MAP_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.mem_flatMap_of_mem'",
    MEM_APPEND_LEFT = "Std.Tactic.BVDecide.EPR.BitVec.mem_append_left'",
    MEM_APPEND_RIGHT = "Std.Tactic.BVDecide.EPR.BitVec.mem_append_right'",
    GET_ELEM_APPEND_LEFT = "Std.Tactic.BVDecide.EPR.BitVec.getElem?_append_left'",
    GET_ELEM_APPEND_RIGHT = "Std.Tactic.BVDecide.EPR.BitVec.getElem?_append_right'",
    LENGTH_APPEND_EQ = "Std.Tactic.BVDecide.EPR.BitVec.length_append_eq",
    LENGTH_LT_OF_LENGTH_EQ = "Std.Tactic.BVDecide.EPR.BitVec.length_lt_of_length_eq",
    TO_BV_AUX_LT_OF_NAT_LENGTH_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_lt_ofNat_length_of_mem",
    TO_BV_AUX_LE_OF_NAT_OF_GET_ELEM_EQ_SOME = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_le_ofNat_of_getElem?_eq_some",
    TO_BV_AUX_NE_OF_TO_BV_AUX_LT = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux_ne_of_toBvAux_lt",
    X = "x",
    H = "h",
}

fn c(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::from_vec(us))
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn app_vec(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

fn nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

fn level_one() -> Level {
    Level::succ(Level::zero())
}

fn sym_meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    s.inner_mut()
}

/// The `SymM` under a `SimpM`.
fn simp_sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut()
}

fn default_bv_sort_info() -> BvSortInfo {
    <BvSortInfo as lean_types::derive::Inhabited>::default_value()
}

/// `mkLambdaFVars xs e` (its default arguments).
fn lambda_fvars(m: &mut lean_types::monad::MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `Nat.log2 n` (`0` for `0`).
fn nat_log2(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(0) => 0,
        Some(v) => u64::from(63 - v.leading_zeros()),
        None => {
            let limbs = n.limbs().expect("a big Nat");
            let top = limbs.len() - 1;
            64 * top as u64 + u64::from(63 - limbs[top].leading_zeros())
        }
    }
}

/// `natRefl n`: `Eq.refl n`.
fn nat_refl(n: &Nat) -> Expr {
    app(
        c(EQ_REFL.get(), vec![level_one()]),
        &[&c(NAT.get(), vec![]), &nat_lit(n)],
    )
}

// ----- `TranslateCtx`

/// `TranslateCtx`.
#[derive(Clone)]
struct TranslateCtx {
    pred_info: HashMap<Expr, BvPredInfo>,
    sort_info: HashMap<SortId, BvSortInfo>,
    fun_info: HashMap<Expr, FunInfo>,
    /// The sort of each sort element (not of the quantified variables).
    sort_map: HashMap<Expr, SortId>,
    /// The encodings of the terms that stand for the quantified variables of the current fact.
    var_map: HashMap<Expr, EncodedTerm>,
}

/// `TranslateCtx.encode? ctx e`: a quantified variable's encoding, or `e`'s encoding by the
/// segment of its sort its head belongs to.
fn encode_q(ctx: &TranslateCtx, e: &Expr) -> Option<EncodedTerm> {
    encode_with(
        &ctx.var_map,
        &ctx.sort_map,
        &ctx.fun_info,
        &ctx.sort_info,
        e,
    )
}

fn encode_with(
    var_map: &HashMap<Expr, EncodedTerm>,
    sort_map: &HashMap<Expr, SortId>,
    fun_info: &HashMap<Expr, FunInfo>,
    sort_info: &HashMap<SortId, BvSortInfo>,
    e: &Expr,
) -> Option<EncodedTerm> {
    if let Some(encoding) = var_map.get(e) {
        return Some(encoding.clone());
    }
    let sort = match sort_map.get(e) {
        Some(sort) => sort.clone(),
        None => fun_info
            .get(&crate::data::vocab::expr::get_app_fn(e))?
            .result_sort()
            .clone(),
    };
    let info = get_bang(sort_info, &sort, default_bv_sort_info);
    let encode_arg = encode_closure(var_map, sort_map, fun_info, sort_info);
    sort_encode(&info, &encode_arg, e)
}

/// `ctx.encode?` as a closure, the `encodeArg` the segments' encoders call back.
fn encode_closure(
    var_map: &HashMap<Expr, EncodedTerm>,
    sort_map: &HashMap<Expr, SortId>,
    fun_info: &HashMap<Expr, FunInfo>,
    sort_info: &HashMap<SortId, BvSortInfo>,
) -> Obj {
    Closure::from_fn_with(
        [
            var_map.clone().into_obj(),
            sort_map.clone().into_obj(),
            fun_info.clone().into_obj(),
            sort_info.clone().into_obj(),
        ],
        1,
        |caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            let r = encode_with(
                HashMap::cast_ref(&caps[0]),
                HashMap::cast_ref(&caps[1]),
                HashMap::cast_ref(&caps[2]),
                HashMap::cast_ref(&caps[3]),
                &e,
            );
            match r {
                Some(enc) => LOption::some(enc).into_obj(),
                None => LOption::<EncodedTerm>::none().into_obj(),
            }
        },
    )
    .into_obj()
}

/// The panic of a failed `assert!` in `translateAtom`, and the `default` it yields.
fn translate_atom_assert(line_col: &str, cond: &str, indent: &str) -> Res<SResult> {
    crate::sym::sym_m::lean_panic(&format!(
        "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.translateAtom Lean.Meta.Tactic.BVDecide.EPR.BitVec:{line_col}: assertion violation: {cond}\n{indent}"
    ));
    Err(super::basic::default_exception())
}

/// `translateAtom ctx e`: an atom rewritten onto the `BitVec` encoding (an equality of sort terms
/// to their encodings' equality, a predicate application to its encoding, a propositional
/// variable to `Bool.ofProp p = true`); `Bool.ofProp` atoms and `toBvAux` applications left
/// alone.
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
        let Some(lhs_enc) = encode_q(ctx, lhs) else {
            return Ok(SResult::rfl(false, false));
        };
        let Some(rhs_enc) = encode_q(ctx, rhs) else {
            return Ok(SResult::rfl(false, false));
        };
        if lhs_enc.sort().idx() != rhs_enc.sort().idx() {
            return translate_atom_assert("67:6", "lhsEnc.sort == rhsEnc.sort", "      ");
        }
        let info = get_bang(&ctx.sort_info, lhs_enc.sort(), default_bv_sort_info);
        let u = info.to_bv_universe();
        let res_expr = crate::sym::sym_m::share(
            simp_sym(d),
            app(
                c(EQ.get(), vec![level_one()]),
                &[&univ_bv_type(u), lhs_enc.bv(), rhs_enc.bv()],
            ),
        )?;
        let res_proof = app(
            c(EQ_EQ_OF_TO_SORT_AUX_EQ.get(), vec![u.level().clone()]),
            &[
                alpha,
                &nat_lit(u.width()),
                u.elem_list(),
                u.elem_list_lt(),
                u.default(),
                lhs,
                rhs,
                lhs_enc.bv(),
                rhs_enc.bv(),
                lhs_enc.decode_proof(),
                rhs_enc.decode_proof(),
                lhs_enc.image_proof(),
                rhs_enc.image_proof(),
            ],
        );
        return Ok(SResult::step(res_expr, res_proof, true, false));
    }
    if app_args_m(d.meta_m_mut(), e, TO_BV_AUX.get(), 4).is_some() {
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
                c(EQ.get(), vec![level_one()]),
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
        let Some(arg_enc) = encode_q(ctx, arg) else {
            return Ok(SResult::rfl(false, false));
        };
        if arg_enc.sort().idx() != sort.idx() {
            return translate_atom_assert("107:10", "argEnc.sort == sort", "          ");
        }
        res_expr = Expr::app(res_expr, arg_enc.bv().clone());
        res_proof = app(res_proof, &[arg, arg_enc.bv(), arg_enc.decode_proof()]);
    }
    if matches!(pred_info.to_pred_info().encoding(), PredEncoding::Prop) {
        res_expr = app(
            c(EQ.get(), vec![level_one()]),
            &[
                &c(BOOL.get(), vec![]),
                &res_expr,
                &c(BOOL_TRUE.get(), vec![]),
            ],
        );
    }
    let res_expr = crate::sym::sym_m::share(simp_sym(d), res_expr)?;
    Ok(SResult::step(res_expr, res_proof, true, false))
}

// ----- `TranslateExprM`

/// `TranslateState`.
struct TranslateState {
    simp_cache: Obj,
    /// The elements of each sort that occur in the facts translated so far.
    introduced: HashMap<SortId, IntroducedElements>,
    /// The constraints the translation generates.
    constraints: Vec<Hyp>,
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

/// `TranslateExprM.translateProp type value`: `type` rewritten by `translateAtom` (the simplifier's
/// cache kept across the calls), and `value` transported along the rewrite.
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

/// `TranslateExprM.introduceConst sort element`: the constant recorded as an introduced element
/// of its sort (no constraint: symmetry breaking bounds it).
fn introduce_const(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    sort: &SortId,
    element: &Expr,
) -> Res<()> {
    let info = get_bang(&ctx.sort_info, sort, default_bv_sort_info);
    let u = info.to_bv_universe();
    let mem_proof = mk_mem_proof(&info, element);
    let bv = crate::sym::sym_m::share(s, app_to_bv(u, element))?;
    let elem = IntroducedElement::mk(bv, mk_image_proof(u, element, &mem_proof), element.clone());
    let introduced = std::mem::replace(&mut st.introduced, HashMap::empty());
    st.introduced = introduce(introduced, sort, elem);
    Ok(())
}

/// `introduceOccurring.introduceFunApp app`: a ground application of a function between sorts
/// recorded as an introduced element of its result sort, with the constraint bounding its
/// encoding.
fn introduce_fun_app(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    fun_app: &Expr,
) -> Res<()> {
    let Some(encoding) = encode_q(ctx, fun_app) else {
        return Ok(());
    };
    let info = get_bang(&ctx.sort_info, encoding.sort(), default_bv_sort_info);
    let u = info.to_bv_universe();
    let bv = crate::sym::sym_m::share_common(s, encoding.bv().clone())?;
    let elem = IntroducedElement::mk(bv.clone(), encoding.image_proof().clone(), fun_app.clone());
    if st
        .introduced
        .get(encoding.sort())
        .is_some_and(|elems| introduced_contains(elems, &elem))
    {
        return Ok(());
    }
    let ty = crate::sym::sym_m::share_common(s, mk_guard(u, &bv))?;
    let constr = Hyp::mk(
        Name::anonymous(),
        ty,
        mk_guard_proof(u, &bv, encoding.image_proof()),
        HypSource::epr(),
    );
    let introduced = std::mem::replace(&mut st.introduced, HashMap::empty());
    st.introduced = introduce(introduced, encoding.sort(), elem);
    st.constraints.push(constr);
    Ok(())
}

/// `TranslateExprM.introduceOccurring e vars`: the sort elements and ground applications of
/// functions between sorts that occur in `e` introduced; the applications that mention a variable
/// of `vars` returned instead.
fn introduce_occurring(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    e: &Expr,
    vars: &[Expr],
) -> Res<Vec<Expr>> {
    struct IntroState {
        visited: HashSet<Expr>,
        non_ground_apps: Vec<Expr>,
    }
    fn go(
        s: &mut SymM<'_>,
        ctx: &TranslateCtx,
        st: &mut TranslateState,
        is: &mut IntroState,
        vars: &[Expr],
        e: &Expr,
    ) -> Res<()> {
        if is.visited.contains(e) {
            return Ok(());
        }
        let visited = std::mem::replace(&mut is.visited, HashSet::empty());
        is.visited = visited.insert(e.clone());
        if let Some(sort) = ctx.sort_map.get(e).cloned() {
            return introduce_const(s, ctx, st, &sort, e);
        }
        match e.view() {
            ExprView::App { .. } => {
                let f = crate::data::vocab::expr::get_app_fn(e);
                let args = crate::data::vocab::expr::get_app_args(e.clone());
                go(s, ctx, st, is, vars, &f)?;
                for arg in args.iter() {
                    go(s, ctx, st, is, vars, arg)?;
                }
                if ctx
                    .fun_info
                    .get(&f)
                    .is_some_and(|info| info.argument_sorts().len() == args.len())
                {
                    let mentions_var = crate::data::vocab::expr2::any_fvar(e, &|fvar_id| {
                        let v = Expr::fvar(fvar_id.clone());
                        vars.iter().any(|x| *x == v)
                    });
                    if mentions_var {
                        is.non_ground_apps.push(e.clone());
                    } else {
                        introduce_fun_app(s, ctx, st, e)?;
                    }
                }
                Ok(())
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                go(s, ctx, st, is, vars, &d)?;
                go(s, ctx, st, is, vars, &b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                go(s, ctx, st, is, vars, &t)?;
                go(s, ctx, st, is, vars, &v)?;
                go(s, ctx, st, is, vars, &b)
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                let b = expr.clone();
                go(s, ctx, st, is, vars, &b)
            }
            _ => Ok(()),
        }
    }
    let mut is = IntroState {
        visited: HashSet::empty(),
        non_ground_apps: Vec::new(),
    };
    go(s, ctx, st, &mut is, vars, e)?;
    Ok(is.non_ground_apps)
}

/// `translateGround hyp`: the elements the fact mentions introduced, and the fact translated.
fn translate_ground(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    hyp: &Hyp,
) -> Res<Hyp> {
    introduce_occurring(s, ctx, st, hyp.r#type(), &[])?;
    let (ty, value) = translate_prop(s, ctx, st, hyp.r#type(), hyp.value())?;
    Ok(hyp.clone().with_type(ty).with_value(value))
}

/// `translateQuantified hyp`: `∀ (x₁ : α₁) … (xₙ : αₙ), body x₁ … xₙ` translated into
/// `∀ (v₁ : BitVec w₁) … (vₙ : BitVec wₙ), InImage .. v₁ → … → InImage .. vₙ → body' v₁ … vₙ`,
/// each `xᵢ` standing for `toSortAux vᵢ`; with an introduction template for each application of
/// a function between sorts that mentions a variable.
fn translate_quantified(
    s: &mut SymM<'_>,
    ctx: &TranslateCtx,
    st: &mut TranslateState,
    hyp: &QuantifiedFact,
) -> Res<BvQuantifiedFact> {
    let bound = hyp.bound_sorts().clone();
    super::basic::sym_forall_bounded_telescope(
        s,
        hyp.hyp().r#type().clone(),
        Some(bound.len()),
        |s, xs, body| {
            if xs.len() != bound.len() {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.translateQuantified Lean.Meta.Tactic.BVDecide.EPR.BitVec:240:4: assertion violation: xs.size == hyp.boundSorts.size\n    ",
                );
                return Err(super::basic::default_exception());
            }
            let infos: Vec<BvSortInfo> = bound
                .iter()
                .map(|sort| get_bang(&ctx.sort_info, sort, default_bv_sort_info))
                .collect();
            let mut bv_decls = Vec::with_capacity(xs.len());
            for (x, info) in xs.iter().zip(infos.iter()) {
                let ExprView::Fvar { fvar_id } = x.view() else {
                    unreachable!("a telescope's variable")
                };
                let name = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                    sym_meta(s),
                    fvar_id.clone(),
                )?;
                let ty = crate::sym::sym_m::share(s, univ_bv_type(info.to_bv_universe()))?;
                bv_decls.push((name, ty));
            }
            let xs = xs.to_vec();
            super::basic::sym_with_local_decls_dnd(s, &bv_decls, |s, vs| {
                let mut img_decls = Vec::with_capacity(vs.len());
                for (v, info) in vs.iter().zip(infos.iter()) {
                    let ty = crate::sym::sym_m::share(s, mk_in_image(info.to_bv_universe(), v))?;
                    img_decls.push((Name::anonymous(), ty));
                }
                let vs = vs.to_vec();
                super::basic::sym_with_local_decls_dnd(s, &img_decls, |s, imgs| {
                    let mut terms = Vec::with_capacity(vs.len());
                    let mut var_map: HashMap<Expr, EncodedTerm> = HashMap::empty();
                    for (((v, img), info), sort) in vs
                        .iter()
                        .zip(imgs.iter())
                        .zip(infos.iter())
                        .zip(bound.iter())
                    {
                        let u = info.to_bv_universe();
                        let term = crate::sym::sym_m::share(s, app_to_sort(u, v))?;
                        let decode_proof = app(
                            c(EQ_REFL.get(), vec![Level::succ(u.level().clone())]),
                            &[u.r#type(), &term],
                        );
                        terms.push(term.clone());
                        var_map = var_map.insert(
                            term,
                            EncodedTerm::mk(sort.clone(), v.clone(), decode_proof, img.clone()),
                        );
                    }
                    let non_ground_apps = introduce_occurring(s, ctx, st, &body, &xs)?;
                    let xs_arr = LArray::from_vec(xs.clone());
                    let terms_arr = LArray::from_vec(terms.clone());
                    let body = crate::sym::sym_m::share_common(
                        s,
                        crate::data::vocab::expr2::replace_fvars(&body, &xs_arr, &terms_arr),
                    )?;
                    let mut ctx2 = ctx.clone();
                    ctx2.var_map = var_map;
                    let value = app_vec(hyp.hyp().value().clone(), &terms);
                    let (body, body_proof) = translate_prop(s, &ctx2, st, &body, &value)?;
                    let binders: Vec<Expr> = vs.iter().chain(imgs.iter()).cloned().collect();
                    let res_expr = crate::sym::abstract_s::mk_forall_fvars_s(
                        s,
                        &LArray::from_vec(binders.clone()),
                        &body,
                    )?;
                    let res_proof = lambda_fvars(sym_meta(s), &binders, body_proof)?;
                    let mut templates = Vec::new();
                    for fun_app in &non_ground_apps {
                        let replaced =
                            crate::data::vocab::expr2::replace_fvars(fun_app, &xs_arr, &terms_arr);
                        let Some(encoding) = encode_q(&ctx2, &replaced) else {
                            continue;
                        };
                        let bv_fn = lambda_fvars(sym_meta(s), &vs, encoding.bv().clone())?;
                        let bv_fn = crate::sym::sym_m::share_common(s, bv_fn)?;
                        let image_fn =
                            lambda_fvars(sym_meta(s), &binders, encoding.image_proof().clone())?;
                        templates.push(IntroductionTemplate::mk(
                            encoding.sort().clone(),
                            bv_fn,
                            image_fn,
                        ));
                    }
                    let new_hyp = hyp.hyp().clone().with_type(res_expr).with_value(res_proof);
                    Ok(BvQuantifiedFact::mk(
                        hyp.clone().with_hyp(new_hyp),
                        LArray::from_vec(templates),
                    ))
                })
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
    for (pred, info) in entries(preds) {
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
        let decls = if matches!(info.encoding(), PredEncoding::Prop) {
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
            let w = nat_lit(u.width());
            bv_pred = app(bv_pred, &[u.r#type(), &w, u.elem_list(), u.default()]);
            eq_thm = app(eq_thm, &[u.r#type(), &w, u.elem_list(), u.default()]);
        }
        let bv_pred = crate::sym::sym_m::share(s, Expr::app(bv_pred, pred.clone()))?;
        let eq_thm = Expr::app(eq_thm, pred.clone());
        new_infos = new_infos.insert(pred, BvPredInfo::mk(info, bv_pred, eq_thm));
    }
    Ok(new_infos)
}

/// `stratifiedOrder sorts funInfo`: the sorts, each after the argument sorts of the functions into
/// it (a depth first search from each sort in turn).
fn stratified_order(
    sorts: &HashMap<SortId, SortInfo>,
    fun_info: &HashMap<Expr, FunInfo>,
) -> Vec<SortId> {
    let mut deps: HashMap<SortId, HashSet<SortId>> = HashMap::empty();
    for (_, info) in entries(fun_info) {
        let ds = deps
            .get(info.result_sort())
            .cloned()
            .unwrap_or_else(HashSet::empty);
        let ds = info
            .argument_sorts()
            .iter()
            .fold(ds, |ds, a| ds.insert(a.clone()));
        deps = deps.insert(info.result_sort().clone(), ds);
    }
    let mut order: Vec<SortId> = Vec::new();
    let mut visited: HashSet<SortId> = HashSet::empty();
    let mut todo: Vec<SortId> = Vec::new();
    for (sort, _) in entries(sorts) {
        todo.push(sort);
        while let Some(next_sort) = todo.last().cloned() {
            if visited.contains(&next_sort) {
                todo.pop();
                continue;
            }
            let mut has_dep = false;
            if let Some(ds) = deps.get(&next_sort) {
                for dep in ds.fold(Vec::new(), |mut v, d| {
                    v.push(d.clone());
                    v
                }) {
                    if !visited.contains(&dep) {
                        todo.push(dep);
                        has_dep = true;
                    }
                }
            }
            if !has_dep {
                order.push(next_sort.clone());
                visited = visited.insert(next_sort);
                todo.pop();
            }
        }
    }
    order
}

// ----- segments

fn some_idx_proof(idx: &Nat, proof: &Expr) -> Obj {
    LOption::some(lean_types::Prod::new(idx.clone(), proof.clone())).into_obj()
}

/// `SegmentDescr.ofConstants`'s `mkMem e` over its captured `positions`, `level`, `type` and
/// `list`: `List.mem_of_getElem? … h` from the constant's position.
fn constants_mk_mem(caps: &[Obj], e: &Expr) -> Expr {
    let positions = HashMap::<Expr, lean_types::Prod<Nat, Expr>>::cast_ref(&caps[0]);
    let (level, ty, list) = (
        Level::cast_ref(&caps[1]),
        Expr::cast_ref(&caps[2]),
        Expr::cast_ref(&caps[3]),
    );
    match positions.get(e) {
        Some(p) => app(
            c(LIST_MEM_OF_GET_ELEM.get(), vec![level.clone()]),
            &[ty, list, &nat_lit(p.fst()), e, p.snd()],
        ),
        None => {
            let body = format!(
                "{} is not a constant of the EPR sort {}",
                lean_types::externs::lean::expr::dbg_to_string(e).as_str(),
                lean_types::externs::lean::expr::dbg_to_string(ty).as_str()
            );
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Lean.Meta.Tactic.BVDecide.EPR.BitVec"),
                &lean_obj::LString::new(
                    "_private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.SegmentDescr.ofConstants",
                ),
                lean_obj::Nat::small(340),
                lean_obj::Nat::small(14),
                &lean_obj::LString::new(&body),
            );
            crate::sym::sym_m::lean_panic(msg.as_str());
            default_expr()
        }
    }
}

/// `SegmentDescr.ofConstants sort info`: the segment of the sort's constants, in order, each with
/// its position (so it supports index proofs).
fn of_constants(s: &mut SymM<'_>, sort: &SortId, info: &SortInfo) -> Res<SegmentDescr> {
    use crate::meta::app_builder as ab;
    let elements: Vec<Expr> = info.elements().iter().cloned().collect();
    let list = ab::mk_list_lit(sym_meta(s), info.r#type().clone(), &elements)?;
    let list = crate::sym::sym_m::share(s, list)?;
    let len = ab::mk_app_m(sym_meta(s), LIST_LENGTH.get(), &[list.clone()])?;
    let card = nat(sort_info_card(info));
    let eq = ab::mk_eq(sym_meta(s), len, nat_lit(&card))?;
    let length_proof = ab::mk_decide_proof(sym_meta(s), eq)?;
    let mut positions: HashMap<Expr, lean_types::Prod<Nat, Expr>> =
        HashMap::with_capacity(sort_info_card(info));
    for (idx, element) in elements.iter().enumerate() {
        let value = ab::mk_app_m(sym_meta(s), OPTION_SOME.get(), &[element.clone()])?;
        let refl = ab::mk_eq_refl(sym_meta(s), value)?;
        let proof = ab::mk_app_m(sym_meta(s), EAGER_REDUCE.get(), &[refl])?;
        positions = positions.insert(element.clone(), lean_types::Prod::new(nat(idx), proof));
    }
    let level = info.level().clone();
    let ty = info.r#type().clone();
    let mk_idx = Closure::from_fn_with([positions.clone().into_obj()], 1, |caps, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        match HashMap::<Expr, lean_types::Prod<Nat, Expr>>::cast_ref(&caps[0]).get(&e) {
            Some(p) => some_idx_proof(p.fst(), p.snd()),
            None => LOption::<lean_types::Prod<Nat, Expr>>::none().into_obj(),
        }
    });
    let mem_caps = [
        positions.clone().into_obj(),
        level.clone().into_obj(),
        ty.clone().into_obj(),
        list.clone().into_obj(),
    ];
    let mk_mem = Closure::from_fn_with(mem_caps.clone(), 1, |caps, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        constants_mk_mem(caps, &e).into_obj()
    });
    // `encodeTemplate univ liftMem`: `pure fun _ e => …`, over the constants' positions.
    let template_caps = [
        sort.clone().into_obj(),
        positions.into_obj(),
        level.into_obj(),
        ty.into_obj(),
        list.clone().into_obj(),
    ];
    let encode_template =
        Closure::from_monadic_fn_with::<SymFamily>(template_caps, 2, |_s, caps, args| {
            let mut args = args.into_iter();
            let univ = args.next().expect("the universe");
            let lift_mem = args.next().expect("liftMem");
            let encode = Closure::from_fn_with(
                [
                    caps[0].clone(),
                    univ,
                    lift_mem,
                    caps[1].clone(),
                    caps[2].clone(),
                    caps[3].clone(),
                    caps[4].clone(),
                ],
                2,
                |caps, mut args| {
                    let e = Expr::from_obj(args.pop().expect("the term"));
                    let positions =
                        HashMap::<Expr, lean_types::Prod<Nat, Expr>>::cast_ref(&caps[3]);
                    if !positions.contains(&e) {
                        return LOption::<EncodedTerm>::none().into_obj();
                    }
                    let mem = constants_mk_mem(&caps[3..7], &e);
                    let mem_proof = Expr::from_obj(
                        Closure::from_obj(caps[2].clone())
                            .apply2(e.clone().into_obj(), mem.into_obj()),
                    );
                    let univ = BvUniverse::cast_ref(&caps[1]);
                    LOption::some(EncodedTerm::mk(
                        SortId::cast_ref(&caps[0]).clone(),
                        app_to_bv(univ, &e),
                        mk_decode_proof(univ, &e, &mem_proof),
                        mk_image_proof(univ, &e, &mem_proof),
                    ))
                    .into_obj()
                },
            );
            Ok(encode.into_obj())
        });
    let heads: Vec<Expr> = elements
        .iter()
        .map(crate::data::vocab::expr::get_app_fn)
        .collect();
    Ok(SegmentDescr::mk(
        list,
        card,
        length_proof,
        LArray::from_vec(heads),
        mk_mem.into_obj(),
        mk_idx.into_obj(),
        encode_template.into_obj(),
    ))
}

/// `mkFunImage f argInfos result`: for a function `f` between sorts, the list of its applications
/// to the universes of its argument sorts (a `List.map` inside nested `List.flatMap`s), a proof of
/// its length and that length, and the proof that the applications to members of these universes
/// are members of the list: `fun x₁ (h₁ : x₁ ∈ elems₁) … xₙ (hₙ : xₙ ∈ elemsₙ) => (_ : f x₁ … xₙ ∈
/// list)`.
fn mk_fun_image(
    s: &mut SymM<'_>,
    f: &Expr,
    arg_infos: &[BvSortInfo],
    result: &SortInfo,
) -> Res<(Expr, Expr, Nat, Expr)> {
    let x_decls: Vec<(Name, Expr)> = arg_infos
        .iter()
        .map(|info| (X.get().clone(), info.to_bv_universe().r#type().clone()))
        .collect();
    super::basic::sym_with_local_decls_dnd(s, &x_decls, |s, xs| {
        let h_decls: Vec<(Name, Expr)> = xs
            .iter()
            .zip(arg_infos.iter())
            .map(|(x, info)| {
                let u = info.to_bv_universe();
                (
                    H.get().clone(),
                    mk_list_mem(u.level(), u.r#type(), u.elem_list(), x),
                )
            })
            .collect();
        let xs = xs.to_vec();
        super::basic::sym_with_local_decls_dnd(s, &h_decls, |s, hs| {
            let term = app_vec(f.clone(), &xs);
            let last = arg_infos.len() - 1;
            let u = arg_infos[last].to_bv_universe();
            let levels = vec![u.level().clone(), result.level().clone()];
            // Eta reduced, as the normalizer would otherwise do so inside of atoms.
            let g = crate::data::vocab::expr3::eta(lambda_fvars(
                sym_meta(s),
                std::slice::from_ref(&xs[last]),
                term.clone(),
            )?);
            let mut list = app(
                c(LIST_MAP.get(), levels.clone()),
                &[u.r#type(), result.r#type(), &g, u.elem_list()],
            );
            let mut length_proof = app(
                c(LENGTH_MAP_EQ.get(), levels.clone()),
                &[
                    u.r#type(),
                    result.r#type(),
                    &g,
                    u.elem_list(),
                    &nat_lit(u.size()),
                    u.elem_list_length(),
                ],
            );
            let mut size = u.size().clone();
            let mut mem = app(
                c(MEM_MAP_OF_MEM.get(), levels),
                &[
                    u.r#type(),
                    result.r#type(),
                    &g,
                    u.elem_list(),
                    &xs[last],
                    &hs[last],
                ],
            );
            for i in (0..last).rev() {
                let u = arg_infos[i].to_bv_universe();
                let levels = vec![u.level().clone(), result.level().clone()];
                let x = &xs[i];
                let g = lambda_fvars(sym_meta(s), std::slice::from_ref(x), list.clone())?;
                let inner_size = size.clone();
                size = lean_obj::lean_h::nat_mul(u.size(), &inner_size);
                list = app(
                    c(LIST_FLAT_MAP.get(), levels.clone()),
                    &[u.r#type(), result.r#type(), &g, u.elem_list()],
                );
                let inner_length =
                    lambda_fvars(sym_meta(s), std::slice::from_ref(x), length_proof.clone())?;
                length_proof = app(
                    c(LENGTH_FLAT_MAP_EQ.get(), levels.clone()),
                    &[
                        u.r#type(),
                        result.r#type(),
                        &g,
                        u.elem_list(),
                        &nat_lit(u.size()),
                        &nat_lit(&inner_size),
                        &nat_lit(&size),
                        u.elem_list_length(),
                        &inner_length,
                        &nat_refl(&size),
                    ],
                );
                mem = app(
                    c(MEM_FLAT_MAP_OF_MEM.get(), levels),
                    &[
                        u.r#type(),
                        result.r#type(),
                        &g,
                        u.elem_list(),
                        x,
                        &term,
                        &hs[i],
                        &mem,
                    ],
                );
            }
            let mut binders = Vec::with_capacity(2 * xs.len());
            for (x, h) in xs.iter().zip(hs.iter()) {
                binders.push(x.clone());
                binders.push(h.clone());
            }
            let list = crate::sym::sym_m::share_common(s, list)?;
            let mem_closure = lambda_fvars(sym_meta(s), &binders, mem)?;
            Ok((list, length_proof, size, mem_closure))
        })
    })
}

/// `SegmentDescr.ofFun`'s `mkMem e` over its captured `memListClosure` and argument sorts: the
/// closure applied to each argument and its membership proof.
fn fun_mk_mem(caps: &[Obj], e: &Expr) -> Expr {
    let mem_list_closure = Expr::cast_ref(&caps[0]);
    let arg_infos = LArray::<BvSortInfo>::cast_ref(&caps[1]);
    let mut args = Vec::new();
    for (arg, info) in crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .zip(arg_infos.iter())
    {
        args.push(arg.clone());
        args.push(mk_mem_proof(info, arg));
    }
    crate::data::vocab::expr2::beta(mem_list_closure.clone(), LArray::from_vec(args))
}

/// `SegmentDescr.ofFun`'s encoder over its captured function information, `toBvFunₙ` encoding
/// and theorems: the arguments encoded by `encodeArg`, the application encoded as `bvFun`
/// applied to their encodings.
fn fun_encode(caps: &[Obj], encode_arg: &Obj, e: &Expr) -> Option<EncodedTerm> {
    let fun_info = FunInfo::cast_ref(&caps[0]);
    let (bv_fun, decode_thm, image_thm) = (
        Expr::cast_ref(&caps[1]),
        Expr::cast_ref(&caps[2]),
        Expr::cast_ref(&caps[3]),
    );
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    if args.len() != fun_info.argument_sorts().len() {
        return None;
    }
    let encode = Closure::from_obj(encode_arg.clone());
    let mut arg_encs = Vec::with_capacity(args.len());
    for arg in args.iter() {
        let r = LOption::<EncodedTerm>::from_obj(encode.apply1(arg.clone().into_obj()));
        arg_encs.push(r.get()?.clone());
    }
    let mut decode_proof = decode_thm.clone();
    for ((arg, enc), sort) in args
        .iter()
        .zip(arg_encs.iter())
        .zip(fun_info.argument_sorts().iter())
    {
        if enc.sort().idx() != sort.idx() {
            return None;
        }
        decode_proof = app(
            decode_proof,
            &[arg, enc.bv(), enc.decode_proof(), enc.image_proof()],
        );
    }
    let bvs: Vec<Expr> = arg_encs.iter().map(|enc| enc.bv().clone()).collect();
    let mut image_args = bvs.clone();
    image_args.extend(arg_encs.iter().map(|enc| enc.image_proof().clone()));
    Some(EncodedTerm::mk(
        fun_info.result_sort().clone(),
        app_vec(bv_fun.clone(), &bvs),
        decode_proof,
        app_vec(image_thm.clone(), &image_args),
    ))
}

/// `SegmentDescr.ofFun`'s `encodeTemplate univ liftMem`: the `toBvFunₙ` encoding of `f` and its
/// decoding and image theorems, instantiated for the universe (the applications' memberships
/// lifted into it by `liftMem`).
fn fun_encode_template(
    s: &mut SymM<'_>,
    caps: &[Obj],
    univ: &BvUniverse,
    lift_mem: &Obj,
) -> Res<Obj> {
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let f = Expr::cast_ref(&caps[0]);
    let fun_info = FunInfo::cast_ref(&caps[1]);
    let arg_infos = LArray::<BvSortInfo>::cast_ref(&caps[2]);
    let mem_list_closure = Expr::cast_ref(&caps[3]);
    let arity = fun_info.argument_sorts().len();
    let decls = eb::to_bv_fun_decls();
    let entry = match decls.get(arity.wrapping_sub(1)) {
        Some(d) => d.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            lean_types::Prod::new(
                Name::anonymous(),
                lean_types::Prod::new(Name::anonymous(), Name::anonymous()),
            )
        }
    };
    let (bv_fun_base, decode_base, image_base) = (
        entry.fst().clone(),
        entry.snd().fst().clone(),
        entry.snd().snd().clone(),
    );
    let mut levels: Vec<Level> = arg_infos
        .iter()
        .map(|info| info.to_bv_universe().level().clone())
        .collect();
    levels.push(univ.level().clone());
    let mut bv_fun = c(&bv_fun_base, levels.clone());
    let mut decode_thm = c(&decode_base, levels.clone());
    let mut image_thm = c(&image_base, levels);
    for info in arg_infos.iter() {
        let u = info.to_bv_universe();
        let w = nat_lit(u.width());
        bv_fun = app(bv_fun, &[u.r#type(), &w, u.elem_list(), u.default()]);
        decode_thm = app(
            decode_thm,
            &[u.r#type(), &w, u.elem_list(), u.elem_list_lt(), u.default()],
        );
        image_thm = app(
            image_thm,
            &[u.r#type(), &w, u.elem_list(), u.elem_list_lt(), u.default()],
        );
    }
    let uw = nat_lit(univ.width());
    let bv_fun =
        crate::sym::sym_m::share(s, app(bv_fun, &[univ.r#type(), &uw, univ.elem_list(), f]))?;
    // An application to members of the universes is a member of the universe of the result sort.
    let lift = Closure::from_obj(lift_mem.clone());
    let closure = crate::meta::imports::lambda_telescope_imp(
        sym_meta(s),
        mem_list_closure.clone(),
        true,
        false,
        true,
        false,
        Some(2 * arity),
        false,
        |m, binders, proof| {
            let xs: Vec<Expr> = (0..arity)
                .map(|i| match binders.get(2 * i) {
                    Some(b) => b.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        default_expr()
                    }
                })
                .collect();
            let lifted =
                Expr::from_obj(lift.apply2(app_vec(f.clone(), &xs).into_obj(), proof.into_obj()));
            lambda_fvars(m, binders, lifted)
        },
    )?;
    let decode_thm = app(
        decode_thm,
        &[
            univ.r#type(),
            &uw,
            univ.elem_list(),
            univ.elem_list_lt(),
            univ.default(),
            f,
            &closure,
        ],
    );
    let image_thm = app(
        image_thm,
        &[univ.r#type(), &uw, univ.elem_list(), f, &closure],
    );
    Ok(Closure::from_fn_with(
        [
            fun_info.clone().into_obj(),
            bv_fun.into_obj(),
            decode_thm.into_obj(),
            image_thm.into_obj(),
        ],
        2,
        |caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("the term"));
            let encode_arg = args.pop().expect("encodeArg");
            match fun_encode(caps, &encode_arg, &e) {
                Some(enc) => LOption::some(enc).into_obj(),
                None => LOption::<EncodedTerm>::none().into_obj(),
            }
        },
    )
    .into_obj())
}

/// `SegmentDescr.ofFun f funInfo finished result`: the segment of `result`'s universe that holds
/// the applications of `f` to the universes of its argument sorts (already in `finished`).
fn of_fun(
    s: &mut SymM<'_>,
    f: &Expr,
    fun_info: &FunInfo,
    finished: &HashMap<SortId, BvSortInfo>,
    result: &SortInfo,
) -> Res<SegmentDescr> {
    use crate::core::rt::trace::MetaStack;
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let arity = fun_info.argument_sorts().len();
    if arity as u64 > eb::MAX_TO_BV_FUN_ARITY {
        return crate::meta::imports::throw_error_meta(
            s.meta_m_mut(),
            crate::m!(
                "EPR functions with more than ",
                Nat::from_u64(eb::MAX_TO_BV_FUN_ARITY),
                " arguments are not supported yet: ",
                f.clone()
            ),
        );
    }
    let arg_infos: Vec<BvSortInfo> = fun_info
        .argument_sorts()
        .iter()
        .map(|sort| get_bang(finished, sort, default_bv_sort_info))
        .collect();
    let (list, length_proof, length, mem_list_closure) = mk_fun_image(s, f, &arg_infos, result)?;
    let arg_infos = LArray::from_vec(arg_infos);
    let mk_mem = Closure::from_fn_with(
        [
            mem_list_closure.clone().into_obj(),
            arg_infos.clone().into_obj(),
        ],
        1,
        |caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            fun_mk_mem(caps, &e).into_obj()
        },
    );
    // `mkIdx?`'s default: `fun _ => none`.
    let mk_idx = Closure::from_fn_with([], 1, |_, _| {
        LOption::<lean_types::Prod<Nat, Expr>>::none().into_obj()
    });
    let encode_template = Closure::from_monadic_fn_with::<SymFamily>(
        [
            f.clone().into_obj(),
            fun_info.clone().into_obj(),
            arg_infos.into_obj(),
            mem_list_closure.into_obj(),
        ],
        2,
        |s, caps, args| {
            let mut args = args.into_iter();
            let univ = BvUniverse::from_obj(args.next().expect("the universe"));
            let lift_mem = args.next().expect("liftMem");
            fun_encode_template(s, caps, &univ, &lift_mem).map_err(Value::into_obj)
        },
    );
    Ok(SegmentDescr::mk(
        list,
        length,
        length_proof,
        LArray::from_vec(vec![f.clone()]),
        mk_mem.into_obj(),
        mk_idx.into_obj(),
        encode_template.into_obj(),
    ))
}

/// `mkUniverse`'s `liftIdxProof` of the first segment: `fun i _ proof => (i, proof)`.
fn lift_idx_base() -> Obj {
    Closure::from_fn_with([], 3, |_, args| {
        let mut args = args.into_iter();
        let i = args.next().expect("the index");
        let _x = args.next();
        let proof = args.next().expect("the proof");
        lean_types::Prod::new(Nat::from_obj(i), Expr::from_obj(proof)).into_obj()
    })
    .into_obj()
}

/// `mkUniverse.thm name args`: `name.{level} type args…`.
fn thm(name: &Name, level: &Level, ty: &Expr, args: &[&Expr]) -> Expr {
    app(app(c(name, vec![level.clone()]), &[ty]), args)
}

/// `mkUniverse info descrs`: the segments compiled into the sort's `BitVec` information: their
/// lists concatenated into the universe, its length and bit width, and each segment's
/// membership and index proofs lifted into the full list.
fn mk_universe(s: &mut SymM<'_>, info: &SortInfo, descrs: Vec<SegmentDescr>) -> Res<BvSortInfo> {
    use crate::core::rt::trace::MetaStack;
    use crate::meta::app_builder as ab;
    let Some(first) = descrs.first() else {
        return crate::meta::imports::throw_error_meta(
            s.meta_m_mut(),
            crate::m!(
                "The EPR sort ",
                info.r#type().clone(),
                " has no segments, this is a bug."
            ),
        );
    };
    let (level, ty) = (info.level().clone(), info.r#type().clone());
    let mut elem_list = first.list().clone();
    let mut size = first.length().clone();
    let mut elem_list_length = first.length_proof().clone();
    // Per segment a proof of `x ∈ elemList` from `h : x ∈ segment.list`, open in `.bvar 0 = h`
    // and `.bvar 1 = x` (closed by lambdas below).
    let mut mem_lifts: Vec<Expr> = vec![Expr::bvar(Nat::small(0))];
    // Per segment the index of an element in `elemList`, and its proof, from its index in the
    // segment's list and that proof.
    let mut idx_lifts: Vec<Obj> = vec![lift_idx_base()];
    for descr in descrs.iter().skip(1) {
        let next_elem_list = crate::sym::sym_m::share(
            s,
            thm(LIST_APPEND.get(), &level, &ty, &[&elem_list, descr.list()]),
        )?;
        // The new segment is appended on the right: every earlier proof is shifted left.
        let bvar0 = Expr::bvar(Nat::small(0));
        let bvar1 = Expr::bvar(Nat::small(1));
        mem_lifts = mem_lifts
            .into_iter()
            .map(|lift| {
                thm(
                    MEM_APPEND_LEFT.get(),
                    &level,
                    &ty,
                    &[&elem_list, descr.list(), &bvar1, &lift],
                )
            })
            .collect();
        mem_lifts.push(thm(
            MEM_APPEND_RIGHT.get(),
            &level,
            &ty,
            &[&elem_list, descr.list(), &bvar1, &bvar0],
        ));
        let left_caps = |prev: Obj| {
            [
                prev,
                level.clone().into_obj(),
                ty.clone().into_obj(),
                elem_list.clone().into_obj(),
                descr.list().clone().into_obj(),
            ]
        };
        idx_lifts = idx_lifts
            .into_iter()
            .map(|prev| {
                Closure::from_fn_with(left_caps(prev), 3, |caps, args| {
                    let r = lean_types::Prod::<Nat, Expr>::from_obj(
                        Closure::from_obj(caps[0].clone()).apply(args.clone()),
                    );
                    let mut args = args.into_iter();
                    let _i = args.next();
                    let x = Expr::from_obj(args.next().expect("the element"));
                    let (idx, proof) = (r.fst().clone(), r.snd().clone());
                    let p = thm(
                        GET_ELEM_APPEND_LEFT.get(),
                        Level::cast_ref(&caps[1]),
                        Expr::cast_ref(&caps[2]),
                        &[
                            Expr::cast_ref(&caps[3]),
                            Expr::cast_ref(&caps[4]),
                            &nat_lit(&idx),
                            &x,
                            &proof,
                        ],
                    );
                    lean_types::Prod::new(idx, p).into_obj()
                })
                .into_obj()
            })
            .collect();
        idx_lifts.push(
            Closure::from_fn_with(
                [
                    level.clone().into_obj(),
                    ty.clone().into_obj(),
                    elem_list.clone().into_obj(),
                    descr.list().clone().into_obj(),
                    size.clone().into_obj(),
                    elem_list_length.clone().into_obj(),
                ],
                3,
                |caps, args| {
                    let mut args = args.into_iter();
                    let i = Nat::from_obj(args.next().expect("the index"));
                    let x = Expr::from_obj(args.next().expect("the element"));
                    let proof = Expr::from_obj(args.next().expect("the proof"));
                    let size = Nat::cast_ref(&caps[4]);
                    let idx = lean_obj::lean_h::nat_add(size, &i);
                    let p = thm(
                        GET_ELEM_APPEND_RIGHT.get(),
                        Level::cast_ref(&caps[0]),
                        Expr::cast_ref(&caps[1]),
                        &[
                            Expr::cast_ref(&caps[2]),
                            Expr::cast_ref(&caps[3]),
                            &nat_lit(size),
                            &nat_lit(&i),
                            &nat_lit(&idx),
                            &x,
                            Expr::cast_ref(&caps[5]),
                            &nat_refl(&idx),
                            &proof,
                        ],
                    );
                    lean_types::Prod::new(idx, p).into_obj()
                },
            )
            .into_obj(),
        );
        let next_length = lean_obj::lean_h::nat_add(&size, descr.length());
        elem_list_length = thm(
            LENGTH_APPEND_EQ.get(),
            &level,
            &ty,
            &[
                &elem_list,
                descr.list(),
                &nat_lit(&size),
                &nat_lit(descr.length()),
                &nat_lit(&next_length),
                &elem_list_length,
                descr.length_proof(),
                &nat_refl(&next_length),
            ],
        );
        elem_list = next_elem_list;
        size = next_length;
    }
    let width = Nat::from_u64(nat_log2(&size) + 1);
    let bound = nat_lit(&Nat::small(2).pow(&width));
    let lt = ab::mk_lt(sym_meta(s), nat_lit(&size), bound)?;
    let lt_proof = ab::mk_decide_proof(sym_meta(s), lt)?;
    let elem_list_lt = thm(
        LENGTH_LT_OF_LENGTH_EQ.get(),
        &level,
        &ty,
        &[
            &elem_list,
            &nat_lit(&size),
            &nat_lit(&width),
            &elem_list_length,
            &lt_proof,
        ],
    );
    let w = nat_lit(&width);
    let to_bv = crate::sym::sym_m::share(
        s,
        app(
            c(TO_BV_AUX.get(), vec![level.clone()]),
            &[&ty, &w, &elem_list],
        ),
    )?;
    let default = sort_info_default(info);
    let to_sort = crate::sym::sym_m::share(
        s,
        app(
            c(TO_SORT_AUX.get(), vec![level.clone()]),
            &[&ty, &w, &elem_list, &default],
        ),
    )?;
    let in_image = crate::sym::sym_m::share(
        s,
        app(
            c(IN_IMAGE.get(), vec![level.clone()]),
            &[&ty, &w, &elem_list],
        ),
    )?;
    let univ = BvUniverse::mk(
        ty.clone(),
        level.clone(),
        default,
        width,
        to_bv,
        to_sort,
        size,
        elem_list,
        elem_list_lt,
        in_image,
        elem_list_length,
    );
    let mut segments: Vec<Segment> = Vec::with_capacity(descrs.len());
    let mut segment_idx: HashMap<Expr, Nat> = HashMap::empty();
    for ((descr, lift_mem_proof), lift_idx_proof) in descrs
        .into_iter()
        .zip(mem_lifts.into_iter())
        .zip(idx_lifts.into_iter())
    {
        let htype = mk_list_mem(&level, &ty, descr.list(), &Expr::bvar(Nat::small(0)));
        let lift_mem_proof = Expr::lam(
            X.get().clone(),
            ty.clone(),
            Expr::lam(H.get().clone(), htype, lift_mem_proof, BinderInfo::Default),
            BinderInfo::Default,
        );
        for head in descr.heads().iter() {
            segment_idx = segment_idx.insert(head.clone(), nat(segments.len()));
        }
        // `descr.encodeTemplate univ fun x mem => liftMemProof.beta #[x, mem]`
        let lift_mem =
            Closure::from_fn_with([lift_mem_proof.clone().into_obj()], 2, |caps, args| {
                crate::data::vocab::expr2::beta(
                    Expr::cast_ref(&caps[0]).clone(),
                    LArray::from_vec(args.into_iter().map(Expr::from_obj).collect()),
                )
                .into_obj()
            });
        let template = Closure::from_obj(descr.encode_template().clone());
        let encode = template
            .call(s, vec![univ.clone().into_obj(), lift_mem.into_obj()])
            .map_err(Exception::from_obj)?;
        segments.push(Segment::mk(descr, lift_mem_proof, lift_idx_proof, encode));
    }
    Ok(BvSortInfo::mk(
        univ,
        LArray::from_vec(segments),
        segment_idx,
    ))
}

/// `translateSorts sorts funs`: each sort's universe, built in a stratified order (a sort after
/// the argument sorts of the functions into it) from its constants and the images of those
/// functions (by `Expr.lt`).
fn translate_sorts(
    s: &mut SymM<'_>,
    sorts: &HashMap<SortId, SortInfo>,
    funs: &HashMap<Expr, FunInfo>,
) -> Res<HashMap<SortId, BvSortInfo>> {
    let mut funs_into: std::collections::HashMap<u64, Vec<(Expr, FunInfo)>> =
        std::collections::HashMap::new();
    for (f, info) in entries(funs) {
        let key = info.result_sort().idx().to_u64().unwrap_or(u64::MAX);
        funs_into.entry(key).or_default().push((f, info));
    }
    let mut bv_sort_info: HashMap<SortId, BvSortInfo> = HashMap::with_capacity(sorts.size());
    for sort_id in stratified_order(sorts, funs) {
        let sort_info = get_bang(sorts, &sort_id, || {
            <SortInfo as lean_types::derive::Inhabited>::default_value()
        });
        let mut descrs = vec![of_constants(s, &sort_id, &sort_info)?];
        let key = sort_id.idx().to_u64().unwrap_or(u64::MAX);
        let mut into = funs_into.get(&key).cloned().unwrap_or_default();
        crate::sym::bv_decide::normalize::rewrite::qsort(&mut into, &|a, b| {
            slean_leanobj::expr_lt::lt(&a.0, &b.0)
        });
        for (f, info) in &into {
            descrs.push(of_fun(s, f, info, &bv_sort_info, &sort_info)?);
        }
        let universe = mk_universe(s, &sort_info, descrs)?;
        bv_sort_info = bv_sort_info.insert(sort_id, universe);
    }
    Ok(bv_sort_info)
}

/// `mkSymBreakFacts sorts bvSortInfo symBreak`: the facts bounding the constants' encodings, and
/// breaking their symmetries by `symBreak`.
fn mk_sym_break_facts(
    s: &mut SymM<'_>,
    sorts: &HashMap<SortId, SortInfo>,
    bv_sort_info: &HashMap<SortId, BvSortInfo>,
    sym_break: EprSymBreak,
) -> Res<Vec<Hyp>> {
    use crate::core::rt::trace::MetaStack;
    use crate::meta::app_builder as ab;
    let mut facts = Vec::new();
    let mk_fact = |ty: Expr, value: Expr| Hyp::mk(Name::anonymous(), ty, value, HypSource::epr());
    for (sort_id, info) in entries(sorts) {
        let sort_info = get_bang(bv_sort_info, &sort_id, default_bv_sort_info);
        let u = sort_info.to_bv_universe().clone();
        let w = nat_lit(u.width());
        let elements: Vec<Expr> = info.elements().iter().cloned().collect();
        for (j, element) in elements.iter().enumerate() {
            let Some((idx, idx_proof)) = mk_idx_proof(&sort_info, element) else {
                return crate::meta::imports::throw_error_meta(
                    s.meta_m_mut(),
                    crate::m!(
                        "Failed to find the index of ",
                        element.clone(),
                        ", this is a bug."
                    ),
                );
            };
            let to_bv_elem = Expr::app(u.to_bv().clone(), element.clone());
            if matches!(sym_break, EprSymBreak::Off) {
                let lt = ab::mk_lt(sym_meta(s), to_bv_elem.clone(), bv_lit(u.width(), u.size()))?;
                let ty = crate::sym::sym_m::share(s, lt)?;
                let proof = app(
                    c(
                        TO_BV_AUX_LT_OF_NAT_LENGTH_OF_MEM.get(),
                        vec![u.level().clone()],
                    ),
                    &[
                        u.r#type(),
                        &w,
                        u.elem_list(),
                        &nat_lit(u.size()),
                        u.elem_list_lt(),
                        u.elem_list_length(),
                        element,
                        &mk_mem_proof(&sort_info, element),
                    ],
                );
                facts.push(mk_fact(ty, proof));
            }
            if matches!(sym_break, EprSymBreak::Simple | EprSymBreak::Full) {
                let le = ab::mk_le(sym_meta(s), to_bv_elem.clone(), bv_lit(u.width(), &idx))?;
                let ty = crate::sym::sym_m::share(s, le)?;
                let proof = app(
                    c(
                        TO_BV_AUX_LE_OF_NAT_OF_GET_ELEM_EQ_SOME.get(),
                        vec![u.level().clone()],
                    ),
                    &[
                        u.r#type(),
                        &w,
                        u.elem_list(),
                        u.elem_list_lt(),
                        element,
                        &nat_lit(&idx),
                        &idx_proof,
                    ],
                );
                facts.push(mk_fact(ty, proof));
            }
            if matches!(sym_break, EprSymBreak::Full) && !idx.is_zero() {
                let thm = app(
                    c(TO_BV_AUX_NE_OF_TO_BV_AUX_LT.get(), vec![u.level().clone()]),
                    &[
                        u.r#type(),
                        &w,
                        u.elem_list(),
                        u.elem_list_lt(),
                        element,
                        &nat_lit(&idx),
                        &idx_proof,
                    ],
                );
                let premise = ab::mk_lt(sym_meta(s), to_bv_elem.clone(), bv_lit(u.width(), &idx))?;
                for later in elements.iter().skip(j + 1) {
                    let conclusion = crate::data::vocab::expr3::mk_not(app(
                        c(EQ.get(), vec![level_one()]),
                        &[
                            &bv_type(u.width()),
                            &Expr::app(u.to_bv().clone(), later.clone()),
                            &bv_lit(u.width(), &idx),
                        ],
                    ));
                    let arrow = crate::env::core_m_ops::mk_arrow(
                        sym_meta(s).inner_mut(),
                        premise.clone(),
                        conclusion,
                    )?;
                    let ty = crate::sym::sym_m::share(s, arrow)?;
                    facts.push(mk_fact(ty, Expr::app(thm.clone(), later.clone())));
                }
            }
        }
    }
    Ok(facts)
}

/// `epr2BitVec problem g symBreak`: the problem translated into its `BitVec` encoding, in `g`'s
/// context: the sorts' universes, the symmetry breaking facts, the predicates' encodings, the
/// translated facts (the constraints of the introduced applications appended to the ground
/// ones), and the introduced elements (at least one of every sort, for the quantifier checks).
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
            let sort_info = translate_sorts(s, problem.sort_info(), problem.fun_info())?;
            let sym_break_facts =
                mk_sym_break_facts(s, problem.sort_info(), &sort_info, sym_break)?;
            let pred_info = translate_preds(s, problem.pred_info(), &sort_info)?;
            let ctx = TranslateCtx {
                pred_info: pred_info.clone(),
                sort_info: sort_info.clone(),
                fun_info: problem.fun_info().clone(),
                sort_map: problem.sort_map().clone(),
                var_map: HashMap::empty(),
            };
            let mut st = TranslateState {
                simp_cache: empty_simp_cache(),
                introduced: HashMap::empty(),
                constraints: Vec::new(),
            };
            let mut ground = Vec::with_capacity(problem.ground_facts().len());
            for hyp in problem.ground_facts().iter() {
                ground.push(translate_ground(s, &ctx, &mut st, hyp)?);
            }
            let mut quantified = Vec::with_capacity(problem.quantified_facts().len());
            for fact in problem.quantified_facts().iter() {
                quantified.push(translate_quantified(s, &ctx, &mut st, fact)?);
            }
            // The quantifier check needs at least one element of every sort.
            for (sort, info) in entries(&sort_info) {
                if !st.introduced.contains(&sort) {
                    let default = info.to_bv_universe().default().clone();
                    introduce_const(s, &ctx, &mut st, &sort, &default)?;
                }
            }
            ground.extend(sym_break_facts);
            ground.extend(std::mem::take(&mut st.constraints));
            Ok(EprBvProblem::mk(
                sort_info,
                problem.sort_map().clone(),
                pred_info,
                problem.fun_info().clone(),
                LArray::from_vec(ground),
                LArray::from_vec(quantified),
                st.introduced,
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
