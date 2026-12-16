//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/NormSym.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0), in part: the `Sym.simp` normalizer's theorem set derived from
//! the legacy `[grind norm]`/`[grind unfold]` set (`addNormSymTheorem`, `mkNormSymTheorems`).
//! `normSym` is in `simp.rs`; `mkNormSymMethods`/`mkNormSymDSimpMethods` (closure chains) stay
//! Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::Res;
use crate::m;
use crate::name;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::ExprView;
use lean_types::lean::meta::sym::simp::theorems::Theorems;
use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpTheorem, SimpTheoremApi};
use lean_types::monad::MetaM;

name! {
    CLS_NORM_SYM = "grind.norm.sym",
    NAT_NOT_LE_EQ = "Nat.not_le_eq",
    INT_NOT_LE_EQ = "Int.not_le_eq",
}

/// `try x catch ex => h ex` in `MetaM`: interrupts and runtime exceptions are rethrown.
fn try_catch<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
    h: impl FnOnce(&mut MetaM<'_>, lean_types::lean::exception::Exception) -> Res<T>,
) -> Res<T> {
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                h(m, ex)
            }
        }
    }
}

/// `({} : Sym.Simp.Theorems)`.
fn empty_theorems() -> Theorems {
    use lean_containers::PersistentHashMapExt;
    use lean_types::lean::meta::sym::simp::theorems::TheoremsApi;
    let empty = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Obj,
        >::empty()
        .into_obj()
    };
    Theorems::mk(Value::from_obj(empty()), Value::from_obj(empty()))
}

/// `addNormSymTheorem thms thm` (private): the global declaration's `Sym.simp` theorem added, or
/// `thms` with a trace (not a global declaration, or not a `Sym.simp` theorem).
fn add_norm_sym_theorem(m: &mut MetaM<'_>, thms: Theorems, thm: &SimpTheorem) -> Res<Theorems> {
    let ExprView::Const { decl_name, .. } = thm.proof().view() else {
        let key = crate::simp::simp_theorems::exports::origin_key(thm.origin());
        crate::core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
            m!(
                "skipping `",
                crate::data::vocab::message::message_of_name(key),
                "`, not a global declaration"
            )
        })?;
        return Ok(thms);
    };
    let decl_name = decl_name.clone();
    let thms0 = thms.clone();
    try_catch(
        m,
        |m| {
            let t = crate::sym::simp::theorems::mk_theorem_from_decl(m, &decl_name)?;
            Ok(crate::sym::simp::theorems::theorems_insert(thms, t))
        },
        |m, ex| {
            let msg = crate::env::exception::to_message_data(ex.clone());
            crate::core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
                m!(
                    "skipping `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`: ",
                    msg
                )
            })?;
            Ok(thms0)
        },
    )
}

/// `addNormSymTheorem`'s C entry signature.
pub fn entry_add_norm_sym_theorem(
    m: &mut MetaM<'_>,
    thms: Theorems,
    thm: SimpTheorem,
) -> Res<Theorems> {
    add_norm_sym_theorem(m, thms, &thm)
}

/// `mkNormSymTheorems`: `[grind norm ↓]` as `pre` (with `Nat.not_le_eq`/`Int.not_le_eq`), the
/// `[grind norm]` theorems and the equational theorems of the `[grind unfold]` declarations (not
/// reducible ones) as `post`, and the `rfl` ones with the unfolded declarations for `Sym.dsimp`.
pub fn mk_norm_sym_theorems(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheorems> {
    use lean_types::lean::meta::sym::d_simp::rewrite::{Decls, DeclsApi};
    use lean_types::lean::meta::tactic::grind::norm_sym::{NormSymTheorems, NormSymTheoremsApi};
    let simp_thms = crate::grind::simp_util::get_norm_theorems(m)?;
    let v = simp_thms.view();
    let pre_values = crate::meta::discr_tree_util::values(
        lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::cast_ref(v.pre.obj()),
    );
    let post_values = crate::meta::discr_tree_util::values(
        lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::cast_ref(v.post.obj()),
    );
    // `toUnfold.toList`: the persistent set's fold order, reversed (each element consed in front).
    let mut to_unfold: Vec<Name> =
        lean_containers::phash_map::raw::foldl(v.to_unfold, Vec::new(), |mut acc, k, _| {
            acc.push(Name::cast_ref(k).clone());
            acc
        });
    to_unfold.reverse();
    let mut pre = empty_theorems();
    let mut post = empty_theorems();
    for thm in pre_values.iter() {
        pre = add_norm_sym_theorem(m, pre, SimpTheorem::cast_ref(thm))?;
    }
    for decl_name in [NAT_NOT_LE_EQ.get(), INT_NOT_LE_EQ.get()] {
        let t = crate::sym::simp::theorems::mk_theorem_from_decl(m, decl_name)?;
        pre = crate::sym::simp::theorems::theorems_insert(pre, t);
    }
    let mut dsimp = Decls::mk(
        crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
            .get()
            .clone(),
        lean_containers::TreeSetExt::empty(),
    );
    for thm in post_values.iter() {
        let thm = SimpTheorem::cast_ref(thm);
        post = add_norm_sym_theorem(m, post, thm)?;
        if thm.rfl() {
            if let ExprView::Const { decl_name, .. } = thm.proof().view() {
                dsimp = crate::sym::d_simp::rewrite::decls_add(m, dsimp, decl_name)?;
            }
        }
    }
    for decl_name in to_unfold {
        let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut()).clone();
        if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(env, decl_name.clone())
            as u8)
            == 0
        {
            continue;
        }
        let (post0, dsimp0) = (post.clone(), dsimp.clone());
        let r = try_catch(
            m,
            |m| {
                let thms = crate::sym::simp::theorems::mk_theorems_from_decl(m, &decl_name)?;
                let mut post = post0;
                for t in thms.iter() {
                    post = crate::sym::simp::theorems::theorems_insert(post, t.clone());
                }
                let dsimp = crate::sym::d_simp::rewrite::decls_add(m, dsimp0, &decl_name)?;
                Ok(Some((post, dsimp)))
            },
            |m, ex| {
                let msg = crate::env::exception::to_message_data(ex.clone());
                crate::core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
                    m!(
                        "skipping unfold `",
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false
                        ),
                        "`: ",
                        msg
                    )
                })?;
                Ok(None)
            },
        )?;
        if let Some((p, d)) = r {
            post = p;
            dsimp = d;
        }
    }
    Ok(NormSymTheorems::mk(pre, post, dsimp))
}

lean_obj::import! {
    /// `Sym.Simp.Simproc.andThen f g` as a closure (`f >> g`, `>>` right-associative).
    pap fn simproc_and_then(f: Obj, g: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_Simproc_andThen___boxed" / 13;
    /// `Sym.DSimp.DSimproc.andThen f g` as a closure.
    pap fn dsimproc_and_then(f: Obj, g: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_DSimproc_andThen___boxed" / 13;
    /// `thms.rewrite d`.
    pap fn theorems_rewrite(thms: Obj, d: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed" / 13;
    /// `Sym.Simp.evalGround config`.
    pap fn simp_eval_ground(config: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_evalGround___boxed" / 12;
    /// `Sym.DSimp.evalGround config`.
    pap fn dsimp_eval_ground(config: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_evalGround___boxed" / 12;
    pap fn sym_simp_beta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_beta___boxed" / 11;
    pap fn sym_simp_reduce_proj() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_reduceProj___boxed" / 11;
    pap fn sym_simp_reduce_control() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_reduceControl___boxed" / 11;
    pap fn sym_simp_exists_prop_domain() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpExistsPropDomain___boxed" / 11;
    pap fn sym_simp_zeta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_zeta___boxed" / 11;
    pap fn sym_simp_zeta_delta_all() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_zetaDeltaAll___boxed" / 11;
    pap fn sym_simp_nat_rel() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpNatRel___boxed" / 11;
    pap fn sym_discharge_simp_self() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed" / 11;
    pap fn sym_dsimp_beta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_beta___boxed" / 11;
    pap fn sym_dsimp_proj() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimpProj___boxed" / 11;
    pap fn sym_dsimp_match() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimpMatch___boxed" / 11;
    pap fn sym_dsimp_zeta() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_zeta___boxed" / 11;
    pap fn sym_dsimp_zeta_delta_all() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_zetaDeltaAll___boxed" / 11;
    pap fn erase_m_data() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_eraseMData___boxed" / 11;
    pap fn pre_match_cond() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_preMatchCond___boxed" / 11;
    pap fn simp_match_discrs_only() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly___boxed" / 11;
    pap fn push_not() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_pushNot___boxed" / 11;
    pap fn simp_eq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpEq___boxed" / 11;
    pap fn simp_or() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpOr___boxed" / 11;
    pap fn simp_d_ite() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpDIte___boxed" / 11;
    pap fn reduce_ctor_eq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_reduceCtorEq___boxed" / 11;
    pap fn simp_forall() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpForall___boxed" / 11;
    pap fn simp_exists() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSym_simpExists___boxed" / 11;
}

/// `Sym.Simp.simpArith d lhsOnly distrib`.
fn simp_arith(d: Obj, lhs_only: Obj, distrib: Obj) -> lean_obj::closure::Closure {
    slean_version::if_else_ge_4_36!({
        {
            lean_obj::import! {
                pap fn p(d: Obj, lhs_only: Obj, distrib: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simpArith___boxed" / 14;
            }
            p(d, lhs_only, distrib)
        }
    } else {
        lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
            vec![d, lhs_only, distrib],
            1,
            |m, caps, mut args| {
                let e = Expr::from_obj(args.pop().expect("expr"));
                crate::sym::simp::arith::simp_arith(
                    m,
                    caps[0].clone(),
                    caps[1].unbox().unwrap_or(0) != 0,
                    caps[2].unbox().unwrap_or(0) != 0,
                    e,
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            },
        )
    })
}

/// `decls.toDSimproc`.
fn decls_to_dsimproc(decls: Obj) -> lean_obj::closure::Closure {
    slean_version::if_else_ge_4_36!({
        {
            lean_obj::import! {
                pap fn p(decls: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_Decls_toDSimproc___boxed" / 12;
            }
            p(decls)
        }
    } else {
        lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::DSimpFamily>(
            vec![decls],
            1,
            |m, caps, mut args| {
                let e = Expr::from_obj(args.pop().expect("expr"));
                let d = lean_types::lean::meta::sym::d_simp::rewrite::Decls::cast_ref(&caps[0]);
                crate::sym::d_simp::rewrite::decls_to_dsimproc(m, d, e)
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
            },
        )
    })
}

/// `f₁ >> f₂ >> … >> fₙ` over `andThen` (`>>` is right-associative: `f₁ >> (f₂ >> …)`).
fn chain(and_then: fn(Obj, Obj) -> lean_obj::closure::Closure, fs: Vec<Obj>) -> Obj {
    let mut it = fs.into_iter().rev();
    let last = it.next().expect("a non-empty chain");
    it.fold(last, |acc, f| and_then(f, acc).into_obj())
}

/// `mkNormSymMethods config thms`: the `Sym.simp` methods approximating the legacy `grind`
/// normalizer: `pre` erases metadata, simplifies match conditions and discriminants, reduces
/// (beta, projections, control flow, `∃` over propositions, `zeta`/`zetaDelta` per the
/// configuration), pushes negations, normalizes arithmetic on the left-hand side and rewrites
/// with the `↓` theorems; `post` rewrites with the other theorems, evaluates ground terms (bit-vector
/// literals kept as `OfNat.ofNat`) and applies the `grind` simprocs.
pub fn mk_norm_sym_methods(
    config: &lean_types::init::grind::config::Config,
    thms: lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheorems,
) -> lean_types::lean::meta::sym::simp::simp_m::Methods {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi as _};
    use lean_types::lean::meta::sym::simp::simp_m::{Methods, MethodsApi as _};
    use lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheoremsApi as _;
    let d = sym_discharge_simp_self().into_obj();
    let mut pre = chain(
        simproc_and_then,
        vec![
            erase_m_data().into_obj(),
            pre_match_cond().into_obj(),
            simp_match_discrs_only().into_obj(),
            sym_simp_beta().into_obj(),
            sym_simp_reduce_proj().into_obj(),
            sym_simp_reduce_control().into_obj(),
            sym_simp_exists_prop_domain().into_obj(),
        ],
    );
    if config.zeta() {
        pre = simproc_and_then(pre, sym_simp_zeta().into_obj()).into_obj();
    }
    if config.zeta_delta() {
        pre = simproc_and_then(pre, sym_simp_zeta_delta_all().into_obj()).into_obj();
    }
    let rest = chain(
        simproc_and_then,
        vec![
            push_not().into_obj(),
            simp_arith(
                d.clone(),
                Obj::boxed(1),
                Obj::boxed(config.distrib() as usize),
            )
            .into_obj(),
            theorems_rewrite(thms.pre().clone().into_obj(), d.clone()).into_obj(),
        ],
    );
    let pre = simproc_and_then(pre, rest).into_obj();
    let ground = EvalStepConfig::mk(lean_obj::Nat::from_u64(255), false);
    let post = chain(
        simproc_and_then,
        vec![
            theorems_rewrite(thms.post().clone().into_obj(), d).into_obj(),
            simp_eval_ground(ground.into_obj()).into_obj(),
            sym_simp_nat_rel().into_obj(),
            simp_eq().into_obj(),
            simp_or().into_obj(),
            simp_d_ite().into_obj(),
            reduce_ctor_eq().into_obj(),
            simp_forall().into_obj(),
            simp_exists().into_obj(),
        ],
    );
    Methods::mk(pre, post)
}

/// `mkNormSymDSimpMethods config thms`: the `Sym.dsimp` methods approximating the legacy `grind`
/// `dsimp` step: `pre` reduces beta, projections and matches (`zeta`/`zetaDelta` per the
/// configuration); `post` rewrites with the `rfl` theorems and unfolds, then evaluates ground terms.
pub fn mk_norm_sym_d_simp_methods(
    config: &lean_types::init::grind::config::Config,
    thms: lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheorems,
) -> lean_types::lean::meta::sym::d_simp::d_simp_m::Methods {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Methods, MethodsApi as _};
    use lean_types::lean::meta::tactic::grind::norm_sym::NormSymTheoremsApi as _;
    let mut pre = chain(
        dsimproc_and_then,
        vec![
            sym_dsimp_beta().into_obj(),
            sym_dsimp_proj().into_obj(),
            sym_dsimp_match().into_obj(),
        ],
    );
    if config.zeta() {
        pre = dsimproc_and_then(pre, sym_dsimp_zeta().into_obj()).into_obj();
    }
    if config.zeta_delta() {
        pre = dsimproc_and_then(pre, sym_dsimp_zeta_delta_all().into_obj()).into_obj();
    }
    // `Sym.DSimp.evalGround` with its default configuration (`maxExponent := 255`, the structure's
    // single field kept by the representation).
    let post = dsimproc_and_then(
        decls_to_dsimproc(thms.dsimp().clone().into_obj()).into_obj(),
        dsimp_eval_ground(lean_obj::Nat::from_u64(255).into_obj()).into_obj(),
    )
    .into_obj();
    Methods::mk(pre, post)
}
