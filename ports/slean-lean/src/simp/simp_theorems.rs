//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/SimpTheorems.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: theorem origins, `rfl` theorems, building
//! simp theorems from constants and proofs (`preprocess`, `mkSimpTheoremKeys`, `isPerm`), the
//! `SimpTheorems` sets, their module summaries and `mkSimpExt`. `getSimpExtension?` and
//! `Simp.unfoldEvenWithEqns` stay compiled.

use lean_obj::{HashEq, LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::ConfigWithKey;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};
use slean_rt::containers::{PersistentHashMapExt as _, PersistentHashSetExt as _};

use lean_types::lean::meta::discr_tree::types::DiscrTree;

use crate::core::rt::message::{indent_expr, of_expr, of_name, of_syntax, of_text};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginView, SimpEntry, SimpEntryView, SimpLemmaNames, SimpTheorem, SimpTheoremApi,
    SimpTheorems,
};

type R<T> = MetaResult<T>;
type CoreResult<T> = crate::core::rt::core_m::CoreResult<T>;

crate::static_name! {
    N_EQ = "Eq";
    N_EQ_REFL = "Eq.refl";
    N_RFL = "rfl";
    N_EQ_SYMM = "Eq.symm";
    N_IFF = "Iff";
    N_AND = "And";
    N_FALSE = "False";
    N_TRUE = "True";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_BOOL_OF_NOT_EQ_TRUE = "Bool.of_not_eq_true";
    N_BOOL_OF_NOT_EQ_FALSE = "Bool.of_not_eq_false";
    N_SIMP_KIND = "_simp";
}

// ---------------------------------------------------------------------------------------------
// Origin

/// `Origin.key`.
pub fn origin_key(o: &Origin) -> Name {
    match o.view() {
        OriginView::Decl { decl_name, .. } => decl_name.clone(),
        OriginView::Fvar { fvar_id } => fvar_id.name().clone(),
        OriginView::Stx { id, .. } => id.clone(),
        OriginView::Other { name } => name.clone(),
    }
}

/// `Origin.converse`.
pub fn origin_converse(o: &Origin) -> Option<Origin> {
    match o.view() {
        OriginView::Decl {
            decl_name,
            post,
            inv,
        } => Some(Origin::decl(decl_name.clone(), post, !inv)),
        _ => None,
    }
}

fn name_hash(n: &Name) -> u64 {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_hash(n.obj())
}

fn name_eq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.obj(), b.obj())
}

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

/// `instance : BEq Origin`.
pub fn origin_beq(a: &Origin, b: &Origin) -> bool {
    match (a.view(), b.view()) {
        (
            OriginView::Decl {
                decl_name: n1,
                inv: i1,
                ..
            },
            OriginView::Decl {
                decl_name: n2,
                inv: i2,
                ..
            },
        ) => name_eq(n1, n2) && i1 == i2,
        (OriginView::Decl { .. }, _) | (_, OriginView::Decl { .. }) => false,
        _ => name_eq(&origin_key(a), &origin_key(b)),
    }
}

/// `instance : Hashable Origin`.
pub fn origin_hash(a: &Origin) -> u64 {
    match a.view() {
        OriginView::Decl {
            decl_name,
            inv: true,
            ..
        } => mix_hash(name_hash(decl_name), 11),
        OriginView::Decl {
            decl_name,
            inv: false,
            ..
        } => mix_hash(name_hash(decl_name), 13),
        _ => name_hash(&origin_key(a)),
    }
}

/// `Origin.lt`.
pub fn origin_lt(a: &Origin, b: &Origin) -> bool {
    match (a.view(), b.view()) {
        (
            OriginView::Decl {
                decl_name: n1,
                inv: i1,
                ..
            },
            OriginView::Decl {
                decl_name: n2,
                inv: i2,
                ..
            },
        ) => crate::data::data::name::lt(n1, n2) || (name_eq(n1, n2) && !i1 && i2),
        (OriginView::Decl { .. }, _) => false,
        (_, OriginView::Decl { .. }) => true,
        _ => crate::data::data::name::lt(&origin_key(a), &origin_key(b)),
    }
}

// ---------------------------------------------------------------------------------------------
// rfl theorems

fn option_bool(
    opts: &Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    {
        use lean_types::BoxedApi as _;
        crate::data::data::options::get_bool(opts, opt.name(), opt.def_value().get())
    }
}

/// `isRflProofCore includeBackward type proof`.
fn is_rfl_proof_core(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    include_backward: bool,
    ty: &Expr,
    proof: &Expr,
) -> CoreResult<bool> {
    let (mut ty, mut proof) = (ty.clone(), proof.clone());
    loop {
        if let ExprView::ForallE { body, .. } = ty.view() {
            let body = body.clone();
            let ExprView::Lam { body: pbody, .. } = proof.view() else {
                return Ok(false);
            };
            let pbody = pbody.clone();
            ty = body;
            proof = pbody;
            continue;
        }
        if !crate::data::vocab::expr::is_app_of_arity(&ty, N_EQ.get(), Nat::small(3)) {
            return Ok(false);
        }
        if crate::data::vocab::expr::is_app_of_arity(&proof, N_EQ_REFL.get(), Nat::small(2))
            || crate::data::vocab::expr::is_app_of_arity(&proof, N_RFL.get(), Nat::small(2))
        {
            return Ok(true);
        }
        if crate::data::vocab::expr::is_app_of_arity(&proof, N_EQ_SYMM.get(), Nat::small(4)) {
            proof = crate::data::vocab::expr::app_arg_bang(&proof);
            continue;
        }
        let f = proof.get_app_fn();
        if let ExprView::Const { decl_name, .. } = f.view() {
            return is_rfl_theorem_core(m, include_backward, decl_name);
        }
        return Ok(false);
    }
}

/// `isRflTheoremCore includeBackward declName`.
fn is_rfl_theorem_core(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    include_backward: bool,
    decl_name: &Name,
) -> CoreResult<bool> {
    use crate::core::rt::core_m::CoreOps as _;
    if option_bool(
        m.options(),
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get(),
    ) {
        let env = m.env().clone();
        return Ok(crate::env::attributes::has_tag(
            crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get(),
            env.clone(),
            decl_name.clone(),
        ) || (include_backward
            && crate::env::attributes::has_tag(
                crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR.get(),
                env,
                decl_name.clone(),
            )));
    }
    // `let { kind := .thm, constInfo, .. } ← getAsyncConstInfo declName | return false`.
    use lean_types::lean::declaration::{ConstantInfoView, TheoremValApi as _};
    use lean_types::lean::environment::{AsyncConstantInfoApi as _, ConstantKind};
    let ci = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    if ci.kind() != ConstantKind::Thm {
        return Ok(false);
    }
    // `let .thmInfo info ← traceBlock "isRflTheorem theorem body" constInfo | return false`.
    let info = crate::env::core_m_ops::trace_block(
        m,
        lean_obj::LString::new("isRflTheorem theorem body"),
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(ci.const_info().clone())),
    )?;
    let info = lean_types::lean::declaration::ConstantInfo::from_obj(info);
    let (ty, value) = match info.view() {
        ConstantInfoView::ThmInfo { val } => {
            use lean_types::lean::declaration::ConstantValApi as _;
            (val.to_constant_val().r#type().clone(), val.value().clone())
        }
        _ => return Ok(false),
    };
    is_rfl_proof_core(m, include_backward, &ty, &value)
}

/// `withoutExporting x` (`withExporting (isExporting := false)`): skips the environment updates
/// when they would be no-ops.
fn without_exporting_core<T>(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    k: impl FnOnce(&mut crate::core::rt::core_m::CoreM<'_>) -> CoreResult<T>,
) -> CoreResult<T> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || !old {
        return k(m);
    }
    m.modify_env(|env| crate::env::environment::set_exporting(env, false));
    let r = k(m);
    m.modify_env(|env| crate::env::environment::set_exporting(env, old));
    r
}

fn without_exporting<T>(m: &mut MetaM<'_>, k: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || !old {
        return k(m);
    }
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = k(m);
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `isRflTheorem declName`.
pub fn is_rfl_theorem(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    decl_name: &Name,
) -> CoreResult<bool> {
    without_exporting_core(m, |m| is_rfl_theorem_core(m, false, decl_name))
}

/// `isBackwardRflTheorem declName`.
pub fn is_backward_rfl_theorem(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    decl_name: &Name,
) -> CoreResult<bool> {
    without_exporting_core(m, |m| is_rfl_theorem_core(m, true, decl_name))
}

fn is_rfl_proof_with(m: &mut MetaM<'_>, include_backward: bool, proof: &Expr) -> R<bool> {
    without_exporting(m, |m| {
        if let ExprView::Const { decl_name, .. } = proof.view() {
            let n = decl_name.clone();
            return is_rfl_theorem_core(m.inner_mut(), include_backward, &n);
        }
        let ty = m.infer_type(proof.clone())?;
        is_rfl_proof_core(m.inner_mut(), include_backward, &ty, proof)
    })
}

/// `isRflProof proof`.
pub fn is_rfl_proof(m: &mut MetaM<'_>, proof: &Expr) -> R<bool> {
    is_rfl_proof_with(m, false, proof)
}

/// `isBackwardRflProof proof`.
pub fn is_backward_rfl_proof(m: &mut MetaM<'_>, proof: &Expr) -> R<bool> {
    is_rfl_proof_with(m, true, proof)
}

// ---------------------------------------------------------------------------------------------
// Building simp theorems

/// `withConfigWithKey c x` in `MetaM`.
pub fn with_config_with_key<T>(
    m: &mut MetaM<'_>,
    c: ConfigWithKey,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_keyed_config(c);
    m.with_ctx(&ctx, k)
}

/// `withSimpGlobalConfig x`.
pub fn with_simp_global_config<T>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    with_config_with_key(m, simp_global_config(), k)
}

fn instantiate1(e: &Expr, x: &Expr) -> Expr {
    slean_leanobj::instantiate::instantiate1(e, x)
}

/// `isPerm s t`.
fn is_perm(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> R<bool> {
    match (s.view(), t.view()) {
        (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
            let (f1, a1, f2, a2) = (f1.clone(), a1.clone(), f2.clone(), a2.clone());
            Ok(is_perm(m, &f1, &f2)? && is_perm(m, &a1, &a2)?)
        }
        (ExprView::Mdata { expr, .. }, _) => {
            let s = expr.clone();
            is_perm(m, &s, t)
        }
        (_, ExprView::Mdata { expr, .. }) => {
            let t2 = expr.clone();
            is_perm(m, s, &t2)
        }
        (ExprView::Mvar { .. }, ExprView::Mvar { .. }) => m.is_def_eq(s.clone(), t.clone()),
        (
            ExprView::ForallE {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        )
        | (
            ExprView::Lam {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => {
            let (n1, d1, b1, d2, b2) = (n1.clone(), d1.clone(), b1.clone(), d2.clone(), b2.clone());
            if !is_perm(m, &d1, &d2)? {
                return Ok(false);
            }
            m.with_local_decl(n1, BinderInfo::Default, d1, |m, x| {
                is_perm(m, &instantiate1(&b1, &x), &instantiate1(&b2, &x))
            })
        }
        (
            ExprView::LetE {
                decl_name: n1,
                r#type: t1,
                value: v1,
                body: b1,
                ..
            },
            ExprView::LetE {
                r#type: t2,
                value: v2,
                body: b2,
                ..
            },
        ) => {
            let (n1, t1, v1, b1, t2, v2, b2) = (
                n1.clone(),
                t1.clone(),
                v1.clone(),
                b1.clone(),
                t2.clone(),
                v2.clone(),
                b2.clone(),
            );
            if !is_perm(m, &t1, &t2)? || !is_perm(m, &v1, &v2)? {
                return Ok(false);
            }
            m.with_let_decl(n1, t1, v1, false, 0, |m, x| {
                is_perm(m, &instantiate1(&b1, &x), &instantiate1(&b2, &x))
            })
        }
        (
            ExprView::Proj {
                idx: i1,
                r#struct: b1,
                ..
            },
            ExprView::Proj {
                idx: i2,
                r#struct: b2,
                ..
            },
        ) => {
            if i1 != i2 {
                return Ok(false);
            }
            let (b1, b2) = (b1.clone(), b2.clone());
            is_perm(m, &b1, &b2)
        }
        _ => Ok(slean_leanobj::expr_eq::expr_eqv(s, t)),
    }
}

fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    crate::data::util::recognizers::eq_q(e).get().map(|p| {
        (
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().clone(),
        )
    })
}

fn throw_error<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `checkBadRewrite lhs rhs`.
fn check_bad_rewrite(m: &mut MetaM<'_>, lhs: &Expr, rhs: &Expr) -> R<()> {
    let lhs = with_simp_global_config(m, |m| {
        crate::meta::discr_tree::main::reduce_dt(m, lhs.clone(), true)
    })?;
    if slean_leanobj::expr_eq::expr_eqv(&lhs, rhs) && matches!(lhs.view(), ExprView::Fvar { .. }) {
        let eq = crate::meta::app_builder::mk_eq(m, lhs.clone(), rhs.clone())?;
        return throw_error(
            m,
            m!(
                "Invalid simp theorem: Equation is equivalent to",
                indent_expr(&eq)
            ),
        );
    }
    Ok(())
}

/// `shouldPreprocess type`.
fn should_preprocess(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
    m.forall_telescope_reducing(ty, false, false, |m, _, result| {
        if let Some((_, lhs, rhs)) = eq_q(&result) {
            check_bad_rewrite(m, &lhs, &rhs)?;
            Ok(false)
        } else {
            Ok(true)
        }
    })
}

fn inline_expr(e: &Expr) -> MessageData {
    crate::data::vocab::message_inline::inline_expr(e.clone(), Nat::small(80))
}

fn mk_const(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::imports::mk_lambda_fvars(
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

fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

/// `preprocess e type inv isGlobal`.
fn preprocess(
    m: &mut MetaM<'_>,
    e: Expr,
    ty: Expr,
    inv: bool,
    is_global: bool,
) -> R<Vec<(Expr, Expr)>> {
    without_exporting(m, |m| preprocess_go(m, e, ty, inv, is_global))
}

fn preprocess_go(
    m: &mut MetaM<'_>,
    e: Expr,
    ty: Expr,
    inv: bool,
    is_global: bool,
) -> R<Vec<(Expr, Expr)>> {
    use crate::meta::app_builder as ab;
    let ty = m.whnf(ty)?;
    if ty.is_forall() {
        return m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let e = xs.iter().fold(e, |f, x| Expr::app(f, x.clone()));
            let ps = preprocess_go(m, e, ty, inv, is_global)?;
            let mut out = Vec::with_capacity(ps.len());
            for (e, ty) in ps {
                let e = mk_lambda_fvars(m, xs, e)?;
                let ty = mk_forall_fvars(m, xs, ty)?;
                out.push((e, ty));
            }
            Ok(out)
        });
    }
    if let Some((_, lhs, rhs)) = eq_q(&ty) {
        if is_global {
            check_bad_rewrite(m, &lhs, &rhs)?;
        }
        if inv {
            let ty = ab::mk_eq(m, rhs, lhs)?;
            let e = ab::mk_eq_symm(m, e)?;
            return Ok(vec![(e, ty)]);
        }
        return Ok(vec![(e, ty)]);
    }
    if let Some(p) = crate::data::util::recognizers::iff_q(&ty).get() {
        let (lhs, rhs) = (p.fst().clone(), p.snd().clone());
        if is_global {
            check_bad_rewrite(m, &lhs, &rhs)?;
        }
        if inv {
            let ty = ab::mk_eq(m, rhs, lhs)?;
            let pe = ab::mk_prop_ext(m, e)?;
            let e = ab::mk_eq_symm(m, pe)?;
            return Ok(vec![(e, ty)]);
        }
        let ty = ab::mk_eq(m, lhs, rhs)?;
        let e = ab::mk_prop_ext(m, e)?;
        return Ok(vec![(e, ty)]);
    }
    if let Some(p) = crate::data::util::recognizers::ne_q(&ty).get() {
        let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
        if inv {
            let eq = ab::mk_eq(m, lhs.clone(), rhs.clone())?;
            let note = crate::data::vocab::message::message_note(m!(
                "This simp theorem will rewrite",
                inline_expr(&eq),
                "to `",
                crate::data::vocab::message_format::of_const_name_port(
                    N_FALSE.get().clone(),
                    false
                ),
                "`, which should not be applied in the reverse direction"
            ));
            return throw_error(
                m,
                m!(
                    "Invalid `←` modifier: Cannot be applied to simp theorems of the form `a ≠ b`",
                    note
                ),
            );
        }
        if crate::data::vocab::expr::is_const_of(&rhs, N_BOOL_TRUE.get()) {
            let h = ab::mk_app_m(m, N_BOOL_OF_NOT_EQ_TRUE.get(), &[e])?;
            let t = ab::mk_eq(m, lhs, mk_const(N_BOOL_FALSE.get()))?;
            return Ok(vec![(h, t)]);
        } else if crate::data::vocab::expr::is_const_of(&rhs, N_BOOL_FALSE.get()) {
            let h = ab::mk_app_m(m, N_BOOL_OF_NOT_EQ_FALSE.get(), &[e])?;
            let t = ab::mk_eq(m, lhs, mk_const(N_BOOL_TRUE.get()))?;
            return Ok(vec![(h, t)]);
        }
        let eq = ab::mk_eq(m, lhs, rhs)?;
        let ty = ab::mk_eq(m, eq, mk_const(N_FALSE.get()))?;
        let e = ab::mk_eq_false(m, e)?;
        return Ok(vec![(e, ty)]);
    }
    if let Some(p) = crate::data::util::recognizers::not_q(&ty).get().cloned() {
        if inv {
            let note = crate::data::vocab::message::message_note(m!(
                "This simp theorem will rewrite",
                inline_expr(&p),
                "to `",
                crate::data::vocab::message_format::of_const_name_port(
                    N_FALSE.get().clone(),
                    false
                ),
                "`, which should not be applied in the reverse direction"
            ));
            return throw_error(
                m,
                m!(
                    "Invalid `←` modifier: Cannot be applied to simp theorems of the form `¬ P`",
                    note
                ),
            );
        }
        if let Some((_, lhs, rhs)) = eq_q(&p) {
            if crate::data::vocab::expr::is_const_of(&rhs, N_BOOL_TRUE.get()) {
                let h = ab::mk_app_m(m, N_BOOL_OF_NOT_EQ_TRUE.get(), &[e])?;
                let t = ab::mk_eq(m, lhs, mk_const(N_BOOL_FALSE.get()))?;
                return Ok(vec![(h, t)]);
            } else if crate::data::vocab::expr::is_const_of(&rhs, N_BOOL_FALSE.get()) {
                let h = ab::mk_app_m(m, N_BOOL_OF_NOT_EQ_FALSE.get(), &[e])?;
                let t = ab::mk_eq(m, lhs, mk_const(N_BOOL_TRUE.get()))?;
                return Ok(vec![(h, t)]);
            }
        }
        let ty = ab::mk_eq(m, p, mk_const(N_FALSE.get()))?;
        let e = without_exporting(m, |m| ab::mk_eq_false(m, e))?;
        return Ok(vec![(e, ty)]);
    }
    if let Some(p) = crate::data::util::recognizers::and_q(&ty).get() {
        let (t1, t2) = (p.fst().clone(), p.snd().clone());
        let e1 = crate::data::vocab::expr::mk_proj(N_AND.get().clone(), Nat::small(0), e.clone());
        let e2 = crate::data::vocab::expr::mk_proj(N_AND.get().clone(), Nat::small(1), e);
        let mut r = preprocess_go(m, e1, t1, inv, is_global)?;
        r.extend(preprocess_go(m, e2, t2, inv, is_global)?);
        return Ok(r);
    }
    if inv {
        let note = crate::data::vocab::message::message_note(m!(
            "This simp theorem will rewrite",
            inline_expr(&ty),
            "to `True`, which should not be applied in the reverse direction"
        ));
        return throw_error(
            m,
            m!(
                "Invalid `←` modifier: Cannot be applied to a rule that rewrites to `True`",
                note
            ),
        );
    }
    let ty2 = ab::mk_eq(m, ty, mk_const(N_TRUE.get()))?;
    let e = without_exporting(m, |m| ab::mk_eq_true(m, e))?;
    Ok(vec![(e, ty2)])
}

/// `checkTypeIsProp type`.
fn check_type_is_prop(m: &mut MetaM<'_>, ty: &Expr) -> R<()> {
    if !crate::meta::infer_type::is_prop(m, ty)? {
        return throw_error(
            m,
            m!(
                "Invalid simp theorem: Expected a proposition, but found",
                indent_expr(ty)
            ),
        );
    }
    Ok(())
}

fn log_warning(m: &mut MetaM<'_>, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_warning(m, msg).map(drop)
}

fn is_key_star(k: &Key) -> bool {
    matches!(k.view(), KeyView::Star)
}

fn is_key_other(k: &Key) -> bool {
    matches!(k.view(), KeyView::Other)
}

/// `mkSimpTheoremKeys type noIndexAtArgs checkLhs`.
fn mk_simp_theorem_keys(
    m: &mut MetaM<'_>,
    ty: Expr,
    no_index_at_args: bool,
    check_lhs: bool,
) -> R<(LArray<Key>, bool)> {
    m.with_new_mctx_depth(false, |m| {
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(m, ty, lean_types::Option::none(), lean_types::lean::metavar_context::MetavarKind::from_repr(0))?;
        let ty = r.snd().snd().clone();
        let ty = m.whnf_r(ty)?;
        let Some((_, lhs, rhs)) = eq_q(&ty) else {
            return throw_error(m, m!("Unexpected kind of simp theorem", indent_expr(&ty)));
        };
        let keys = crate::meta::discr_tree::main::mk_path(m, lhs.clone(), no_index_at_args)?;
        if check_lhs {
            use crate::core::rt::core_m::CoreOps as _;
            let opts = m.inner().options().clone();
            if option_bool(&opts, crate::lean_globals::lean::meta::tactic::simp::simp_theorems::VAR_HEAD.get())
                && keys.get(0).is_some_and(is_key_star)
            {
                log_warning(m, m!("Left-hand side of simp theorem has a variable as head symbol. This means the theorem will be tried on every simp step, which can be expensive. This may be acceptable for `local` or `scoped` simp lemmas.\nUse `set_option warning.simp.varHead false` to disable this warning."))?;
            }
            if option_bool(&opts, crate::lean_globals::lean::meta::tactic::simp::simp_theorems::OTHER_HEAD.get())
                && keys.get(0).is_some_and(is_key_other)
            {
                log_warning(m, m!("Left-hand side of simp theorem is headed by a `.other` key in the discrimination tree (e.g. because it is a lambda expression). This theorem will be tried against all expressions that also have a `.other` key as head, which can cause slowdowns. This may be acceptable for `local` or `scoped` simp lemmas.\nUse `set_option warning.simp.otherHead false` to disable this warning."))?;
            }
        }
        let perm = is_perm(m, &lhs, &rhs)?;
        Ok((keys, perm))
    })
}

/// `mkSimpTheoremCore`'s `simp.rfl.checkTransparency` pass (SimpTheorems.lean): under the
/// statement's binders (`forallTelescopeReducing`), an `Eq _ lhs rhs` or `Iff lhs rhs` whose sides
/// are not defeq at `.implicit` transparency with projections unfolding (`.yesWithDelta`) gets a
/// warning, and any other statement gets the unexpected-type warning (`match_expr`, annotations
/// cleaned up).
fn check_rfl_transparency(m: &mut MetaM<'_>, origin: &Origin, ty: Expr) -> R<()> {
    use crate::core::rt::message::indent_expr;
    use lean_types::lean::meta::basic::ConfigApi as _;
    let key = origin_key(origin);
    m.forall_telescope_reducing(ty, true, true, |m, _, ty| {
        let ty = crate::data::vocab::expr2::cleanup_annotations(ty);
        let sides = if crate::data::vocab::expr::is_app_of_arity(&ty, N_EQ.get(), Nat::small(3)) {
            let args = ty.get_app_args();
            Some((args[1].clone(), args[2].clone()))
        } else if crate::data::vocab::expr::is_app_of_arity(&ty, N_IFF.get(), Nat::small(2)) {
            let args = ty.get_app_args();
            Some((args[0].clone(), args[1].clone()))
        } else {
            None
        };
        let Some((lhs, rhs)) = sides else {
            let msg = m!(
                "'",
                key.clone(),
                "' is a 'rfl' simp theorem, unexpected resulting type",
                indent_expr(&ty)
            );
            return crate::core::rt::log::log_warning(m, msg);
        };
        let cfg = m
            .config_ref()
            .clone()
            .with_proj(lean_types::lean::meta::basic::ProjReductionKind::YesWithDelta)
            .with_transparency(lean_types::init::meta_types::TransparencyMode::Implicit);
        let (l, r) = (lhs.clone(), rhs.clone());
        let ok = crate::meta::imports::with_config(m, cfg, move |m| m.is_def_eq(l, r))?;
        if !ok {
            let msg = m!(
                "`",
                key.clone(),
                "` is a `[defeq]` simp theorem, but its left-hand side",
                indent_expr(&lhs),
                "\nis not definitionally equal to the right-hand side",
                indent_expr(&rhs),
                "\nat `.implicit` transparency. Possible solutions:\n1- use `(rfl)` as the proof\n2- mark constants occurring in the lhs and rhs as `[implicit_reducible]`"
            );
            crate::core::rt::log::log_warning(m, msg)?;
        }
        Ok(())
    })
}

/// `mkSimpTheoremCore origin e levelParams proof post prio noIndexAtArgs checkLhs`.
#[allow(clippy::too_many_arguments)]
fn mk_simp_theorem_core(
    m: &mut MetaM<'_>,
    origin: Origin,
    e: Expr,
    level_params: LArray<Name>,
    proof: Expr,
    post: bool,
    prio: Nat,
    no_index_at_args: bool,
    check_lhs: bool,
) -> R<SimpTheorem> {
    let t = m.infer_type(e)?;
    let ty = m.instantiate_mvars(t);
    let (keys, perm) = mk_simp_theorem_keys(m, ty.clone(), no_index_at_args, check_lhs)?;
    let rfl = is_rfl_proof(m, &proof)?;
    let backward_rfl = if rfl {
        true
    } else {
        is_backward_rfl_proof(m, &proof)?
    };
    let check = {
        use crate::core::rt::core_m::CoreOps as _;
        option_bool(
            m.inner().options(),
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::CHECK_TRANSPARENCY.get(),
        )
    };
    if rfl && check {
        check_rfl_transparency(m, &origin, ty.clone())?;
    }
    Ok(SimpTheorem::mk(
        keys,
        level_params,
        proof,
        prio,
        post,
        perm,
        origin,
        rfl,
        backward_rfl,
    ))
}

/// `getSimpExtension? attrName`: the simp extension registered for the attribute, its
/// extension's declaration recorded as a meta module use.
pub fn get_simp_extension_q(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    attr_name: &Name,
) -> R<Option<lean_obj::Obj>> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    use slean_rt::containers::HashMapExt as _;
    let map: lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj> =
        lean_obj::Value::from_obj(lean_types::externs::init::system::st::r_ref_get_::<
            lean_obj::Obj,
            lean_obj::Obj,
        >(lean_types::init::system::st::Ref::cast_ref(
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_EXTENSION_MAP_REF
                .get(),
        )));
    let Some(ext) = map.get(attr_name).cloned() else {
        return Ok(None);
    };
    // spec 011 FR32: the simp sets of `env`'s imports only
    {
        use crate::core::rt::core_m::CoreOps as _;
        if !crate::env::attributes::attribute_of_env(&m.env(), attr_name) {
            return Ok(None);
        }
    }
    let scoped = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::cast_ref(&ext);
    let name = scoped.ext().name().clone();
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &name, true)?;
    Ok(Some(ext))
}

/// `Lean.Meta.addSimpTheorem ext declName post inv attrKind prio`: the declaration's simp
/// theorems (lhs checked), built exporting unless the attribute is local or the name private,
/// each added to `ext` at `attrKind`.
pub fn meta_add_simp_theorem(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    post: bool,
    inv: bool,
    attr_kind: u8,
    prio: Nat,
) -> R<()> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntryApi as _;
    // `attrKind != .local`: `AttributeKind.local` is constructor 1.
    let exporting = attr_kind != 1 && !crate::core::private_name::is_private_name(decl_name);
    let thms = crate::meta::imports::with_exporting(m, exporting, |m| {
        mk_simp_theorem_from_const(m, decl_name, post, inv, prio, true)
    })?;
    for thm in thms {
        crate::simp::attr::ext_add(
            m,
            ext,
            lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry::thm(thm),
            attr_kind,
        );
    }
    Ok(())
}

/// `mkSimpTheoremFromConst declName post inv prio checkLhs`.
pub fn mk_simp_theorem_from_const(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    post: bool,
    inv: bool,
    prio: Nat,
    check_lhs: bool,
) -> R<Vec<SimpTheorem>> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let cinfo = crate::meta::imports::get_const_val(m, decl_name.clone())?;
    let lps: Vec<Name> = cinfo.level_params().iter().cloned().collect();
    let us = lps.iter().rev().fold(lean_types::List::nil(), |l, n| {
        lean_types::List::cons(lean_types::lean::level::Level::param(n.clone()), l)
    });
    let origin = Origin::decl(decl_name.clone(), post, inv);
    let val = Expr::r#const(decl_name.clone(), us.clone());
    with_simp_global_config(m, |m| {
        let ty = m.infer_type(val.clone())?;
        check_type_is_prop(m, &ty)?;
        // `if inv || (← shouldPreprocess type)`: the nested action runs first, whatever `inv`.
        let preprocess_needed = should_preprocess(m, ty.clone())?;
        if inv || preprocess_needed {
            let mut r = Vec::new();
            for (val, ty) in preprocess(m, val, ty, inv, true)? {
                let defeq = inv && {
                    let env = m.env().clone();
                    crate::env::attributes::has_tag(
                        crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get(),
                        env,
                        decl_name.clone(),
                    )
                };
                let aux = crate::tactic_meta::meta::tactic::aux_lemma::exports::mk_aux_lemma(
                    m,
                    cinfo.level_params().clone(),
                    ty,
                    val,
                    lean_types::Option::some(N_SIMP_KIND.get().clone()),
                    true,
                    true,
                    true,
                    defeq,
                )?;
                let thm = mk_simp_theorem_core(
                    m,
                    origin.clone(),
                    Expr::r#const(aux.clone(), us.clone()),
                    LArray::new(),
                    mk_const(&aux),
                    post,
                    prio.clone(),
                    false,
                    check_lhs,
                )?;
                r.push(thm);
            }
            Ok(r)
        } else {
            let thm = without_exporting(m, |m| {
                mk_simp_theorem_core(
                    m,
                    origin.clone(),
                    Expr::r#const(decl_name.clone(), us.clone()),
                    LArray::new(),
                    mk_const(decl_name),
                    post,
                    prio.clone(),
                    false,
                    check_lhs,
                )
            })?;
            Ok(vec![thm])
        }
    })
}

/// `isSimpTheoremGuardedBy p type` (private): whether `simp` rewrites with the simp theorem `type`
/// only on terms that contain a constant satisfying `p`.
fn is_simp_theorem_guarded_by(m: &mut MetaM<'_>, p: &dyn Fn(&Name) -> bool, ty: Expr) -> R<bool> {
    m.with_new_mctx_depth(false, |m| {
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m,
            ty,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let ty = r.snd().snd().clone();
        let whnf = m.whnf_r(ty.clone())?;
        let Some((_, lhs, _)) = eq_q(&whnf) else {
            return throw_error(m, m!("Unexpected kind of simp theorem", indent_expr(&ty)));
        };
        let keys = crate::meta::discr_tree::main::mk_path(m, lhs.clone(), false)?;
        if keys.iter().any(|k| match k.view() {
            KeyView::Const { a0: n, .. } | KeyView::Proj { a0: n, .. } => p(n),
            _ => false,
        }) {
            return Ok(true);
        }
        // Keys omit instances and implicit arguments, which `simp` matches up to definitional
        // equality. Proofs never constrain matching, and reducible definitions may be unfolded away.
        let mut found = false;
        crate::meta::for_each_expr::for_each_expr_prime(m, &lhs, &mut |m, e| {
            if found || crate::meta::infer_type::is_proof(m, e)? {
                return Ok(false);
            }
            if let ExprView::Const { decl_name, .. } = e.view()
                && p(decl_name)
                && crate::env::reducibility_attrs::get_reducibility_status_core(&m.env(), decl_name)
                    != lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible
            {
                found = true;
            }
            Ok(true)
        })?;
        Ok(found)
    })
}

/// `isSimpTheoremFromConstGuardedBy p declName inv`: whether `simp` rewrites with the simp
/// theorems that `mkSimpTheoremFromConst declName (inv := inv)` creates only on terms that contain
/// a constant satisfying `p`.
pub fn is_simp_theorem_from_const_guarded_by(
    m: &mut MetaM<'_>,
    p: &dyn Fn(&Name) -> bool,
    decl_name: &Name,
    inv: bool,
) -> R<bool> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let cinfo = crate::meta::imports::get_const_val(m, decl_name.clone())?;
    let lps: Vec<Name> = cinfo.level_params().iter().cloned().collect();
    let us = lps.iter().rev().fold(lean_types::List::nil(), |l, n| {
        lean_types::List::cons(lean_types::lean::level::Level::param(n.clone()), l)
    });
    let val = Expr::r#const(decl_name.clone(), us);
    with_simp_global_config(m, |m| {
        without_exporting(m, |m| {
            let ty = m.infer_type(val.clone())?;
            check_type_is_prop(m, &ty)?;
            // `if inv || (← shouldPreprocess type)`: the nested action runs first, whatever `inv`.
            let preprocess_needed = should_preprocess(m, ty.clone())?;
            let types: Vec<Expr> = if inv || preprocess_needed {
                preprocess(m, val, ty, inv, false)?
                    .into_iter()
                    .map(|(_, ty)| ty)
                    .collect()
            } else {
                vec![ty]
            };
            for ty in types {
                let ty = m.instantiate_mvars(ty);
                if !is_simp_theorem_guarded_by(m, p, ty)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    })
}

// ## `SimpModuleSummary`: the global simp entries of a module, preprocessed when it is exported
// so that importing adds them without inserting every theorem.

use lean_types::lean::meta::tactic::simp::simp_theorems::SimpModuleSummary;

/// `BEq SimpTheorem`: `e₁.proof == e₂.proof`.
fn simp_theorem_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
    SimpTheorem::cast_ref(a).proof() == SimpTheorem::cast_ref(b).proof()
}

/// `SimpModuleSummary.ofEntries env es`: the global simp entries the current module exports,
/// preprocessed: the theorems' trees as module roots (`DiscrTree.moduleRootsOf`), the origins of
/// the theorems the module owns (`ImportedDeclKeyedMap.sortOwned`) and of the others, the constants
/// of the theorems added backward, and the other entries in order.
pub fn simp_module_summary_of_entries(
    env: &lean_types::lean::environment::LeanEnvironment,
    es: &LArray<SimpEntry>,
) -> SimpModuleSummary {
    let (mut pre, mut post) = (Vec::new(), Vec::new());
    let (mut owned, mut foreign, mut backward, mut rest) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for e in es.iter() {
        let SimpEntryView::Thm { a0: t } = e.view() else {
            rest.push(e.clone());
            continue;
        };
        let entry = (t.keys().clone(), t.clone().into_obj());
        if t.post() {
            post.push(entry);
        } else {
            pre.push(entry);
        }
        if let OriginView::Decl { decl_name, inv, .. } = t.origin().view() {
            if inv {
                backward.push(decl_name.clone());
            }
            if crate::env::decl_keyed_map::is_owned(env.clone(), decl_name.clone()) {
                owned.push((t.origin().clone(), lean_obj::Obj::boxed(0)));
                continue;
            }
        }
        foreign.push(t.origin().clone());
    }
    let beq = crate::meta::discr_tree::basic::ValueBeq::Rust(simp_theorem_beq);
    let roots =
        |es: &[(LArray<Key>, lean_obj::Obj)]| -> LArray<
            lean_types::Prod<Key, lean_types::lean::meta::discr_tree::types::Trie<SimpTheorem>>,
        > { lean_obj::retype(crate::meta::discr_tree::basic::module_roots_of(&beq, es)) };
    SimpModuleSummary::mk(
        roots(&pre),
        roots(&post),
        crate::env::decl_keyed_map::sort_owned(owned).0,
        LArray::from_vec(foreign),
        LArray::from_vec(backward),
        LArray::from_vec(rest),
    )
}

/// `SimpModuleSummary.addImported d mods`: the global entries of all imported modules, given in
/// module order with their summaries, added to the empty simp set `d` as `addSimpEntry` would.
pub fn simp_module_summary_add_imported(
    d: SimpTheorems,
    mods: &[(
        Option<SimpModuleSummary>,
        LArray<lean_types::lean::scoped_env_extension::Entry<SimpEntry>>,
    )],
    env: &lean_types::lean::environment::LeanEnvironment,
) -> SimpTheorems {
    use lean_types::lean::const_map::ConstMapApi as _;
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    use lean_types::lean::scoped_env_extension::EntryView;
    let idxs: Vec<&SimpModuleSummary> = mods.iter().filter_map(|(s, _)| s.as_ref()).collect();
    let consts = crate::env::environment::to_kernel_env(env.clone())
        .constants()
        .map1()
        .clone();
    let owned: Vec<(LArray<Origin>, LArray<lean_obj::Obj>)> = mods
        .iter()
        .map(|(s, _)| {
            (
                s.as_ref().map(|s| s.owned().clone()).unwrap_or_default(),
                LArray::new(),
            )
        })
        .collect();
    let foreign: Vec<(LArray<Origin>, LArray<lean_obj::Obj>)> = idxs
        .iter()
        .map(|s| (s.foreign().clone(), LArray::new()))
        .collect();
    let imported =
        crate::env::decl_keyed_map::of_modules(consts, &owned, &foreign, &lean_obj::Obj::boxed(0));
    if idxs.iter().any(|s| {
        s.backward().iter().any(|n| {
            crate::env::decl_keyed_map::imported_contains(
                &imported,
                &Origin::decl(n.clone(), true, false),
            )
        })
    }) {
        // Adding a theorem erases its converse (`eraseFwdIfBwd`), so all entries are added in
        // order. This does not happen in core, which has no backward simp theorems, or in Mathlib.
        return mods.iter().fold(d, |d, (_, es)| {
            es.iter().fold(d, |d, e| match e.view() {
                EntryView::Global { a0 } => add_simp_entry(d, a0),
                _ => d,
            })
        });
    }
    let beq = crate::meta::discr_tree::basic::ValueBeq::Rust(simp_theorem_beq);
    let tree = |roots: Vec<
        LArray<
            lean_types::Prod<Key, lean_types::lean::meta::discr_tree::types::Trie<lean_obj::Obj>>,
        >,
    >|
     -> DiscrTree<SimpTheorem> {
        lean_obj::retype(crate::meta::discr_tree::basic::of_module_roots(
            &beq, &roots,
        ))
    };
    let pre = tree(
        idxs.iter()
            .map(|s| lean_obj::retype(s.pre().clone()))
            .collect(),
    );
    let post = tree(
        idxs.iter()
            .map(|s| lean_obj::retype(s.post().clone()))
            .collect(),
    );
    let lemma_names = SimpLemmaNames::mk(lean_types::lean::decl_keyed_map::DeclKeyedMap::mk(
        imported,
        crate::data::data::persistent_hash_map::mk_empty_entries().into_obj(),
        crate::data::data::persistent_hash_map::mk_empty_entries().into_obj(),
    ));
    let d = d
        .with_pre(pre)
        .with_post(post)
        .with_lemma_names(lemma_names);
    idxs.iter()
        .fold(d, |d, s| s.rest().iter().fold(d, add_simp_entry))
}

/// `SimpTheorem.getValue simpThm`.
pub fn get_value(m: &mut MetaM<'_>, thm: &SimpTheorem) -> R<Expr> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let proof = thm.proof();
    if let ExprView::Const { decl_name, .. } = proof.view() {
        if thm.level_params().is_empty() {
            let info = crate::meta::imports::get_const_val(m, decl_name.clone())?;
            let n = info.level_params().len();
            if n == 0 {
                return Ok(proof.clone());
            }
            let mut us = Vec::with_capacity(n);
            for _ in 0..n {
                us.push(m.mk_fresh_level_mvar()?);
            }
            let us = us
                .into_iter()
                .rev()
                .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
            return Ok(Expr::r#const(decl_name.clone(), us));
        }
    }
    let n = thm.level_params().len();
    let mut us = Vec::with_capacity(n);
    for _ in 0..n {
        us.push(m.mk_fresh_level_mvar()?);
    }
    Ok(
        crate::meta::level_params::exports::instantiate_level_params_array(
            proof,
            thm.level_params().clone(),
            LArray::from_vec(us),
        ),
    )
}

/// `preprocessProof val inv`.
fn preprocess_proof(m: &mut MetaM<'_>, val: Expr, inv: bool) -> R<Vec<Expr>> {
    let ty = m.infer_type(val.clone())?;
    check_type_is_prop(m, &ty)?;
    let ps = preprocess(m, val, ty, inv, false)?;
    Ok(ps.into_iter().map(|(v, _)| v).collect())
}

/// `mkSimpTheoremFromExpr id levelParams proof inv post prio config`.
#[allow(clippy::too_many_arguments)]
pub fn mk_simp_theorem_from_expr(
    m: &mut MetaM<'_>,
    id: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    inv: bool,
    post: bool,
    prio: Nat,
    config: ConfigWithKey,
) -> R<Vec<SimpTheorem>> {
    if let ExprView::Const { decl_name, .. } = proof.view() {
        let n = decl_name.clone();
        return mk_simp_theorem_from_const(m, &n, post, inv, prio, false);
    }
    with_config_with_key(m, config, |m| {
        m.with_transparency(TransparencyMode::Reducible, |m| {
            let vals = preprocess_proof(m, proof, inv)?;
            let mut out = Vec::with_capacity(vals.len());
            for val in vals {
                out.push(mk_simp_theorem_core(
                    m,
                    id.clone(),
                    val.clone(),
                    level_params.clone(),
                    val,
                    post,
                    prio.clone(),
                    true,
                    false,
                )?);
            }
            Ok(out)
        })
    })
}

/// `mkDSimpTheorem id levelParams type post prio config`.
pub fn mk_dsimp_theorem(
    m: &mut MetaM<'_>,
    id: Origin,
    level_params: LArray<Name>,
    ty: Expr,
    post: bool,
    prio: Nat,
    config: ConfigWithKey,
) -> R<SimpTheorem> {
    with_config_with_key(m, config, |m| {
        let (keys, perm) = mk_simp_theorem_keys(m, ty.clone(), true, false)?;
        let proof = m.forall_telescope_reducing(ty.clone(), false, false, |m, xs, r| {
            let Some((_, lhs, _)) = eq_q(&r) else {
                return throw_error(m, m!("Unexpected kind of dsimp theorem", indent_expr(&ty)));
            };
            let refl = crate::meta::app_builder::mk_eq_refl(m, lhs)?;
            let lam = mk_lambda_fvars(m, xs, refl)?;
            crate::meta::app_builder::mk_expected_type_hint(m, lam, ty.clone())
        })?;
        Ok(SimpTheorem::mk(
            keys,
            level_params,
            proof,
            prio,
            post,
            perm,
            id,
            true,
            false,
        ))
    })
}

/// `Simp.ignoreEquations declName`.
pub fn ignore_equations(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    let env = m.env().clone();
    Ok(
        crate::core::proj_fns::is_projection_fn(env.clone(), decl_name.clone())
            || (crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                env,
                decl_name.clone(),
            ) as u8)
                == 0,
    )
}

/// `mkSimpEntryOfDeclToUnfold declName`.
pub fn mk_simp_entry_of_decl_to_unfold(m: &mut MetaM<'_>, decl_name: &Name) -> R<Vec<SimpEntry>> {
    let mut entries = Vec::new();
    let Some(info) =
        m.with_env_ref(|env| crate::env::environment::find_meta(env, decl_name, false))
    else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl_name.clone())
            .map(|_| Vec::new());
    };
    if !crate::data::vocab::declaration::is_definition(&info) {
        let env = m.env().clone();
        let kind =
            crate::core::original_const_kind::get_original_const_kind_q(env, decl_name.clone());
        // `ConstantKind.defn` is the first constructor.
        if kind
            .get()
            .is_some_and(|k| matches!(k.get(), lean_types::lean::environment::ConstantKind::Defn))
        {
            let msg = m!(
                "Invalid simp theorem `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`: Expected a definition with an exposed body"
            );
            return throw_error(m, msg);
        }
    }
    if ignore_equations(m, decl_name)? {
        entries.push(SimpEntry::to_unfold(decl_name.clone()));
    } else if let Some(eqns) = crate::meta::eqns::exports::get_eqns_for_q(m, decl_name.clone())?
        .get()
        .cloned()
    {
        let size = eqns.len();
        for (i, eqn) in eqns.iter().enumerate() {
            let prio = if size > 100 {
                if i + 1 == size { 0 } else { 1 }
            } else {
                100 - i
            };
            let thms = mk_simp_theorem_from_const(m, eqn, true, false, Nat::small(prio), false)?;
            entries.extend(thms.into_iter().map(SimpEntry::thm));
        }
        if crate::simp::simp_theorems::exports::unfold_even_with_eqns(
            m.inner_mut(),
            decl_name.clone(),
        )? {
            entries.push(SimpEntry::to_unfold(decl_name.clone()));
        }
    } else {
        entries.push(SimpEntry::to_unfold(decl_name.clone()));
    }
    Ok(entries)
}

// ---------------------------------------------------------------------------------------------
// SimpTheorems

// ## `SimpLemmaNames`: the origins of a simp set's theorems, the imported ones an
// `ImportedDeclKeyedMap`.

/// `Origin.quickLt a b`: declarations first, by name and then forward before backward; the
/// others by key.
pub fn origin_quick_lt(a: &Origin, b: &Origin) -> bool {
    use crate::data::data::name::quick_lt;
    match (a.view(), b.view()) {
        (
            OriginView::Decl {
                decl_name: n1,
                inv: inv1,
                ..
            },
            OriginView::Decl {
                decl_name: n2,
                inv: inv2,
                ..
            },
        ) => quick_lt(n1, n2) || (n1 == n2 && !inv1 && inv2),
        (OriginView::Decl { .. }, _) => true,
        (_, OriginView::Decl { .. }) => false,
        _ => quick_lt(&origin_key(a), &origin_key(b)),
    }
}

/// `instance : ImportedDeclKeyedMap.Key Origin`: `declName := Origin.key`, `lt := Origin.quickLt`.
impl crate::env::decl_keyed_map::DeclKey for Origin {
    fn decl_name(&self) -> Name {
        origin_key(self)
    }
    fn lt(&self, other: &Origin) -> bool {
        origin_quick_lt(self, other)
    }
}

type LemmaMap = lean_types::lean::decl_keyed_map::DeclKeyedMap<Origin, lean_obj::Obj>;

/// `s.toDeclKeyedMap`: the same object (`SimpLemmaNames` has one field).
fn lemma_map(s: &SimpLemmaNames) -> &LemmaMap {
    LemmaMap::cast_ref(s.as_obj())
}

/// `SimpLemmaNames.contains s o`.
pub fn simp_lemma_names_contains(s: &SimpLemmaNames, o: &Origin) -> bool {
    crate::env::decl_keyed_map::contains(lemma_map(s), o)
}

/// `SimpLemmaNames.insert s o`: `⟨s.toDeclKeyedMap.insert o ()⟩`.
pub fn simp_lemma_names_insert(s: SimpLemmaNames, o: Origin) -> SimpLemmaNames {
    let m: LemmaMap = lean_obj::retype(s);
    lean_obj::retype(crate::env::decl_keyed_map::insert(
        m,
        o,
        lean_obj::Obj::boxed(0),
    ))
}

/// `SimpLemmaNames.erase s o`.
pub fn simp_lemma_names_erase(s: SimpLemmaNames, o: &Origin) -> SimpLemmaNames {
    let m: LemmaMap = lean_obj::retype(s);
    lean_obj::retype(crate::env::decl_keyed_map::erase(m, o))
}

/// `SimpLemmaNames.isEmpty s`.
pub fn simp_lemma_names_is_empty(s: &SimpLemmaNames) -> bool {
    crate::env::decl_keyed_map::is_empty(lemma_map(s))
}

/// `SimpLemmaNames.fold f init s`.
pub fn simp_lemma_names_fold<A>(
    s: &SimpLemmaNames,
    init: A,
    mut f: impl FnMut(A, &Origin) -> A,
) -> A {
    crate::env::decl_keyed_map::fold(lemma_map(s), &lean_obj::Obj::boxed(0), init, |b, o, _| {
        f(b, o)
    })
}

/// `SimpLemmaNames.toList s`: the origins consed in `fold`'s order.
pub fn simp_lemma_names_to_list(s: &SimpLemmaNames) -> lean_types::List<Origin> {
    simp_lemma_names_fold(s, lean_types::List::nil(), |l, o| {
        lean_types::List::cons(o.clone(), l)
    })
}

/// `d.lemmaNames.contains o`.
fn lemma_names_contains(d: &SimpTheorems, o: &Origin) -> bool {
    simp_lemma_names_contains(d.lemma_names(), o)
}
fn to_unfold(d: &SimpTheorems) -> &PersistentHashSet<Name> {
    PersistentHashSet::cast_ref(d.to_unfold())
}
fn erased(d: &SimpTheorems) -> &PersistentHashSet<Origin> {
    PersistentHashSet::cast_ref(d.erased())
}
fn to_unfold_thms(d: &SimpTheorems) -> &PersistentHashMap<Name, LArray<Name>> {
    PersistentHashMap::cast_ref(d.to_unfold_thms())
}

/// The shared empty `SimpTheorems` (`default`), whose fields stand in for a field moved out.
fn placeholder() -> &'static SimpTheorems {
    crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT.get()
}

// Moving a field out of `d` before updating it: an exclusive `d` then hands over an exclusive
// field, and the persistent structure is updated in place, as the compiled `{ d with f := … }`
// is (a clone left in `d` makes every update copy its path; +2 G importing Mathlib's simp sets).

fn take_lemma_names(d: SimpTheorems) -> (SimpTheorems, SimpLemmaNames) {
    let v = d.lemma_names().clone();
    (d.with_lemma_names(placeholder().lemma_names().clone()), v)
}

fn take_to_unfold(d: SimpTheorems) -> (SimpTheorems, PersistentHashSet<Name>) {
    let v = to_unfold(&d).clone();
    (d.with_to_unfold(placeholder().to_unfold().clone()), v)
}
fn take_erased(d: SimpTheorems) -> (SimpTheorems, PersistentHashSet<Origin>) {
    let v = erased(&d).clone();
    (d.with_erased(placeholder().erased().clone()), v)
}
fn take_to_unfold_thms(d: SimpTheorems) -> (SimpTheorems, PersistentHashMap<Name, LArray<Name>>) {
    let v = to_unfold_thms(&d).clone();
    (
        d.with_to_unfold_thms(placeholder().to_unfold_thms().clone()),
        v,
    )
}

fn take_post(d: SimpTheorems) -> (SimpTheorems, DiscrTree<SimpTheorem>) {
    let v = d.post().clone();
    (d.with_post(placeholder().post().clone()), v)
}
fn take_pre(d: SimpTheorems) -> (SimpTheorems, DiscrTree<SimpTheorem>) {
    let v = d.pre().clone();
    (d.with_pre(placeholder().pre().clone()), v)
}

/// `SimpTheorems.eraseCore d thmId`.
pub fn erase_core(d: SimpTheorems, thm_id: &Origin) -> SimpTheorems {
    let (d, erased2) = take_erased(d);
    let erased2 = erased2.insert(thm_id.clone());
    let d = {
        let (d, names2) = take_lemma_names(d);
        let names2 = simp_lemma_names_erase(names2, thm_id);
        d.with_erased(erased2.into_obj()).with_lemma_names(names2)
    };
    if let OriginView::Decl { decl_name, .. } = thm_id.view() {
        let (d, tu) = take_to_unfold(d);
        let tu = tu.erase(decl_name);
        let d = d.with_to_unfold(tu.into_obj());
        if let Some(thms) = to_unfold_thms(&d).find(decl_name).cloned() {
            return thms.iter().fold(d, |d, n| {
                erase_core(d, &Origin::decl(n.clone(), true, false))
            });
        }
        d
    } else {
        d
    }
}

fn erase_if_exists(d: SimpTheorems, thm_id: &Origin) -> SimpTheorems {
    if lemma_names_contains(&d, thm_id) {
        erase_core(d, thm_id)
    } else {
        d
    }
}

fn erase_fwd_if_bwd(d: SimpTheorems, e: &SimpTheorem) -> SimpTheorems {
    match origin_converse(e.origin()) {
        Some(o) => erase_if_exists(d, &o),
        None => d,
    }
}

/// `SimpTheorems.unerase d thmId`.
pub fn unerase(d: SimpTheorems, thm_id: &Origin) -> SimpTheorems {
    let (d, e) = take_erased(d);
    let e = e.erase(thm_id);
    d.with_erased(e.into_obj())
}

fn insert_key_value(
    t: DiscrTree<SimpTheorem>,
    keys: &LArray<Key>,
    v: SimpTheorem,
) -> DiscrTree<SimpTheorem> {
    // `BEq SimpTheorem` is `e₁.proof == e₂.proof` (Expr.eqv), compiled callers' specialization.
    let eq =
        |a: &Obj, b: &Obj| SimpTheorem::cast_ref(a).proof() == SimpTheorem::cast_ref(b).proof();
    let t = crate::meta::discr_tree::basic::insert_key_value_with(
        &eq,
        lean_obj::Value::from_obj(t.into_obj()),
        keys,
        v.into_obj(),
    );
    lean_obj::Value::from_obj(t.into_obj())
}

/// `SimpTheorems.addSimpTheorem d e`.
pub fn add_simp_theorem(d: SimpTheorems, e: &SimpTheorem) -> SimpTheorems {
    {
        let d = erase_fwd_if_bwd(d, e);
        let (d, names) = take_lemma_names(d);
        let names = simp_lemma_names_insert(names, e.origin().clone());
        if e.post() {
            let (d, post) = take_post(d);
            let post = insert_key_value(post, e.keys(), e.clone());
            d.with_post(post).with_lemma_names(names)
        } else {
            let (d, pre) = take_pre(d);
            let pre = insert_key_value(pre, e.keys(), e.clone());
            d.with_pre(pre).with_lemma_names(names)
        }
    }
}

/// `SimpTheorems.addDeclToUnfoldCore d declName`.
pub fn add_decl_to_unfold_core(d: SimpTheorems, decl_name: &Name) -> SimpTheorems {
    let (d, t) = take_to_unfold(d);
    let t = t.insert(decl_name.clone());
    d.with_to_unfold(t.into_obj())
}

/// `SimpTheorems.addLetDeclToUnfold d fvarId`.
pub fn add_let_decl_to_unfold(
    d: SimpTheorems,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> SimpTheorems {
    add_decl_to_unfold_core(d, fvar_id.name())
}

/// `SimpTheorems.isDeclToUnfold d declName`.
pub fn is_decl_to_unfold(d: &SimpTheorems, decl_name: &Name) -> bool {
    to_unfold(d).contains(decl_name)
}

/// `SimpTheorems.isLetDeclToUnfold d fvarId`.
pub fn is_let_decl_to_unfold(d: &SimpTheorems, fvar_id: &lean_types::lean::expr::FVarId) -> bool {
    to_unfold(d).contains(fvar_id.name())
}

/// `SimpTheorems.isLemma d thmId`.
pub fn is_lemma(d: &SimpTheorems, thm_id: &Origin) -> bool {
    lemma_names_contains(d, thm_id)
}

/// `SimpTheorems.registerDeclToUnfoldThms d declName eqThms`.
pub fn register_decl_to_unfold_thms(
    d: SimpTheorems,
    decl_name: &Name,
    eq_thms: LArray<Name>,
) -> SimpTheorems {
    let (d, t) = take_to_unfold_thms(d);
    let t = t.insert(decl_name.clone(), eq_thms);
    d.with_to_unfold_thms(t.into_obj())
}

/// `SimpTheorems.erase d thmId` in `MetaM`.
pub fn erase(m: &mut MetaM<'_>, d: SimpTheorems, thm_id: &Origin) -> R<SimpTheorems> {
    let direct = is_lemma(&d, thm_id)
        || match thm_id.view() {
            OriginView::Decl { decl_name, .. } => {
                is_decl_to_unfold(&d, decl_name) || to_unfold_thms(&d).contains(decl_name)
            }
            _ => false,
        };
    if direct {
        return Ok(erase_core(d, thm_id));
    }
    if let Some(o) = origin_converse(thm_id) {
        if is_lemma(&d, &o) {
            return Ok(erase_core(d, &o));
        }
    }
    log_warning(
        m,
        m!(
            "`",
            of_name(&origin_key(thm_id)),
            "` does not have the `[simp]` attribute"
        ),
    )?;
    Ok(d)
}

/// `SimpTheorems.erase d thmId` at `AttrM` (`CoreM`, as `mkSimpAttr`'s erase runs it): as
/// [`erase`], the warning logged through CoreM's `logWarning`.
pub(crate) fn erase_attr_m(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    d: SimpTheorems,
    thm_id: &Origin,
) -> crate::core::rt::core_m::CoreResult<SimpTheorems> {
    let direct = is_lemma(&d, thm_id)
        || match thm_id.view() {
            OriginView::Decl { decl_name, .. } => {
                is_decl_to_unfold(&d, decl_name) || to_unfold_thms(&d).contains(decl_name)
            }
            _ => false,
        };
    if direct {
        return Ok(erase_core(d, thm_id));
    }
    if let Some(o) = origin_converse(thm_id) {
        if is_lemma(&d, &o) {
            return Ok(erase_core(d, &o));
        }
    }
    let msg = m!(
        "`",
        of_name(&origin_key(thm_id)),
        "` does not have the `[simp]` attribute"
    );
    let act = crate::env::log::log_warning(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_OPTIONS_CORE_M
            .get()
            .clone(),
        msg,
    );
    lean_obj::closure::Closure::from_obj(act)
        .call(core, vec![])
        .map_err(lean_obj::Value::from_obj)?;
    Ok(d)
}

/// `SimpTheorems.addSimpEntry d e`.
pub fn add_simp_entry(d: SimpTheorems, e: &SimpEntry) -> SimpTheorems {
    match e.view() {
        SimpEntryView::Thm { a0 } => add_simp_theorem(d, a0),
        SimpEntryView::ToUnfold { a0 } => add_decl_to_unfold_core(d, a0),
        SimpEntryView::ToUnfoldThms { a0, a1 } => register_decl_to_unfold_thms(d, a0, a1.clone()),
        _ => d,
    }
}

/// `SimpTheorems.uneraseSimpEntry d e`.
pub fn unerase_simp_entry(d: SimpTheorems, e: &SimpEntry) -> SimpTheorems {
    match e.view() {
        SimpEntryView::Thm { a0 } => unerase(d, a0.origin()),
        _ => d,
    }
}

/// `SimpTheorems.addConst s declName post inv prio`.
pub fn add_const(
    m: &mut MetaM<'_>,
    s: SimpTheorems,
    decl_name: &Name,
    post: bool,
    inv: bool,
    prio: Nat,
) -> R<SimpTheorems> {
    let thms = mk_simp_theorem_from_const(m, decl_name, post, inv, prio, false)?;
    Ok(thms.iter().fold(s, add_simp_theorem))
}

/// `SimpTheorems.addDeclToUnfold d declName`.
pub fn add_decl_to_unfold(m: &mut MetaM<'_>, d: SimpTheorems, decl_name: &Name) -> R<SimpTheorems> {
    let entries = mk_simp_entry_of_decl_to_unfold(m, decl_name)?;
    Ok(entries.iter().fold(d, add_simp_entry))
}

/// `SimpTheorems.add s id levelParams proof inv post prio config`.
#[allow(clippy::too_many_arguments)]
pub fn add(
    m: &mut MetaM<'_>,
    s: SimpTheorems,
    id: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    inv: bool,
    post: bool,
    prio: Nat,
    config: ConfigWithKey,
) -> R<SimpTheorems> {
    let thms = mk_simp_theorem_from_expr(m, id, level_params, proof, inv, post, prio, config)?;
    Ok(thms.iter().fold(s, add_simp_theorem))
}

/// `{}` for `SimpTheorems`.
fn empty_simp_theorems() -> SimpTheorems {
    crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
        .get()
        .clone()
}

/// `SimpTheoremsArray.addTheorem thmsArray id h config`.
pub fn simp_theorems_array_add_theorem(
    m: &mut MetaM<'_>,
    arr: LArray<SimpTheorems>,
    id: Origin,
    h: Expr,
    config: ConfigWithKey,
) -> R<LArray<SimpTheorems>> {
    if arr.is_empty() {
        let thms = add(
            m,
            empty_simp_theorems(),
            id,
            LArray::new(),
            h,
            false,
            true,
            Nat::small(1000),
            config,
        )?;
        return Ok(LArray::new().push(thms));
    }
    let first = arr.get(0).cloned().expect("a non-empty array");
    let thms = add(
        m,
        first,
        id,
        LArray::new(),
        h,
        false,
        true,
        Nat::small(1000),
        config,
    )?;
    Ok(arr.set(0, thms))
}

/// `SimpTheoremsArray.eraseTheorem thmsArray thmId`.
pub fn simp_theorems_array_erase_theorem(
    arr: &LArray<SimpTheorems>,
    thm_id: &Origin,
) -> LArray<SimpTheorems> {
    LArray::from_vec(arr.iter().map(|t| erase_core(t.clone(), thm_id)).collect())
}

/// `SimpTheoremsArray.isErased thmsArray thmId`.
pub fn simp_theorems_array_is_erased(arr: &LArray<SimpTheorems>, thm_id: &Origin) -> bool {
    arr.iter().any(|t| erased(t).contains(thm_id))
}

/// `SimpTheoremsArray.isDeclToUnfold thmsArray declName`.
pub fn simp_theorems_array_is_decl_to_unfold(arr: &LArray<SimpTheorems>, decl_name: &Name) -> bool {
    arr.iter().any(|t| is_decl_to_unfold(t, decl_name))
}

/// `SimpTheoremsArray.isLetDeclToUnfold thmsArray fvarId`.
pub fn simp_theorems_array_is_let_decl_to_unfold(
    arr: &LArray<SimpTheorems>,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> bool {
    arr.iter().any(|t| is_let_decl_to_unfold(t, fvar_id))
}

/// `ppOrigin o` and `ppSimpTheorem s`.
pub fn pp_origin(o: &Origin) -> MessageData {
    match o.view() {
        OriginView::Decl {
            decl_name,
            post,
            inv,
        } => {
            let r =
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false);
            match (post, inv) {
                (true, true) => m!("← ", r),
                (true, false) => r,
                (false, true) => m!("↓ ← ", r),
                (false, false) => m!("↓ ", r),
            }
        }
        OriginView::Fvar { fvar_id } => of_expr(&Expr::fvar(fvar_id.clone())),
        OriginView::Stx { r#ref, .. } => of_syntax(r#ref),
        OriginView::Other { name } => of_name(name),
    }
}

/// `ppSimpTheorem s`.
pub fn pp_simp_theorem(s: &SimpTheorem) -> MessageData {
    let perm = if s.perm() { ":perm" } else { "" };
    let name = pp_origin(s.origin());
    let prio = m!(":", of_text(&s.priority().to_string()));
    m!(name, prio, perm)
}

/// `ext.getState env` for a simp extension (`SimpleScopedEnvExtension SimpEntry SimpTheorems`),
/// at the extension's own async mode.
pub fn simp_extension_state(
    ext: &lean_obj::Obj,
    env: lean_types::lean::environment::LeanEnvironment,
) -> SimpTheorems {
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry,
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry,
        SimpTheorems,
    >::cast_ref(ext);
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    crate::env::typed::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS
            .get(),
        ext,
        env,
        &async_mode,
        false,
    )
}

/// `withSimpGlobalConfig x`: `x` under the configuration for global simp theorems
/// (`withConfigWithKey simpGlobalConfig`).
pub fn with_simp_global_config_closure(m: &mut MetaM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
    let ctx = crate::core::rt::core_m::copy_of(m.context()).with_keyed_config(
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
            .get()
            .clone(),
    );
    m.with_meta_ctx(&ctx, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(x)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    /// `preprocess e type inv isGlobal` (private, SimpTheorems.lean:319; Mathlib's compiled code
    /// calls it): `go e type` under `withoutExporting`, its pairs as a list.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.preprocess",
        boxed
    )]
    pub fn preprocess_e(
        m: &mut MetaM<'_>,
        e: Expr,
        ty: Expr,
        inv: bool,
        is_global: bool,
    ) -> R<lean_types::List<lean_types::Prod<Expr, Expr>>> {
        use lean_types::ProdApi as _;
        let r = super::preprocess(m, e, ty, inv, is_global)?;
        Ok(lean_types::List::from_vec(
            r.into_iter()
                .map(|(a, b)| lean_types::Prod::new(a, b))
                .collect(),
        ))
    }

    /// `preprocess.go inv isGlobal e type` (private, SimpTheorems.lean:319's `go`, over
    /// preprocess's `inv` and `isGlobal`): the crate's `preprocess_go`, its pairs as a list.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.preprocess.go",
        boxed
    )]
    pub fn preprocess_go_e(
        m: &mut MetaM<'_>,
        inv: bool,
        is_global: bool,
        e: Expr,
        ty: Expr,
    ) -> R<lean_types::List<lean_types::Prod<Expr, Expr>>> {
        use lean_types::ProdApi as _;
        let r = super::preprocess_go(m, e, ty, inv, is_global)?;
        Ok(lean_types::List::from_vec(
            r.into_iter()
                .map(|(a, b)| lean_types::Prod::new(a, b))
                .collect(),
        ))
    }

    /// `instBEqSimpTheorem._lam_0 e₁ e₂` (SimpTheorems.lean:276, the closure FR46's generated
    /// instance constant is): `e₁.proof == e₂.proof` (`Expr.eqv`).
    #[lean_obj::lean_export("Lean.Meta.instBEqSimpTheorem._lam_0", boxed)]
    pub fn inst_beq_simp_theorem_lam_0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
        use lean_types::lean::meta::tactic::simp::simp_theorems::{
            SimpTheorem, SimpTheoremApi as _,
        };
        (SimpTheorem::cast_ref(a).proof() == SimpTheorem::cast_ref(b).proof()) as u8
    }

    lean_obj::import! {
        // mkSimpExt's descriptor functions: SimpTheorems.addSimpEntry and the two lambdas below,
        // and the summaries' `build` and `addImported`.
        pap fn add_simp_entry_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_SimpTheorems_addSimpEntry" / 2;
        pap fn finalize_import_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpExt___lam__0___boxed" / 1;
        pap fn export_entry_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpExt___lam__1___boxed" / 2;
        pap fn of_entries_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_SimpModuleSummary_ofEntries___boxed" / 2;
        pap fn add_imported_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_SimpModuleSummary_addImported___boxed" / 4;
    }

    /// `mkSimpExt`'s `finalizeImport := id` (`_lam_0`).
    #[lean_obj::lean_export("Lean.Meta.mkSimpExt._lam_0", boxed)]
    pub fn mk_simp_ext_finalize_import(s: &lean_obj::Obj) -> lean_obj::Obj {
        s.clone()
    }

    /// `mkSimpExt`'s `exportEntry? := fun _ e => …` (`_lam_1`): an entry about a private
    /// declaration is exported to the private part only (`⟨none, none, some e⟩`), any other to all
    /// three (`.uniform (some e)`). A theorem whose origin is not a declaration is unreachable
    /// (Lean's panic, then the default name, which is not private).
    #[lean_obj::lean_export("Lean.Meta.mkSimpExt._lam_1", boxed)]
    pub fn mk_simp_ext_export_entry(_env: &lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let entry = SimpEntry::cast_ref(&e);
        let decl_name = match entry.view() {
            SimpEntryView::Thm { a0 } => match a0.origin().view() {
                OriginView::Decl { decl_name, .. } => decl_name.clone(),
                _ => lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
                    lean_obj::LString::new(
                        "PANIC at Lean.Meta.mkSimpExt Lean.Meta.Tactic.Simp.SimpTheorems:890:17: unreachable code has been reached",
                    ),
                ),
            },
            SimpEntryView::ToUnfold { a0 } => a0.clone(),
            SimpEntryView::ToUnfoldThms { a0, .. } => a0.clone(),
            _ => Name::anonymous(),
        };
        let some = || lean_types::Option::some(e.clone()).into_obj();
        if crate::core::private_name::is_private_name(&decl_name) {
            let none = lean_types::Option::<lean_obj::Obj>::none().into_obj();
            lean_obj::Obj::new_ctor(0, [none.clone(), none, some()], 0).finish()
        } else {
            lean_obj::Obj::new_ctor(0, [some(), some(), some()], 0).finish()
        }
    }

    /// `instInhabitedSimpModuleSummary.default`: no roots, origins or entries.
    #[lean_obj::lean_export(
        "Lean.Meta.instInhabitedSimpModuleSummary.default",
        module = "Lean.Meta.Tactic.Simp.SimpTheorems"
    )]
    pub fn inst_inhabited_simp_module_summary_default()
    -> lean_types::lean::meta::tactic::simp::simp_theorems::SimpModuleSummary {
        use lean_types::lean::meta::tactic::simp::simp_theorems::{
            SimpModuleSummary, SimpModuleSummaryApi as _,
        };
        SimpModuleSummary::mk(
            LArray::new(),
            LArray::new(),
            LArray::new(),
            LArray::new(),
            LArray::new(),
            LArray::new(),
        )
    }

    /// `instInhabitedSimpModuleSummary`: `⟨default⟩`.
    #[lean_obj::lean_export(
        "Lean.Meta.instInhabitedSimpModuleSummary",
        module = "Lean.Meta.Tactic.Simp.SimpTheorems"
    )]
    pub fn inst_inhabited_simp_module_summary()
    -> lean_types::lean::meta::tactic::simp::simp_theorems::SimpModuleSummary {
        inst_inhabited_simp_module_summary_default()
    }

    /// `SimpModuleSummary.ofEntries env es`.
    #[lean_obj::lean_export("Lean.Meta.SimpModuleSummary.ofEntries", boxed)]
    pub fn simp_module_summary_of_entries(
        env: lean_types::lean::environment::LeanEnvironment,
        es: &LArray<SimpEntry>,
    ) -> lean_types::lean::meta::tactic::simp::simp_theorems::SimpModuleSummary {
        super::simp_module_summary_of_entries(&env, es)
    }

    /// `SimpModuleSummary.addImported d mods` (`ImportM`).
    #[lean_obj::lean_export("Lean.Meta.SimpModuleSummary.addImported", io, boxed)]
    pub fn simp_module_summary_add_imported(
        d: SimpTheorems,
        mods: LArray<
            lean_types::Prod<
                lean_types::Option<
                    lean_types::lean::meta::tactic::simp::simp_theorems::SimpModuleSummary,
                >,
                LArray<lean_types::lean::scoped_env_extension::Entry<SimpEntry>>,
            >,
        >,
        ctx: &lean_obj::Obj,
    ) -> Result<SimpTheorems, lean_types::init::system::io_error::Error> {
        use lean_types::ProdApi as _;
        // `(← read).env`: the import context's first field.
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            ctx.ctor().expect("an ImportM context").field(0).clone(),
        );
        let mods: Vec<_> = mods
            .iter()
            .map(|p| (p.fst().get().cloned(), p.snd().clone()))
            .collect();
        Ok(super::simp_module_summary_add_imported(d, &mods, &env))
    }

    /// `mkSimpExt name`: `registerSimpleScopedEnvExtensionWithSummaries` of the descriptor with
    /// `initial := {}`, `addEntry := SimpTheorems.addSimpEntry` and the `exportEntry?` above,
    /// summarized by `SimpModuleSummary.ofEntries` and imported by
    /// `SimpModuleSummary.addImported`.
    #[lean_obj::lean_export("Lean.Meta.mkSimpExt", io, boxed)]
    pub fn mk_simp_ext(
        name: Name,
    ) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        let initial: SimpTheorems =
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
                .get()
                .clone();
        let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<
            lean_obj::Obj,
            SimpTheorems,
        >(
            name,
            add_simp_entry_pap().into_obj(),
            initial,
            finalize_import_pap().into_obj(),
            export_entry_pap().into_obj(),
            false,
            false,
            lean_types::Option::none(),
        );
        crate::env::scoped_env_extension::register_simple_scoped_env_extension_with_summaries(
            lean_obj::Value::from_obj(lean_obj::Value::into_obj(descr)),
            of_entries_pap().into_obj(),
            add_imported_pap().into_obj(),
        )
    }

    /// `ppOrigin o` at a monad `m` (its `Monad` dictionary): `pure` of the message.
    #[lean_obj::lean_export("Lean.Meta.ppOrigin", erased = [0], boxed, red_arg(x1, x4))]
    pub fn pp_origin_e(
        monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        _env: &lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
        _err: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
        o: Origin,
    ) -> lean_obj::Obj {
        crate::meta::generic::monad_pure(&monad, lean_obj::Value::into_obj(super::pp_origin(&o)))
    }
    /// `ppSimpTheorem s` at `m`: `ppOrigin s.origin` bound to `name ++ prio ++ perm`.
    #[lean_obj::lean_export("Lean.Meta.ppSimpTheorem", erased = [0], boxed, red_arg(x1, x4))]
    pub fn pp_simp_theorem_e(
        monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        env: &lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
        err: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
        s: SimpTheorem,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let origin = pp_origin_e(monad.clone(), env, err, s.origin().clone());
        let perm = if s.perm() { ":perm" } else { "" };
        let prio = m!(":", of_text(&s.priority().to_string()));
        let cont = lean_obj::closure::Closure::from_fn_with(
            vec![
                monad.clone().into_obj(),
                prio.into_obj(),
                Obj::boxed(s.perm() as usize),
            ],
            1,
            |caps, args| {
                let name = MessageData::from_obj(args.into_iter().next().expect("the name"));
                let prio = MessageData::cast_ref(&caps[1]).clone();
                let perm = if caps[2].unbox() == Some(1) {
                    ":perm"
                } else {
                    ""
                };
                crate::meta::generic::monad_pure(
                    lean_types::init::prelude::Monad::cast_ref(&caps[0]),
                    m!(name, prio, perm).into_obj(),
                )
            },
        );
        let _ = perm;
        crate::meta::generic::monad_bind(&monad, origin, cont)
    }
    /// `SimpTheorems.erase d thmId` at `m`: `eraseCore` of `thmId` when it is a lemma or (for a
    /// declaration) a declaration to unfold or with unfold theorems, else of its converse when
    /// that is a lemma; otherwise Lean's warning (logWarning through the dictionaries) and `d`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.erase", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn simp_theorems_erase_e(
        monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
        add_ctx: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
        opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
        d: SimpTheorems,
        thm_id: Origin,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let direct = super::is_lemma(&d, &thm_id)
            || match thm_id.view() {
                OriginView::Decl { decl_name, .. } => {
                    super::is_decl_to_unfold(&d, decl_name)
                        || super::to_unfold_thms(&d).contains(decl_name)
                }
                _ => false,
            };
        if direct {
            return crate::meta::generic::monad_pure(
                &monad,
                super::erase_core(d, &thm_id).into_obj(),
            );
        }
        if let Some(conv) = super::origin_converse(&thm_id)
            && super::is_lemma(&d, &conv)
        {
            return crate::meta::generic::monad_pure(
                &monad,
                super::erase_core(d, &conv).into_obj(),
            );
        }
        let msg = m!(
            "`",
            of_name(&super::origin_key(&thm_id)),
            "` does not have the `[simp]` attribute"
        );
        let warn = crate::env::log::log_warning(monad.clone(), log, add_ctx, opts, msg);
        let cont = lean_obj::closure::Closure::from_fn_with(
            vec![monad.clone().into_obj(), d.into_obj()],
            1,
            |caps, _| {
                crate::meta::generic::monad_pure(
                    lean_types::init::prelude::Monad::cast_ref(&caps[0]),
                    caps[1].clone(),
                )
            },
        );
        crate::meta::generic::monad_bind(&monad, warn, cont)
    }

    /// `withSimpGlobalConfig x`.
    #[lean_obj::lean_export("Lean.Meta.withSimpGlobalConfig", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn with_simp_global_config(m: &mut MetaM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_simp_global_config_closure(m, x)
    }

    /// `getSimpExtension? attrName`.
    #[lean_obj::lean_export("Lean.Meta.getSimpExtension?", boxed)]
    pub fn get_simp_extension_q(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        attr_name: &Name,
    ) -> R<lean_types::Option<lean_obj::Obj>> {
        Ok(lean_types::Option::from_option(
            super::get_simp_extension_q(m, attr_name)?,
        ))
    }

    /// `Lean.Meta.addSimpTheorem ext declName post inv attrKind prio`.
    #[lean_obj::lean_export("Lean.Meta.addSimpTheorem", boxed, repr(x4 = u8))]
    pub fn meta_add_simp_theorem(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        post: bool,
        inv: bool,
        attr_kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> R<()> {
        super::meta_add_simp_theorem(m, &ext, &decl_name, post, inv, attr_kind as u8, prio)
    }

    /// `Simp.unfoldEvenWithEqns declName`: a smart-unfolding or non-recursive definition.
    #[lean_obj::lean_export("Lean.Meta.Simp.unfoldEvenWithEqns", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn unfold_even_with_eqns(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: Name,
    ) -> Result<bool, lean_types::lean::exception::Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        if crate::meta::whnf::exports::has_smart_unfolding_decl(m.env(), decl_name.clone()) {
            return Ok(true);
        }
        if !crate::meta::completion_name::exports::is_recursive_definition(m, decl_name)? {
            return Ok(true);
        }
        Ok(false)
    }

    /// `ext.getTheorems`: the extension's state in the current environment.
    #[lean_obj::lean_export("Lean.Meta.SimpExtension.getTheorems", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn simp_extension_get_theorems(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        ext: &lean_obj::Obj,
    ) -> Result<SimpTheorems, lean_types::lean::exception::Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::simp_extension_state(ext, m.env()))
    }
    use super::*;
    use crate::core::rt::core_m::CoreM;

    #[lean_obj::lean_export("Lean.Meta.Origin.key", boxed)]
    pub fn origin_key(o: &Origin) -> Name {
        super::origin_key(o)
    }
    #[lean_obj::lean_export("Lean.Meta.Origin.converse")]
    pub fn origin_converse(o: Origin) -> lean_types::Option<Origin> {
        lean_types::Option::from_option(super::origin_converse(&o))
    }
    /// `instBEqOrigin._lam_0`: the instance's `beq` (a hand-written instance).
    #[lean_obj::lean_export("Lean.Meta.instBEqOrigin._lam_0", boxed)]
    pub fn origin_beq_lam(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
        use lean_obj::Value as _;
        super::origin_beq(Origin::cast_ref(a), Origin::cast_ref(b)) as u8
    }
    lean_obj::import! {
        // The instances' functions (Rust exports), as the instances' closures.
        pap fn origin_beq_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instBEqOrigin___lam__0___boxed" / 2;
        pap fn origin_hash_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instHashableOrigin___lam__0___boxed" / 1;
    }
    /// `instBEqOrigin`: `⟨beq⟩`, the closure of `instBEqOrigin._lam_0`.
    #[lean_obj::lean_export(
        "Lean.Meta.instBEqOrigin",
        module = "Lean.Meta.Tactic.Simp.SimpTheorems"
    )]
    pub fn inst_beq_origin() -> lean_obj::Obj {
        lean_obj::Value::into_obj(origin_beq_pap())
    }
    /// `instHashableOrigin`: `⟨hash⟩`, the closure of `instHashableOrigin._lam_0`.
    #[lean_obj::lean_export(
        "Lean.Meta.instHashableOrigin",
        module = "Lean.Meta.Tactic.Simp.SimpTheorems"
    )]
    pub fn inst_hashable_origin() -> lean_obj::Obj {
        lean_obj::Value::into_obj(origin_hash_pap())
    }
    /// `instHashableOrigin._lam_0`: the instance's `hash`.
    #[lean_obj::lean_export("Lean.Meta.instHashableOrigin._lam_0", boxed)]
    pub fn origin_hash_lam(a: &lean_obj::Obj) -> u64 {
        use lean_obj::Value as _;
        super::origin_hash(Origin::cast_ref(a))
    }
    pub fn origin_beq(a: &Origin, b: &Origin) -> bool {
        super::origin_beq(a, b)
    }
    pub fn origin_hash(a: &Origin) -> u64 {
        super::origin_hash(a)
    }
    #[lean_obj::lean_export("Lean.Meta.Origin.lt", boxed)]
    pub fn origin_lt(a: &Origin, b: &Origin) -> bool {
        super::origin_lt(a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.isRflTheorem", boxed)]
    pub fn is_rfl_theorem(m: &mut CoreM<'_>, n: Name) -> CoreResult<bool> {
        super::is_rfl_theorem(m, &n)
    }
    #[lean_obj::lean_export("Lean.Meta.isBackwardRflTheorem", boxed)]
    pub fn is_backward_rfl_theorem(m: &mut CoreM<'_>, n: Name) -> CoreResult<bool> {
        super::is_backward_rfl_theorem(m, &n)
    }
    #[lean_obj::lean_export("Lean.Meta.isRflProof", boxed)]
    pub fn is_rfl_proof(m: &mut MetaM<'_>, p: Expr) -> R<bool> {
        super::is_rfl_proof(m, &p)
    }
    #[lean_obj::lean_export("Lean.Meta.isBackwardRflProof", boxed)]
    pub fn is_backward_rfl_proof(m: &mut MetaM<'_>, p: Expr) -> R<bool> {
        super::is_backward_rfl_proof(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.isRflProofCore",
        boxed
    )]
    pub fn is_rfl_proof_core(m: &mut CoreM<'_>, b: bool, t: &Expr, p: Expr) -> CoreResult<bool> {
        super::is_rfl_proof_core(m, b, t, &p)
    }
    pub fn is_rfl_theorem_core(m: &mut CoreM<'_>, b: bool, n: Name) -> CoreResult<bool> {
        super::is_rfl_theorem_core(m, b, &n)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.isPerm",
        boxed
    )]
    pub fn is_perm(m: &mut MetaM<'_>, s: Expr, t: Expr) -> R<bool> {
        super::is_perm(m, &s, &t)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.checkBadRewrite",
        boxed,
        types(ret = "()")
    )]
    pub fn check_bad_rewrite(m: &mut MetaM<'_>, l: Expr, r: Expr) -> R<lean_obj::Obj> {
        super::check_bad_rewrite(m, &l, &r).map(|()| lean_obj::Obj::boxed(0))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.shouldPreprocess",
        boxed
    )]
    pub fn should_preprocess(m: &mut MetaM<'_>, t: Expr) -> R<bool> {
        super::should_preprocess(m, t)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.checkTypeIsProp",
        boxed,
        types(ret = "()")
    )]
    pub fn check_type_is_prop(m: &mut MetaM<'_>, t: Expr) -> R<lean_obj::Obj> {
        super::check_type_is_prop(m, &t).map(|()| lean_obj::Obj::boxed(0))
    }
    #[lean_obj::lean_export("Lean.Meta.mkSimpTheoremFromConst", boxed)]
    pub fn mk_simp_theorem_from_const(
        m: &mut MetaM<'_>,
        n: Name,
        post: bool,
        inv: bool,
        prio: Nat,
        check_lhs: bool,
    ) -> R<LArray<SimpTheorem>> {
        Ok(LArray::from_vec(super::mk_simp_theorem_from_const(
            m, &n, post, inv, prio, check_lhs,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.Origin.quickLt", boxed)]
    pub fn origin_quick_lt(a: &Origin, b: &Origin) -> bool {
        super::origin_quick_lt(a, b)
    }
    /// `instKeyOrigin`: `declName := Origin.key`, `lt := Origin.quickLt`.
    #[lean_obj::lean_export(
        "Lean.Meta.instKeyOrigin",
        module = "Lean.Meta.Tactic.Simp.SimpTheorems"
    )]
    pub fn inst_key_origin() -> lean_obj::Obj {
        let decl_name = crate::server::support::closure_fn(1, |a| {
            super::origin_key(Origin::cast_ref(&a[0])).into_obj()
        });
        let lt = crate::server::support::closure_fn(2, |a| {
            lean_obj::Obj::boxed(super::origin_quick_lt(
                Origin::cast_ref(&a[0]),
                Origin::cast_ref(&a[1]),
            ) as usize)
        });
        lean_obj::Obj::new_ctor(0, [decl_name.into_obj(), lt.into_obj()], 0).finish()
    }
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.contains", boxed)]
    pub fn simp_lemma_names_contains(s: &SimpLemmaNames, o: &Origin) -> bool {
        super::simp_lemma_names_contains(s, o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.insert")]
    pub fn simp_lemma_names_insert(s: SimpLemmaNames, o: Origin) -> SimpLemmaNames {
        super::simp_lemma_names_insert(s, o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.erase")]
    pub fn simp_lemma_names_erase(s: SimpLemmaNames, o: Origin) -> SimpLemmaNames {
        super::simp_lemma_names_erase(s, &o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.isEmpty", boxed)]
    pub fn simp_lemma_names_is_empty(s: SimpLemmaNames) -> bool {
        super::simp_lemma_names_is_empty(&s)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.toList")]
    pub fn simp_lemma_names_to_list(s: SimpLemmaNames) -> lean_types::List<Origin> {
        super::simp_lemma_names_to_list(&s)
    }
    /// `SimpLemmaNames.fold f init s`.
    #[lean_obj::lean_export("Lean.Meta.SimpLemmaNames.fold", erased = [0], red_arg(x1, x2, x3))]
    pub fn simp_lemma_names_fold(
        f: lean_obj::Obj,
        init: lean_obj::Obj,
        s: SimpLemmaNames,
    ) -> lean_obj::Obj {
        let f = lean_obj::closure::Closure::from_obj(f);
        super::simp_lemma_names_fold(&s, init, |b, o| f.apply2(b, o.clone().into_obj()))
    }
    #[lean_obj::lean_export("Lean.Meta.isSimpTheoremFromConstGuardedBy", boxed)]
    pub fn is_simp_theorem_from_const_guarded_by(
        m: &mut MetaM<'_>,
        p: lean_obj::Obj,
        decl_name: Name,
        inv: bool,
    ) -> R<bool> {
        let p = lean_obj::closure::Closure::from_obj(p);
        super::is_simp_theorem_from_const_guarded_by(
            m,
            &|n: &Name| lean_obj::Obj::unbox(&p.apply1(n.clone().into_obj())) == Some(1),
            &decl_name,
            inv,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorem.getValue", boxed)]
    pub fn get_value(m: &mut MetaM<'_>, t: SimpTheorem) -> R<Expr> {
        super::get_value(m, &t)
    }
    #[lean_obj::lean_export("Lean.Meta.mkSimpTheoremFromExpr", boxed)]
    pub fn mk_simp_theorem_from_expr(
        m: &mut MetaM<'_>,
        id: Origin,
        lps: LArray<Name>,
        p: Expr,
        inv: bool,
        post: bool,
        prio: Nat,
        c: ConfigWithKey,
    ) -> R<LArray<SimpTheorem>> {
        Ok(LArray::from_vec(super::mk_simp_theorem_from_expr(
            m, id, lps, p, inv, post, prio, c,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.mkDSimpTheorem", boxed)]
    pub fn mk_dsimp_theorem(
        m: &mut MetaM<'_>,
        id: Origin,
        lps: LArray<Name>,
        t: Expr,
        post: bool,
        prio: Nat,
        c: ConfigWithKey,
    ) -> R<SimpTheorem> {
        super::mk_dsimp_theorem(m, id, lps, t, post, prio, c)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.ignoreEquations", boxed)]
    pub fn ignore_equations(m: &mut CoreM<'_>, n: Name) -> CoreResult<bool> {
        use crate::core::rt::core_m::CoreOps as _;
        let env = m.env().clone();
        Ok(
            crate::core::proj_fns::is_projection_fn(env.clone(), n.clone())
                || (crate::env::reducibility_attrs::get_reducibility_status_core_ex(env, n) as u8)
                    == 0,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.mkSimpEntryOfDeclToUnfold", boxed)]
    pub fn mk_simp_entry_of_decl_to_unfold(m: &mut MetaM<'_>, n: Name) -> R<LArray<SimpEntry>> {
        Ok(LArray::from_vec(super::mk_simp_entry_of_decl_to_unfold(
            m, &n,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.eraseCore")]
    pub fn erase_core(d: SimpTheorems, o: Origin) -> SimpTheorems {
        super::erase_core(d, &o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.unerase", boxed)]
    pub fn unerase(d: SimpTheorems, o: &Origin) -> SimpTheorems {
        super::unerase(d, o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addSimpTheorem")]
    pub fn add_simp_theorem(d: SimpTheorems, e: SimpTheorem) -> SimpTheorems {
        super::add_simp_theorem(d, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addDeclToUnfoldCore")]
    pub fn add_decl_to_unfold_core(d: SimpTheorems, n: Name) -> SimpTheorems {
        super::add_decl_to_unfold_core(d, &n)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addLetDeclToUnfold")]
    pub fn add_let_decl_to_unfold(
        d: SimpTheorems,
        f: lean_types::lean::expr::FVarId,
    ) -> SimpTheorems {
        super::add_let_decl_to_unfold(d, &f)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.isDeclToUnfold", boxed)]
    pub fn is_decl_to_unfold(d: &SimpTheorems, n: &Name) -> bool {
        super::is_decl_to_unfold(d, n)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.isLetDeclToUnfold", boxed)]
    pub fn is_let_decl_to_unfold(d: &SimpTheorems, f: &lean_types::lean::expr::FVarId) -> bool {
        super::is_let_decl_to_unfold(d, f)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.isLemma", boxed)]
    pub fn is_lemma(d: &SimpTheorems, o: &Origin) -> bool {
        super::is_lemma(d, o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.registerDeclToUnfoldThms")]
    pub fn register_decl_to_unfold_thms(d: SimpTheorems, n: Name, t: LArray<Name>) -> SimpTheorems {
        super::register_decl_to_unfold_thms(d, &n, t)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addSimpEntry")]
    pub fn add_simp_entry(d: SimpTheorems, e: SimpEntry) -> SimpTheorems {
        super::add_simp_entry(d, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.uneraseSimpEntry", boxed)]
    pub fn unerase_simp_entry(d: SimpTheorems, e: &SimpEntry) -> SimpTheorems {
        super::unerase_simp_entry(d, e)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addConst", boxed)]
    pub fn add_const(
        m: &mut MetaM<'_>,
        s: SimpTheorems,
        n: Name,
        post: bool,
        inv: bool,
        prio: Nat,
    ) -> R<SimpTheorems> {
        super::add_const(m, s, &n, post, inv, prio)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.addDeclToUnfold", boxed)]
    pub fn add_decl_to_unfold(m: &mut MetaM<'_>, d: SimpTheorems, n: Name) -> R<SimpTheorems> {
        super::add_decl_to_unfold(m, d, &n)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheorems.add", boxed)]
    pub fn add(
        m: &mut MetaM<'_>,
        s: SimpTheorems,
        id: Origin,
        lps: LArray<Name>,
        p: Expr,
        inv: bool,
        post: bool,
        prio: Nat,
        c: ConfigWithKey,
    ) -> R<SimpTheorems> {
        super::add(m, s, id, lps, p, inv, post, prio, c)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheoremsArray.addTheorem", boxed)]
    pub fn simp_theorems_array_add_theorem(
        m: &mut MetaM<'_>,
        a: LArray<SimpTheorems>,
        id: Origin,
        h: Expr,
        c: ConfigWithKey,
    ) -> R<LArray<SimpTheorems>> {
        super::simp_theorems_array_add_theorem(m, a, id, h, c)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheoremsArray.eraseTheorem")]
    pub fn simp_theorems_array_erase_theorem(
        a: LArray<SimpTheorems>,
        o: Origin,
    ) -> LArray<SimpTheorems> {
        super::simp_theorems_array_erase_theorem(&a, &o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheoremsArray.isErased", boxed)]
    pub fn simp_theorems_array_is_erased(a: &LArray<SimpTheorems>, o: &Origin) -> bool {
        super::simp_theorems_array_is_erased(a, o)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheoremsArray.isDeclToUnfold", boxed)]
    pub fn simp_theorems_array_is_decl_to_unfold(a: &LArray<SimpTheorems>, n: &Name) -> bool {
        super::simp_theorems_array_is_decl_to_unfold(a, n)
    }
    #[lean_obj::lean_export("Lean.Meta.SimpTheoremsArray.isLetDeclToUnfold", boxed)]
    pub fn simp_theorems_array_is_let_decl_to_unfold(
        a: &LArray<SimpTheorems>,
        f: &lean_types::lean::expr::FVarId,
    ) -> bool {
        super::simp_theorems_array_is_let_decl_to_unfold(a, f)
    }
}

/// `simpGlobalConfig` (its generated constant).
pub fn simp_global_config() -> lean_types::lean::meta::basic::ConfigWithKey {
    crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
        .get()
        .clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_meta_config_toconfigwithkey(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Meta_Config_toConfigWithKey";
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_meta_instbeqsimptheorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instBEqSimpTheorem___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_logat_at_00lean_log_at_00lean_logwarning_at_00_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_mksimptheoremkeys_spec_1_spec_1_spec_3_lam_0_closed_1 "Lean.logAt._at_.Lean.log._at_.Lean.logWarning._at_._private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.mkSimpTheoremKeys.spec_1.spec_1.spec_3._lam_0._closed_1" = {
        s("Tactic")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instBEqSimpTheorem", module = "Lean.Meta.Tactic.Simp.SimpTheorems")] pub c_l_lean_meta_instbeqsimptheorem "Lean.Meta.instBEqSimpTheorem" = { obj(p_l_lean_meta_instbeqsimptheorem_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.mkSimpExt._auto_1", module = "Lean.Meta.Tactic.Simp.SimpTheorems")] pub c_l_lean_meta_mksimpext_auto_1 "Lean.Meta.mkSimpExt._auto_1" = {
        let v1031_x_1 = s("decl_name%");
        let v1032_x_1 = f_l_lean_mkatom(v1031_x_1.clone());
        let v1032_x_2 = c_l_lean_meta_mksimpext_auto_1_closed_3();
        let v1033_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1032_x_2.clone()).push(v1032_x_1.clone()));
        let v1029_x_1 = s("declName");
        let v1029_x_2 = s("Term");
        let v1029_x_3 = c_l_lean_meta_mksimpext_auto_1_closed_0();
        let v1029_x_4 = c_l_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_initfn_closed_6_00_x40_lean_meta_tactic_simp_simptheorems_838478111_hygctx_hyg_4();
        let v1033_x_2 = f_l_lean_name_mkstr4(v1029_x_4.clone(), v1029_x_3.clone(), v1029_x_2.clone(), v1029_x_1.clone());
        let v1033_x_3 = boxed(2);
        let v1034_x_1 = ctor(1, [v1033_x_3.clone(), v1033_x_2.clone(), v1033_x_1.clone()], 0).finish();
        let v1025_x_1 = c_l_lean_meta_mksimpext_auto_1_closed_8();
        let v1026_x_1 = f_l_lean_mkatom(v1025_x_1.clone());
        let v1026_x_2 = c_l_lean_meta_mksimpext_auto_1_closed_3();
        let v1034_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1026_x_2.clone()).push(v1026_x_1.clone()));
        let v1036_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1034_x_2.clone()).push(v1034_x_1.clone()));
        let v1047_x_1 = c_l_lean_meta_mksimpext_auto_1_closed_8();
        let v1047_x_2 = c_l_lean_logat_at_00lean_log_at_00lean_logwarning_at_00_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_mksimptheoremkeys_spec_1_spec_1_spec_3_lam_0_closed_1();
        let v1047_x_3 = c_l_lean_meta_mksimpext_auto_1_closed_0();
        let v1047_x_4 = c_l_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_initfn_closed_6_00_x40_lean_meta_tactic_simp_simptheorems_838478111_hygctx_hyg_4();
        let v1036_x_2 = f_l_lean_name_mkstr4(v1047_x_4.clone(), v1047_x_3.clone(), v1047_x_2.clone(), v1047_x_1.clone());
        let v1036_x_3 = boxed(2);
        let v1037_x_1 = ctor(1, [v1036_x_3.clone(), v1036_x_2.clone(), v1036_x_1.clone()], 0).finish();
        let v1037_x_2 = c_l_lean_meta_mksimpext_auto_1_closed_3();
        let v1038_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1037_x_2.clone()).push(v1037_x_1.clone()));
        let v1046_x_1 = s("null");
        let v1038_x_2 = f_l_lean_name_mkstr1(v1046_x_1.clone());
        let v1038_x_3 = boxed(2);
        let v1039_x_1 = ctor(1, [v1038_x_3.clone(), v1038_x_2.clone(), v1038_x_1.clone()], 0).finish();
        let v1039_x_2 = c_l_lean_meta_mksimpext_auto_1_closed_3();
        let v1040_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1039_x_2.clone()).push(v1039_x_1.clone()));
        let v1044_x_1 = s("tacticSeq1Indented");
        let v1044_x_2 = c_l_lean_logat_at_00lean_log_at_00lean_logwarning_at_00_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_mksimptheoremkeys_spec_1_spec_1_spec_3_lam_0_closed_1();
        let v1044_x_3 = c_l_lean_meta_mksimpext_auto_1_closed_0();
        let v1044_x_4 = c_l_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_initfn_closed_6_00_x40_lean_meta_tactic_simp_simptheorems_838478111_hygctx_hyg_4();
        let v1040_x_2 = f_l_lean_name_mkstr4(v1044_x_4.clone(), v1044_x_3.clone(), v1044_x_2.clone(), v1044_x_1.clone());
        let v1040_x_3 = boxed(2);
        let v1041_x_1 = ctor(1, [v1040_x_3.clone(), v1040_x_2.clone(), v1040_x_1.clone()], 0).finish();
        let v1041_x_2 = c_l_lean_meta_mksimpext_auto_1_closed_3();
        let v1042_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1041_x_2.clone()).push(v1041_x_1.clone()));
        let v1035_x_1 = s("tacticSeq");
        let v1035_x_2 = c_l_lean_logat_at_00lean_log_at_00lean_logwarning_at_00_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_mksimptheoremkeys_spec_1_spec_1_spec_3_lam_0_closed_1();
        let v1035_x_3 = c_l_lean_meta_mksimpext_auto_1_closed_0();
        let v1035_x_4 = c_l_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_initfn_closed_6_00_x40_lean_meta_tactic_simp_simptheorems_838478111_hygctx_hyg_4();
        let v1042_x_2 = f_l_lean_name_mkstr4(v1035_x_4.clone(), v1035_x_3.clone(), v1035_x_2.clone(), v1035_x_1.clone());
        let v1042_x_3 = boxed(2);
        ctor(1, [v1042_x_3.clone(), v1042_x_2.clone(), v1042_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpext_auto_1_closed_0 "Lean.Meta.mkSimpExt._auto_1._closed_0" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpext_auto_1_closed_3 "Lean.Meta.mkSimpExt._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpext_auto_1_closed_8 "Lean.Meta.mkSimpExt._auto_1._closed_8" = { s("exact") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.simpGlobalConfig", module = "Lean.Meta.Tactic.Simp.SimpTheorems")] pub c_l_lean_meta_simpglobalconfig "Lean.Meta.simpGlobalConfig" = {
        let v1093_x_1 = 0u8;
        let v1093_x_2 = 0u8;
        let v1093_x_3 = 2u8;
        let v1093_x_4 = 1u8;
        let v1093_x_5 = 0u8;
        let v1094_x_1 = ctor(0, [], 21).u8(0, v1093_x_5).u8(1, v1093_x_5).u8(2, v1093_x_5).u8(3, v1093_x_5).u8(4, v1093_x_5).u8(5, v1093_x_4).u8(6, v1093_x_4).u8(7, v1093_x_5).u8(8, v1093_x_4).u8(9, v1093_x_3).u8(10, v1093_x_2).u8(11, v1093_x_4).u8(12, v1093_x_5).u8(13, v1093_x_4).u8(14, v1093_x_1).u8(15, v1093_x_4).u8(16, v1093_x_5).u8(17, v1093_x_4).u8(18, v1093_x_4).u8(19, v1093_x_5).u8(20, v1093_x_4).finish();
        f_l_lean_meta_config_toconfigwithkey(v1094_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_simp_simptheorems_0_lean_meta_initfn_closed_6_00_x40_lean_meta_tactic_simp_simptheorems_838478111_hygctx_hyg_4 "_private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.initFn._closed_6._@.Lean.Meta.Tactic.Simp.SimpTheorems.838478111._hygCtx._hyg.4" = {
        s("Lean")
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "simp_theorems/derived.rs"]
pub mod derived;
