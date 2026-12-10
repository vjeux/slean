//! Port of Lean v4.36.0's `src/Lean/Meta/CongrTheorems.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `simp`'s congruence argument kinds (`getCongrSimpKinds`,
//! `getCongrSimpKindsForArgZero`) and the heterogeneous congruence theorems (`mkHCongrWithArity`,
//! `mkHCongr`). `mkCongrSimpCore?`/`mkCongrSimp?` (casts through `substCore`) stay compiled.

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::basic::{FunInfo, FunInfoApi as _, ParamInfoApi as _};
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem, CongrTheoremApi as _};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_core::rt::views::*;

slean_core::static_name! {
    N_E = "e";
}

fn contains(xs: &LArray<Nat>, i: usize) -> bool {
    xs.iter().any(|n| *n == Nat::small(i))
}

/// `fixKindsForDependencies info kinds`.
fn fix_kinds_for_dependencies(info: &FunInfo, kinds: &mut [CongrArgKind]) {
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for i in 0..params.len() {
        for j in (i + 1)..params.len() {
            if contains(params[j].back_deps(), i) {
                if matches!(kinds[j], CongrArgKind::Eq | CongrArgKind::Fixed) {
                    kinds[i] = CongrArgKind::Fixed;
                    break;
                }
            }
        }
    }
}

/// `hasCastLike kinds`.
pub fn has_cast_like(kinds: &[CongrArgKind]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(k, CongrArgKind::Cast | CongrArgKind::SubsingletonInst))
}

/// `shouldUseSubsingletonInst info kinds i`.
fn should_use_subsingleton_inst(info: &FunInfo, kinds: &[CongrArgKind], i: usize) -> bool {
    let p = info.param_info().get(i).cloned().expect("a parameter");
    if p.is_dec_inst() {
        for j in p.back_deps().iter() {
            let j = j.to_u64().unwrap_or(u64::MAX) as usize;
            if matches!(kinds.get(j), Some(CongrArgKind::Eq)) {
                return true;
            }
        }
    }
    false
}

/// `getClassSubobjectMask? f`.
fn get_class_subobject_mask_q(m: &mut MetaM<'_>, f: &Expr) -> MetaResult<Option<Vec<bool>>> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let info =
        lc::meta::basic::get_const_info_at_mk_const_with_fresh_mvar_levels(m, decl_name.clone())?;
    let ConstantInfoView::CtorInfo { val } = info.view() else {
        return Ok(None);
    };
    let val = val.clone();
    let env = m.env().clone();
    if !lc::class::is_class(env, val.induct()) {
        return Ok(None);
    }
    let num_params = val.num_params().to_u64().unwrap_or(0) as usize;
    let ty = {
        use lean_types::lean::declaration::ConstantValApi as _;
        val.to_constant_val().r#type().clone()
    };
    let induct = val.induct().clone();
    m.forall_telescope_reducing(ty, true, false, |m, xs, _| {
        let env = m.env().clone();
        let mut mask = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            if i < num_params {
                mask.push(false);
            } else {
                let decl = m.get_fvar_local_decl(x)?;
                let user_name = local_decl_user_name(&decl);
                mask.push(
                    lc::structure::is_subobject_field_q(env.clone(), induct.clone(), user_name)
                        .get()
                        .is_some(),
                );
            }
        }
        Ok(Some(mask))
    })
}

/// `getCongrSimpKinds f info`.
pub fn get_congr_simp_kinds(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
) -> MetaResult<Vec<CongrArgKind>> {
    let mut result: Vec<CongrArgKind> = Vec::new();
    let mask = get_class_subobject_mask_q(m, f)?;
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for (i, p) in params.iter().enumerate() {
        if contains(info.result_deps(), i) {
            result.push(CongrArgKind::Fixed);
        } else if p.is_prop() {
            result.push(CongrArgKind::Cast);
        } else if p.is_instance() {
            if let Some(mask) = &mask {
                if i < mask.len() && mask[i] {
                    result.push(CongrArgKind::Eq);
                    continue;
                }
            }
            if should_use_subsingleton_inst(info, &result, i) {
                result.push(CongrArgKind::SubsingletonInst);
            } else {
                result.push(CongrArgKind::Fixed);
            }
        } else {
            result.push(CongrArgKind::Eq);
        }
    }
    fix_kinds_for_dependencies(info, &mut result);
    Ok(result)
}

/// `getCongrSimpKindsForArgZero info`.
pub fn get_congr_simp_kinds_for_arg_zero(info: &FunInfo) -> Vec<CongrArgKind> {
    let mut result: Vec<CongrArgKind> = Vec::new();
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for (i, p) in params.iter().enumerate() {
        if contains(info.result_deps(), i) {
            result.push(CongrArgKind::Fixed);
        } else if i == 0 {
            result.push(CongrArgKind::Eq);
        } else if p.is_prop() {
            result.push(CongrArgKind::Cast);
        } else if p.is_instance() {
            if should_use_subsingleton_inst(info, &result, i) {
                result.push(CongrArgKind::SubsingletonInst);
            } else {
                result.push(CongrArgKind::Fixed);
            }
        } else {
            result.push(CongrArgKind::Fixed);
        }
    }
    fix_kinds_for_dependencies(info, &mut result);
    result
}

fn local_decl_user_name(d: &lean_types::lean::local_context::LocalDecl) -> Name {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!("LocalDecl: cdecl or ldecl"),
    }
}

fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

/// `mkHCongrWithArity f numArgs`.
pub fn mk_hcongr_with_arity(
    m: &mut MetaM<'_>,
    f: &Expr,
    num_args: usize,
) -> MetaResult<CongrTheorem> {
    let f_type = m.infer_type(f.clone())?;
    let ft2 = f_type.clone();
    m.forall_telescope_reducing_aux(f_type, Some(num_args), true, false, |m, xs, _| {
        let xs = xs.to_vec();
        m.forall_telescope_reducing_aux(ft2, Some(num_args), true, false, |m, ys, _| {
            let ys = ys.to_vec();
            if xs.len() != num_args {
                let msg = m!(
                    "failed to generate `hcongr` theorem: expected ",
                    slean_core::rt::message::of_text(&num_args.to_string()),
                    " arguments, but got ",
                    slean_core::rt::message::of_text(&xs.len().to_string()),
                    " for",
                    indent_expr(f)
                );
                return crate::imports::throw_error_meta(m, msg);
            }
            let mut lctx = m.lctx().clone();
            for y in &ys {
                let id = fvar_id(y);
                let decl = lc::local_context::get_f_var_bang(lctx.clone(), y);
                let user_name = local_decl_user_name(&decl);
                let prime =
                    lean_calls::init::meta::defs::append_after(user_name, LString::new("'"));
                lctx = lc::local_context::local_context_set_user_name(lctx, id, prime);
            }
            for y in &ys {
                lctx = lc::local_context::local_context_set_binder_info(
                    lctx,
                    fvar_id(y),
                    BinderInfo::Default as u8,
                );
            }
            for x in &xs {
                lctx = lc::local_context::local_context_set_binder_info(
                    lctx,
                    fvar_id(x),
                    BinderInfo::Default as u8,
                );
            }
            let insts = m.local_instances().clone();
            m.with_local_context(lctx, insts, |m| {
                with_new_eqs(
                    m,
                    &xs,
                    &ys,
                    0,
                    Vec::new(),
                    Vec::new(),
                    &mut |m, eqs, kinds| {
                        let mut hs = Vec::with_capacity(xs.len() * 3);
                        for ((x, y), eq) in xs.iter().zip(ys.iter()).zip(eqs.iter()) {
                            hs.push(x.clone());
                            hs.push(y.clone());
                            hs.push(eq.clone());
                        }
                        let lhs = xs
                            .iter()
                            .fold(f.clone(), |acc, x| Expr::app(acc, x.clone()));
                        let rhs = ys
                            .iter()
                            .fold(f.clone(), |acc, y| Expr::app(acc, y.clone()));
                        let heq = crate::app_builder::mk_heq(m, lhs, rhs)?;
                        let congr_type = crate::imports::mk_forall_fvars(
                            m,
                            &LArray::from_vec(hs),
                            heq,
                            false,
                            true,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let proof = mk_proof(m, &congr_type)?;
                        let kinds = LArray::from_vec(
                            kinds.iter().map(|k| lean_types::Boxed::new(*k)).collect(),
                        );
                        Ok(CongrTheorem::mk(congr_type, proof, kinds))
                    },
                )
            })
        })
    })
}

/// `mkHCongrWithArity.withNewEqs xs ys k` (its `loop`).
#[allow(clippy::too_many_arguments)]
fn with_new_eqs<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    ys: &[Expr],
    i: usize,
    eqs: Vec<Expr>,
    kinds: Vec<CongrArgKind>,
    k: &mut dyn FnMut(&mut MetaM<'_>, &[Expr], &[CongrArgKind]) -> MetaResult<T>,
) -> MetaResult<T> {
    if i >= xs.len() {
        return k(m, &eqs, &kinds);
    }
    let (x, y) = (xs[i].clone(), ys[i].clone());
    let x_type = lc::expr::cleanup_annotations(m.infer_type(x.clone())?);
    let y_type = lc::expr::cleanup_annotations(m.infer_type(y.clone())?);
    let name =
        lean_calls::init::meta::defs::append_index_after(N_E.get().clone(), Nat::small(i + 1));
    let (ty, kind) = if lc::expr::eqv(&x_type, &y_type) {
        (crate::app_builder::mk_eq(m, x, y)?, CongrArgKind::Eq)
    } else {
        (crate::app_builder::mk_heq(m, x, y)?, CongrArgKind::Heq)
    };
    m.with_local_decl(name, BinderInfo::Default, ty, |m, h| {
        let mut eqs = eqs;
        let mut kinds = kinds;
        eqs.push(h);
        kinds.push(kind);
        with_new_eqs(m, xs, ys, i + 1, eqs, kinds, k)
    })
}

fn binding_body(e: &Expr) -> Expr {
    lc::expr::binding_body_bang(e)
}

/// `mkHCongrWithArity.mkProof type`.
fn mk_proof(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Expr> {
    if let Some(p) = lc::util::recognizers::eq_q(ty).get() {
        return crate::app_builder::mk_eq_refl(m, p.snd().fst().clone());
    }
    if let Some(p) = lc::util::recognizers::heq_q(ty).get() {
        return crate::app_builder::mk_heq_refl(m, p.snd().fst().clone());
    }
    let ty0 = ty.clone();
    m.forall_telescope_reducing_aux(ty0, Some(1), true, false, |m, a, ty1| {
        let a = a[0].clone();
        let ty1c = ty1.clone();
        m.forall_telescope_reducing_aux(ty1c, Some(1), true, false, |m, b, motive| {
            let b = b[0].clone();
            let ty2 = lc::expr::instantiate1(&binding_body(&ty1), &a);
            let (bn, bd) = match motive.view() {
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    ..
                } => (binder_name.clone(), binder_type.clone()),
                _ => unreachable!("mkProof: a forall motive"),
            };
            m.with_local_decl(bn, BinderInfo::Default, bd, |m, eq_pr| {
                let ty3 = binding_body(&ty2);
                let motive2 = binding_body(&motive);
                let minor = mk_proof(m, &ty3)?;
                let mut major = eq_pr.clone();
                let et = m.infer_type(eq_pr.clone())?;
                let et = m.whnf(et)?;
                if lc::util::recognizers::is_h_eq(&et) {
                    major = crate::app_builder::mk_eq_of_heq(m, major, true)?;
                }
                let motive3 = crate::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![b.clone()]),
                    motive2,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                let rec = crate::app_builder::mk_eq_nd_rec(m, motive3, minor, major)?;
                crate::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![a.clone(), b.clone(), eq_pr]),
                    rec,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )
            })
        })
    })
}

/// `mkHCongr f`.
pub fn mk_hcongr(m: &mut MetaM<'_>, f: &Expr) -> MetaResult<CongrTheorem> {
    let info = crate::fun_info::exports::get_fun_info(m, f.clone(), lean_types::Option::none())?;
    let arity = info.param_info().len();
    mk_hcongr_with_arity(m, f, arity)
}

/// `String.isNat s` (v4.36): ASCII digits, with single underscores between digits as
/// separators, ending in a digit.
fn string_is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `isHCongrReservedNameSuffix s`: `s` is `hcongr_<n>`.
pub fn is_hcongr_reserved_name_suffix(s: &str) -> bool {
    match s.strip_prefix("hcongr_") {
        Some(rest) => string_is_nat(rest),
        None => false,
    }
}

/// `mkCongrSimp? f subsingletonInstImplicitRhs maxArgs?`: `mkCongrSimpCore?` over the
/// instantiated, annotation-free function's info and congruence kinds.
pub fn mk_congr_simp_q(
    m: &mut MetaM<'_>,
    f: Expr,
    subsingleton_inst_implicit_rhs: bool,
    max_args: Option<Nat>,
) -> MetaResult<Option<CongrTheorem>> {
    let f = lc::expr::cleanup_annotations(m.instantiate_mvars(f));
    let info = crate::fun_info::get_fun_info(m, &f, max_args)?;
    let kinds = get_congr_simp_kinds(m, &f, &info)?;
    let kinds: LArray<lean_types::Boxed<CongrArgKind>> =
        kinds.into_iter().map(lean_types::Boxed::new).collect();
    Ok(lc::meta::congr_theorems::mk_congr_simp_core_q(
        m,
        f,
        info,
        kinds,
        subsingleton_inst_implicit_rhs,
    )?
    .get()
    .cloned())
}

slean_core::static_name! {
    C_CONGR_THM = "congr.thm";
}

/// `PANIC at <decl> Lean.Meta.CongrTheorems:<line>:<col>: unreachable code has been reached`,
/// then `default` (a `MetaM` default throws the default exception).
fn congr_unreachable<T>(decl: &str, line: usize, col: usize) -> MetaResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at {decl} Lean.Meta.CongrTheorems:{line}:{col}: unreachable code has been reached"
    );
    let _: Nat = lean_calls::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        lean_obj::LString::new(&text),
    );
    Err(lc::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone())
}

/// The congruence theorem stored under the reserved name `thm_name` (realized first when not on
/// the current branch): its proof at `levels`, its type and its recorded argument kinds.
fn congr_theorem_for_reserved_name(
    m: &mut MetaM<'_>,
    thm_name: &Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    decl: &str,
    line: usize,
) -> MetaResult<Option<CongrTheorem>> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    if !lc::environment::contains_on_branch(&m.env(), thm_name) {
        lc::reserved_name_action::execute_reserved_name_action(m.inner_mut(), thm_name.clone())?;
    }
    let proof = Expr::r#const(thm_name.clone(), levels);
    let ty = m.infer_type(proof.clone())?;
    let ext = lc::meta::congr_theorems::CONGR_KINDS_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let kinds = lc::env_extension::find_q(
        lean_types::init::prelude::Inhabited::mk(LArray::new()),
        ext,
        m.env(),
        thm_name.clone(),
        &async_mode,
        0,
    );
    let Some(arg_kinds) = kinds.get().cloned() else {
        return congr_unreachable(decl, line, 8);
    };
    Ok(Some(CongrTheorem::mk(ty, proof, arg_kinds)))
}

/// `mkHCongrWithArityForConst? declName levels numArgs`: the reserved `hcongr_<numArgs>`
/// theorem of `declName`; none when anything fails.
pub fn mk_h_congr_with_arity_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    num_args: &Nat,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(
        decl_name,
        lean_obj::LString::new(&format!("hcongr_{num_args}")),
    );
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkHCongrWithArityForConst?",
                461,
            )
        },
        |_, _| Ok(None),
    )
}

/// `mkCongrSimpForConst? declName levels`: the reserved `congr_simp` theorem of `declName`; a
/// failure is traced (`congr.thm`) and gives none.
pub fn mk_congr_simp_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(decl_name, lean_obj::LString::new("congr_simp"));
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkCongrSimpForConst?",
                478,
            )
        },
        |m, ex| {
            if slean_core::rt::trace::is_tracing_enabled_for(m.inner(), C_CONGR_THM.get()) {
                let msg = m!(
                    "failed to generate `",
                    slean_core::rt::message::of_name(&thm_name),
                    "` ",
                    lc::exception::to_message_data(ex)
                );
                slean_core::rt::trace::add_trace(m, C_CONGR_THM.get(), msg)?;
            }
            Ok(None)
        },
    )
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    pub fn mk_congr_simp_q(
        m: &mut MetaM<'_>,
        f: Expr,
        subsingleton_inst_implicit_rhs: bool,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(super::mk_congr_simp_q(
            m,
            f,
            subsingleton_inst_implicit_rhs,
            max_args.get().cloned(),
        )?))
    }

    pub fn mk_h_congr_with_arity_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
        num_args: Nat,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_h_congr_with_arity_for_const_q(m, decl_name, levels, &num_args)?,
        ))
    }
    pub fn mk_congr_simp_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_congr_simp_for_const_q(m, decl_name, levels)?,
        ))
    }

    pub fn is_hcongr_reserved_name_suffix(s: lean_obj::LString) -> bool {
        super::is_hcongr_reserved_name_suffix(s.as_str())
    }
    use super::*;
    type Kinds = LArray<lean_types::Boxed<CongrArgKind>>;
    fn kinds(v: Vec<CongrArgKind>) -> Kinds {
        LArray::from_vec(v.into_iter().map(lean_types::Boxed::new).collect())
    }

    pub fn get_congr_simp_kinds(m: &mut MetaM<'_>, f: Expr, info: &FunInfo) -> MetaResult<Kinds> {
        Ok(kinds(super::get_congr_simp_kinds(m, &f, info)?))
    }
    pub fn get_congr_simp_kinds_for_arg_zero(
        m: &mut MetaM<'_>,
        info: &FunInfo,
    ) -> MetaResult<Kinds> {
        let _ = m;
        Ok(kinds(super::get_congr_simp_kinds_for_arg_zero(info)))
    }
    pub fn mk_hcongr_with_arity(m: &mut MetaM<'_>, f: Expr, n: Nat) -> MetaResult<CongrTheorem> {
        super::mk_hcongr_with_arity(m, &f, n.to_u64().unwrap_or(u64::MAX) as usize)
    }
    pub fn mk_hcongr(m: &mut MetaM<'_>, f: Expr) -> MetaResult<CongrTheorem> {
        super::mk_hcongr(m, &f)
    }
}
