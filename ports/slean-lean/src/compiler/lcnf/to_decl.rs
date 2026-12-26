//! Port of `Lean.Compiler.LCNF.ToDecl` (`src/Lean/Compiler/LCNF/ToDecl.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: a declaration of the environment as an LCNF `Decl`
//! (erased type, eta-expanded value, unsafe-rec version first, extern and `[init]` declarations as
//! `.extern`).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::name;
use crate::core::rt::views::ExprExt as _;
use crate::meta::basic::MetaOps as _;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    CodeView, Decl, DeclApi as _, DeclValue, FunDeclApi as _, Param, ParamApi as _, Signature,
    SignatureApi as _,
};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CompilerM, CoreM, MetaM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    fn is_unsafe_rec_name_q(n: &Name) -> lean_types::Option<Name> = "l_Lean_Compiler_isUnsafeRecName_x3f";
    fn mk_unsafe_rec_name(n: Name) -> Name = "l_Lean_Compiler_mkUnsafeRecName";
    fn get_extern_attr_data_q(env: LeanEnvironment, n: Name) -> lean_types::Option<lean_types::lean::compiler::extern_attr::ExternAttrData> =
        "l_Lean_getExternAttrData_x3f";
}

/// `getDeclInfo? declName`: the unsafe-rec version first.
pub fn get_decl_info_q(m: &CoreM<'_>, decl_name: &Name) -> Option<ConstantInfo> {
    let env = m.env().clone();
    let find = |n: Name| {
        crate::env::environment::find_q(env.clone(), n, false)
            .get()
            .cloned()
    };
    find(mk_unsafe_rec_name(decl_name.clone())).or_else(|| find(decl_name.clone()))
}

/// `declIsNotUnsafe declName`.
pub fn decl_is_not_unsafe(m: &CoreM<'_>, decl_name: &Name) -> bool {
    let env = m.env().clone();
    let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return true;
    };
    if crate::data::vocab::declaration::is_unsafe(&info) {
        return false;
    }
    if let ConstantInfoView::OpaqueInfo { .. } = info.view() {
        return crate::env::environment::find_q(env, mk_unsafe_rec_name(decl_name.clone()), false)
            .get()
            .is_none();
    }
    true
}

/// spec 023 FR131: whether the function `f` is defined by `partial_fixpoint`, or the compiler has made it of such a one: `f._redArg`, a copy
/// `f._at_…`. Its definition is `fun … => Lean.Order.fix …`, or a part of `f.mutual …`, which is that. What it gives if it ends says nothing
/// of what it is: by its definition it's something else where it never ends. A module that keeps the definition to itself says only that the
/// function calls itself, by `partial_fixpoint` or with a proof that it ends. So such a one may be by it, but if there's beside it what Lean
/// makes of such a proof: `f._f` for a structural recursion, `f._unary` or `f._mutual` for a well-founded one.
pub(crate) fn may_be_by_partial_fixpoint(env: &LeanEnvironment, f: &Name) -> bool {
    use crate::meta::completion_name::is_recursive_definition_core;
    let info = |f: &Name| {
        let info = crate::env::environment::find_q(env.clone(), f.clone(), false);
        info.get().cloned()
    };
    let mut f = f.clone();
    if info(&f).is_none()
        && let Some(of) = crate::compiler_ir::compiler::two_of_a_name::made_of(&f)
    {
        f = of;
    }
    let is_packed = |g: &Name| {
        let g = crate::meta_match::util::erase_macro_scopes(g);
        matches!(g.view(), NameView::Str { str, .. } if str.as_str() == "mutual")
    };
    // (the function, and the one that it's a part of)
    for _ in 0..2 {
        let of = info(&f);
        let of = of.as_ref().map(|info| info.view());
        match of {
            Some(ConstantInfoView::DefnInfo { val }) => match head(val.value()) {
                Some(g) if g == fix_name() => return true,
                Some(g) if is_packed(&g) => f = g,
                _ => return false,
            },
            None | Some(ConstantInfoView::AxiomInfo { .. }) => {
                return is_recursive_definition_core(env, &f) && !has_a_proof(env, &f);
            }
            _ => return false,
        }
    }
    false
}

/// Whether Lean has made something of a proof that the function `f`, which calls itself, ends ([`may_be_by_partial_fixpoint`]). What a module
/// keeps to itself is no constant for others, but its tables name it: `f._f` is reducible, `f._unary` and `f._mutual` call themselves.
fn has_a_proof(env: &LeanEnvironment, f: &Name) -> bool {
    use crate::env::reducibility_attrs::{get_reducibility_status_core, reducibility_status_in};
    use crate::meta::completion_name::{is_recursive_definition_core, is_recursive_definition_in};
    use lean_types::lean::reducibility_attrs::ReducibilityStatus;
    let module = crate::env::environment::module_idx_for(env, f);
    let of_f = |part: &str| {
        let part = Name::str(Name::anonymous(), LString::new(part));
        slean_init::core_data::init::prelude::name_append(f.clone(), part)
    };
    let calls_itself = |g: &Name| match &module {
        Some(m) => is_recursive_definition_in(env, m, g),
        None => is_recursive_definition_core(env, g),
    };
    let status = match &module {
        Some(m) => reducibility_status_in(env, m, &of_f("_f")),
        None => get_reducibility_status_core(env, &of_f("_f")),
    };
    if status == ReducibilityStatus::Reducible
        || calls_itself(&of_f("_unary"))
        || calls_itself(&of_f("_mutual"))
    {
        return true;
    }
    // (Of a `mutual` block only the first function has `_mutual` beside it. Functions whose code comes to each other are of one block.)
    let part = Name::str(Name::anonymous(), LString::new("_mutual"));
    let is_first = |g: &Name| {
        calls_itself(&slean_init::core_data::init::prelude::name_append(
            g.clone(),
            part.clone(),
        ))
    };
    let comes_to = |from: &Name| {
        let mut all: Vec<Name> = Vec::new();
        let mut left = vec![from.clone()];
        while let Some(g) = left.pop() {
            for h in calls_of(env, &g) {
                let is_there = module == crate::env::environment::module_idx_for(env, &h);
                if is_there && !all.contains(&h) {
                    all.push(h.clone());
                    left.push(h);
                }
            }
        }
        all
    };
    let of_f = comes_to(f);
    of_f.iter().any(|g| is_first(g) && comes_to(g).contains(f))
}

/// The functions that the code of `f` calls, where a module shows it.
fn calls_of(env: &LeanEnvironment, f: &Name) -> Vec<Name> {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::basic::{DeclValueView, Purity};
    let base = crate::lean_globals::lean::compiler::lcnf::phase_ext::BASE_EXT.get();
    let d = crate::compiler::lcnf::phase_ext::get_decl_core(
        Purity::Pure,
        env.clone(),
        base.as_obj(),
        f.clone(),
    );
    match d.get().map(|d| d.value().view()) {
        Some(DeclValueView::Code { code }) => {
            crate::compiler::lcnf::visibility::collect_used_decls(code)
        }
        _ => Vec::new(),
    }
}

/// The constant that a definition's value begins with, behind its parameters: `g` of `fun … => (g …).1 …`.
fn head(mut e: &Expr) -> Option<Name> {
    loop {
        e = match e.view() {
            ExprView::Lam { body, .. } => body,
            ExprView::App { r#fn, .. } => r#fn,
            ExprView::Proj { r#struct, .. } => r#struct,
            ExprView::Mdata { expr, .. } => expr,
            ExprView::Const { decl_name, .. } => return Some(decl_name.clone()),
            _ => return None,
        };
    }
}

/// `Lean.Order.fix`.
fn fix_name() -> Name {
    crate::compiler::closed!(
        Name,
        ["Lean", "Order", "fix"]
            .into_iter()
            .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
    )
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
pub(crate) fn run_meta<T>(
    core: &mut CoreM<'_>,
    f: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `paramsFromTypeBinders expr`.
fn params_from_type_binders(m: &mut CompilerM<'_>, expr: &Expr) -> Res<LArray<Param>> {
    let ignore_borrow = crate::data::data::options::get(
        m.inner().options(),
        crate::lean_globals::lean::compiler::options::COMPILER_IGNORE_BORROW_ANNOTATION.get(),
    );
    let mut params = Vec::new();
    let mut cur = expr.clone();
    loop {
        let next = match cur.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } => {
                let borrow = !ignore_borrow
                    && crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(
                        binder_type,
                    );
                params.push(crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    binder_name.clone(),
                    binder_type.clone(),
                    borrow,
                )?);
                body.clone()
            }
            _ => break,
        };
        cur = next;
    }
    Ok(LArray::from_vec(params))
}

fn mk_decl(
    name: Name,
    params: LArray<Param>,
    ty: Expr,
    value: DeclValue,
    level_params: lean_types::List<Name>,
    safe: bool,
    inline_attr: lean_types::Option<
        lean_types::Boxed<lean_types::lean::compiler::inline_attrs::InlineAttributeKind>,
    >,
) -> Decl {
    Decl::mk(
        Signature::mk(name, level_params, ty, params, safe),
        value,
        false,
        inline_attr,
    )
}

fn throw<T>(m: &mut CompilerM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    crate::compiler::lcnf::compiler_m::throw_error(m, msg)
}

/// `toDecl declName`. On Lean v4.33 and v4.34 Lean's compiled `toDecl` runs: its value
/// preprocessing and its `toLCNF` (whose module is held there) differ from v4.35's (spec 036 FR4).
pub fn to_decl(m: &mut CompilerM<'_>, decl_name: Name) -> Res<Decl> {
    to_decl_port(m, decl_name)
}

/// `toDecl declName`, ported (v4.35 on).
fn to_decl_port(m: &mut CompilerM<'_>, decl_name: Name) -> Res<Decl> {
    let decl_name = is_unsafe_rec_name_q(&decl_name)
        .get()
        .cloned()
        .unwrap_or(decl_name);
    let Some(info) = get_decl_info_q(m.inner(), &decl_name) else {
        let msg = crate::m!(
            "declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` not found"
        );
        return throw(m, msg);
    };
    let safe = decl_is_not_unsafe(m.inner(), &decl_name);
    let env = m.inner().env().clone();
    let inline_attr = crate::compiler_ir::compiler::inline_attrs::get_inline_attribute_q(
        env.clone(),
        decl_name.clone(),
    );
    let level_params = crate::data::vocab::declaration::level_params(&info);
    let info_type = crate::data::vocab::declaration::ci_type(&info);
    if let Some(extern_data) = get_extern_attr_data_q(env.clone(), decl_name.clone())
        .get()
        .cloned()
    {
        let ty = run_meta(m.inner_mut(), |mm| {
            crate::compiler::lcnf::types::to_lcnf_type(mm, info_type.clone())
        })?;
        let params = params_from_type_binders(m, &ty)?;
        return Ok(mk_decl(
            decl_name,
            params,
            ty,
            DeclValue::r#extern(extern_data),
            level_params,
            safe,
            inline_attr,
        ));
    }
    if crate::compiler_ir::compiler::init_attr::has_init_attr(env.clone(), decl_name.clone()) {
        let ty = run_meta(m.inner_mut(), |mm| {
            crate::compiler::lcnf::types::to_lcnf_type(mm, info_type.clone())
        })?;
        let params = params_from_type_binders(m, &ty)?;
        let ext =
            lean_types::lean::compiler::extern_attr::ExternAttrData::mk(lean_types::List::nil());
        return Ok(mk_decl(
            decl_name,
            params,
            ty,
            DeclValue::r#extern(ext),
            level_params,
            safe,
            inline_attr,
        ));
    }
    let Some(value) = crate::data::vocab::declaration::value_q(info.clone(), true)
        .get()
        .cloned()
    else {
        let msg = crate::m!(
            "declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` does not have a value"
        );
        return throw(m, msg);
    };
    let (ty, value) = run_meta(m.inner_mut(), |mm| {
        let ty = crate::compiler::lcnf::types::to_lcnf_type(mm, info_type.clone())?;
        // `lambdaTelescope value fun xs body => do mkLambdaFVars xs (' etaExpand body)`.
        let value = crate::meta::imports::lambda_telescope_imp(
            mm,
            value,
            true,
            false,
            true,
            false,
            None,
            false,
            |mm, xs, body| {
                let body = crate::meta::basic_misc::exports::eta_expand(mm, body)?;
                let xs = LArray::from_vec(xs.to_vec());
                crate::meta::binding::exports::mk_lambda_fvars(
                    mm,
                    &xs,
                    body,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            },
        )?;
        let value = replace_logic_constants(mm.core_mut(), value)?;
        let value = macro_inline(mm.core_mut(), value)?;
        let value = inline_matchers(mm.core_mut(), value)?;
        let value = macro_inline(mm.core_mut(), value)?;
        Ok((ty, value))
    })?;
    let code = crate::compiler::lcnf::to_lcnf::to_lcnf(m, value, ty.clone())?;
    let mut decl = match code.view() {
        CodeView::Fun { decl: fd, k, .. } if matches!(k.view(), CodeView::Return { .. }) => {
            let fd = fd.clone();
            crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                &fd,
                false,
            )?;
            mk_decl(
                decl_name,
                fd.params().clone(),
                ty,
                DeclValue::code(fd.value().clone()),
                level_params,
                safe,
                inline_attr,
            )
        }
        _ => mk_decl(
            decl_name,
            LArray::new(),
            ty,
            DeclValue::code(code.clone()),
            level_params,
            safe,
            inline_attr,
        ),
    };
    // `toLCNF` may eta-reduce simple declarations.
    decl = crate::compiler::lcnf::bind::entries::decl_eta_expand(m, decl)?;
    let opts = m.inner().options().clone();
    if crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::compiler::options::COMPILER_IGNORE_BORROW_ANNOTATION.get(),
    ) {
        let mut ps = Vec::new();
        for p in decl.to_signature().params().iter() {
            ps.push(
                crate::compiler::lcnf::compiler_m_ports::entries::update_param_borrow_imp(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    p.clone(),
                    false,
                )?,
            );
        }
        let sig = decl
            .to_signature()
            .clone()
            .with_params(LArray::from_vec(ps));
        decl = decl.with_to_signature(sig);
    }
    let env = m.inner().env().clone();
    if crate::compiler_ir::compiler::export_attr::is_export(env, decl.to_signature().name().clone())
        && decl.to_signature().params().iter().any(|p| p.borrow())
    {
        let msg = crate::m!(
            " Declaration ",
            decl.to_signature().name().clone(),
            " is marked as `export` but some of its parameters have borrow annotations.\n Consider using `set_option compiler.ignoreBorrowAnnotation true in` to suppress the borrow annotations in its type.\n If the declaration is part of an `export`/`extern` pair make sure to also suppress the annotations at the `extern` declaration."
        );
        return throw(m, msg);
    }
    Ok(decl)
}

/// `Lean.Compiler.LCNF.macroInline e` (src/Lean/Compiler/LCNF/ToDecl.lean, v4.34.1): inline
/// constants tagged with `[macro_inline]` occurring in `e`.
pub fn macro_inline(m: &mut CoreM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::transform::{Step, core_done, core_transform};
    let mut pre = |m: &mut CoreM<'_>, e: &Expr| -> Res<Step> {
        let f = e.get_app_fn();
        let ExprView::Const { decl_name, us } = f.view() else {
            return Ok(Step::Continue(None));
        };
        let (decl_name, us) = (decl_name.clone(), us.clone());
        let env = m.env().clone();
        if !crate::compiler_ir::compiler::inline_attrs::has_macro_inline_attribute(
            env,
            decl_name.clone(),
        ) {
            return Ok(Step::Continue(None));
        }
        let info = crate::core::rt::monad_env::get_const_info(m, decl_name)?;
        let val = crate::env::core_m_ops::instantiate_value_level_params(m, &info, us, false)?;
        let args = LArray::from_vec(e.get_app_args());
        Ok(Step::Visit(crate::data::vocab::expr2::beta(val, args)))
    };
    core_transform(m, &e, &mut pre, &mut core_done)
}

/// `mkLambdaFVars xs e` with Lean's defaults.
fn lambda_fvars(m: &mut MetaM<'_>, xs: Vec<Expr>, e: Expr) -> Res<Expr> {
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `normalizeAlt e numParams` (src/Lean/Compiler/LCNF/ToDecl.lean, v4.34.1).
fn normalize_alt(m: &mut MetaM<'_>, e: Expr, num_params: usize) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::BinderInfo;
    let e0 = e.clone();
    crate::meta::imports::lambda_telescope_imp(
        m,
        e,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, xs, body| {
            if xs.len() == num_params {
                return Ok(e0);
            }
            if xs.len() > num_params {
                let body = lambda_fvars(m, xs[num_params..].to_vec(), body)?;
                let n = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), name(&["_k"]))?;
                let ty = crate::meta::imports::infer_type(m, body.clone())?;
                let body = m.with_let_decl(n, ty, body, false, 0, |m, x| {
                    crate::meta::binding::exports::mk_let_fvars(
                        m,
                        &LArray::from_vec(vec![x.clone()]),
                        x,
                        true,
                        true,
                        BinderInfo::Implicit,
                    )
                })?;
                return lambda_fvars(m, xs[..num_params].to_vec(), body);
            }
            // spec 023 FR120: the body, under the lambdas that are there. (Lean eta-expands `e`, whose own lambdas take the
            // new variables then, before 4.38: lean4#17004.)
            let ty = crate::meta::imports::infer_type(m, body.clone())?;
            let missing = Some(num_params - xs.len());
            let body = m.forall_telescope_reducing_aux(ty, missing, false, false, |m, ys, _| {
                let applied = crate::data::vocab::expr::mk_app_n(
                    body.clone(),
                    &LArray::from_vec(ys.to_vec()),
                );
                lambda_fvars(m, ys.to_vec(), applied)
            })?;
            lambda_fvars(m, xs.to_vec(), body)
        },
    )
}

/// `inlineMatchers.inlineMatcher i args letFVars`.
fn inline_matcher_aux(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    us: &lean_types::List<lean_types::lean::level::Level>,
    first_alt: usize,
    alt_num_params: &[usize],
    i: usize,
    mut args: Vec<Expr>,
    mut let_fvars: Vec<Expr>,
) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::BinderInfo;
    if i < alt_num_params.len() {
        let alt_idx = i + first_alt;
        let alt = normalize_alt(m, args[alt_idx].clone(), alt_num_params[i])?;
        let n = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), name(&["_alt"]))?;
        let ty = crate::meta::imports::infer_type(m, alt.clone())?;
        m.with_let_decl(n, ty, alt, false, 0, |m, x| {
            args[alt_idx] = x.clone();
            let_fvars.push(x);
            inline_matcher_aux(
                m,
                decl_name,
                us,
                first_alt,
                alt_num_params,
                i + 1,
                args,
                let_fvars,
            )
        })
    } else {
        let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
        let value = crate::env::core_m_ops::instantiate_value_level_params(
            m.core_mut(),
            &info,
            us.clone(),
            false,
        )?;
        let value = crate::data::vocab::expr2::beta(value, LArray::from_vec(args));
        crate::meta::binding::exports::mk_let_fvars(
            m,
            &LArray::from_vec(let_fvars),
            value,
            true,
            true,
            BinderInfo::Implicit,
        )
    }
}

/// `Lean.Compiler.LCNF.inlineMatchers e` (src/Lean/Compiler/LCNF/ToDecl.lean, v4.34.1).
pub fn inline_matchers(m: &mut CoreM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use crate::meta::transform::{Step, meta_done, transform};
    use crate::meta_match::match_::matcher_info as mi;
    run_meta(m, |mm| {
        let mut pre = |mm: &mut MetaM<'_>, e: &Expr| -> Res<Step> {
            let f = e.get_app_fn();
            let ExprView::Const { decl_name, us } = f.view() else {
                return Ok(Step::Continue(None));
            };
            let (decl_name, us) = (decl_name.clone(), us.clone());
            let env = mm.core().env().clone();
            if let Some(info) = mi::get_matcher_info_core_q(&env, &decl_name) {
                let arity = mi::arity(&info);
                let num_args = e.get_app_num_args();
                if arity < num_args {
                    return Ok(Step::Continue(None));
                } else if arity > num_args {
                    let ty = crate::meta::imports::infer_type(mm, e.clone())?;
                    let e0 = e.clone();
                    let expanded = mm.forall_telescope_reducing_aux(
                        ty,
                        Some(arity - num_args),
                        false,
                        false,
                        |mm, xs, _| {
                            let applied = crate::data::vocab::expr::mk_app_n(
                                e0.clone(),
                                &LArray::from_vec(xs.to_vec()),
                            );
                            lambda_fvars(mm, xs.to_vec(), applied)
                        },
                    )?;
                    return Ok(Step::Visit(expanded));
                } else {
                    let args = e.get_app_args();
                    let alt_num_params = mi::alt_num_params(&info);
                    let first_alt = mi::get_first_alt_pos(&info).min(args.len());
                    let inlined = inline_matcher_aux(
                        mm,
                        &decl_name,
                        &us,
                        first_alt,
                        &alt_num_params,
                        0,
                        args,
                        Vec::new(),
                    )?;
                    return Ok(Step::Visit(inlined));
                }
            }
            if mi::is_matcher_like_core(&env, &decl_name) {
                let info = crate::core::rt::monad_env::get_const_info(mm, decl_name)?;
                let value = crate::env::core_m_ops::instantiate_value_level_params(
                    mm.core_mut(),
                    &info,
                    us,
                    false,
                )?;
                let args = LArray::from_vec(e.get_app_args());
                return Ok(Step::Visit(crate::data::vocab::expr2::beta(value, args)));
            }
            Ok(Step::Continue(None))
        };
        transform(mm, &e, &mut pre, &mut meta_done, false, false)
    })
}

/// `replaceLogicConstants value` (src/Lean/Compiler/LCNF/ToDecl.lean, v4.34.1).
fn replace_logic_constants(m: &mut CoreM<'_>, value: Expr) -> Res<Expr> {
    use crate::meta::transform::{Step, core_done, core_transform};
    let mut pre = |m: &mut CoreM<'_>, e: &Expr| -> Res<Step> {
        let ExprView::Const { decl_name, us } = e.view() else {
            return Ok(Step::Continue(None));
        };
        let e2 = match is_unsafe_rec_name_q(decl_name).get() {
            Some(safe) => Expr::r#const(safe.clone(), us.clone()),
            None => e.clone(),
        };
        let env = m.env().clone();
        let replaced = crate::compiler_ir::compiler::c_simp_attr::replace_constant_q(m, env, &e2)?
            .get()
            .cloned()
            .unwrap_or(e2);
        Ok(Step::Done(replaced))
    };
    core_transform(m, &value, &mut pre, &mut core_done)
}

/// Port entries of `Lean.Compiler.LCNF.ToDecl`.
pub mod entries {
    use super::*;

    /// `macroInline`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.macroInline", boxed)]
    pub fn macro_inline(m: &mut CoreM<'_>, e: Expr) -> Res<Expr> {
        super::macro_inline(m, e)
    }
    /// `inlineMatchers`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.inlineMatchers", boxed)]
    pub fn inline_matchers(m: &mut CoreM<'_>, e: Expr) -> Res<Expr> {
        super::inline_matchers(m, e)
    }
    /// `getDeclInfo?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getDeclInfo?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn get_decl_info_q(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> Res<lean_types::Option<ConstantInfo>> {
        Ok(match super::get_decl_info_q(m, &decl_name) {
            Some(i) => lean_types::Option::some(i),
            None => lean_types::Option::none(),
        })
    }
    /// `declIsNotUnsafe`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.declIsNotUnsafe", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn decl_is_not_unsafe(m: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
        Ok(super::decl_is_not_unsafe(m, &decl_name))
    }
    /// `toDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.toDecl", boxed)]
    pub fn to_decl(m: &mut CompilerM<'_>, decl_name: Name) -> Res<Decl> {
        super::to_decl(m, decl_name)
    }
}
