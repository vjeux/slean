//! Port of Lean v4.36.0's `src/Lean/Meta/WrapInstance.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `wrapInstance`, which rebuilds an instance (from `inferInstanceAs` or a
//! `deriving` handler) at its expected type: constructor fields re-wrapped recursively, existing
//! instances reused for sub-instances and inherited fields, data fields and non-constructor
//! instances moved into auxiliary definitions, proofs into auxiliary theorems.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstructorValApi as _, InductiveValApi as _,
};
use lean_types::lean::metavar_context::MetavarDeclApi as _;
use lean_types::lean::structure::{StructureFieldInfoApi as _, StructureParentInfoApi as _};

type R<T> = MetaResult<T>;

crate::static_name! {
    C_WRAP = "Meta.wrapInstance";
    O_WRAP_REUSE = "backward.inferInstanceAs.wrap.reuseSubInstances";
    O_WRAP_INSTANCES = "backward.inferInstanceAs.wrap.instances";
    O_WRAP_DATA = "backward.inferInstanceAs.wrap.data";
    N_SELF = "self";
    N_AUX = "_aux";
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn trace(m: &mut MetaM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing_enabled_for(m.inner(), C_WRAP.get()) {
        add_trace(m, C_WRAP.get(), msg())?;
    }
    Ok(())
}

fn opt(m: &MetaM<'_>, name: &Name) -> bool {
    crate::data::data::options::get_bool(m.options(), name, true)
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `getFieldOrigin structName field`.
pub fn get_field_origin(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    field: &Name,
) -> R<(Name, lean_types::lean::structure::StructureFieldInfo)> {
    let env = m.env();
    for parent in
        crate::env::structure::get_structure_parent_info(env.clone(), struct_name.clone()).iter()
    {
        let p = parent.struct_name().clone();
        if crate::env::structure::find_field_q(env.clone(), p.clone(), field)
            .get()
            .is_some()
        {
            return get_field_origin(m, &p, field);
        }
    }
    let Some(fi) = crate::env::structure::get_field_info_q(env, struct_name.clone(), field.clone())
        .get()
        .cloned()
    else {
        return throw(
            m,
            m!(
                "no such field ",
                crate::core::rt::message::of_name(field),
                " in ",
                crate::core::rt::message::of_name(struct_name)
            ),
        );
    };
    Ok((struct_name.clone(), fi))
}

/// `getParentStructType? structName parentStructName structType`.
pub fn get_parent_struct_type_q(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    parent_struct_name: &Name,
    struct_type: &Expr,
) -> R<Option<Expr>> {
    let env = m.env();
    let Some(path) = crate::env::structure::get_path_to_base_structure_q(
        env,
        parent_struct_name,
        struct_name.clone(),
    )
    .get()
    .cloned() else {
        return Ok(None);
    };
    m.with_local_decl(
        N_SELF.get().clone(),
        BinderInfo::Default,
        struct_type.clone(),
        |m, self_| {
            let mut proj = self_.clone();
            for proj_fn in path.iter() {
                let t = m.infer_type(proj.clone())?;
                let ty = m.whnf(t)?;
                let ExprView::Const { us, .. } = ty.get_app_fn().view() else {
                    trace(m, || m!("could not reduce type `", ty.clone(), "`"))?;
                    return Ok(None);
                };
                let us = us.clone();
                let params = ty.get_app_args();
                proj = Expr::app(app_n(Expr::r#const(proj_fn.clone(), us), &params), proj);
            }
            let t = m.infer_type(proj)?;
            let proj_ty = m.whnf(t)?;
            let ExprView::Fvar { fvar_id } = self_.view() else {
                unreachable!("a local declaration")
            };
            if crate::data::vocab::expr2::contains_fvar(&proj_ty, fvar_id) {
                trace(m, || {
                    m!(
                        "parent type depends on instance fields",
                        crate::core::rt::message::indent_expr(&proj_ty)
                    )
                })?;
                return Ok(None);
            }
            Ok(Some(proj_ty))
        },
    )
}

/// `etaStructExpand? e`.
pub fn eta_struct_expand_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Expr>> {
    if crate::meta::dec_level::is_constructor_app_q(m, e)?.is_some() {
        return Ok(None);
    }
    let t = m.infer_type(e.clone())?;
    let t = m.whnf(t)?;
    let e_type = m.instantiate_mvars(t);
    let ExprView::Const {
        decl_name: induct_name,
        us,
    } = e_type.get_app_fn().view()
    else {
        return Ok(None);
    };
    let (induct_name, us) = (induct_name.clone(), us.clone());
    let env = m.env();
    if !crate::env::structure::is_structure(env.clone(), induct_name.clone()) {
        return Ok(None);
    }
    if !crate::env::structure::is_non_rec_structure(env.clone(), induct_name.clone()) {
        return Ok(None);
    }
    if crate::meta::infer_type::is_prop(m, &e_type)? {
        return Ok(None);
    }
    let iv = match crate::meta::imports::environment_find_q(&env, &induct_name)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::InductInfo { val }) => val.clone(),
        _ => {
            return throw(
                m,
                m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(
                        induct_name.clone(),
                        false
                    ),
                    "` is not an inductive type"
                ),
            );
        }
    };
    let Some(ctor_name) = iv.ctors().iter().next().cloned() else {
        return Ok(None);
    };
    let ctor = match crate::meta::imports::environment_find_q(&env, &ctor_name)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
        _ => {
            return throw(
                m,
                m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(
                        ctor_name.clone(),
                        false
                    ),
                    "` is not a constructor"
                ),
            );
        }
    };
    let num_params = usize_of(ctor.num_params());
    let params: Vec<Expr> = e_type.get_app_args().into_iter().take(num_params).collect();
    let struct_info = crate::env::structure::get_structure_info_q(env, induct_name.clone());
    let mut result = app_n(Expr::r#const(ctor_name, us.clone()), &params);
    for i in 0..usize_of(ctor.num_fields()) {
        let proj_fn = struct_info.get().and_then(|si| {
            crate::env::structure::get_proj_fn_q(si, &Nat::small(i))
                .get()
                .cloned()
        });
        let proj = match proj_fn {
            Some(f) => Expr::app(app_n(Expr::r#const(f, us.clone()), &params), e.clone()),
            None => Expr::proj(induct_name.clone(), Nat::small(i), e.clone()),
        };
        result = Expr::app(result, proj);
    }
    Ok(Some(result))
}

/// Whether the reuse checks' `isDefEq new arg` and `isDefEq proj arg` run without exporting too
/// (`withoutExporting (when := !exposeAux)`): from v4.36; v4.35 and earlier run them as they are
/// (spec 036 FR5).
const DEFEQ_WITHOUT_EXPORTING: bool = true;

/// `withoutExporting (when := w) k` in `MetaM`.
fn without_exporting<T>(
    m: &mut MetaM<'_>,
    when: bool,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    if !when {
        return k(m);
    }
    crate::meta::imports::without_exporting(m, k)
}

/// `setReducibilityStatus n s` in `MetaM` (`modifyEnv`, global, no namespace).
fn set_reducibility_status(m: &mut MetaM<'_>, n: &Name, s: u8) {
    let n = n.clone();
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::reducibility_attrs::set_reducibility_status_core(
            env,
            n,
            lean_types::lean::reducibility_attrs::ReducibilityStatus::from_repr(s),
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            Name::anonymous(),
        )
    });
}

const IMPLICIT_REDUCIBLE: u8 = 3;
const SEMIREDUCIBLE: u8 = 1;

struct Flags {
    compile: bool,
    log_compile_errors: bool,
    is_meta: bool,
    expose_aux: bool,
}

/// An auxiliary definition for `value : ty` (non-constructor instances and data fields).
fn wrap_aux_definition(
    m: &mut MetaM<'_>,
    flags: &Flags,
    ty: &Expr,
    value: &Expr,
    value_ty: &Expr,
    inline: bool,
) -> R<Expr> {
    let name = crate::meta::imports::mk_aux_decl_name(m, N_AUX.get().clone())?;
    let wrapped = without_exporting(m, !flags.expose_aux, |m| {
        crate::meta::closure::mk_aux_definition(m, &name, ty, value, false, false, true)
    })?;
    let implicit_eq = m.with_transparency(TransparencyMode::Implicit, |m| {
        m.is_def_eq(ty.clone(), value_ty.clone())
    })?;
    set_reducibility_status(
        m,
        &name,
        if implicit_eq {
            IMPLICIT_REDUCIBLE
        } else {
            SEMIREDUCIBLE
        },
    );
    if inline {
        // `setInlineAttribute name` (`.inline`).
        crate::meta::basic_misc::exports::set_inline_attribute(
            m,
            name.clone(),
            lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
        )?;
    }
    if flags.is_meta {
        let n = name.clone();
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::compiler_ir::compiler::meta_attr::mark_meta(env, n)
        });
    }
    if flags.compile {
        crate::env::core_m_ops::compile_decls(
            m.core_mut(),
            LArray::from_vec(vec![name.clone()]),
            flags.log_compile_errors,
        )?;
    }
    crate::env::core_m_ops::core_enable_realizations_for_const(m.core_mut(), name)?;
    Ok(wrapped)
}

/// `wrapInstance.go inst expectedType isEta`.
fn go(
    m: &mut MetaM<'_>,
    flags: &Flags,
    inst: &Expr,
    expected_type: &Expr,
    is_eta: bool,
) -> R<Option<Expr>> {
    let msg = m!("type: ", expected_type.clone());
    with_trace_node(
        m,
        C_WRAP.get(),
        default_trace_result,
        move |_, _| Ok(msg),
        |m| go_core(m, flags, inst, expected_type, is_eta),
        true,
        "",
    )
}

fn go_core(
    m: &mut MetaM<'_>,
    flags: &Flags,
    inst: &Expr,
    expected_type: &Expr,
    is_eta: bool,
) -> R<Option<Expr>> {
    let Some(class_name) = m.is_class(expected_type.clone())? else {
        return Ok(Some(inst.clone()));
    };
    trace(m, || {
        m!("class is ", crate::core::rt::message::of_name(&class_name))
    })?;
    if crate::meta::infer_type::is_prop(m, expected_type)? {
        if opt(m, O_WRAP_INSTANCES.get()) {
            let lemma = crate::meta::closure::mk_aux_theorem(
                m,
                expected_type,
                inst,
                true,
                lean_types::Option::none(),
                true,
            )?;
            return Ok(Some(lemma));
        }
        return Ok(Some(inst.clone()));
    }
    if let ExprView::Const { decl_name, .. } = inst.get_app_fn().view() {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, decl_name, flags.is_meta)?;
    }
    let w = m.whnf(inst.clone())?;
    let f = w.get_app_fn().clone();
    let args = w.get_app_args();
    let ctor = match f.view() {
        ExprView::Const { decl_name, .. } => {
            let n = decl_name.clone();
            match crate::meta::imports::environment_find_q(&m.env(), &n) {
                Some(c) => match c.view() {
                    ConstantInfoView::CtorInfo { val } => Some(val.clone()),
                    _ => None,
                },
                None => {
                    return crate::meta::imports::throw_unknown_constant(m, n)
                        .map(|_: lean_obj::Obj| None);
                }
            }
        }
        _ => None,
    };
    let Some(ci) = ctor else {
        trace(m, || {
            m!("did not reduce to constructor application: ", inst.clone())
        })?;
        let inst_type = m.infer_type(inst.clone())?;
        if m.is_def_eq(expected_type.clone(), inst_type.clone())? {
            return Ok(Some(inst.clone()));
        }
        if opt(m, O_WRAP_REUSE.get()) {
            if let Some(e2) = eta_struct_expand_q(m, inst)? {
                if let Some(i2) = go(m, flags, &e2, expected_type, true)? {
                    return Ok(Some(i2));
                }
            }
        }
        if opt(m, O_WRAP_INSTANCES.get()) {
            let wrapped = wrap_aux_definition(m, flags, expected_type, inst, &inst_type, false)?;
            return Ok(Some(wrapped));
        }
        return Ok(Some(inst.clone()));
    };
    let ft = m.infer_type(f.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m,
        ft,
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let mvars: Vec<Expr> = r.fst().iter().cloned().collect();
    let cls = r.snd().snd().clone();
    if args.len() != mvars.len() {
        let msg = m!(
            "wrapInstance: incorrect number of arguments for constructor application `",
            f.clone(),
            "`: ",
            crate::meta::app_builder::msg_exprs(&args)
        );
        return throw(m, msg);
    }
    let ci_name = lean_types::lean::declaration::ConstantValApi::name(ci.to_constant_val()).clone();
    if !m.is_def_eq(expected_type.clone(), cls)? {
        let msg = m!(
            "wrapInstance: `",
            expected_type.clone(),
            "` does not unify with the conclusion of `",
            crate::data::vocab::message_format::of_const_name_port(ci_name, false),
            "`"
        );
        return throw(m, msg);
    }
    let mut is_eta = is_eta;
    for i in usize_of(ci.num_params())..args.len() {
        let ExprView::Mvar { mvar_id } = mvars[i].view() else {
            continue;
        };
        let mvar_id = mvar_id.clone();
        let mvar_decl = m.get_mvar_decl(&mvar_id)?;
        let arg_expected_type = m.instantiate_mvars(mvar_decl.r#type().clone());
        let arg = args[i].clone();
        if crate::meta::infer_type::is_prop(m, &arg_expected_type)? {
            let arg_type = m.infer_type(arg.clone())?;
            if m.is_def_eq(arg_expected_type.clone(), arg_type.clone())? {
                crate::meta::imports::mvar_id_assign(m, mvar_id, arg)?;
            } else {
                trace(m, || {
                    m!(
                        "proof field ",
                        i.to_string(),
                        " does not have expected type ",
                        arg_expected_type.clone(),
                        " but ",
                        arg_type.clone(),
                        ", wrapping in auxiliary theorem: ",
                        arg.clone()
                    )
                })?;
                let lemma = crate::meta::closure::mk_aux_theorem(
                    m,
                    &arg_expected_type,
                    &arg,
                    true,
                    lean_types::Option::none(),
                    true,
                )?;
                crate::meta::imports::mvar_id_assign(m, mvar_id, lemma)?;
            }
            continue;
        }
        if m.is_class(arg_expected_type.clone())?.is_some() {
            if opt(m, O_WRAP_REUSE.get()) {
                // `try … catch _ => pure ()`.
                let attempt = (|| -> R<bool> {
                    let synth = crate::meta::synth_instance::try_synth_instance(
                        m,
                        arg_expected_type.clone(),
                        None,
                    )?;
                    if let crate::meta::basic::LOption::Some(new) = synth {
                        let ok = without_exporting(
                            m,
                            !flags.expose_aux && DEFEQ_WITHOUT_EXPORTING,
                            |m| {
                                m.with_transparency(TransparencyMode::Default, |m| {
                                    m.is_def_eq(new.clone(), arg.clone())
                                })
                            },
                        )?;
                        if ok {
                            trace(m, || m!("using existing instance ", new.clone()))?;
                            crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), new)?;
                            return Ok(true);
                        }
                    }
                    Ok(false)
                })();
                match attempt {
                    Ok(true) => {
                        is_eta = false;
                        continue;
                    }
                    Ok(false) => {}
                    Err(ex) => {
                        if !crate::meta::meta_basic::caught(&ex) {
                            return Err(ex);
                        }
                    }
                }
            }
            if is_eta {
                if let Some(arg2) = eta_struct_expand_q(m, &arg)? {
                    if let Some(i2) = go(m, flags, &arg2, &arg_expected_type, true)? {
                        crate::meta::imports::mvar_id_assign(m, mvar_id, i2)?;
                        is_eta = false;
                        continue;
                    }
                }
            }
            let i2 = go(m, flags, &arg, &arg_expected_type, false)?;
            let Some(i2) = i2 else {
                // `(← go …).get!` on `none`.
                return crate::meta::imports::panic_meta(
                    m,
                    "_private.Lean.Meta.WrapInstance.0.Lean.Meta.wrapInstance.go",
                    "Init.Data.Option.BasicAux",
                    16,
                    14,
                    "value is none",
                );
            };
            crate::meta::imports::mvar_id_assign(m, mvar_id, i2)?;
            continue;
        }
        if is_eta {
            return Ok(None);
        }
        if opt(m, O_WRAP_REUSE.get()) {
            let user_name = mvar_decl.user_name().clone();
            let (base_class_name, field_info) = get_field_origin(m, &class_name, &user_name)?;
            if base_class_name != class_name {
                trace(m, || {
                    m!(
                        "found inherited field `",
                        crate::core::rt::message::of_name(&user_name),
                        "` from parent `",
                        crate::core::rt::message::of_name(&base_class_name),
                        "`"
                    )
                })?;
                if let Some(base_ty) =
                    get_parent_struct_type_q(m, &class_name, &base_class_name, expected_type)?
                {
                    let attempt = (|| -> R<bool> {
                        if let crate::meta::basic::LOption::Some(existing) =
                            crate::meta::synth_instance::try_synth_instance(
                                m,
                                base_ty.clone(),
                                None,
                            )?
                        {
                            let proj = crate::meta::app_builder::exports::mk_projection(
                                m,
                                existing.clone(),
                                field_info.field_name().clone(),
                            )?;
                            let ok = without_exporting(
                                m,
                                !flags.expose_aux && DEFEQ_WITHOUT_EXPORTING,
                                |m| {
                                    m.with_transparency(TransparencyMode::Default, |m| {
                                        m.is_def_eq(proj.clone(), arg.clone())
                                    })
                                },
                            )?;
                            if ok {
                                trace(m, || {
                                    m!(
                                        "using projection of existing instance `",
                                        existing.clone(),
                                        "`"
                                    )
                                })?;
                                crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), proj)?;
                                return Ok(true);
                            }
                        }
                        trace(m, || {
                            m!(
                                "did not find existing instance for `",
                                crate::core::rt::message::of_name(&base_class_name),
                                "`"
                            )
                        })?;
                        Ok(false)
                    })();
                    match attempt {
                        Ok(true) => continue,
                        Ok(false) => {}
                        Err(ex) => {
                            if !crate::meta::meta_basic::caught(&ex) {
                                return Err(ex);
                            }
                            let emsg = crate::env::exception::to_message_data(ex);
                            trace(m, || {
                                m!(
                                    "error when attempting to reuse existing instance for `",
                                    crate::core::rt::message::of_name(&base_class_name),
                                    "`: ",
                                    emsg
                                )
                            })?;
                        }
                    }
                }
            }
        }
        if opt(m, O_WRAP_DATA.get()) {
            let arg_type = m.infer_type(arg.clone())?;
            if m.is_def_eq(arg_expected_type.clone(), arg_type.clone())? {
                crate::meta::imports::mvar_id_assign(m, mvar_id, arg)?;
            } else {
                let wrapped =
                    wrap_aux_definition(m, flags, &arg_expected_type, &arg, &arg_type, true)?;
                crate::meta::imports::mvar_id_assign(m, mvar_id, wrapped)?;
            }
        } else {
            crate::meta::imports::mvar_id_assign(m, mvar_id, arg)?;
        }
    }
    let mut new_args = Vec::with_capacity(mvars.len());
    for mv in &mvars {
        new_args.push(m.instantiate_mvars(mv.clone()));
    }
    Ok(Some(app_n(f, &new_args)))
}

/// `wrapInstance inst expectedType compile logCompileErrors isMeta exposeAux`.
pub fn wrap_instance(
    m: &mut MetaM<'_>,
    inst: &Expr,
    expected_type: &Expr,
    compile: bool,
    log_compile_errors: bool,
    is_meta: bool,
    expose_aux: bool,
) -> R<Expr> {
    let flags = Flags {
        compile,
        log_compile_errors,
        is_meta,
        expose_aux,
    };
    m.with_transparency(TransparencyMode::Instances, |m| {
        match go(m, &flags, inst, expected_type, false)? {
            Some(e) => Ok(e),
            None => crate::meta::imports::panic_meta(
                m,
                "Lean.Meta.wrapInstance",
                "Init.Data.Option.BasicAux",
                16,
                14,
                "value is none",
            ),
        }
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.getFieldOrigin", boxed)]
    pub fn get_field_origin(
        m: &mut MetaM<'_>,
        struct_name: Name,
        field: Name,
    ) -> R<lean_types::Prod<Name, lean_types::lean::structure::StructureFieldInfo>> {
        let (n, fi) = super::get_field_origin(m, &struct_name, &field)?;
        Ok(lean_types::Prod::new(n, fi))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.WrapInstance.0.Lean.Meta.getParentStructType?",
        boxed
    )]
    pub fn get_parent_struct_type_q(
        m: &mut MetaM<'_>,
        struct_name: Name,
        parent: &Name,
        struct_type: Expr,
    ) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::get_parent_struct_type_q(m, &struct_name, parent, &struct_type)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.etaStructExpand?", boxed)]
    pub fn eta_struct_expand_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::eta_struct_expand_q(
            m, &e,
        )?))
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.wrapInstance.go", boxed)]
    pub fn go(
        m: &mut MetaM<'_>,
        compile: bool,
        log_compile_errors: bool,
        is_meta: bool,
        expose_aux: bool,
        inst: Expr,
        expected_type: Expr,
        is_eta: bool,
    ) -> R<lean_types::Option<Expr>> {
        let flags = Flags {
            compile,
            log_compile_errors,
            is_meta,
            expose_aux,
        };
        Ok(lean_types::Option::from_option(super::go(
            m,
            &flags,
            &inst,
            &expected_type,
            is_eta,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.wrapInstance", boxed)]
    pub fn wrap_instance(
        m: &mut MetaM<'_>,
        inst: Expr,
        expected_type: Expr,
        compile: bool,
        log_compile_errors: bool,
        is_meta: bool,
        expose_aux: bool,
    ) -> R<Expr> {
        super::wrap_instance(
            m,
            &inst,
            &expected_type,
            compile,
            log_compile_errors,
            is_meta,
            expose_aux,
        )
    }
    /// `<= v4.33` trampoline for `wrapInstance.go` (before `exposeAux` was added in v4.34; spec 036 FR4).
    #[allow(dead_code, clippy::too_many_arguments)]
    pub fn go_v433(
        m: &mut MetaM<'_>,
        compile: bool,
        log_compile_errors: bool,
        is_meta: bool,
        inst: Expr,
        expected_type: Expr,
        is_eta: bool,
    ) -> R<lean_types::Option<Expr>> {
        go(
            m,
            compile,
            log_compile_errors,
            is_meta,
            false,
            inst,
            expected_type,
            is_eta,
        )
    }
    /// `<= v4.33` trampoline for `wrapInstance` (before `exposeAux` was added in v4.34; spec 036 FR4).
    #[allow(dead_code)]
    pub fn wrap_instance_v433(
        m: &mut MetaM<'_>,
        inst: Expr,
        expected_type: Expr,
        compile: bool,
        log_compile_errors: bool,
        is_meta: bool,
    ) -> R<Expr> {
        wrap_instance(
            m,
            inst,
            expected_type,
            compile,
            log_compile_errors,
            is_meta,
            false,
        )
    }
}
