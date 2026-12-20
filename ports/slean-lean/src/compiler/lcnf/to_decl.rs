//! Port of `Lean.Compiler.LCNF.ToDecl` (`src/Lean/Compiler/LCNF/ToDecl.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: a declaration of the environment as an LCNF `Decl`
//! (erased type, eta-expanded value, unsafe-rec version first, extern and `[init]` declarations as
//! `.extern`).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::name;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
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

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> Res<T>) -> Res<T> {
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
    let ignore_borrow = crate::core::rt::options::get_bool(
        m.inner().options(),
        &name(&["compiler", "ignoreBorrowAnnotation"]),
        false,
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

/// `toDecl declName`.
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
    if crate::core::rt::options::get_bool(
        &opts,
        &name(&["compiler", "ignoreBorrowAnnotation"]),
        false,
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
        && !crate::core::rt::options::get_bool(
            &opts,
            &name(&["compiler", "exportBorrowAnnotation"]),
            false,
        )
    {
        let msg = crate::m!(
            " Declaration ",
            decl.to_signature().name().clone(),
            " is marked as `export` but some of its parameters have borrow annotations.\n Consider using `set_option compiler.ignoreBorrowAnnotation true in` to suppress the borrow annotations in its type,\n or `set_option compiler.exportBorrowAnnotation true in` to make them part of its exported ABI.\n If the declaration is part of an `export`/`extern` pair make sure to mirror the annotations at the `extern` declaration."
        );
        return throw(m, msg);
    }
    Ok(decl)
}

/// Port entries of `Lean.Compiler.LCNF.ToDecl`.
pub mod entries {
    use super::*;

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
