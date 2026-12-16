//! `Lean.Meta.Constructions.CtorIdx` (`Lean/Meta/Constructions/CtorIdx.lean`): `T.ctorIdx`, the
//! index of the constructor a value of an inductive type is built with.

use super::*;
use crate::core::rt::message::indent_d;
use crate::core::rt::options::get_bool;
use lean_obj::LString;
use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi, InductiveValApi};
use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::level::Level;

crate::meta_match_name! {
    GET_OBJ_TAG_NAT = "getObjTagNat",
    NAT = "Nat",
    X = "x",
}

/// `mkCtorIdxImplName indName`.
fn mk_ctor_idx_impl_name(ind_name: &Name) -> Name {
    Name::str(ctor_idx_name(ind_name), LString::new("_impl"))
}

/// `isCtorIdxCore? env declName`.
pub fn is_ctor_idx_core_q(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<InductiveVal> {
    use super::ConstantInfoOwnedExt;
    let (ind_name, s) = name_str_parts(decl_name)?;
    if s != "ctorIdx" {
        return None;
    }
    match crate::env::environment::find_q(env.clone(), ind_name.clone(), false)
        .get()?
        .view_owned()
    {
        ConstantInfoOwned::Induct(v) => Some(v),
        _ => None,
    }
}

fn name_str_parts(n: &Name) -> Option<(Name, String)> {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str } => Some((pre.clone(), str.as_str().to_string())),
        _ => None,
    }
}

/// `isCtorIdx? declName`.
pub fn is_ctor_idx_q(m: &MetaM<'_>, decl_name: &Name) -> Option<InductiveVal> {
    is_ctor_idx_core_q(&m.env(), decl_name)
}

/// `withExporting x (isExporting := isExporting)` at `MetaM`.
pub fn with_exporting<T>(
    m: &mut MetaM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let env = m.env().clone();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || old == is_exporting {
        return x(m);
    }
    modify_env(m, |env| {
        crate::env::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    modify_env(m, |env| crate::env::environment::set_exporting(env, old));
    r
}

/// `prependError msg x` at `MetaM` (`mapErrorImp`).
pub fn prepend_error<T>(
    m: &mut MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    lean_obj::except::try_catch(m, x, |m, ex| match ex.view() {
        ExceptionView::Error { r#ref, msg: e } => {
            let msg2 = MessageDataExt::compose(msg.clone(), indent_d(e.clone()));
            let msg2 = add_message_context(m, msg2)?;
            Err(Exception::error(r#ref.clone(), msg2))
        }
        _ => Err(ex),
    })
}

/// `MessageData.compose`.
struct MessageDataExt;
impl MessageDataExt {
    fn compose(
        a: lean_types::lean::message::MessageData,
        b: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::message::MessageData {
        lean_types::lean::message::MessageData::compose(a, b)
    }
}

/// `setInlineAttribute declName kind` at `MetaM`.
pub fn set_inline_attribute(m: &mut MetaM<'_>, decl_name: &Name, kind: u8) -> R<()> {
    crate::meta::basic_misc::exports::set_inline_attribute(
        m,
        decl_name.clone(),
        lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(kind),
    )
    .map(drop)
}

/// `compileDecl decl` (`logErrors := true`).
pub fn compile_decl(m: &mut MetaM<'_>, decl: Declaration) -> R<()> {
    crate::env::core_m_ops::compile_decl(m.inner_mut(), decl, true).map(drop)
}

/// `isMarkedMeta env n`, then `modifyEnv (markMeta · n)`.
fn mark_meta_like(m: &mut MetaM<'_>, ind_name: &Name, decl_name: &Name) {
    if lean_calls::lean::compiler::meta_attr::is_marked_meta(m.env().clone(), ind_name.clone()) {
        let n = decl_name.clone();
        modify_env(m, |env| {
            lean_calls::lean::compiler::meta_attr::mark_meta(env, n)
        });
    }
}

/// `mkCtorIdxImpl indName levelParams declType`: the `unsafe` implementation reading the
/// object's tag.
fn mk_ctor_idx_impl(
    m: &mut MetaM<'_>,
    ind_name: &Name,
    level_params: &List<Name>,
    decl_type: &Expr,
) -> R<Name> {
    let impl_name = mk_ctor_idx_impl_name(ind_name);
    let value = m.forall_telescope(decl_type.clone(), false, |m, args, _| {
        let discr = args.last().cloned().unwrap_or_else(default_expr);
        let ind_type = infer_type(m, &discr)?;
        let u = get_level(m, &ind_type)?;
        let body = mk_app_n(
            mk_const(GET_OBJ_TAG_NAT.get().clone(), list(vec![u])),
            &[ind_type, discr],
        );
        mk_lambda_fvars(m, args, body)
    })?;
    let decl = Declaration::defn_decl(DefinitionVal::mk(
        ConstantVal::mk(impl_name.clone(), level_params.clone(), decl_type.clone()),
        value,
        ReducibilityHints::opaque(),
        DefinitionSafety::Unsafe,
        List::cons(impl_name.clone(), List::nil()),
    ));
    add_decl(m, decl.clone())?;
    let n = impl_name.clone();
    modify_env(m, |env| {
        crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
    });
    add_protected(m, &impl_name);
    mark_meta_like(m, ind_name, &impl_name);
    set_inline_attribute(m, &impl_name, 4)?;
    compile_decl(m, decl)?;
    Ok(impl_name)
}

slean_version::if_lt_4_34! {
    lean_obj::import! {
        /// `Lean.mkCtorIdx indName`: v4.33's compiled original (emits deprecated `<Ind>.toCtorIdx`
        /// enum alias; held in `ports-compat.txt` on `<= 4.33`).
        fn mk_ctor_idx_v433(m: &mut MetaM<'_>, ind_name: Name) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_mkCtorIdx"(ind_name, m..4);
    }
}

/// `mkCtorIdx indName`: declares `indName.ctorIdx`.
pub fn mk_ctor_idx(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    // spec 036 FR5: v4.33 also emits the deprecated `<Ind>.toCtorIdx` alias for enum types.
    slean_version::if_else_ge_4_34!({{
        let exporting = !is_private_name(ind_name);
        with_exporting(m, exporting, |m| {
            let msg = m!(
                "failed to construct `T.ctorIdx` for `",
                of_const_name(ind_name),
                "`:"
            );
            prepend_error(m, msg, |m| mk_ctor_idx_core(m, ind_name))
        })
    }} else {
        mk_ctor_idx_v433(m, ind_name.clone()).map(drop)
    })
}

fn mk_ctor_idx_core(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let (oname, odefault) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::constructions::ctor_idx::GEN_CTOR_IDX.get(),
    );
    if !get_bool(m.options(), &oname, odefault) {
        return Ok(());
    }
    let decl_name = ctor_idx_name(ind_name);
    if has_const(m, &decl_name) {
        return Ok(());
    }
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        unreachable!()
    };
    let ind_cval = info.to_constant_val().clone();
    if crate::meta::infer_type::exports::is_prop_former_type(m, ind_cval.r#type().clone())? {
        return Ok(());
    }
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = crate::core::rt::monad_env::get_const_info(m, (&cases_on_name).clone())?;
    let cases_on_lps = crate::data::vocab::declaration::to_constant_val(&cases_on_info)
        .level_params()
        .len();
    if cases_on_lps <= ind_cval.level_params().len() {
        return Ok(());
    }
    let us: Vec<Level> = vec_of(ind_cval.level_params())
        .into_iter()
        .map(Level::param)
        .collect();
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let num_ctors = info.ctors().len();
    let ctors = vec_of(info.ctors());
    m.forall_telescope_reducing_aux(
            ind_cval.r#type().clone(),
            Some(np + ni),
            false,
            false,
            |m, xs, _| {
                let xs = xs.to_vec();
                super::no_confusion::with_implicit_binder_infos(m, &xs, |m| {
                    let params = xs[..np.min(xs.len())].to_vec();
                    let indices = xs[np.min(xs.len())..].to_vec();
                    let ind_type = mk_app_n(mk_const(ind_name.clone(), list(us.clone())), &xs);
                    let nat_type = mk_const0(NAT.get());
                    let decl_type = mk_arrow(m, ind_type.clone(), nat_type.clone())?;
                    let decl_type = mk_forall_fvars(m, &xs, decl_type)?;
                    let decl_value =
                        with_local_decl_d(m, X.get().clone(), ind_type.clone(), |m, x| {
                            let value = if num_ctors == 1 {
                                Expr::lit(lean_types::lean::expr::Literal::nat_val(nat(0)))
                            } else {
                                let mut ix = indices.clone();
                                ix.push(x.clone());
                                let motive = mk_lambda_fvars(m, &ix, nat_type.clone())?;
                                let mut lv = vec![Level::succ(Level::zero())];
                                lv.extend(us.iter().cloned());
                                let mut value = mk_const(cases_on_name.clone(), list(lv));
                                value = mk_app_n(value, &params);
                                value = Expr::app(value, motive);
                                value = mk_app_n(value, &indices);
                                value = Expr::app(value, x.clone());
                                for c in &ctors {
                                    let c_info = get_const_info_ctor(m, c)?;
                                    let c_type = crate::meta::basic_misc::exports::instantiate_forall(
                                        m,
                                        c_info.to_constant_val().r#type().clone(),
                                        &larray(&params),
                                    )?;
                                    let cidx = c_info.cidx().clone();
                                    let alt = m.forall_telescope_reducing_aux(
                                        c_type,
                                        Some(small(c_info.num_fields())),
                                        false,
                                        false,
                                        |m, ys, _| {
                                            mk_lambda_fvars(
                                                m,
                                                ys,
                                                Expr::lit(lean_types::lean::expr::Literal::nat_val(
                                                    cidx.clone(),
                                                )),
                                            )
                                        },
                                    )?;
                                    value = Expr::app(value, alt);
                                }
                                value
                            };
                            let mut xx = xs.clone();
                            xx.push(x);
                            mk_lambda_fvars(m, &xx, value)
                        })?;
                    let h = crate::env::environment::get_max_height(m.env().clone(), decl_value.clone());
                    let hints = ReducibilityHints::regular(h.wrapping_add(1));
                    let decl = Declaration::defn_decl(mk_definition_val_inferring_unsafe(
                        m,
                        decl_name.clone(),
                        ind_cval.level_params().clone(),
                        decl_type.clone(),
                        decl_value,
                        hints,
                    ));
                    add_decl(m, decl.clone())?;
                    let n = decl_name.clone();
                    modify_env(m, |env| {
                        crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
                    });
                    add_protected(m, &decl_name);
                    mark_meta_like(m, ind_name, &decl_name);
                    if num_ctors == 1 {
                        set_inline_attribute(m, &decl_name, 2)?;
                    } else {
                        slean_version::if_ge_4_36! {
                            if !lean_calls::lean::compiler::lcnf::util::is_runtime_builtin_type(ind_name)
                            {
                                let impl_name =
                                    mk_ctor_idx_impl(m, ind_name, ind_cval.level_params(), &decl_type)?;
                                set_implemented_by(m, &decl_name, &impl_name)?;
                            }
                        }
                    }
                    compile_decl(m, decl)?;
                    enable_realizations_for_const(m, &decl_name)
                })
            },
        )
}

/// `setImplementedBy declName impName` at `MetaM`.
pub fn set_implemented_by(m: &mut MetaM<'_>, decl_name: &Name, imp_name: &Name) -> R<()> {
    use lean_types::init::prelude::ExceptView;
    let r = lean_calls::lean::compiler::implemented_by_attr::compiler_set_implemented_by(
        m.env().clone(),
        decl_name.clone(),
        imp_name.clone(),
    );
    match r.view() {
        ExceptView::Ok { a0: a } => {
            let env = a.clone();
            modify_env(m, |_| env);
            Ok(())
        }
        ExceptView::Error { a0: e } => {
            let msg = crate::core::rt::message::of_str(e.as_str());
            throw_error(m, msg)
        }
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn mk_ctor_idx_name(ind_name: Name) -> Name {
        crate::meta_match::constructions::ctor_idx_name(&ind_name)
    }

    pub fn is_ctor_idx_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> R<lean_types::Option<InductiveVal>> {
        Ok(lean_types::Option::from_option(super::is_ctor_idx_q(
            m, &decl_name,
        )))
    }

    pub fn is_ctor_idx_core_q(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> lean_types::Option<InductiveVal> {
        lean_types::Option::from_option(super::is_ctor_idx_core_q(&env, &decl_name))
    }

    pub fn mk_ctor_idx(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_ctor_idx(m, &ind_name)
    }

    /// `mkCtorIdxImplName indName`.
    pub fn mk_ctor_idx_impl_name_e(ind_name: Name) -> Name {
        super::mk_ctor_idx_impl_name(&ind_name)
    }
    /// `mkCtorIdxImpl indName levelParams declType`.
    pub fn mk_ctor_idx_impl_e(
        m: &mut MetaM<'_>,
        ind_name: Name,
        level_params: List<Name>,
        decl_type: Expr,
    ) -> R<Name> {
        super::mk_ctor_idx_impl(m, &ind_name, &level_params, &decl_type)
    }
}
