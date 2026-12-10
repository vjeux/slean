//! Port of Lean v4.36.0's `src/Lean/Elab/Structure.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `structure` command's helpers that run in `TermElabM`, `MetaM` or none (field kinds,
//! messages, projection names, universe checks, registration).
//! Stay compiled for now: the `StructElabM` (`StateT State TermElabM`) definitions, whose
//! value-passed state the generated glue has no handle for, the view construction from syntax
//! (quotations and hints), and the `@[builtin_inductive_elab]` descriptor.

use crate::term;
use crate::util::*;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::mutual_inductive::{CtorView, InductiveViewApi};
use lean_types::lean::elab::structure::{
    StructFieldInfo, StructFieldInfoApi, StructFieldKind, StructFieldKindView, StructParentView,
    StructParentViewApi, StructView, StructViewApi,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

/// `StructView.ctor view`: the structure's one constructor view.
pub fn struct_view_ctor(view: &StructView) -> CtorView {
    get_bang(view.to_inductive_view().ctors(), 0, || {
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_CTOR_VIEW_DEFAULT
            .get()
            .clone()
    })
}

/// `StructFieldKind.isFromSubobject kind`.
pub fn struct_field_kind_is_from_subobject(kind: &StructFieldKind) -> bool {
    matches!(kind.view(), StructFieldKindView::FromSubobject)
}

/// `StructFieldKind.isSubobject kind`.
pub fn struct_field_kind_is_subobject(kind: &StructFieldKind) -> bool {
    matches!(kind.view(), StructFieldKindView::Subobject { .. })
}

/// `StructFieldKind.isParent kind`.
pub fn struct_field_kind_is_parent(kind: &StructFieldKind) -> bool {
    matches!(
        kind.view(),
        StructFieldKindView::Subobject { .. } | StructFieldKindView::OtherParent { .. }
    )
}

/// `StructFieldKind.isInCtor kind`.
pub fn struct_field_kind_is_in_ctor(kind: &StructFieldKind) -> bool {
    matches!(
        kind.view(),
        StructFieldKindView::NewField
            | StructFieldKindView::CopiedField
            | StructFieldKindView::Subobject { .. }
    )
}

/// `checkValidFieldModifier modifiers`.
pub fn check_valid_field_modifier(m: &mut TermM<'_>, modifiers: &Modifiers) -> R<()> {
    if lean_calls::lean::elab::decl_modifiers::is_noncomputable(modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Fields cannot be marked as `noncomputable`"),
        );
    }
    if lean_calls::lean::elab::decl_modifiers::is_partial(modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Fields cannot be marked as `partial`"),
        );
    }
    if modifiers.is_unsafe() {
        return throw_error(
            m,
            text("Invalid modifier: Fields cannot be marked as `unsafe`"),
        );
    }
    if !modifiers.attrs().is_empty() {
        return throw_error(
            m,
            text("Invalid attribute: Attributes cannot be added to fields"),
        );
    }
    Ok(())
}

/// `fieldFromMsg info`: ``field `x` `` (from its source structure).
pub fn field_from_msg(info: StructFieldInfo) -> MessageData {
    match info.source_struct_names().iter().next() {
        Some(source) => slean_core::m!(
            "field `",
            info.name().clone(),
            "` from `",
            lean_calls::lean::message::of_const_name(source.clone(), false),
            "`"
        ),
        None => slean_core::m!("field `", info.name().clone(), "`"),
    }
}

/// `mkToParentName parentStructName`: `toP` for the parent `P`.
pub fn mk_to_parent_name(parent_struct_name: &Name) -> Name {
    let s = lean_calls::lean::data::name::get_string_bang(
        &lean_calls::init::prelude::erase_macro_scopes(parent_struct_name),
    );
    let mut t = String::from("to");
    t.push_str(s.as_str());
    lean_calls::init::prelude::mk_simple(LString::new(&t))
}

/// `StructParentView.mkToParentNames parentView parentStructName`: the raw and resolved names of the
/// projection to the parent.
pub fn struct_parent_view_mk_to_parent_names(
    parent_view: &StructParentView,
    parent_struct_name: &Name,
) -> Prod<Name, Name> {
    match (parent_view.raw_name_q().get(), parent_view.name_q().get()) {
        (Some(raw_name), Some(name)) => Prod::new(raw_name.clone(), name.clone()),
        _ => {
            let n = mk_to_parent_name(parent_struct_name);
            Prod::new(n.clone(), n)
        }
    }
}

/// `registerFailedToInferFieldType fieldName e ref`.
pub fn register_failed_to_infer_field_type(
    m: &mut TermM<'_>,
    field_name: Name,
    e: Expr,
    r: Syntax,
) -> R<()> {
    let e2 = term::instantiate_mvars(m.inner_mut(), e.clone());
    lean_calls::lean::elab::term::term_elab_m::register_custom_error_if_m_var(
        m,
        &e2,
        r.clone(),
        slean_core::m!(
            "Failed to infer type of field `",
            lean_calls::lean::message::of_const_name(field_name.clone(), false),
            "`"
        ),
    )?;
    lean_calls::lean::elab::term::term_elab_m::register_level_m_var_error_expr_info(
        m,
        e,
        r,
        lean_types::Option::some(slean_core::m!(
            "Failed to infer universe levels in type of field `",
            lean_calls::lean::message::of_const_name(field_name, false),
            "`"
        )),
    )?;
    Ok(())
}

/// `registerFailedToInferDefaultValue fieldName e ref`.
pub fn register_failed_to_infer_default_value(
    m: &mut TermM<'_>,
    field_name: Name,
    e: Expr,
    r: Syntax,
) -> R<()> {
    let e2 = term::instantiate_mvars(m.inner_mut(), e.clone());
    lean_calls::lean::elab::term::term_elab_m::register_custom_error_if_m_var(
        m,
        &e2,
        r.clone(),
        slean_core::m!(
            "Failed to infer default value for field `",
            lean_calls::lean::message::of_const_name(field_name.clone(), false),
            "`"
        ),
    )?;
    lean_calls::lean::elab::term::term_elab_m::register_level_m_var_error_expr_info(
        m,
        e,
        r,
        lean_types::Option::some(slean_core::m!(
            "Failed to infer universe levels in default value for field `",
            lean_calls::lean::message::of_const_name(field_name, false),
            "`"
        )),
    )?;
    Ok(())
}

/// `checkResultingUniversesForFields fieldInfos u`: every field fits in the structure's resulting
/// universe.
pub fn check_resulting_universes_for_fields(
    m: &mut TermM<'_>,
    field_infos: &LArray<StructFieldInfo>,
    u: Level,
) -> R<()> {
    let u = &u;
    for info in field_infos.iter() {
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), info.fvar().clone())?;
        let l = lean_calls::lean::meta::infer_type::get_level(m.inner_mut(), ty.clone())?;
        let v = term::instantiate_level_mvars(m.inner_mut(), l);
        let v = lean_calls::lean::level::normalize(&v);
        if !lean_calls::lean::level::geq(u, &v) {
            let msg = slean_core::m!(
                "Invalid universe level for field `",
                info.name().clone(),
                "`: Field has type",
                lean_calls::lean::message::indent_expr(ty),
                "\nat universe level",
                lean_calls::lean::message::indent_d(lean_calls::lean::message::of_level(v)),
                "\nwhich is not less than or equal to the structure's resulting universe level",
                lean_calls::lean::message::indent_d(lean_calls::lean::message::of_level(u.clone()))
            );
            return throw_error_at(m, info.r#ref(), msg);
        }
    }
    Ok(())
}

/// `registerStructure structName infos`: the structure's fields registered in the environment.
pub fn register_structure(
    m: &mut TermM<'_>,
    struct_name: Name,
    infos: &LArray<StructFieldInfo>,
) -> R<()> {
    use lean_types::lean::structure::{
        StructureDescr, StructureDescrApi, StructureFieldInfo, StructureFieldInfoApi,
    };
    let mut fields = Vec::new();
    for info in infos.iter() {
        if struct_field_kind_is_in_ctor(info.kind()) {
            let subobject = match info.kind().view() {
                StructFieldKindView::Subobject { struct_name } => {
                    lean_types::Option::some(struct_name.clone())
                }
                _ => lean_types::Option::none(),
            };
            fields.push(StructureFieldInfo::mk(
                info.name().clone(),
                info.decl_name().clone(),
                subobject,
                info.binfo(),
                lean_types::Option::none(),
            ));
        }
    }
    let descr = StructureDescr::mk(struct_name, LArray::from_vec(fields));
    term::meta_modify_env(m.inner_mut(), |env| {
        lean_calls::lean::structure::register_structure(env, descr)
    });
    Ok(())
}

/// `setSourceInstImplicit type`: the last binder of the telescope made instance implicit.
pub fn set_source_inst_implicit(ty: Expr) -> Expr {
    match ty.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } => {
            if matches!(body.view(), ExprView::ForallE { .. }) {
                let b = set_source_inst_implicit(body.clone());
                lean_calls::lean::expr::update_forall_e_bang(ty.clone(), binder_type.clone(), b)
            } else {
                lean_calls::lean::expr::mk_forall(
                    binder_name.clone(),
                    lean_types::lean::expr::BinderInfo::InstImplicit as u8,
                    binder_type.clone(),
                    body.clone(),
                )
            }
        }
        _ => panic_with(
            unreachable_msg(
                "Lean.Elab.Structure",
                "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.setSourceInstImplicit",
                1405,
                9,
            ),
            {
                use lean_types::init::prelude::InhabitedApi;
                lean_calls::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            },
        ),
    }
}
