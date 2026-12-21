//! Port of Lean v4.37.0's `src/Lean/Elab/Structure.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `structure` command: its syntax and views, parents and fields (copied or as
//! subobjects), field types and defaults, the constructor, projections, default-value
//! declarations, coercions to parents, and registration.
//! The `StructElabM` (`StateT State TermElabM`) definitions take and return the state by value;
//! they stay switched off until the generated glue passes value state, as do the
//! `StateRefT` ones (`collectUsedFVars`, `collectExtraHeaderLMVars`). Stay compiled: the
//! `@[builtin_inductive_elab]` descriptor `elabStructureCommand` (its closures are registered by
//! the compiled initializer) and the options.

use crate::elab_decl::term;
use crate::elab_decl::util::*;
use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::attributes::AttributeApi as _;
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::mutual_inductive::{CtorView, InductiveViewApi};
use lean_types::lean::elab::structure::{
    StructFieldInfo, StructFieldInfoApi, StructFieldKind, StructFieldKindView, StructParentView,
    StructParentViewApi, StructView, StructViewApi,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

/// `StructView.ctor view`: the structure's one constructor view.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.StructView.ctor", boxed)]
pub fn struct_view_ctor(view: &StructView) -> CtorView {
    get_bang(view.to_inductive_view().ctors(), 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_CTOR_VIEW_DEFAULT
            .get()
            .clone()
    })
}

/// `StructFieldKind.isFromSubobject kind`.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.StructFieldKind.isFromSubobject", boxed)]
pub fn struct_field_kind_is_from_subobject(kind: &StructFieldKind) -> bool {
    matches!(kind.view(), StructFieldKindView::FromSubobject)
}

/// `StructFieldKind.isSubobject kind`.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.StructFieldKind.isSubobject", boxed)]
pub fn struct_field_kind_is_subobject(kind: &StructFieldKind) -> bool {
    matches!(kind.view(), StructFieldKindView::Subobject { .. })
}

/// `StructFieldKind.isParent kind`.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.StructFieldKind.isParent", boxed)]
pub fn struct_field_kind_is_parent(kind: &StructFieldKind) -> bool {
    matches!(
        kind.view(),
        StructFieldKindView::Subobject { .. } | StructFieldKindView::OtherParent { .. }
    )
}

/// `StructFieldKind.isInCtor kind`.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.StructFieldKind.isInCtor", boxed)]
pub fn struct_field_kind_is_in_ctor(kind: &StructFieldKind) -> bool {
    matches!(
        kind.view(),
        StructFieldKindView::NewField
            | StructFieldKindView::CopiedField
            | StructFieldKindView::Subobject { .. }
    )
}

/// `checkValidFieldModifier modifiers`.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.checkValidFieldModifier", boxed)]
pub fn check_valid_field_modifier(m: &mut TermM<'_>, modifiers: &Modifiers) -> R<()> {
    if crate::elab::decl_modifiers::modifiers_is_noncomputable(modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Fields cannot be marked as `noncomputable`"),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_partial(modifiers) {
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
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.fieldFromMsg")]
pub fn field_from_msg(info: StructFieldInfo) -> MessageData {
    match info.source_struct_names().iter().next() {
        Some(source) => crate::m!(
            "field `",
            info.name().clone(),
            "` from `",
            crate::data::vocab::message_format::of_const_name_port(source.clone(), false),
            "`"
        ),
        None => crate::m!("field `", info.name().clone(), "`"),
    }
}

/// `mkToParentName parentStructName`: `toP` for the parent `P`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkToParentName",
    boxed
)]
pub fn mk_to_parent_name(parent_struct_name: &Name) -> Name {
    let s = crate::data::data::name::get_string_bang(
        &slean_init::core_data::init::prelude::name_erase_macro_scopes(parent_struct_name),
    );
    let mut t = String::from("to");
    t.push_str(s.as_str());
    slean_init::core_data::init::prelude::name_mk_simple(LString::new(&t))
}

/// `StructParentView.mkToParentNames parentView parentStructName`: the raw and resolved names of the
/// projection to the parent.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.StructParentView.mkToParentNames",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.registerFailedToInferFieldType",
    boxed
)]
pub fn register_failed_to_infer_field_type(
    m: &mut TermM<'_>,
    field_name: Name,
    e: Expr,
    r: Syntax,
) -> R<()> {
    let e2 = term::instantiate_mvars(m.inner_mut(), e.clone());
    crate::elab::term::term_elab_m::register_custom_error_if_mvar(
        m,
        &e2,
        r.clone(),
        crate::m!(
            "Failed to infer type of field `",
            crate::data::vocab::message_format::of_const_name_port(field_name.clone(), false),
            "`"
        ),
    )?;
    crate::elab::term::term_elab_m::register_level_mvar_error_expr_info(
        m,
        e,
        r,
        lean_types::Option::some(crate::m!(
            "Failed to infer universe levels in type of field `",
            crate::data::vocab::message_format::of_const_name_port(field_name, false),
            "`"
        )),
    )?;
    Ok(())
}

/// `registerFailedToInferDefaultValue fieldName e ref`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.registerFailedToInferDefaultValue", boxed, red_arg(x0, x1, x2, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn register_failed_to_infer_default_value(
    m: &mut TermM<'_>,
    field_name: Name,
    e: Expr,
    r: Syntax,
) -> R<()> {
    let e2 = term::instantiate_mvars(m.inner_mut(), e.clone());
    crate::elab::term::term_elab_m::register_custom_error_if_mvar(
        m,
        &e2,
        r.clone(),
        crate::m!(
            "Failed to infer default value for field `",
            crate::data::vocab::message_format::of_const_name_port(field_name.clone(), false),
            "`"
        ),
    )?;
    crate::elab::term::term_elab_m::register_level_mvar_error_expr_info(
        m,
        e,
        r,
        lean_types::Option::some(crate::m!(
            "Failed to infer universe levels in default value for field `",
            crate::data::vocab::message_format::of_const_name_port(field_name, false),
            "`"
        )),
    )?;
    Ok(())
}

/// `checkResultingUniversesForFields fieldInfos u`: every field fits in the structure's resulting
/// universe.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.checkResultingUniversesForFields",
    boxed
)]
pub fn check_resulting_universes_for_fields(
    m: &mut TermM<'_>,
    field_infos: &LArray<StructFieldInfo>,
    u: Level,
) -> R<()> {
    let u = &u;
    for info in field_infos.iter() {
        let ty =
            crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), info.fvar().clone())?;
        let l = crate::meta::infer_type::exports::get_level(m.inner_mut(), ty.clone())?;
        let v = term::instantiate_level_mvars(m.inner_mut(), l);
        let v = crate::data::vocab::level::normalize(&v);
        if !crate::data::vocab::level::geq(u, &v) {
            let msg = crate::m!(
                "Invalid universe level for field `",
                info.name().clone(),
                "`: Field has type",
                crate::data::vocab::message_format::indent_expr_port(ty),
                "\nat universe level",
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_level(v)
                ),
                "\nwhich is not less than or equal to the structure's resulting universe level",
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_level(u.clone())
                )
            );
            return throw_error_at(m, info.r#ref(), msg);
        }
    }
    Ok(())
}

/// `registerStructure structName infos`: the structure's fields registered in the environment.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.registerStructure",
    boxed
)]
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
        crate::env::structure::register_structure(env, descr)
    });
    Ok(())
}

/// `setSourceInstImplicit type`: the last binder of the telescope made instance implicit.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.setSourceInstImplicit"
)]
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
                crate::data::vocab::expr3::update_forall_e_bang(ty.clone(), binder_type.clone(), b)
            } else {
                crate::data::vocab::expr::mk_forall(
                    binder_name.clone(),
                    lean_types::lean::expr::BinderInfo::InstImplicit,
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
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            },
        ),
    }
}

/// `addProjections params r fieldInfos`: the projections of the constructor's fields (with the
/// parameters' binder updates), and the subobject fields' declaration ranges.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addProjections",
    boxed
)]
pub fn add_projections(
    m: &mut TermM<'_>,
    params: LArray<Expr>,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    field_infos: &LArray<StructFieldInfo>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResultApi, InductiveViewApi, PreElabHeaderResultApi,
    };
    use lean_types::lean::meta::structure::{StructProjDecl, StructProjDeclApi};
    use slean_rt::containers::hash_map::HashMapExt;
    type Overrides = lean_types::lean_std::data::hash_map::basic::HashMap<
        Expr,
        Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
    >;
    let mut proj_decls: Vec<StructProjDecl> = Vec::new();
    for info in field_infos.iter() {
        if !struct_field_kind_is_in_ctor(info.kind()) {
            continue;
        }
        let overrides = Overrides::from_obj(info.param_info_overrides().clone());
        let bad: Option<(Syntax, Expr)> = overrides.fold(None, |acc, p, v| {
            if acc.is_none()
                && !params
                    .iter()
                    .any(|q| slean_leanobj::expr_eq::expr_eqv(q, p))
            {
                Some((v.fst().clone(), p.clone()))
            } else {
                acc
            }
        });
        if let Some((rf, p)) = bad {
            let msg = cat(
                text("Invalid parameter binder update: Not a parameter:"),
                crate::data::vocab::message_format::indent_expr_port(p),
            );
            return throw_error_at(m, &rf, msg);
        }
        let pio: Vec<lean_types::Option<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>> =
            params
                .iter()
                .map(|param| match overrides.get(param) {
                    Some(v) => lean_types::Option::some(v.snd().clone()),
                    None => lean_types::Option::none(),
                })
                .collect();
        proj_decls.push(StructProjDecl::mk(
            info.r#ref().clone(),
            info.decl_name().clone(),
            lean_types::ListApi::from_vec(pio),
        ));
    }
    let view = r.to_pre_elab_header_result().view_().clone();
    crate::meta::structure::exports::mk_projections(
        m.inner_mut(),
        view.decl_name().clone(),
        LArray::from_vec(proj_decls),
        view.is_class(),
    )?;
    for field_info in field_infos.iter() {
        if struct_field_kind_is_subobject(field_info.kind()) {
            crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
                m.inner_mut(),
                field_info.decl_name().clone(),
                view.r#ref(),
                (field_info.r#ref()).clone(),
            )?;
        }
    }
    Ok(())
}

/// `checkOtherParents parents` (Lean v4.38 `Lean/Elab/Structure.lean`, lean4#16714): check
/// non-subobject parents for unassigned expression and level metavariables.
fn check_other_parents(
    m: &mut TermM<'_>,
    parents: &LArray<lean_types::lean::elab::structure::StructParentInfo>,
) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::elab::structure::StructParentInfoApi as _;
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    let mut mvars = crate::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let mut lmvars = crate::lean_globals::lean::util::collect_level_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for parent in parents.iter() {
        if !parent.subobject() {
            let ty = crate::meta::infer_type::exports::infer_type_imp(
                m.inner_mut(),
                parent.fvar().clone(),
            )?;
            let ty = term::instantiate_mvars(m.inner_mut(), ty);
            mvars = crate::data::util::collect_mvars::collect_mvars(mvars, ty.clone());
            lmvars = crate::data::util::collect_level_mvars::collect_level_mvars(lmvars, ty);
        }
    }
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        mvars.result(),
        lean_types::Option::none(),
    )? {
        return Ok(());
    }
    crate::elab::term::term_elab_m::log_unassigned_level_mvars_using_error_infos(
        m,
        lmvars.result(),
    )?;
    Ok(())
}

/// `checkDefaults fieldInfos`: unassigned metavariables in the resolved default values are logged
/// (the defaults are later omitted).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.checkDefaults",
    boxed
)]
pub fn check_defaults(m: &mut TermM<'_>, field_infos: &LArray<StructFieldInfo>) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    let mut mvars = crate::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let mut lmvars = crate::lean_globals::lean::util::collect_level_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for field_info in field_infos.iter() {
        if let Some(d) = field_info.resolved_default_q().get() {
            if let StructFieldDefaultView::OptParam { value } = d.view() {
                let value = term::instantiate_mvars(m.inner_mut(), value.clone());
                mvars = crate::data::util::collect_mvars::collect_mvars(mvars, value.clone());
                lmvars = crate::data::util::collect_level_mvars::collect_level_mvars(lmvars, value);
            }
        }
    }
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        mvars.result(),
        lean_types::Option::none(),
    )? {
        return Ok(());
    }
    crate::elab::term::term_elab_m::log_unassigned_level_mvars_using_error_infos(
        m,
        lmvars.result(),
    )?;
    Ok(())
}

static_names! {
    ELAB_STRUCTURE_RESOLUTION_ORDER = "Elab.structure.resolutionOrder";
}

/// `checkResolutionOrder structName`: a warning listing the conflicts when the strict resolution
/// order cannot be computed.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.checkResolutionOrder",
    boxed
)]
pub fn check_resolution_order(m: &mut TermM<'_>, struct_name: Name) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::structure::{
        StructureResolutionOrderConflictApi, StructureResolutionOrderResultApi,
    };
    let opt = crate::lean_globals::lean::elab::structure::STRICT_RESOLUTION_ORDER.get();
    let strict = crate::core::rt::options::get_bool(
        m.inner().inner().options(),
        opt.name(),
        opt.def_value().get(),
    );
    let result = crate::env::structure::direct::compute_structure_resolution_order(
        m.inner_mut(),
        &struct_name,
        !strict,
    );
    let ro = result.resolution_order().clone();
    trace(m, ELAB_STRUCTURE_RESOLUTION_ORDER.get(), move || {
        let ms: Vec<MessageData> = ro
            .iter()
            .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
            .collect();
        cat(
            text("computed resolution order: "),
            crate::data::vocab::message::message_of_list(lean_types::ListApi::from_vec(ms)),
        )
    })?;
    if result.conflicts().is_empty() {
        return Ok(());
    }
    let parent_kind = |direct: bool| if direct { "parent" } else { "indirect parent" };
    let mut defects: Vec<MessageData> = Vec::new();
    for conflict in result.conflicts().iter() {
        let conflicts: Vec<MessageData> = conflict
            .conflicts()
            .iter()
            .map(|c| {
                let is_direct = c.fst().get();
                crate::m!(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        parent_kind(is_direct)
                    )),
                    " `",
                    crate::data::vocab::message_format::of_const_name_port(c.snd().clone(), false),
                    "`"
                )
            })
            .collect();
        defects.push(crate::m!(
            "- ",
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                parent_kind(conflict.is_direct_parent())
            )),
            " `",
            crate::data::vocab::message_format::of_const_name_port(
                conflict.bad_parent().clone(),
                false
            ),
            "` must come after ",
            crate::data::vocab::message::message_and_list(lean_types::ListApi::from_vec(conflicts))
        ));
    }
    // the `"\n"` separator coerced to `MessageData` (`stringToMessageData`)
    let sep = text("\n");
    let msg = cat(
        text("Failed to compute strict resolution order:\n"),
        crate::data::vocab::message::message_join_sep(lean_types::ListApi::from_vec(defects), sep),
    );
    crate::core::rt::log::log_warning(m, msg)?;
    Ok(())
}

/// `addParentInstances parents`: each class parent's projection registered as an instance,
/// unless the parent is an ancestor of another class parent.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addParentInstances",
    boxed
)]
pub fn add_parent_instances(
    m: &mut MetaM<'_>,
    parents: &LArray<lean_types::lean::structure::StructureParentInfo>,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::structure::StructureParentInfoApi;
    let env = m.inner().env();
    let inst_parents: Vec<lean_types::lean::structure::StructureParentInfo> = parents
        .iter()
        .filter(|p| crate::env::class::is_class(env.clone(), p.struct_name()))
        .cloned()
        .collect();
    let mut res_orders: Vec<LArray<Name>> = Vec::new();
    for p in &inst_parents {
        res_orders.push(
            crate::env::structure::direct::get_structure_resolution_order(m, p.struct_name()),
        );
    }
    for p in inst_parents.iter().filter(|p| {
        !res_orders
            .iter()
            .any(|ro| ro.iter().skip(1).any(|n| name_eq(n, p.struct_name())))
    }) {
        crate::meta::instances::exports::register_instance(
            m,
            p.proj_fn().clone(),
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            lean_obj::Nat::from_u64(1000),
        )?;
    }
    Ok(())
}

// ------------------------------------------------------------- `StructElabM` state accessors
// `StructElabM := StateT State TermElabM`: the state is passed and returned by value.

use lean_types::lean::elab::structure::{State as StructState, StateApi as StructStateApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;

type StructR<A> = R<Prod<A, StructState>>;

fn name_map(o: &lean_obj::Obj) -> TreeMap<Name, lean_obj::Nat> {
    TreeMap::<Name, lean_obj::Nat>::from_obj(o.clone())
}

fn fvar_map(o: &lean_obj::Obj) -> TreeMap<lean_types::lean::expr::FVarId, lean_obj::Nat> {
    TreeMap::<lean_types::lean::expr::FVarId, lean_obj::Nat>::from_obj(o.clone())
}

fn qc(a: &Name, b: &Name) -> core::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

fn fvar_qc(
    a: &lean_types::lean::expr::FVarId,
    b: &lean_types::lean::expr::FVarId,
) -> core::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn field_at(s: &StructState, idx: &lean_obj::Nat) -> StructFieldInfo {
    get_bang(s.fields(), nat_usize(idx), || {
        crate::lean_globals::lean::elab::structure::INST_INHABITED_STRUCT_FIELD_INFO_DEFAULT
            .get()
            .clone()
    })
}

/// `addParentInfo parent`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addParentInfo",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn add_parent_info(
    _m: &mut TermM<'_>,
    parent: lean_types::lean::elab::structure::StructParentInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    let parents = s.parents().clone().push(parent);
    Ok(Prod::new(unit(), s.with_parents(parents)))
}

/// `findFieldInfo? fieldName`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.findFieldInfo?", boxed, red_arg(x0 borrowed, x1, void), red_arg_boxed)]
pub fn find_field_info_q(
    _m: &mut TermM<'_>,
    field_name: &Name,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use slean_rt::containers::tree_map::TreeMapExt;
    let r = match name_map(s.field_idx()).get(qc, field_name) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `hasFieldName fieldName`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.hasFieldName", boxed, red_arg(x0 borrowed, x1, void), red_arg_boxed)]
pub fn has_field_name(
    _m: &mut TermM<'_>,
    field_name: &Name,
    s: StructState,
) -> StructR<lean_types::Boxed<bool>> {
    use lean_types::BoxedApi;
    use slean_rt::containers::tree_map::TreeMapExt;
    let r = name_map(s.field_idx()).contains(qc, field_name);
    Ok(Prod::new(lean_types::Boxed::new(r), s))
}

/// `findFieldInfoByFVarId? fvarId`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.findFieldInfoByFVarId?", boxed, red_arg(x0 borrowed, x1, void), red_arg_boxed)]
pub fn find_field_info_by_f_var_id_q(
    _m: &mut TermM<'_>,
    fvar_id: &lean_types::lean::expr::FVarId,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use slean_rt::containers::tree_map::TreeMapExt;
    let r = match fvar_map(s.fvar_id_field_idx()).get(fvar_qc, fvar_id) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `addFieldInfo info`: a new field (Lean's internal error when its name exists).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addFieldInfo",
    boxed
)]
pub fn add_field_info(
    m: &mut TermM<'_>,
    info: StructFieldInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use slean_rt::containers::tree_map::TreeMapExt;
    if name_map(s.field_idx()).contains(qc, info.name()) {
        let msg = crate::m!(
            "Internal error in addFieldInfo: Structure field `",
            info.name().clone(),
            "` already exists"
        );
        return throw_error(m, msg);
    }
    let idx = lean_obj::Nat::from_u64(s.fields().len() as u64);
    let fields = s.fields().clone().push(info.clone());
    let field_idx = name_map(s.field_idx()).insert(qc, info.name().clone(), idx.clone());
    let fvar_idx = fvar_map(s.fvar_id_field_idx()).insert(
        fvar_qc,
        crate::data::vocab::expr::fvar_id_bang(info.fvar()),
        idx.clone(),
    );
    let ancestor = match info.kind().view() {
        StructFieldKindView::Subobject { struct_name }
        | StructFieldKindView::OtherParent { struct_name } => name_map(s.ancestor_field_idx())
            .insert(qc, struct_name.clone(), idx)
            .into_obj(),
        _ => s.ancestor_field_idx().clone(),
    };
    let s = s
        .with_fields(fields)
        .with_field_idx(field_idx.into_obj())
        .with_fvar_id_field_idx(fvar_idx.into_obj())
        .with_ancestor_field_idx(ancestor);
    Ok(Prod::new(unit(), s))
}

/// `findParentFieldInfo? structName`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.findParentFieldInfo?", boxed, red_arg(x0 borrowed, x1, void), red_arg_boxed)]
pub fn find_parent_field_info_q(
    _m: &mut TermM<'_>,
    struct_name: &Name,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use slean_rt::containers::tree_map::TreeMapExt;
    let r = match name_map(s.ancestor_field_idx()).get(qc, struct_name) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `replaceFieldInfo info`: the field's info replaced (Lean's internal error when it is missing).
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.replaceFieldInfo", boxed, red_arg(x0, x1, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn replace_field_info(
    m: &mut TermM<'_>,
    info: StructFieldInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use slean_rt::containers::tree_map::TreeMapExt;
    match name_map(s.field_idx()).get(qc, info.name()).cloned() {
        Some(idx) => {
            let i = nat_usize(&idx);
            let fields = if i < s.fields().len() {
                s.fields().clone().set(i, info)
            } else {
                // `Array.set!` out of bounds: Lean's panic, the array unchanged.
                panic_with(
                    LString::new("Error: index out of bounds"),
                    s.fields().clone(),
                )
            };
            Ok(Prod::new(unit(), s.with_fields(fields)))
        }
        None => {
            let msg = crate::m!(
                "Internal error in replaceFieldInfo: Structure field `",
                info.name().clone(),
                "` does not already exist"
            );
            throw_error(m, msg)
        }
    }
}

/// `addFieldInheritedDefault fieldName structName d`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addFieldInheritedDefault", boxed, red_arg(x0, x1, x2, x3, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn add_field_inherited_default(
    m: &mut TermM<'_>,
    field_name: Name,
    struct_name: Name,
    d: lean_types::lean::elab::structure::StructFieldDefault,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    let r = find_field_info_q(m, &field_name, s)?;
    let (info, s) = (r.fst().clone(), r.snd().clone());
    let Some(info) = info.get().cloned() else {
        let msg = crate::m!(
            "Internal error in addFieldInheritedDefault: Structure field `",
            field_name,
            "` does not already exist"
        );
        return throw_error(m, msg);
    };
    let defaults = info
        .inherited_defaults()
        .clone()
        .push(Prod::new(struct_name, d));
    replace_field_info(m, info.with_inherited_defaults(defaults), s)
}

/// `solveParentMVars e`: natural metavariables of `e` whose type is a parent structure assigned
/// that parent's field.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.solveParentMVars",
    boxed
)]
pub fn solve_parent_m_vars(m: &mut TermM<'_>, e: Expr, s: StructState) -> StructR<lean_obj::Obj> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
    use slean_rt::containers::tree_map::TreeMapExt;
    let mvars = crate::meta::collect_mvars::exports::get_mvars_no_delayed(m.inner_mut(), e)?;
    if !mvars.is_empty() {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            m,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
            false,
        )?;
        for mvar in mvars.iter() {
            if crate::elab::term::term_elab_m::mvar_id_is_assigned_typed(m, mvar)? {
                continue;
            }
            let decl =
                crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut(), mvar.clone())?;
            if decl.kind() as u8 != MetavarKind::Natural as u8 {
                continue;
            }
            let ctx = MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(m.inner().ctx().clone(), decl.lctx().clone()),
                decl.local_instances().clone(),
            );
            let (mv, ty) = (mvar.clone(), decl.r#type().clone());
            let s2 = s.clone();
            term::with_meta_ctx(m, &ctx, move |m| -> R<()> {
                let t = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), ty)?;
                let head = crate::data::vocab::expr::get_app_fn(&t);
                let ExprView::Const { decl_name, .. } = head.view() else {
                    return Ok(());
                };
                let Some(idx) = name_map(s2.ancestor_field_idx())
                    .get(qc, decl_name)
                    .cloned()
                else {
                    return Ok(());
                };
                let parent_info = field_at(&s2, &idx);
                let mty = crate::tactic::meta::tactic::util::exports::get_type(
                    m.inner_mut(),
                    mv.clone(),
                )?;
                let pty = crate::meta::infer_type::exports::infer_type_imp(
                    m.inner_mut(),
                    parent_info.fvar().clone(),
                )?;
                if crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), mty, pty)? {
                    crate::meta::expr_def_eq::exports::checked_assign_impl(
                        m.inner_mut(),
                        mv,
                        parent_info.fvar().clone(),
                    )?;
                }
                Ok(())
            })?;
        }
    }
    Ok(Prod::new(unit(), s))
}

/// `elabParamInfoUpdatesForField structParams binders`: the binder updates of the structure's
/// parameters among the field's binders (the fields themselves are not parameters).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.elabParamInfoUpdatesForField",
    boxed
)]
pub fn elab_param_info_updates_for_field(
    m: &mut TermM<'_>,
    struct_params: LArray<Expr>,
    binders: LArray<Syntax>,
    s: StructState,
) -> StructR<Prod<LArray<Syntax>, lean_obj::Obj>> {
    use slean_rt::containers::tree_map::TreeMapExt;
    let fvars = fvar_map(s.fvar_id_field_idx());
    let maybe_param = move |_: &mut TermM<'_>, id: lean_types::lean::expr::FVarId| -> R<bool> {
        Ok(!fvars.contains(fvar_qc, &id))
    };
    let r = crate::elab_decl::mutual_inductive::elab_param_info_updates_obj(
        m,
        struct_params,
        binders,
        &maybe_param,
    )?;
    Ok(Prod::new(r, s))
}

/// `throwExistingDefaultValue name`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.throwExistingDefaultValue", erased = [0], boxed, red_arg(x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn throw_existing_default_value(
    m: &mut TermM<'_>,
    name: Name,
    _s: &StructState,
) -> StructR<lean_obj::Obj> {
    let msg = crate::m!(
        "A default value for field `",
        name,
        "` has already been set for this structure"
    );
    throw_error(m, msg)
}

/// `elabFieldType structParams view`: the field's type over its own binders (auto-bound implicits
/// included), its parameter binder updates and the number of its binders.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.elabFieldType",
    boxed
)]
pub fn elab_field_type(
    m: &mut TermM<'_>,
    struct_params: LArray<Expr>,
    view: lean_types::lean::elab::structure::StructFieldView,
    s: StructState,
) -> StructR<Prod<Expr, Prod<lean_obj::Obj, lean_obj::Nat>>> {
    use lean_types::lean::elab::structure::StructFieldViewApi;
    let private = crate::elab::decl_modifiers::modifiers_is_private(view.modifiers());
    let r = term::without_exporting_when(m, private, move |m| {
        let state = s.clone();
        let binders = args(view.binders());
        let p =
            elab_param_info_updates_for_field(m, struct_params.clone(), binders, state.clone())?;
        let (binders, overrides) = (p.fst().fst().clone(), p.fst().snd().clone());
        let state = p.snd().clone();
        let view2 = view.clone();
        let st2 = state.clone();
        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
            1,
            move |m, args| {
                let params =
                    LArray::<Expr>::from_obj(args.into_iter().next().expect("the binders"));
                elab_field_type_body(m, &view2, &st2, params)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let (elab, _scope_elab) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |m, _| {
            crate::elab::binders::elab_binders(m, binders.clone(), k.clone().into_obj())
                .map_err(|e| e.into_obj())
        });
        // kept in the context while the field type elaborates: the name is a capture (spec 003 FR13)
        let pred = Closure::from_fn_with(vec![view.name().clone().into_obj()], 1, |caps, args| {
            let n = Name::from_obj(args.into_iter().next().expect("a name"));
            lean_obj::Obj::boxed(name_eq(Name::cast_ref(&caps[0]), &n) as usize)
        });
        let (forbidden, _scope_forbidden) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |m, _| {
            crate::elab::term::term_elab_m::with_auto_bound_implicit_forbidden_pred_as::<
                lean_obj::Obj,
            >(m, pred.clone().into_obj(), elab.clone().into_obj())
            .map_err(|e| e.into_obj())
        });
        let r = crate::elab::term::term_elab_m::with_auto_bound_implicit(m, forbidden.into_obj())?;
        let r = Prod::<Expr, lean_obj::Nat>::from_obj(r);
        Ok(Prod::new(
            Prod::new(r.fst().clone(), Prod::new(overrides, r.snd().clone())),
            state,
        ))
    })?;
    Ok(r)
}

/// The `Term.elabBinders` continuation of `elabFieldType`.
fn elab_field_type_body(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructFieldView,
    state: &StructState,
    params: LArray<Expr>,
) -> R<Prod<Expr, lean_obj::Nat>> {
    use lean_types::lean::elab::structure::StructFieldViewApi;
    let ty = match view.type_q().get().cloned() {
        Some(type_stx) => {
            let ty = crate::elab::term::term_elab_m::elab_type(m, type_stx.clone())?;
            solve_parent_m_vars(m, ty.clone(), state.clone())?;
            register_failed_to_infer_field_type(m, view.name().clone(), ty.clone(), type_stx)?;
            ty
        }
        None => {
            let ty = crate::meta::meta_basic::exports::mk_fresh_type_mvar(
                m.inner_mut(),
                lean_types::lean::metavar_context::MetavarKind::Natural,
                Name::anonymous(),
            )?;
            register_failed_to_infer_field_type(
                m,
                view.name().clone(),
                ty.clone(),
                view.name_id().clone(),
            )?;
            ty
        }
    };
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(view.name_id(), true);
    let params = crate::elab::term::term_elab_m::add_auto_bound_implicits(m, &params, pos)?;
    let ty = crate::meta::binding::exports::mk_forall_fvars(
        m.inner_mut(),
        &params,
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    Ok(Prod::new(ty, lean_obj::Nat::from_u64(params.len() as u64)))
}

/// `reduceFieldProjs e zetaDelta`: projections of constructors (or of parent fields, zeta-reduced
/// when `zetaDelta`) of structures that appeared as parents reduced.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.reduceFieldProjs",
    boxed
)]
pub fn reduce_field_projs(
    m: &mut TermM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: StructState,
) -> StructR<Expr> {
    let e = term::instantiate_mvars(m.inner_mut(), e);
    // `Meta.transform e (post := postVisit)` (slean-meta's): the post-visit only reads `MetaM`
    let mut pre = crate::meta::transform::meta_continue;
    let mut post =
        |mm: &mut MetaM<'_>, e: &Expr| reduce_field_projs_post(mm, e.clone(), zeta_delta, &s);
    let r =
        crate::meta::transform::transform(m.inner_mut(), &e, &mut pre, &mut post, false, false)?;
    Ok(Prod::new(r, s))
}

/// `reduceFieldProjs.postVisit e`.
fn reduce_field_projs_post(
    m: &mut MetaM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: &StructState,
) -> R<crate::meta::transform::Step> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
    use slean_rt::containers::tree_map::TreeMapExt;
    let cont = || crate::meta::transform::Step::Continue(None);
    let f = crate::data::vocab::expr::get_app_fn(&e);
    let ExprView::Const {
        decl_name: proj_name,
        ..
    } = f.view()
    else {
        return Ok(cont());
    };
    let env = m.inner().env();
    let Some(proj_info) =
        crate::core::proj_fns::get_projection_fn_info_q(env.clone(), proj_name.clone())
            .get()
            .cloned()
    else {
        return Ok(cont());
    };
    let cinfo = crate::env::environment::find_q(env, proj_info.ctor_name().clone(), false);
    let cval = match cinfo.get().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
        _ => {
            // `unreachable!`: the panic reported, then the monad's default action (an error).
            return crate::meta::imports::panic_meta(
                m,
                "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.reduceFieldProjs",
                "Lean.Elab.Structure",
                568,
                79,
                "unreachable code has been reached",
            );
        }
    };
    let Some(idx) = name_map(s.ancestor_field_idx())
        .get(qc, cval.induct())
        .cloned()
    else {
        return Ok(cont());
    };
    let info = field_at(s, &idx);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let np = nat_usize(proj_info.num_params());
    let Some(major) = args.get(np).cloned() else {
        return Ok(cont());
    };
    let major = if zeta_delta && slean_leanobj::expr_eq::expr_eqv(&major, info.fvar()) {
        let id = crate::data::vocab::expr::fvar_id_bang(&major);
        match crate::meta::meta_basic::exports::fvar_id_get_value_q(m, id, false)?
            .get()
            .cloned()
        {
            Some(v) => v,
            None => major,
        }
    } else {
        major
    };
    let arity = nat_usize(cval.num_params()) + nat_usize(cval.num_fields());
    if !crate::data::vocab::expr::is_app_of_arity(
        &major,
        proj_info.ctor_name(),
        lean_obj::Nat::from_u64(arity as u64),
    ) {
        return Ok(cont());
    }
    let major_args = crate::data::vocab::expr::get_app_args(major);
    let Some(a) = major_args.get(np + nat_usize(proj_info.i())).cloned() else {
        return Ok(cont());
    };
    let rest: Vec<Expr> = args.iter().skip(np + 1).cloned().collect();
    Ok(crate::meta::transform::Step::Visit(
        crate::data::vocab::expr::mk_app_n(a, &LArray::from_vec(rest)),
    ))
}

/// `fieldNormalizeExpr e zetaDelta`: parent projections reduced (`reduceFieldProjs`), then parent
/// constructors eta-reduced.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.fieldNormalizeExpr",
    boxed
)]
pub fn field_normalize_expr(
    m: &mut TermM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: StructState,
) -> StructR<Expr> {
    let ancestors = name_map(s.ancestor_field_idx());
    let r = reduce_field_projs(m, e, zeta_delta, s)?;
    let (e, s) = (r.fst().clone(), r.snd().clone());
    let (p, _scope_p) = crate::elab::scoped::scoped_fn(1, move |args| {
        use slean_rt::containers::tree_map::TreeMapExt;
        let n = Name::from_obj(args.into_iter().next().expect("a name"));
        lean_obj::Obj::boxed(ancestors.contains(qc, &n) as usize)
    });
    let e = crate::meta::structure::exports::eta_struct_reduce(m.inner_mut(), e, p.into_obj())?;
    Ok(Prod::new(e, s))
}

static_names! {
    AUTO_PARAM = "autoParam";
}

/// `instantiateLCtxMVars lctx` in `MetaM`: the local context with its types and values
/// instantiated, declaration by declaration.
fn instantiate_lctx_mvars(
    m: &mut MetaM<'_>,
    lctx: &lean_types::lean::local_context::LocalContext,
) -> R<lean_types::lean::local_context::LocalContext> {
    use lean_types::lean::local_context::{LocalContextApi, LocalDeclKind, LocalDeclView};
    use slean_rt::containers::tree_map::TreeMapExt;
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::lean::expr::FVarId,
        Name,
    >::from_obj(lctx.aux_decl_to_full_name().clone());
    let mut out = crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
        .get()
        .clone();
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    for d in decls.iter().filter_map(|d| d.get().cloned()) {
        match d.view() {
            LocalDeclView::Cdecl {
                fvar_id,
                user_name,
                r#type,
                bi,
                kind,
                ..
            } => {
                let ty = term::instantiate_mvars(m, r#type.clone());
                if kind as u8 == LocalDeclKind::AuxDecl as u8 {
                    let Some(full_name) = aux.get(fvar_qc, fvar_id).cloned() else {
                        let text = LString::new(&format!(
                            "Invalid auxiliary declaration found in local context: {} does not have an associated full name.",
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                user_name.clone(),
                                true
                            )
                            .as_str()
                        ));
                        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                            &LString::new("Lean.MetavarContext"),
                            &LString::new("Lean.instantiateLCtxMVars"),
                            lean_obj::Nat::from_u64(673),
                            lean_obj::Nat::from_u64(12),
                            &text,
                        );
                        // `panic!` in the monad: the message reported, then its default action (an error).
                        panic_meta_msg::<()>(msg)?;
                        return Ok(out);
                    };
                    out = crate::data::vocab::local_context::mk_aux_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        full_name,
                    );
                } else {
                    out = crate::data::vocab::local_context::mk_local_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
                        lean_types::lean::local_context::LocalDeclKind::from_repr(kind as u8),
                    );
                }
            }
            LocalDeclView::Ldecl {
                fvar_id,
                user_name,
                r#type,
                value,
                nondep,
                kind,
                ..
            } => {
                let ty = term::instantiate_mvars(m, r#type.clone());
                let v = term::instantiate_mvars(m, value.clone());
                out = crate::data::vocab::local_context::mk_let_decl(
                    out,
                    fvar_id.clone(),
                    user_name.clone(),
                    ty,
                    v,
                    nondep,
                    lean_types::lean::local_context::LocalDeclKind::from_repr(kind as u8),
                );
            }
            _ => unreachable!(),
        }
    }
    Ok(out)
}

/// `mkCtorLCtx`: the local context of the constructor: non-constructor fields eliminated (their
/// values substituted), subobject fields as assumptions, `autoParam` defaults on the types.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkCtorLCtx",
    boxed
)]
pub fn mk_ctor_l_ctx(
    m: &mut TermM<'_>,
    s: StructState,
) -> StructR<lean_types::lean::local_context::LocalContext> {
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    use lean_types::lean::local_context::{LocalDecl, LocalDeclApi, LocalDeclView};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_rt::containers::hash_map::HashMapExt;
    type ExprMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>;
    let field_infos = s.fields().clone();
    let mut fvar_map: ExprMap = ExprMap::empty();
    let lctx0 = m.inner().ctx().lctx().clone();
    let mut lctx = instantiate_lctx_mvars(m.inner_mut(), &lctx0)?;
    let replace = |fvar_map: &ExprMap, e: &Expr| -> Expr {
        let map = fvar_map.clone();
        let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
            let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
            match map.get(&e) {
                Some(v) => lean_types::Option::some(v.clone()).into_obj(),
                None => lean_types::Option::<Expr>::none().into_obj(),
            }
        });
        crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
    };
    for field in field_infos.iter() {
        let fvar_id = crate::data::vocab::expr::fvar_id_bang(field.fvar());
        if !struct_field_kind_is_in_ctor(field.kind()) {
            lctx = crate::data::vocab::local_context::erase(lctx, &fvar_id);
            let e = match field.proj_expr_q().get().cloned() {
                Some(e) => Some(e),
                None => crate::meta::meta_basic::exports::fvar_id_get_value_q(
                    m.inner_mut(),
                    fvar_id.clone(),
                    false,
                )?
                .get()
                .cloned(),
            };
            let Some(e) = e else {
                let msg = text("Internal error in mkCtorLCtx: Non-constructor field has no value");
                return throw_error(m, msg);
            };
            let e = term::instantiate_mvars(m.inner_mut(), e);
            let v = replace(&fvar_map, &e);
            fvar_map = fvar_map.insert(field.fvar().clone(), v);
        } else {
            let (map, binfo) = (fvar_map.clone(), field.binfo());
            let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
                let decl = LocalDecl::from_obj(args.into_iter().next().expect("a declaration"));
                let r = match decl.view() {
                    LocalDeclView::Cdecl {
                        index,
                        fvar_id,
                        user_name,
                        r#type,
                        kind,
                        ..
                    }
                    | LocalDeclView::Ldecl {
                        index,
                        fvar_id,
                        user_name,
                        r#type,
                        kind,
                        ..
                    } => {
                        let m2 = map.clone();
                        let (g, _scope_g) = crate::elab::scoped::scoped_fn(1, move |args| {
                            let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
                            match m2.get(&e) {
                                Some(v) => lean_types::Option::some(v.clone()).into_obj(),
                                None => lean_types::Option::<Expr>::none().into_obj(),
                            }
                        });
                        LocalDecl::cdecl(
                            index.clone(),
                            fvar_id.clone(),
                            user_name.clone(),
                            crate::data::util::replace_expr::expr_replace(&g.into_obj(), r#type),
                            binfo,
                            kind,
                        )
                    }
                    _ => unreachable!(),
                };
                r.into_obj()
            });
            lctx = crate::data::vocab::local_context::odb_entries::modify_local_decl(
                lctx,
                fvar_id.clone(),
                f.into_obj(),
            );
            if let Some(d) = field.resolved_default_q().get() {
                if let StructFieldDefaultView::AutoParam { tactic } = d.view() {
                    let fty = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        field.fvar().clone(),
                    )?;
                    let u = crate::meta::infer_type::exports::get_level(m.inner_mut(), fty)?;
                    let tactic = tactic.clone();
                    let (g, _scope_g) = crate::elab::scoped::scoped_fn(1, move |args| {
                        let decl =
                            LocalDecl::from_obj(args.into_iter().next().expect("a declaration"));
                        let ty = crate::data::vocab::local_context::ty(&decl);
                        let c = crate::data::vocab::expr::mk_const(
                            AUTO_PARAM.get().clone(),
                            lean_types::ListApi::from_vec(vec![u.clone()]),
                        );
                        let ty = crate::data::vocab::expr::mk_app2(c, ty, tactic.clone());
                        crate::data::vocab::local_context::set_type(decl, ty).into_obj()
                    });
                    lctx = crate::data::vocab::local_context::odb_entries::modify_local_decl(
                        lctx,
                        fvar_id,
                        g.into_obj(),
                    );
                }
            }
        }
    }
    Ok(Prod::new(lctx, s))
}

static_names! {
    ELAB_STRUCTURE = "Elab.structure";
}

/// `withFreshCache x` in `TermElabM`: `x` with an empty `Meta` cache, the old one restored after.
fn with_fresh_cache<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    let saved = m.inner().with_state(|s| s.cache().clone());
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.inner_mut().state().update(|s| s.with_cache(empty));
    let r = x(m);
    m.inner_mut().state().update(|s| s.with_cache(saved));
    r
}

/// `mkCtor view r params`: the constructor of the structure over its constructor fields, in
/// "field normal form", with the parameters' binder updates.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkCtor",
    boxed
)]
pub fn mk_ctor(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    params: LArray<Expr>,
    s: StructState,
) -> StructR<lean_types::lean::declaration::Constructor> {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    use lean_types::lean::elab::structure::StructViewApi;
    let ctor = struct_view_ctor(&view);
    let private = crate::core::private_name::is_private_name(ctor.decl_name());
    term::without_exporting_when(m, private, move |m| {
        let rf = {
            use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
            view.to_inductive_view().r#ref().clone()
        };
        let (view, r, params, s) = (view.clone(), r.clone(), params.clone(), s.clone());
        term::with_ref(m, &rf, move |m| mk_ctor_core(m, &view, &r, &params, s))
    })
}

fn mk_ctor_core(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    r: &lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    params: &LArray<Expr>,
    s: StructState,
) -> StructR<lean_types::lean::declaration::Constructor> {
    use lean_types::lean::declaration::{Constructor, ConstructorApi};
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, ElabHeaderResultApi};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_rt::containers::hash_map::HashMapExt;
    let ctor = struct_view_ctor(view);
    let p = crate::elab_decl::mutual_inductive::elab_param_info_updates_obj(
        m,
        params.clone(),
        args(ctor.binders()),
        &|_, _| Ok(true),
    )?;
    let (binders, overrides) = (p.fst().clone(), p.snd().clone());
    if !binders.is_empty() {
        use lean_types::init::prelude::SyntaxApi;
        let n = <Syntax as SyntaxApi>::node(
            lean_types::init::prelude::SourceInfo::none(),
            name_of("null"),
            binders,
        );
        let msg = text("Expecting binders that update binder kinds of type parameters.");
        return throw_error_at(m, &n, msg);
    }
    let cb = ctor.binders().clone();
    trace(m, ELAB_STRUCTURE.get(), move || {
        cat(
            text("constructor param overrides "),
            crate::data::vocab::message_format::of_syntax(cb),
        )
    })?;
    let lr = mk_ctor_l_ctx(m, s)?;
    let (lctx, s) = (lr.fst().clone(), lr.snd().clone());
    let ty = term::instantiate_mvars(
        m.inner_mut(),
        crate::data::vocab::expr::mk_app_n(r.ind_f_var().clone(), params),
    );
    let field_ctor_fvars: Vec<Expr> = s
        .fields()
        .iter()
        .filter(|f| struct_field_kind_is_in_ctor(f.kind()))
        .map(|f| f.fvar().clone())
        .collect();
    let ty = crate::data::vocab::local_context::binding_entries::mk_forall(
        lctx.clone(),
        &LArray::from_vec(field_ctor_fvars),
        &ty,
        true,
        false,
    );
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        LArray::new(),
    );
    let (params, s2) = (params.clone(), s.clone());
    let decl_name = ctor.decl_name().clone();
    let ty = with_fresh_cache(m, move |m| {
        term::with_meta_ctx(m, &ctx, move |m| -> R<Expr> {
            let t2 = ty.clone();
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("constructor type before reductions:"),
                    crate::data::vocab::message_format::indent_expr_port(t2),
                )
            })?;
            let r = field_normalize_expr(m, ty, true, s2)?;
            let ty = r.fst().clone();
            let t2 = ty.clone();
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("constructor type after reductions:"),
                    crate::data::vocab::message_format::indent_expr_port(t2),
                )
            })?;
            let ty = crate::meta::binding::exports::mk_forall_fvars(
                m.inner_mut(),
                &params,
                ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )?;
            let ty = term::instantiate_mvars(m.inner_mut(), ty);
            let ty = crate::data::vocab::expr2::infer_implicit(
                ty,
                &lean_obj::Nat::from_u64(params.len() as u64),
                true,
            );
            let map = lean_types::lean_std::data::hash_map::basic::HashMap::<
                Expr,
                Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
            >::from_obj(overrides.clone());
            let infos: Vec<
                lean_types::Option<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
            > = params
                .iter()
                .map(|p| match map.get(p) {
                    Some(v) => lean_types::Option::some(v.snd().clone()),
                    None => lean_types::Option::none(),
                })
                .collect();
            let ty = crate::data::vocab::expr2::update_forall_binder_infos(
                ty,
                &lean_types::ListApi::from_vec(infos),
            );
            let t2 = ty.clone();
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("full constructor type:"),
                    crate::data::vocab::message_format::indent_expr_port(t2),
                )
            })?;
            Ok(ty)
        })
    })?;
    Ok(Prod::new(Constructor::mk(decl_name, ty), s))
}

/// `mkFlatCtorExpr levelParams params ctor replaceIndFVars`: the flat constructor, taking every
/// non-parent field directly (parent fields zeta-reduced, `autoParam` defaults kept).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkFlatCtorExpr",
    boxed
)]
pub fn mk_flat_ctor_expr(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: &LArray<Expr>,
    ctor: lean_types::lean::declaration::ConstructorVal,
    replace_ind_f_vars: lean_obj::Obj,
    s: StructState,
) -> StructR<Expr> {
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    let replace = |m: &mut TermM<'_>, e: Expr| -> R<Expr> {
        let r = Closure::from_obj(replace_ind_f_vars.clone())
            .call(m.inner_mut(), vec![e.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        Ok(Expr::from_obj(r))
    };
    let levels: Vec<lean_types::lean::level::Level> = level_params
        .iter()
        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
        .collect();
    let mut val = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(
            ctor.to_constant_val().name().clone(),
            lean_types::ListApi::from_vec(levels),
        ),
        &params,
    );
    let field_infos = s.fields().clone();
    for fi in field_infos.iter() {
        if struct_field_kind_is_in_ctor(fi.kind()) {
            val = crate::data::vocab::expr::mk_app(val, fi.fvar().clone());
        }
    }
    let parent_fvars: LArray<lean_types::lean::expr::FVarId> = LArray::from_vec(
        field_infos
            .iter()
            .filter(|f| struct_field_kind_is_parent(f.kind()))
            .map(|f| crate::data::vocab::expr::fvar_id_bang(f.fvar()))
            .collect(),
    );
    let v = term::instantiate_mvars(m.inner_mut(), val);
    val =
        crate::meta::transform::exports::zeta_delta_fvars(m.inner_mut(), v, parent_fvars.clone())?;
    let fields2: Vec<StructFieldInfo> = field_infos
        .iter()
        .filter(|f| !struct_field_kind_is_parent(f.kind()))
        .cloned()
        .collect();
    for fi in fields2.iter().rev() {
        let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
            m.inner_mut(),
            crate::data::vocab::expr::fvar_id_bang(fi.fvar()),
        )?;
        let dty = crate::data::vocab::local_context::ty(&decl);
        let ty = match fi.resolved_default_q().get().map(|d| d.view()) {
            Some(StructFieldDefaultView::AutoParam { tactic }) => {
                crate::meta::app_builder::exports::mk_app_m(
                    m.inner_mut(),
                    AUTO_PARAM.get().clone(),
                    LArray::from_vec(vec![dty, tactic.clone()]),
                )?
            }
            _ => dty,
        };
        let t = term::instantiate_mvars(m.inner_mut(), ty);
        let ty = crate::meta::transform::exports::zeta_delta_fvars(
            m.inner_mut(),
            t,
            parent_fvars.clone(),
        )?;
        let ty = replace(m, ty)?;
        let body =
            slean_leanobj::abstract_::abstract_(&val, &LArray::from_vec(vec![fi.fvar().clone()]));
        val = crate::data::vocab::expr::mk_lambda(
            slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &crate::data::vocab::local_context::user_name(&decl),
            ),
            crate::data::vocab::local_context::binder_info(&decl),
            ty,
            body,
        );
    }
    val = crate::meta::binding::exports::mk_lambda_fvars(
        m.inner_mut(),
        &params,
        val,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let val = replace(m, val)?;
    field_normalize_expr(m, val, true, s)
}

/// `mkFlatCtor levelParams params structName replaceIndFVars`: the flat constructor added as an
/// abbreviation.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkFlatCtor",
    boxed
)]
pub fn mk_flat_ctor(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    struct_name: Name,
    replace_ind_f_vars: lean_obj::Obj,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{
        ConstantValApi, ConstructorValApi, Declaration, DeclarationApi, DefinitionVal,
        DefinitionValApi,
    };
    let env = m.inner().inner().env();
    let ctor = crate::env::structure::get_structure_ctor(env, struct_name);
    let ctor_name = ctor.to_constant_val().name().clone();
    let private = crate::core::private_name::is_private_name(&ctor_name);
    term::without_exporting_when(m, private, move |m| {
        let r = mk_flat_ctor_expr(
            m,
            level_params.clone(),
            &params,
            ctor.clone(),
            replace_ind_f_vars.clone(),
            s.clone(),
        )?;
        let (val, s) = (r.fst().clone(), r.snd().clone());
        let ctx = {
            use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
            MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(
                    m.inner().ctx().clone(),
                    crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
                        .get()
                        .clone(),
                ),
                LArray::new(),
            )
        };
        let v2 = val.clone();
        term::with_meta_ctx(m, &ctx, move |m| {
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("created flat constructor:"),
                    crate::data::vocab::message_format::indent_expr_port(v2),
                )
            })
        })?;
        let flat_ctor_name =
            crate::env::structure::mk_flat_ctor_of_struct_ctor_name(ctor_name.clone());
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), val.clone())?;
        let ty = term::instantiate_mvars(m.inner_mut(), ty);
        let r = Closure::from_obj(replace_ind_f_vars.clone())
            .call(m.inner_mut(), vec![ty.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        let val_type = crate::data::vocab::expr2::infer_implicit(
            Expr::from_obj(r),
            &lean_obj::Nat::from_u64(params.len() as u64),
            true,
        );
        let env = m.inner().inner().env();
        let unsafe_ = crate::env::environment::has_unsafe(env.clone(), &val_type)
            || crate::env::environment::has_unsafe(env, &val);
        let all = lean_types::ListApi::from_vec(vec![flat_ctor_name.clone()]);
        let dval = DefinitionVal::mk(
            lean_types::lean::declaration::ConstantVal::mk(
                flat_ctor_name,
                level_params.clone(),
                val_type,
            ),
            val,
            lean_types::lean::declaration::ReducibilityHints::abbrev(),
            if unsafe_ {
                lean_types::lean::declaration::DefinitionSafety::Unsafe
            } else {
                lean_types::lean::declaration::DefinitionSafety::Safe
            },
            all,
        );
        crate::env::add_decl::add_decl(
            m.inner_mut().inner_mut(),
            Declaration::defn_decl(dval),
            false,
        )?;
        Ok(Prod::new(unit(), s))
    })
}

/// `addDefaults levelParams params replaceIndFVars`: the default-value functions of the fields
/// (own defaults under `mkDefaultFnOfProjFn`, inherited ones under
/// `mkInheritedDefaultFnOfProjFn`), abstracted over the parameters and the fields they use.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.addDefaults",
    boxed
)]
pub fn add_defaults(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    replace_ind_f_vars: lean_obj::Obj,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let field_infos = s.fields().clone();
    let lctx0 = m.inner().ctx().lctx().clone();
    let mut lctx = instantiate_lctx_mvars(m.inner_mut(), &lctx0)?;
    for p in params.iter() {
        lctx = crate::data::vocab::local_context::lctx_set_binder_info(
            lctx,
            crate::data::vocab::expr::fvar_id_bang(p),
            lean_types::lean::expr::BinderInfo::Implicit,
        );
    }
    let parent_fvar_ids: LArray<lean_types::lean::expr::FVarId> = LArray::from_vec(
        field_infos
            .iter()
            .filter(|f| struct_field_kind_is_parent(f.kind()))
            .map(|f| crate::data::vocab::expr::fvar_id_bang(f.fvar()))
            .collect(),
    );
    let fields: Vec<StructFieldInfo> = field_infos
        .iter()
        .filter(|f| !struct_field_kind_is_parent(f.kind()))
        .cloned()
        .collect();
    let local_insts = m.inner().ctx().local_instances().clone();
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        local_insts,
    );
    let s2 = s.clone();
    term::with_meta_ctx(m, &ctx, move |m| -> R<()> {
        for fi in field_infos.iter() {
            let own = match fi.default_q().get().map(|d| d.view()) {
                Some(StructFieldDefaultView::OptParam { value }) => Some(value.clone()),
                _ => None,
            };
            if let Some(value) = own {
                let private = crate::core::private_name::is_private_name(fi.decl_name());
                let decl_name =
                    crate::env::structure::mk_default_fn_of_proj_fn(fi.decl_name().clone());
                let (lp, ps, rif, pf, fs, st) = (
                    level_params.clone(),
                    params.clone(),
                    replace_ind_f_vars.clone(),
                    parent_fvar_ids.clone(),
                    fields.clone(),
                    s2.clone(),
                );
                term::without_exporting_when(m, private, move |m| {
                    add_default(
                        m,
                        &lp,
                        &ps,
                        &rif,
                        &pf,
                        &fs,
                        &st,
                        decl_name.clone(),
                        value.clone(),
                    )?;
                    Ok(unit())
                })?;
            } else if let Some(StructFieldDefaultView::OptParam { value }) =
                fi.resolved_default_q().get().map(|d| d.view())
            {
                let decl_name = crate::env::structure::mk_inherited_default_fn_of_proj_fn(
                    fi.decl_name().clone(),
                );
                add_default(
                    m,
                    &level_params,
                    &params,
                    &replace_ind_f_vars,
                    &parent_fvar_ids,
                    &fields,
                    &s2,
                    decl_name,
                    value.clone(),
                )?;
            }
        }
        Ok(())
    })?;
    Ok(Prod::new(unit(), s))
}

/// `addDefaults.addDefault declName value`.
#[allow(clippy::too_many_arguments)]
fn add_default(
    m: &mut TermM<'_>,
    level_params: &lean_types::List<Name>,
    params: &LArray<Expr>,
    replace_ind_f_vars: &lean_obj::Obj,
    parent_fvar_ids: &LArray<lean_types::lean::expr::FVarId>,
    fields: &[StructFieldInfo],
    s: &StructState,
    decl_name: Name,
    value: Expr,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{
        Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
    };
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let value = term::instantiate_mvars(m.inner_mut(), value);
    if crate::data::vocab::expr::has_mvar(&value)
        || crate::data::util::sorry::has_synthetic_sorry(&value)
    {
        return Ok(());
    }
    let value = crate::meta::app_builder::exports::mk_id(m.inner_mut(), value)?;
    let mut value = crate::meta::transform::exports::zeta_delta_fvars(
        m.inner_mut(),
        value,
        parent_fvar_ids.clone(),
    )?;
    for fi in fields.iter().rev() {
        let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
            m.inner_mut(),
            crate::data::vocab::expr::fvar_id_bang(fi.fvar()),
        )?;
        let ty = crate::meta::transform::exports::zeta_delta_fvars(
            m.inner_mut(),
            crate::data::vocab::local_context::ty(&decl),
            parent_fvar_ids.clone(),
        )?;
        let val2 =
            slean_leanobj::abstract_::abstract_(&value, &LArray::from_vec(vec![fi.fvar().clone()]));
        if slean_leanobj::loose_bvars::has_loose_bvar_at(&val2, &lean_obj::Nat::from_u64(0)) {
            value = crate::data::vocab::expr::mk_lambda(
                crate::data::vocab::local_context::user_name(&decl),
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                val2,
            );
        }
    }
    let value = crate::meta::binding::exports::mk_lambda_fvars(
        m.inner_mut(),
        params,
        value,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let r = field_normalize_expr(m, value, true, s.clone())?;
    let value = r.fst().clone();
    let value = Expr::from_obj(
        Closure::from_obj(replace_ind_f_vars.clone())
            .call(m.inner_mut(), vec![value.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?,
    );
    let empty = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(
            m.inner().ctx().clone(),
            crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
                .get()
                .clone(),
        ),
        LArray::new(),
    );
    let v2 = value.clone();
    term::with_meta_ctx(m, &empty, move |m| {
        trace(m, ELAB_STRUCTURE.get(), move || {
            cat(
                text("default value after abstraction:"),
                crate::data::vocab::message_format::indent_expr_port(v2),
            )
        })
    })?;
    if crate::data::vocab::expr::has_fvar(&value) {
        let v2 = value.clone();
        term::with_meta_ctx(m, &empty, move |m| {
            let msg = cat(
                text("Internal error: Default value contains fvars"),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_expr_port(v2),
                ),
            );
            crate::core::rt::log::log_error(m, msg)?;
            Ok(())
        })?;
    }
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), value.clone())?;
    let env = m.inner().inner().env();
    let unsafe_ = crate::env::environment::has_unsafe(env.clone(), &ty)
        || crate::env::environment::has_unsafe(env, &value);
    let all = lean_types::ListApi::from_vec(vec![decl_name.clone()]);
    let dval = DefinitionVal::mk(
        lean_types::lean::declaration::ConstantVal::mk(decl_name, level_params.clone(), ty),
        value,
        lean_types::lean::declaration::ReducibilityHints::abbrev(),
        if unsafe_ {
            lean_types::lean::declaration::DefinitionSafety::Unsafe
        } else {
            lean_types::lean::declaration::DefinitionSafety::Safe
        },
        all,
    );
    crate::env::add_decl::add_decl(
        m.inner_mut().inner_mut(),
        Declaration::defn_decl(dval),
        false,
    )?;
    Ok(())
}

/// `mkCoercionToCopiedParent levelParams params view source parent parentType parentVal`: the
/// projection to a parent that is not a subobject (a theorem or opaque for propositions).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkCoercionToCopiedParent",
    boxed
)]
pub fn mk_coercion_to_copied_parent(
    m: &mut MetaM<'_>,
    level_params: lean_types::List<Name>,
    params: &LArray<Expr>,
    view: lean_types::lean::elab::structure::StructView,
    source: Expr,
    parent: lean_types::lean::elab::structure::StructParentInfo,
    parent_type: Expr,
    parent_val: Expr,
) -> R<lean_types::lean::structure::StructureParentInfo> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
        OpaqueVal, OpaqueValApi, TheoremVal, TheoremValApi,
    };
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::{StructParentInfoApi, StructViewApi};
    use lean_types::lean::structure::{StructureParentInfo, StructureParentInfoApi};
    let iv = view.to_inductive_view().clone();
    let is_prop = crate::meta::infer_type::exports::is_prop(m, parent_type.clone())?;
    let env = m.inner().env();
    let class_parent = iv.is_class() && crate::env::class::is_class(env, parent.struct_name());
    let inner = crate::meta::binding::exports::mk_forall_fvars(
        m,
        &LArray::from_vec(vec![source.clone()]),
        parent_type.clone(),
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let outer = crate::meta::binding::exports::mk_forall_fvars(
        m,
        &params,
        inner,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let mut decl_type = term::instantiate_mvars(m, outer);
    if class_parent {
        decl_type = set_source_inst_implicit(decl_type);
    }
    let decl_type = crate::data::vocab::expr2::infer_implicit(
        decl_type,
        &lean_obj::Nat::from_u64(params.len() as u64),
        true,
    );
    let inner = crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &LArray::from_vec(vec![source]),
        parent_val,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let outer = crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &params,
        inner,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let decl_val = term::instantiate_mvars(m, outer);
    let decl_name = parent.decl_name().clone();
    let cval = ConstantVal::mk(decl_name.clone(), level_params, decl_type);
    let all = || lean_types::ListApi::from_vec(vec![decl_name.clone()]);
    let is_unsafe = iv.modifiers().is_unsafe();
    if is_prop {
        let decl = if is_unsafe {
            Declaration::opaque_decl(OpaqueVal::mk(cval, decl_val, true, all()))
        } else {
            Declaration::thm_decl(TheoremVal::mk(cval, decl_val, all()))
        };
        crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
    } else {
        let dval = DefinitionVal::mk(
            cval,
            decl_val,
            lean_types::lean::declaration::ReducibilityHints::abbrev(),
            if is_unsafe {
                lean_types::lean::declaration::DefinitionSafety::Unsafe
            } else {
                lean_types::lean::declaration::DefinitionSafety::Safe
            },
            all(),
        );
        crate::env::add_decl::add_and_compile(
            m.inner_mut(),
            Declaration::defn_decl(dval),
            true,
            false,
        )?;
    }
    if !class_parent && !crate::meta::infer_type::exports::is_prop(m, parent_type)? {
        let dn = decl_name.clone();
        term::meta_modify_env(m, move |env| {
            crate::env::reducibility_attrs::set_reducibility_status_core(
                env,
                dn,
                lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible,
                lean_types::lean::attributes::AttributeKind::from_repr(0),
                Name::anonymous(),
            )
        });
    }
    crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
        m,
        decl_name.clone(),
        iv.r#ref(),
        (parent.r#ref()).clone(),
    )?;
    let (dn, np, sn, ic) = (
        decl_name.clone(),
        params.len(),
        parent.struct_name().clone(),
        iv.is_class(),
    );
    term::meta_modify_env(m, move |env| {
        let from_class = ic && crate::env::class::is_class(env.clone(), &sn);
        crate::core::proj_fns::add_aux_parent_projection_info(
            env,
            dn,
            lean_obj::Nat::from_u64(np as u64),
            from_class,
        )
    });
    Ok(StructureParentInfo::mk(
        parent.struct_name().clone(),
        false,
        decl_name,
    ))
}

/// `mkRemainingProjections levelParams params view`: the parent projections; copied parents get a
/// coercion function, with the field fvars replaced by projections of `self`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkRemainingProjections",
    boxed
)]
pub fn mk_remaining_projections(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    view: lean_types::lean::elab::structure::StructView,
    s: StructState,
) -> StructR<LArray<lean_types::lean::structure::StructureParentInfo>> {
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::{StructParentInfoApi, StructViewApi};
    use lean_types::lean::structure::{StructureParentInfo, StructureParentInfoApi};
    let us: Vec<lean_types::lean::level::Level> = level_params
        .iter()
        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
        .collect();
    let us: lean_types::List<lean_types::lean::level::Level> = lean_types::ListApi::from_vec(us);
    let struct_type = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(
            view.to_inductive_view().decl_name().clone(),
            us.clone(),
        ),
        &params,
    );
    let s2 = s.clone();
    let infos = term::with_local_decl(
        m,
        name_of("self"),
        lean_types::lean::expr::BinderInfo::Default as u8,
        struct_type,
        0,
        move |m, source| -> R<Vec<StructureParentInfo>> {
            use slean_rt::containers::hash_map::HashMapExt;
            type ExprMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>;
            let replace = |map: &ExprMap, e: &Expr| -> Expr {
                let map = map.clone();
                let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
                    let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
                    match map.get(&e) {
                        Some(v) => lean_types::Option::some(v.clone()).into_obj(),
                        None => lean_types::Option::<Expr>::none().into_obj(),
                    }
                });
                crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
            };
            let mut fvar_to_const = ExprMap::empty();
            for field in s2.fields().iter() {
                if struct_field_kind_is_in_ctor(field.kind()) {
                    let proj = crate::data::vocab::expr::mk_app(
                        crate::data::vocab::expr::mk_app_n(
                            crate::data::vocab::expr::mk_const(
                                field.decl_name().clone(),
                                us.clone(),
                            ),
                            &params,
                        ),
                        source.clone(),
                    );
                    fvar_to_const = fvar_to_const.insert(field.fvar().clone(), proj);
                }
            }
            for field in s2.fields().iter() {
                if struct_field_kind_is_in_ctor(field.kind()) {
                    continue;
                }
                let val = match field.proj_expr_q().get().cloned() {
                    Some(v) => Some(v),
                    None => crate::meta::meta_basic::exports::fvar_id_get_value_q(
                        m.inner_mut(),
                        crate::data::vocab::expr::fvar_id_bang(field.fvar()),
                        false,
                    )?
                    .get()
                    .cloned(),
                };
                let Some(val) = val else {
                    let msg = crate::m!(
                        "Internal error in mkRemainingProjections: `",
                        field.name().clone(),
                        "` has no value"
                    );
                    return throw_error(m, msg);
                };
                let val = term::instantiate_mvars(m.inner_mut(), val);
                let val = replace(&fvar_to_const, &val);
                let val = field_normalize_expr(m, val, false, s2.clone())?
                    .fst()
                    .clone();
                fvar_to_const = fvar_to_const.insert(field.fvar().clone(), val);
            }
            let mut parent_infos = Vec::new();
            for parent in s2.parents().iter() {
                if parent.subobject() {
                    use slean_rt::containers::tree_map::TreeMapExt;
                    let Some(idx) = name_map(s2.ancestor_field_idx())
                        .get(qc, parent.struct_name())
                        .cloned()
                    else {
                        let msg = unreachable_msg(
                            "Lean.Elab.Structure",
                            "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkRemainingProjections",
                            1479,
                            65,
                        );
                        panic_meta_msg::<()>(msg)?;
                        continue;
                    };
                    let info = field_at(&s2, &idx);
                    parent_infos.push(StructureParentInfo::mk(
                        parent.struct_name().clone(),
                        true,
                        info.decl_name().clone(),
                    ));
                } else {
                    let ty = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        parent.fvar().clone(),
                    )?;
                    let ty = term::instantiate_mvars(m.inner_mut(), ty);
                    // Lean v4.38 (`Structure.lean`, lean4#16714): skip parent projection when
                    // metavariables remain (already reported by `checkOtherParents`).
                    if crate::data::vocab::expr::has_mvar(&ty) {
                        continue;
                    }
                    let parent_type = replace(&fvar_to_const, &ty);
                    let parent_type = field_normalize_expr(m, parent_type, false, s2.clone())?
                        .fst()
                        .clone();
                    let parent_value = match fvar_to_const.get(parent.fvar()).cloned() {
                        Some(v) => v,
                        None => {
                            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                                &LString::new("Std.Data.DHashMap.Internal.AssocList.Basic"),
                                &LString::new("Std.DHashMap.Internal.AssocList.get!"),
                                lean_obj::Nat::from_u64(163),
                                lean_obj::Nat::from_u64(11),
                                &LString::new("key is not present in hash table"),
                            );
                            panic_with(msg, {
                                use lean_types::init::prelude::InhabitedApi;
                                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                                    .get()
                                    .default()
                                    .clone()
                            })
                        }
                    };
                    let info = mk_coercion_to_copied_parent(
                        m.inner_mut(),
                        level_params.clone(),
                        &params,
                        view.clone(),
                        source.clone(),
                        parent.clone(),
                        parent_type,
                        parent_value,
                    )?;
                    parent_infos.push(info);
                }
            }
            Ok(parent_infos)
        },
    )?;
    Ok(Prod::new(LArray::from_vec(infos), s))
}

static_names! {
    ID_NAME = "id";
}

/// `instantiateStructDefaultValueFn? defaultFn none params fieldVal?` in `TermElabM`, with
/// `fieldVal?` reading the structure state: the default value with the parameters and the field
/// values it uses instantiated (`id` markers dropped).
fn instantiate_struct_default_value_fn_q(
    m: &mut TermM<'_>,
    default_fn: Name,
    params: &LArray<Expr>,
    field_val_q: impl Fn(&Name) -> Option<Expr>,
) -> R<Option<Expr>> {
    let cinfo = crate::core::rt::monad_env::get_const_info(m.inner_mut(), default_fn)?;
    let us = crate::meta::meta_basic::exports::mk_fresh_level_mvars_for(m.inner_mut(), &cinfo)?;
    let n_params = crate::data::vocab::declaration::level_params(&cinfo)
        .iter()
        .count();
    if us.iter().count() != n_params {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Meta.Structure"),
            &LString::new("Lean.Meta.instantiateStructDefaultValueFn?"),
            lean_obj::Nat::from_u64(202),
            lean_obj::Nat::from_u64(2),
            &LString::new("assertion violation: us.length == cinfo.levelParams.length\n  "),
        );
        panic_meta_msg::<()>(msg)?;
        return Ok(None);
    }
    let mut val = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &cinfo,
        us,
        false,
    )?;
    for param in params.iter() {
        let ExprView::Lam {
            binder_type, body, ..
        } = val.view()
        else {
            return Ok(None);
        };
        let (t, b) = (binder_type.clone(), body.clone());
        let pty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), param.clone())?;
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), pty, t)? {
            return Ok(None);
        }
        val = slean_leanobj::instantiate::instantiate1(&b, param);
    }
    let _ = cinfo;
    loop {
        match val.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                ..
            } => {
                let (n, d, b) = (binder_name.clone(), binder_type.clone(), body.clone());
                let Some(v) = field_val_q(&n) else {
                    return Ok(None);
                };
                let vty =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), v.clone())?;
                if !crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), vty, d)? {
                    return Ok(None);
                }
                val = slean_leanobj::instantiate::instantiate1(&b, &v);
            }
            _ => {
                if crate::data::vocab::expr::is_app_of_arity(
                    &val,
                    ID_NAME.get(),
                    lean_obj::Nat::from_u64(2),
                ) {
                    let args = crate::data::vocab::expr::get_app_args(val.clone());
                    return Ok(args.get(1).cloned());
                }
                return Ok(Some(val));
            }
        }
    }
}

/// `getFieldDefaultValue? structName params fieldName`: the default value of the field set at
/// `structName`, instantiated with the field fvars (a warning when it cannot be).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.getFieldDefaultValue?",
    boxed
)]
pub fn get_field_default_value_q(
    m: &mut TermM<'_>,
    struct_name: Name,
    params: &LArray<Expr>,
    field_name: Name,
    s: StructState,
) -> StructR<lean_types::Option<Expr>> {
    use crate::core::rt::CoreOps;
    use slean_rt::containers::tree_map::TreeMapExt;
    let env = m.inner().inner().env();
    let Some(def_fn) = crate::env::structure::get_default_fn_for_field_q(
        env,
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned() else {
        return Ok(Prod::new(lean_types::Option::none(), s));
    };
    let s2 = s.clone();
    let field_val_q = move |n: &Name| -> Option<Expr> {
        name_map(s2.field_idx())
            .get(qc, n)
            .map(|idx| field_at(&s2, idx).fvar().clone())
    };
    match instantiate_struct_default_value_fn_q(m, def_fn, &params, field_val_q)? {
        Some(v) => Ok(Prod::new(lean_types::Option::some(v), s)),
        None => {
            let msg = crate::m!(
                "Default value for field `",
                field_name,
                "` of structure `",
                crate::data::vocab::message_format::of_const_name_port(struct_name, false),
                "` could not be instantiated; ignoring"
            );
            crate::core::rt::log::log_warning(m, msg)?;
            Ok(Prod::new(lean_types::Option::none(), s))
        }
    }
}

/// `getFieldDefault? structName params fieldName`: the field's default value at `structName`, else
/// its `autoParam` tactic.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.getFieldDefault?",
    boxed
)]
pub fn get_field_default_q(
    m: &mut TermM<'_>,
    struct_name: Name,
    params: &LArray<Expr>,
    field_name: Name,
    s: StructState,
) -> StructR<lean_types::Option<lean_types::lean::elab::structure::StructFieldDefault>> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::structure::{StructFieldDefault, StructFieldDefaultApi};
    let r = get_field_default_value_q(m, struct_name.clone(), params, field_name.clone(), s)?;
    let (val, s) = (r.fst().clone(), r.snd().clone());
    if let Some(val) = val.get().cloned() {
        let (fn2, sn2, v2) = (field_name.clone(), struct_name.clone(), val.clone());
        trace(m, ELAB_STRUCTURE.get(), move || {
            crate::m!(
                "found default value for '",
                fn2,
                "' from '",
                crate::data::vocab::message_format::of_const_name_port(sn2, false),
                "'",
                crate::data::vocab::message_format::indent_expr_port(v2)
            )
        })?;
        return Ok(Prod::new(
            lean_types::Option::some(StructFieldDefault::opt_param(val)),
            s,
        ));
    }
    let env = m.inner().inner().env();
    if let Some(f) = crate::env::structure::get_auto_param_fn_for_field_q(
        env,
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned()
    {
        let (fn2, sn2) = (field_name.clone(), struct_name.clone());
        trace(m, ELAB_STRUCTURE.get(), move || {
            crate::m!(
                "found autoparam for '",
                fn2,
                "' from '",
                crate::data::vocab::message_format::of_const_name_port(sn2, false),
                "'"
            )
        })?;
        let tactic =
            crate::data::vocab::expr::mk_const(f, lean_types::ListApi::from_vec(Vec::new()));
        return Ok(Prod::new(
            lean_types::Option::some(StructFieldDefault::auto_param(tactic)),
            s,
        ));
    }
    Ok(Prod::new(lean_types::Option::none(), s))
}

/// `toModifiers fieldInfo`: the modifiers of an inherited field (protection and visibility).
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.toModifiers", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn to_modifiers(
    m: &mut lean_types::monad::CoreM<'_>,
    field_info: lean_types::lean::structure::StructureFieldInfo,
) -> R<lean_types::lean::elab::decl_modifiers::Modifiers> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::decl_modifiers::{
        ComputeKind, Modifiers, ModifiersApi, RecKind, Visibility,
    };
    use lean_types::lean::structure::StructureFieldInfoApi;
    let proj_fn = field_info.proj_fn().clone();
    let is_protected = crate::core::modifiers::is_protected(m.env(), proj_fn.clone());
    let visibility = if crate::core::private_name::is_private_name(&proj_fn) {
        Visibility::Private
    } else {
        Visibility::Regular
    };
    Ok(Modifiers::mk(
        lean_types::init::prelude::TSyntax::mk(Syntax::missing()),
        lean_types::Option::none(),
        visibility,
        is_protected,
        ComputeKind::Regular,
        RecKind::Default,
        false,
        LArray::new(),
    ))
}

/// `dropLeadingDeclModifiersDocstring stx`: the syntax without the doc comment of its leading
/// `declModifiers` (for hint preview spans).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.dropLeadingDeclModifiersDocstring"
)]
pub fn drop_leading_decl_modifiers_docstring(stx: Syntax) -> Syntax {
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, |args| {
        let xs = LArray::<Syntax>::from_obj(args.into_iter().next().expect("the arguments"));
        let mut v: Vec<Syntax> = xs.iter().cloned().collect();
        if let Some(a0) = v.first().cloned() {
            v[0] = slean_init::core_data::init::syntax::syntax_set_arg(
                a0,
                &lean_obj::Nat::from_u64(0),
                mk_null_node(LArray::new()),
            );
        }
        LArray::from_vec(v).into_obj()
    });
    crate::data::vocab::syntax::node_entries::modify_args(stx, f.into_obj())
}

/// A `Hint.Suggestion` with the given text, spans and code action title (other fields default).
fn hint_suggestion(
    text: lean_types::lean::meta::try_this::SuggestionText,
    span: lean_types::Option<Syntax>,
    preview: lean_types::Option<Syntax>,
    title: Option<&'static str>,
) -> lean_types::lean::meta::hint::Suggestion {
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi};
    use lean_types::lean::meta::try_this::{
        Suggestion as TrySuggestion, SuggestionApi as TrySuggestionApi,
    };
    let title = title.map(|t| Closure::from_fn(1, move |_| LString::new(t).into_obj()).into_obj());
    let s = TrySuggestion::mk(
        text,
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        match title {
            Some(t) => lean_types::Option::some(t),
            None => lean_types::Option::none(),
        },
    );
    Suggestion::mk(s, span, preview, DiffGranularity::Auto)
}

/// `mkDeletePrivateFieldHint stx fullSpan fieldKindDescr`: a hint deleting the `private` modifier
/// of `stx` (empty when the syntax is not original or has no such modifier).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.mkDeletePrivateFieldHint",
    boxed
)]
pub fn mk_delete_private_field_hint(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: &lean_types::init::prelude::TSyntax,
    full_span: Syntax,
    field_kind_descr: LString,
) -> R<MessageData> {
    use lean_types::init::prelude::{SourceInfoView, TSyntaxApi};
    use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi};
    let raw = stx.raw().clone();
    if !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&raw).view(),
        SourceInfoView::Original { .. }
    ) {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let Some(range) = crate::data::vocab::syntax::get_range_with_trailing_q(&arg(&raw, 2), false)
        .get()
        .cloned()
    else {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    };
    let preview = drop_leading_decl_modifiers_docstring(full_span);
    let msg = cat(
        text("Remove `private` modifier from "),
        crate::data::vocab::message_format::string_to_message_data_port(field_kind_descr),
    );
    let s = hint_suggestion(
        SuggestionText::string(LString::new("")),
        lean_types::Option::some(crate::data::vocab::syntax::of_range(range, true)),
        lean_types::Option::some(preview),
        Some("Delete `private` modifier"),
    );
    crate::meta::hint::exports::message_data_hint(
        m,
        msg,
        &LArray::from_vec(vec![s]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    )
}

static_names! {
    DEFAULT_CTOR_NAME = "mk";
}

/// `defaultCtorName`: a structure's constructor name when it names none, `mk`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.defaultCtorName",
    module = "Lean.Elab.Structure"
)]
pub fn default_ctor_name() -> Name {
    DEFAULT_CTOR_NAME.get().clone()
}

/// `checkValidCtorModifier modifiers` in `TermElabM`.
fn check_valid_ctor_modifier(
    m: &mut TermM<'_>,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> R<()> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    if crate::elab::decl_modifiers::modifiers_is_noncomputable(modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `noncomputable`"),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_partial(modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `partial`"),
        );
    }
    if modifiers.is_unsafe() {
        return throw_error(
            m,
            text("Invalid modifier: Constructors cannot be marked as `unsafe`"),
        );
    }
    Ok(())
}

/// `expandCtor structStx structModifiers structDeclName forcePrivate`: the constructor's view
/// (the default `mk` when the syntax names none).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.expandCtor",
    boxed
)]
pub fn expand_ctor(
    m: &mut TermM<'_>,
    struct_stx: &Syntax,
    struct_modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
    struct_decl_name: Name,
    force_private: bool,
) -> R<lean_types::lean::elab::mutual_inductive::CtorView> {
    use lean_types::lean::elab::decl_modifiers::{ModifiersApi, Visibility};
    use lean_types::lean::elab::mutual_inductive::{CtorView, CtorViewApi};
    let mark_meta = |m: &mut TermM<'_>, decl_name: &Name| {
        if crate::elab::decl_modifiers::modifiers_is_meta(&struct_modifiers) {
            let dn = decl_name.clone();
            term::meta_modify_env(m.inner_mut(), move |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, dn)
            });
        }
    };
    let use_default = |m: &mut TermM<'_>| -> R<CtorView> {
        let visibility = if force_private {
            Visibility::Private
        } else {
            Visibility::Regular
        };
        let modifiers =
            crate::lean_globals::lean::elab::decl_modifiers::INST_INHABITED_MODIFIERS_DEFAULT
                .get()
                .clone()
                .with_visibility(visibility);
        let decl_name = slean_init::core_data::init::prelude::name_append(
            struct_decl_name.clone(),
            DEFAULT_CTOR_NAME.get().clone(),
        );
        let decl_name =
            crate::elab::decl_checks::apply_visibility(m.inner_mut(), &modifiers, decl_name)?;
        let rf = slean_init::core_data::init::meta::defs::syntax_mk_synthetic(arg(&struct_stx, 1));
        crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
            m.inner_mut(),
            decl_name.clone(),
            &rf,
            (&Syntax::missing()).clone(),
        )?;
        mark_meta(m, &decl_name);
        Ok(CtorView::mk(
            rf.clone(),
            modifiers,
            decl_name,
            rf,
            Syntax::missing(),
            lean_types::Option::none(),
        ))
    };
    let opt = arg(&struct_stx, 4);
    if is_none(&opt) {
        return use_default(m);
    }
    let opt_ctor = arg(&opt, 1);
    if is_none(&opt_ctor) {
        return use_default(m);
    }
    let ctor = arg(&opt_ctor, 0);
    let c2 = ctor.clone();
    let sm = struct_modifiers.clone();
    term::with_ref(m, &ctor, move |m| {
        let ctor = c2;
        let modifiers_stx = arg(&ctor, 0);
        let tstx = lean_types::init::prelude::TSyntax::mk(modifiers_stx.clone());
        let ctor_modifiers =
            crate::elab::decl_modifiers::elab_modifiers_term(m, tstx.clone(), false)?;
        check_valid_ctor_modifier(m, &ctor_modifiers)?;
        let ctor_private = crate::elab::decl_modifiers::modifiers_is_private(&ctor_modifiers);
        let struct_private = crate::elab::decl_modifiers::modifiers_is_private(&sm);
        if ctor_private && struct_private {
            let hint = mk_delete_private_field_hint(
                m.inner_mut().inner_mut(),
                &tstx,
                ctor.clone(),
                LString::new("constructor"),
            )?;
            let msg = cat(
                text(
                    "Constructor cannot be marked `private` because it is already in a `private` structure",
                ),
                hint,
            );
            return throw_error(m, msg);
        }
        if ctor_modifiers.is_protected() && struct_private {
            return throw_error(
                m,
                text("Constructor cannot be `protected` because this structure is `private`"),
            );
        }
        if !ctor_private && force_private {
            let hint = mark_ctor_private_hint(m, &ctor, &modifiers_stx)?;
            let msg = cat(
                text(
                    "Constructor must be `private` because one or more of this structure's fields are `private`",
                ),
                hint,
            );
            return throw_error(m, msg);
        }
        let name = get_id(&arg(&ctor, 1));
        let decl_name =
            slean_init::core_data::init::prelude::name_append(struct_decl_name.clone(), name);
        let decl_name =
            crate::elab::decl_checks::apply_visibility(m.inner_mut(), &ctor_modifiers, decl_name)?;
        let binders = arg(&ctor, 2);
        let id = arg(&ctor, 1);
        crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
            m.inner_mut(),
            decl_name.clone(),
            &id,
            (&Syntax::missing()).clone(),
        )?;
        mark_meta(m, &decl_name);
        Ok(CtorView::mk(
            id.clone(),
            ctor_modifiers,
            decl_name,
            id,
            binders,
            lean_types::Option::none(),
        ))
    })
}

/// The hint of `expandCtor` marking the constructor `private`.
fn mark_ctor_private_hint(
    m: &mut TermM<'_>,
    ctor: &Syntax,
    modifiers_stx: &Syntax,
) -> R<MessageData> {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi};
    use lean_types::lean::syntax::{Range, RangeApi};
    if !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(ctor).view(),
        SourceInfoView::Original { .. }
    ) {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let vis = arg(modifiers_stx, 2);
    let span_suggestion: Option<(Syntax, &str)> =
        if crate::data::vocab::syntax::get_range_q(&vis, false)
            .get()
            .is_some()
        {
            Some((vis, "private"))
        } else {
            let pos = slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q(
                &arg(modifiers_stx, 0),
                false,
            )
            .get()
            .cloned()
            .or_else(|| {
                slean_init::core_data::init::prelude::syntax_get_pos_q(modifiers_stx, false)
                    .get()
                    .cloned()
            })
            .or_else(|| {
                slean_init::core_data::init::prelude::syntax_get_pos_q(&arg(ctor, 1), false)
                    .get()
                    .cloned()
            });
            pos.map(|p| {
                (
                    crate::data::vocab::syntax::of_range(Range::mk(p.clone(), p), true),
                    "private ",
                )
            })
        };
    let Some((span, suggestion)) = span_suggestion else {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    };
    let preview = drop_leading_decl_modifiers_docstring(ctor.clone());
    let s = hint_suggestion(
        SuggestionText::string(LString::new(suggestion)),
        lean_types::Option::some(span),
        lean_types::Option::some(preview),
        Some("Mark constructor private"),
    );
    crate::meta::hint::exports::message_data_hint(
        m.inner_mut().inner_mut(),
        text("Mark constructor as `private`"),
        &LArray::from_vec(vec![s]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    )
}

/// `expandParents optExtendsStx`: the views of the `extends` clause's parents.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.expandParents",
    boxed
)]
pub fn expand_parents(
    m: &mut TermM<'_>,
    opt_extends_stx: &Syntax,
) -> R<LArray<lean_types::lean::elab::structure::StructParentView>> {
    use lean_types::lean::elab::structure::{StructParentView, StructParentViewApi};
    let parent_decls: Vec<Syntax> = if is_none(&opt_extends_stx) {
        Vec::new()
    } else {
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(
            &arg(&opt_extends_stx, 0),
            1,
        ))
        .iter()
        .cloned()
        .collect()
    };
    let mut out = Vec::new();
    for parent_decl in parent_decls {
        let pd = parent_decl.clone();
        let v = term::with_ref(m, &parent_decl, move |m| -> R<StructParentView> {
            let mut proj_ref = pd.clone();
            let mut raw_name_q = lean_types::Option::none();
            let mut name_q = lean_types::Option::none();
            if !is_none(&arg(&pd, 0)) {
                let ident = arg(&arg(&pd, 0), 0);
                let raw_name = get_id(&ident);
                let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(&raw_name);
                if !crate::data::data::name::is_atomic(&name) {
                    let msg = crate::m!(
                        "Invalid parent projection name `",
                        name,
                        "`: Name must be atomic"
                    );
                    return throw_error_at(m, &ident, msg);
                }
                proj_ref = ident;
                raw_name_q = lean_types::Option::some(raw_name);
                name_q = lean_types::Option::some(name);
            }
            let ty = arg(&pd, 1);
            Ok(StructParentView::mk(
                pd.clone(),
                proj_ref,
                name_q,
                raw_name_q,
                ty,
            ))
        })?;
        out.push(v);
    }
    Ok(LArray::from_vec(out))
}

static_names! {
    PARSER_COMMAND_CLASS_TK = "Lean.Parser.Command.classTk";
    PARSER_COMMAND_STRUCT_SIMPLE_BINDER = "Lean.Parser.Command.structSimpleBinder";
    PARSER_COMMAND_STRUCT_EXPLICIT_BINDER = "Lean.Parser.Command.structExplicitBinder";
    PARSER_COMMAND_STRUCT_IMPLICIT_BINDER = "Lean.Parser.Command.structImplicitBinder";
    PARSER_COMMAND_STRUCT_INST_BINDER = "Lean.Parser.Command.structInstBinder";
    PARSER_TERM_BINDER_TACTIC = "Lean.Parser.Term.binderTactic";
}

/// `expandFields structStx structModifiers structDeclName`: the views of the fields the structure
/// declares (one per identifier of each binder).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.expandFields",
    boxed
)]
pub fn expand_fields(
    m: &mut TermM<'_>,
    struct_stx: &Syntax,
    struct_modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
    struct_decl_name: Name,
) -> R<LArray<lean_types::lean::elab::structure::StructFieldView>> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    if is_token(&arg(&arg(&struct_stx, 4), 0), ":=") {
        let cmd = if name_eq(&kind(&arg(&struct_stx, 0)), PARSER_COMMAND_CLASS_TK.get()) {
            "class"
        } else {
            "structure"
        };
        let msg = crate::data::vocab::message::message_of_format(Format::text(LString::new(
            &format!("`{cmd} ... :=` has been deprecated in favor of `{cmd} ... where`."),
        )));
        let tk = arg(&arg(&struct_stx, 4), 0);
        term::with_ref(m, &arg(&struct_stx, 0), move |m| {
            log_lint_if(
                m.inner_mut(),
                crate::lean_globals::lean::linter::deprecated::DEPRECATED
                    .get()
                    .clone(),
                tk,
                msg,
            )?;
            Ok(())
        })?;
    }
    let field_binders: Vec<Syntax> = if is_none(&arg(&struct_stx, 4)) {
        Vec::new()
    } else {
        args(&arg(&arg(&arg(&struct_stx, 4), 2), 0))
            .iter()
            .cloned()
            .collect()
    };
    let mut views: Vec<lean_types::lean::elab::structure::StructFieldView> = Vec::new();
    for field_binder in field_binders {
        let (fb, sm, sdn, acc) = (
            field_binder.clone(),
            struct_modifiers.clone(),
            struct_decl_name.clone(),
            std::mem::take(&mut views),
        );
        views = term::with_ref(m, &field_binder, move |m| {
            expand_field_binder(m, fb, &sm, &sdn, acc)
        })?;
    }
    Ok(LArray::from_vec(views))
}

/// One binder of `expandFields`.
fn expand_field_binder(
    m: &mut TermM<'_>,
    field_binder: Syntax,
    struct_modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
    struct_decl_name: &Name,
    mut views: Vec<lean_types::lean::elab::structure::StructFieldView>,
) -> R<Vec<lean_types::lean::elab::structure::StructFieldView>> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    use lean_types::lean::elab::structure::{
        StructFieldView, StructFieldViewApi, StructFieldViewDefault, StructFieldViewDefaultApi,
    };
    use lean_types::lean::expr::BinderInfo;
    let mut field_binder = field_binder;
    if name_eq(
        &kind(&field_binder),
        PARSER_COMMAND_STRUCT_SIMPLE_BINDER.get(),
    ) {
        let fb = field_binder.clone();
        field_binder = mk_node(
            PARSER_COMMAND_STRUCT_EXPLICIT_BINDER.get(),
            LArray::from_vec(vec![
                arg(&fb, 0),
                slean_init::core_data::init::prelude::mk_atom_from(&fb, LString::new("("), false),
                mk_null_node(LArray::from_vec(vec![arg(&fb, 1)])),
                arg(&fb, 2),
                arg(&fb, 3),
                arg(&fb, 4),
                slean_init::core_data::init::prelude::mk_atom_from(&fb, LString::new(")"), false),
            ]),
        );
    }
    let k = kind(&field_binder);
    let binfo = if name_eq(&k, PARSER_COMMAND_STRUCT_EXPLICIT_BINDER.get()) {
        BinderInfo::Default
    } else if name_eq(&k, PARSER_COMMAND_STRUCT_IMPLICIT_BINDER.get()) {
        BinderInfo::Implicit
    } else if name_eq(&k, PARSER_COMMAND_STRUCT_INST_BINDER.get()) {
        BinderInfo::InstImplicit
    } else {
        let msg = cat(
            text("Found an unexpected binder type for field"),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
                field_binder.clone(),
            )),
        );
        return throw_error(m, msg);
    };
    let mods_stx = lean_types::init::prelude::TSyntax::mk(arg(&field_binder, 0));
    let field_modifiers =
        crate::elab::decl_modifiers::elab_modifiers_term(m, mods_stx.clone(), false)?;
    check_valid_field_modifier(m, &field_modifiers)?;
    let field_private = crate::elab::decl_modifiers::modifiers_is_private(&field_modifiers);
    let struct_private = crate::elab::decl_modifiers::modifiers_is_private(struct_modifiers);
    if field_private && struct_private {
        let hint = mk_delete_private_field_hint(
            m.inner_mut().inner_mut(),
            &mods_stx,
            field_binder.clone(),
            LString::new("field"),
        )?;
        let msg = cat(
            text("Field cannot be marked `private` because it is already in a `private` structure"),
            hint,
        );
        return throw_error(m, msg);
    }
    if field_modifiers.is_protected() && struct_private {
        return throw_error(
            m,
            text("Field cannot be marked `protected` because this structure is `private`"),
        );
    }
    let (binders, type_q, default_q) = if binfo as u8 == BinderInfo::Default as u8 {
        let p = crate::elab::decl_util::expand_opt_decl_sig(&arg(&field_binder, 3));
        let (binders, type_q) = (p.fst().clone(), p.snd().clone());
        let opt = arg(&field_binder, 4);
        if is_none(&opt) {
            (binders, type_q, lean_types::Option::none())
        } else if !name_eq(&kind(&arg(&opt, 0)), PARSER_TERM_BINDER_TACTIC.get()) {
            let value = arg(&arg(&opt, 0), 1);
            (
                binders,
                type_q,
                lean_types::Option::some(StructFieldViewDefault::opt_param(value)),
            )
        } else {
            let tac = arg(&arg(&opt, 0), 2);
            (
                binders,
                type_q,
                lean_types::Option::some(StructFieldViewDefault::auto_param(tac)),
            )
        }
    } else {
        let p = crate::elab::decl_util::expand_decl_sig(&arg(&field_binder, 3));
        (
            p.fst().clone(),
            lean_types::Option::some(p.snd().clone()),
            lean_types::Option::none(),
        )
    };
    for ident in args(&arg(&field_binder, 2)).iter() {
        let (id, fm, b, t, d, sdn) = (
            ident.clone(),
            field_modifiers.clone(),
            binders.clone(),
            type_q.clone(),
            default_q.clone(),
            struct_decl_name.clone(),
        );
        let view = term::with_ref(m, ident, move |m| -> R<StructFieldView> {
            let raw_name = get_id(&id);
            let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(&raw_name);
            if !crate::data::data::name::is_atomic(&name) {
                let msg = crate::m!(
                    "Invalid field name `",
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(&name),
                    "`: Field names must be atomic"
                );
                return throw_error_at(m, &id, msg);
            }
            let decl_name = slean_init::core_data::init::prelude::name_append(sdn, name.clone());
            let decl_name =
                crate::elab::decl_checks::apply_visibility(m.inner_mut(), &fm, decl_name)?;
            Ok(StructFieldView::mk(
                id.clone(),
                fm,
                binfo,
                decl_name,
                id,
                name,
                raw_name,
                b,
                t,
                d,
            ))
        })?;
        views.push(view);
    }
    Ok(views)
}

static_names! {
    CLASS_ATTR = "class";
}

/// `structureSyntaxToView modifiers stx`: the view of a `structure`/`class` declaration (header,
/// parents, fields and constructor), with its declaration ranges recorded.
#[lean_obj::lean_export("Lean.Elab.Command.Structure.structureSyntaxToView", boxed)]
pub fn structure_syntax_to_view(
    m: &mut TermM<'_>,
    modifiers: lean_types::lean::elab::decl_modifiers::Modifiers,
    stx: Syntax,
) -> R<lean_types::lean::elab::structure::StructView> {
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    use lean_types::lean::elab::decl_modifiers::{ExpandDeclIdResultApi, ModifiersApi};
    use lean_types::lean::elab::mutual_inductive::InductiveView;
    use lean_types::lean::elab::structure::StructView;
    if crate::elab::decl_modifiers::modifiers_is_noncomputable(&modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Inductive declarations cannot be marked as `noncomputable`"),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_partial(&modifiers) {
        return throw_error(
            m,
            text("Invalid modifier: Inductive declarations cannot be marked as `partial`"),
        );
    }
    let is_class = name_eq(&kind(&arg(&stx, 0)), PARSER_COMMAND_CLASS_TK.get());
    let modifiers = if is_class {
        crate::elab::decl_modifiers::modifiers_add_first_attr(
            modifiers,
            lean_types::lean::elab::attributes::Attribute::mk(
                lean_types::lean::attributes::AttributeKind::Global,
                CLASS_ATTR.get().clone(),
                Syntax::missing(),
                lean_types::Option::none(),
                LArray::new(),
            ),
        )
    } else {
        modifiers
    };
    let decl_id = arg(&stx, 1);
    let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
    let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
    let r = crate::elab::term::elab_term::expand_decl_id(m, ns, level_names, &decl_id, &modifiers)?;
    let (name, decl_name, level_names, doc_string_q) = (
        r.short_name().clone(),
        r.decl_name().clone(),
        r.level_names().clone(),
        r.doc_string_q().clone(),
    );
    let is_exporting = !crate::core::private_name::is_private_name(&decl_name);
    term::with_exporting(m, is_exporting, move |m| {
        let (modifiers, stx, decl_id) = (modifiers.clone(), stx.clone(), decl_id.clone());
        let (name, decl_name, level_names, doc_string_q) = (
            name.clone(),
            decl_name.clone(),
            level_names.clone(),
            doc_string_q.clone(),
        );
        if crate::elab::decl_modifiers::modifiers_is_meta(&modifiers) {
            let dn = decl_name.clone();
            term::meta_modify_env(m.inner_mut(), move |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, dn)
            });
        }
        crate::meta::declaration_range::add_declaration_ranges_for_builtin_meta(
            m.inner_mut(),
            decl_name.clone(),
            lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(
                modifiers.stx().clone(),
            )),
            stx.clone(),
        )?;
        let p = crate::elab::decl_util::expand_opt_decl_sig(&arg(&stx, 2));
        let (binders, type_q) = (p.fst().clone(), p.snd().clone());
        let exts = arg(&stx, 3);
        let note = || {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            crate::data::vocab::message::message_note(
                crate::data::vocab::message::message_of_format(Format::text(LString::new(
                    "The purpose of this change is to accommodate `structure S extends toP : P` syntax for naming parent projections.",
                ))),
            )
        };
        let fmt = |s: &str| {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
        };
        let ext_type = || arg(&arg(&exts, 0), 2);
        let type_q = if type_q.get().is_none() && !is_none(&exts) && !is_none(&ext_type()) {
            let msg = cat(
                fmt(
                    "The syntax is now `structure S : Type extends P` rather than `structure S extends P : Type`",
                ),
                note(),
            );
            crate::core::rt::log::log_warning_at(m, &arg(&ext_type(), 0), msg)?;
            lean_types::Option::some(arg(&arg(&ext_type(), 0), 1))
        } else {
            if !is_none(&exts) && !is_none(&ext_type()) {
                let msg = cat(
                    fmt(
                        "Unexpected additional resulting type. The syntax is now `structure S : Type extends P` rather than `structure S extends P : Type`.",
                    ),
                    note(),
                );
                crate::core::rt::log::log_error_at(m, &arg(&ext_type(), 0), msg)?;
            }
            type_q
        };
        let parents = crate::elab_decl::structure::expand_parents(m, &exts)?;
        let deriving_classes =
            crate::tactic::elab::deriving::basic::exports::get_opt_deriving_classes(
                m.inner_mut().inner_mut(),
                arg(&stx, 5),
            )?;
        let fields =
            crate::elab_decl::structure::expand_fields(m, &stx, &modifiers, decl_name.clone())?;
        let is_module = {
            use crate::core::rt::CoreOps;
            use lean_types::lean::environment::EnvironmentHeaderApi;
            let env = m.inner().inner().env();
            crate::env::environment::header(&env).is_module()
        };
        let force_private = is_module
            && fields
                .iter()
                .any(|f| crate::elab::decl_modifiers::modifiers_is_private(f.modifiers()));
        let ctor = crate::elab_decl::structure::expand_ctor(
            m,
            &stx,
            &modifiers,
            decl_name.clone(),
            force_private,
        )?;
        for field in fields.iter() {
            use lean_types::lean::elab::mutual_inductive::CtorViewApi;
            if lean_types::externs::init::prelude::name_beq(field.decl_name(), ctor.decl_name()) {
                let msg = crate::m!(
                    "Invalid field name `",
                    field.name().clone(),
                    "`: This is the name of the structure constructor"
                );
                return throw_error_at(m, field.r#ref(), msg);
            }
            crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
                m.inner_mut(),
                field.decl_name().clone(),
                field.r#ref(),
                (&Syntax::missing()).clone(),
            )?;
        }
        let iv = <InductiveView as lean_types::lean::elab::mutual_inductive::InductiveViewApi>::mk(
            stx.clone(),
            decl_id,
            modifiers,
            is_class,
            false,
            name,
            decl_name,
            level_names,
            binders,
            type_q,
            LArray::from_vec(vec![ctor]),
            LArray::new(),
            deriving_classes,
            doc_string_q,
            false,
            lean_types::Option::none(),
        );
        Ok(
            <StructView as lean_types::lean::elab::structure::StructViewApi>::mk(
                iv, parents, fields,
            ),
        )
    })
}

/// A `StructElabM` continuation (`x → StructElabM α`, the state passed by value).
type StructK<X> = std::rc::Rc<dyn Fn(&mut TermM<'_>, X, StructState) -> StructR<Obj>>;

/// A Lean continuation closure `x → StructElabM α` as a [`StructK`].
fn struct_k_of_obj<X: Value + 'static>(k: Obj) -> StructK<X> {
    std::rc::Rc::new(move |m: &mut TermM<'_>, x: X, s: StructState| {
        let r = Closure::from_obj(k.clone())
            .call(m, vec![x.into_obj(), s.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        Ok(Prod::<Obj, StructState>::from_obj(r))
    })
}

use lean_obj::Obj;

/// `withStructField view sourceStructNames inSubobject? structName params fieldName fieldType k`:
/// adds the field `fieldName` of the parent `structName` (a subobject field brings its own
/// fields; a field seen before is checked for compatibility).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStructField", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
pub fn with_struct_field(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    source_struct_names: lean_types::List<Name>,
    in_subobject_q: lean_types::Option<Expr>,
    struct_name: Name,
    params: LArray<Expr>,
    field_name: Name,
    field_type: Expr,
    k: Obj,
    s: StructState,
) -> StructR<Obj> {
    with_struct_field_k(
        m,
        &view,
        &source_struct_names,
        &in_subobject_q,
        &struct_name,
        &params,
        &field_name,
        field_type,
        struct_k_of_obj(k),
        s,
    )
}

#[allow(clippy::too_many_arguments)]
fn with_struct_field_k(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    source_struct_names: &lean_types::List<Name>,
    in_subobject_q: &lean_types::Option<Expr>,
    struct_name: &Name,
    params: &LArray<Expr>,
    field_name: &Name,
    field_type: Expr,
    k: StructK<Expr>,
    s: StructState,
) -> StructR<Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::data::options::OptionApi as LeanOptionApi;
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::{
        StructFieldInfo as Sfi, StructFieldInfoApi, StructFieldKind, StructFieldKindApi,
        StructViewApi,
    };
    use lean_types::lean::structure::StructureFieldInfoApi;
    use slean_rt::containers::tree_map::TreeMapExt;
    let (sn, fname) = (struct_name.clone(), field_name.clone());
    trace(m, ELAB_STRUCTURE.get(), move || {
        crate::m!(
            "withStructField '",
            crate::data::vocab::message_format::of_const_name_port(sn, false),
            "', field '",
            fname,
            "'"
        )
    })?;
    let field_type = term::instantiate_mvars(m.inner_mut(), field_type);
    let field_type = crate::data::vocab::expr2::consume_type_annotations(field_type);
    let env = m.inner().inner().env();
    let Some(field_info) =
        crate::env::structure::get_field_info_q(env, struct_name.clone(), field_name.clone())
            .get()
            .cloned()
    else {
        let msg = crate::m!(
            "Internal error in withStructField: No such field `",
            field_name.clone(),
            "` of `",
            crate::data::vocab::message_format::of_const_name_port(struct_name.clone(), false),
            "`"
        );
        return throw_error(m, msg);
    };
    let names2 = lean_types::ListApi::cons(struct_name.clone(), source_struct_names.clone());
    if field_info.subobject_q().get().is_some() {
        let k2 = k.clone();
        let kk: StructK<Sfi> =
            std::rc::Rc::new(move |m, info: Sfi, s| k2(m, info.fvar().clone(), s));
        return with_struct_k(
            m,
            view,
            &names2,
            field_info.binder_info(),
            field_name,
            field_type,
            in_subobject_q,
            kk,
            field_name,
            &Syntax::missing(),
            s,
        );
    }
    let existing = name_map(s.field_idx())
        .get(qc, field_name)
        .map(|idx| field_at(&s, idx));
    if let Some(existing) = existing {
        let opts = m.inner().inner().options();
        let opt = crate::lean_globals::lean::elab::structure::STRUCTURE_DIAMOND_WARNING.get();
        if crate::data::data::options::option_get_bool(
            opts.clone(),
            opt.name().clone(),
            opt.def_value().get(),
        ) {
            let msg = crate::m!(
                "Field `",
                field_name.clone(),
                "` from `",
                crate::data::vocab::message_format::of_const_name_port(struct_name.clone(), false),
                "` has already been declared"
            );
            crate::core::rt::log::log_warning(m, msg)?;
        }
        let existing_type = crate::meta::infer_type::exports::infer_type_imp(
            m.inner_mut(),
            existing.fvar().clone(),
        )?;
        if !crate::meta::meta_basic::exports::is_expr_def_eq(
            m.inner_mut(),
            field_type.clone(),
            existing_type.clone(),
        )? {
            let detail = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                m.inner_mut(),
                field_type,
                existing_type,
                lean_types::Option::none(),
                &LArray::new(),
            )?;
            let msg = crate::m!(
                "Field type mismatch: Field `",
                field_name.clone(),
                "` from parent `",
                crate::data::vocab::message_format::of_const_name_port(struct_name.clone(), false),
                "` ",
                detail
            );
            return throw_error(m, msg);
        }
        let r = get_field_default_q(m, struct_name.clone(), &params, field_name.clone(), s)?;
        let (d, s) = (r.fst().clone(), r.snd().clone());
        let s = match d.get().cloned() {
            Some(d) => {
                add_field_inherited_default(m, field_name.clone(), struct_name.clone(), d, s)?
                    .snd()
                    .clone()
            }
            None => s,
        };
        return k(m, existing.fvar().clone(), s);
    }
    let mut decl_name = slean_init::core_data::init::prelude::name_append(
        view.to_inductive_view().decl_name().clone(),
        field_name.clone(),
    );
    if in_subobject_q.get().is_none() {
        let mods = to_modifiers(m.inner_mut().inner_mut(), field_info.clone())?;
        decl_name = crate::elab::decl_checks::apply_visibility(m.inner_mut(), &mods, decl_name)?;
        // `addInheritedDocString declName info.projFn` (Lean.DocString.Extension) at
        // `TermElabM`: the structure state passes through
        crate::doc::doc_string::add::add_inherited_doc_string_term(
            m,
            decl_name.clone(),
            field_info.proj_fn().clone(),
        )?;
        let rf = m.inner().inner().ctx().r#ref().clone();
        crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
            m.inner_mut(),
            decl_name.clone(),
            &rf,
            (&Syntax::missing()).clone(),
        )?;
    }
    crate::elab::decl_checks::check_not_already_declared(m.inner_mut(), &decl_name)?;
    let r = reduce_field_projs(m, field_type, true, s)?;
    let (reduced, s) = (r.fst().clone(), r.snd().clone());
    let (fname, binfo, isub, sname, params2, proj_fn) = (
        field_name.clone(),
        field_info.binder_info(),
        in_subobject_q.clone(),
        struct_name.clone(),
        params.clone(),
        field_info.proj_fn().clone(),
    );
    let cell = std::cell::RefCell::new(Some(s));
    let out = term::with_local_decl(
        m,
        field_name.clone(),
        binfo as u8,
        reduced,
        0,
        |m, field_fvar| {
            let s = cell.borrow_mut().take().expect("the state");
            let proj_expr_q = match isub.get() {
                Some(sub) => {
                    lean_types::Option::some(crate::meta::app_builder::exports::mk_projection(
                        m.inner_mut(),
                        sub.clone(),
                        fname.clone(),
                    )?)
                }
                None => lean_types::Option::none(),
            };
            let rf = m.inner().inner().ctx().r#ref().clone();
            let kind = if isub.get().is_some() {
                StructFieldKind::from_subobject()
            } else {
                StructFieldKind::copied_field()
            };
            let info = Sfi::mk(
                rf,
                fname.clone(),
                kind,
                decl_name.clone(),
                binfo,
                {
                    use slean_rt::containers::hash_map::HashMapExt;
                    lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, Obj>::empty()
                        .into_obj()
                },
                lean_obj::Nat::from_u64(0),
                names2.clone(),
                field_fvar.clone(),
                proj_expr_q,
                lean_types::Option::none(),
                lean_types::Option::some(proj_fn.clone()),
                LArray::new(),
                lean_types::Option::none(),
            );
            let s = add_field_info(m, info, s)?.snd().clone();
            let r = get_field_default_q(m, sname.clone(), &params2, fname.clone(), s)?;
            let (d, s) = (r.fst().clone(), r.snd().clone());
            let s = match d.get().cloned() {
                Some(d) => add_field_inherited_default(m, fname.clone(), sname.clone(), d, s)?
                    .snd()
                    .clone(),
                None => s,
            };
            k(m, field_fvar, s)
        },
    )?;
    Ok(out)
}

/// `mvarId.assign val` in `MetaM`.
fn assign_mvar(m: &mut MetaM<'_>, mvar_id: lean_types::lean::expr::MVarId, val: Expr) {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    m.state().update(|st| {
        let mctx = st.mctx().clone();
        st.with_mctx(crate::data::vocab::metavar_context::assign_exp(
            mctx, mvar_id, val,
        ))
    });
}

/// `.hint' "The \`toParent : P\` syntax ..."` of `withStruct`.
fn to_parent_hint() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_hint_prime(crate::data::vocab::message::message_of_format(
        Format::text(LString::new(
            "The `toParent : P` syntax can be used to adjust the name for the parent projection",
        )),
    ))
}

/// `withStruct view sourceStructNames binfo structFieldName structType inSubobject? k
/// rawStructFieldName projRef`: adds the parent `structType` (a subobject, or its fields copied)
/// and runs `k` with the parent's field info.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStruct", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, void), red_arg_boxed, repr(x3 = u8))]
pub fn with_struct(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    source_struct_names: lean_types::List<Name>,
    binfo: lean_types::lean::expr::BinderInfo,
    struct_field_name: Name,
    struct_type: Expr,
    in_subobject_q: lean_types::Option<Expr>,
    k: Obj,
    raw_struct_field_name: Name,
    proj_ref: Syntax,
    s: StructState,
) -> StructR<Obj> {
    with_struct_k(
        m,
        &view,
        &source_struct_names,
        binfo,
        &struct_field_name,
        struct_type,
        &in_subobject_q,
        struct_k_of_obj(k),
        &raw_struct_field_name,
        &proj_ref,
        s,
    )
}

#[allow(clippy::too_many_arguments)]
fn with_struct_k(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    source_struct_names: &lean_types::List<Name>,
    binfo: lean_types::lean::expr::BinderInfo,
    struct_field_name: &Name,
    struct_type: Expr,
    in_subobject_q: &lean_types::Option<Expr>,
    k: StructK<StructFieldInfo>,
    raw_struct_field_name: &Name,
    proj_ref: &Syntax,
    s: StructState,
) -> StructR<Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::{
        StructFieldInfoApi, StructFieldKind, StructFieldKindApi, StructViewApi,
    };
    use slean_rt::containers::tree_map::TreeMapExt;
    let env = m.inner().inner().env();
    let w = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), struct_type)?;
    let r = reduce_field_projs(m, w, true, s)?;
    let (struct_type, s) = (r.fst().clone(), r.snd().clone());
    let struct_name =
        crate::meta::structure::exports::get_structure_name(m.inner_mut(), &struct_type)?;
    let params = crate::data::vocab::expr::get_app_args(struct_type.clone());
    let (sn, sfn) = (struct_name.clone(), struct_field_name.clone());
    trace(m, ELAB_STRUCTURE.get(), move || {
        crate::m!(
            "withStructField '",
            crate::data::vocab::message_format::of_const_name_port(sn, false),
            "', using parent field '",
            sfn,
            "'"
        )
    })?;
    if let Some(info) = name_map(s.field_idx())
        .get(qc, struct_field_name)
        .map(|idx| field_at(&s, idx))
    {
        if struct_field_kind_is_parent(info.kind()) {
            let info_type = crate::meta::infer_type::exports::infer_type_imp(
                m.inner_mut(),
                info.fvar().clone(),
            )?;
            if crate::meta::meta_basic::exports::is_expr_def_eq(
                m.inner_mut(),
                info_type.clone(),
                struct_type.clone(),
            )? {
                return k(m, info, s);
            }
            let detail = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                m.inner_mut(),
                struct_type,
                info_type,
                lean_types::Option::none(),
                &LArray::new(),
            )?;
            return throw_error(m, crate::m!("Parent type mismatch: ", detail));
        }
        let msg = cat(
            crate::m!(
                field_from_msg(info),
                " has a name conflict with parent projection for `",
                crate::data::vocab::message_format::of_const_name_port(struct_name, false),
                "`"
            ),
            to_parent_hint(),
        );
        return throw_error_at(m, proj_ref, msg);
    }
    if let Some(idx) = name_map(s.ancestor_field_idx())
        .get(qc, &struct_name)
        .cloned()
    {
        let info = field_at(&s, &idx);
        if lean_types::externs::init::prelude::name_beq(struct_field_name, info.name()) {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.Structure"),
                &LString::new(
                    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStruct",
                ),
                lean_obj::Nat::from_u64(776),
                lean_obj::Nat::from_u64(4),
                &LString::new("assertion violation: structFieldName != info.name\n    "),
            );
            panic_meta_msg::<()>(msg)?;
        }
        let msg = cat(
            crate::m!(
                "Expected `",
                struct_field_name.clone(),
                "` to match ",
                field_from_msg(info),
                " for parent `",
                crate::data::vocab::message_format::of_const_name_port(struct_name, false),
                "`"
            ),
            to_parent_hint(),
        );
        return throw_error_at(m, proj_ref, msg);
    }
    let proj_decl_name = slean_init::core_data::init::prelude::name_append(
        view.to_inductive_view().decl_name().clone(),
        struct_field_name.clone(),
    );
    let pdn = proj_decl_name.clone();
    term::with_ref(m, proj_ref, move |m| {
        crate::elab::decl_checks::check_not_already_declared(m.inner_mut(), &pdn)?;
        Ok(())
    })?;
    let all_fields =
        crate::env::structure::get_structure_fields_flattened(env, struct_name.clone(), false);
    // `withStructFields' kind inSubobject? k`
    let with_struct_fields2 = |m: &mut TermM<'_>,
                               kind: lean_types::lean::elab::structure::StructFieldKind,
                               in_sub: lean_types::Option<Expr>,
                               k: StructK<StructFieldInfo>,
                               s: StructState|
     -> StructR<Obj> {
        let (sfn, pref, all, sname, ps, st, raw, pdn, names, view2) = (
            struct_field_name.clone(),
            proj_ref.clone(),
            all_fields.clone(),
            struct_name.clone(),
            params.clone(),
            struct_type.clone(),
            raw_struct_field_name.clone(),
            proj_decl_name.clone(),
            source_struct_names.clone(),
            view.clone(),
        );
        let _ = &view2;
        let kv: StructK<Expr> = std::rc::Rc::new(move |m, struct_val: Expr, s: StructState| {
            if name_map(s.field_idx()).get(qc, &sfn).is_some() {
                let msg = cat(
                    crate::m!("Field `", sfn.clone(), "` has already been declared"),
                    to_parent_hint(),
                );
                return throw_error_at(m, &pref, msg);
            }
            let mut s = s;
            for field_name in all.iter() {
                let r = get_field_default_q(m, sname.clone(), &ps, field_name.clone(), s)?;
                let (d, s2) = (r.fst().clone(), r.snd().clone());
                s = match d.get().cloned() {
                    Some(d) => {
                        add_field_inherited_default(m, field_name.clone(), sname.clone(), d, s2)?
                            .snd()
                            .clone()
                    }
                    None => s2,
                };
            }
            let (ctx, struct_fvar) =
                term::let_decl_ctx(m.inner_mut(), raw.clone(), st.clone(), struct_val, false, 0)?;
            let (k, kind, sfn, pdn, names) = (
                k.clone(),
                kind.clone(),
                sfn.clone(),
                pdn.clone(),
                names.clone(),
            );
            term::with_meta_ctx(m, &ctx, move |m| {
                let rf = m.inner().inner().ctx().r#ref().clone();
                let info = StructFieldInfo::mk(
                    rf,
                    sfn,
                    kind,
                    pdn,
                    binfo,
                    {
                        use slean_rt::containers::hash_map::HashMapExt;
                        lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, Obj>::empty()
                            .into_obj()
                    },
                    lean_obj::Nat::from_u64(0),
                    names,
                    struct_fvar,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    LArray::new(),
                    lean_types::Option::none(),
                );
                let s = add_field_info(m, info.clone(), s)?.snd().clone();
                k(m, info, s)
            })
        });
        with_struct_fields_k(
            m,
            view,
            source_struct_names,
            struct_type.clone(),
            &in_sub,
            kv,
            s,
        )
    };
    if in_subobject_q.get().is_some() {
        return with_struct_fields2(
            m,
            StructFieldKind::other_parent(struct_name.clone()),
            in_subobject_q.clone(),
            k,
            s,
        );
    }
    let elide_parent = all_fields.is_empty()
        && s.fields()
            .iter()
            .any(|f| struct_field_kind_is_in_ctor(f.kind()));
    let any_has = all_fields
        .iter()
        .any(|f| name_map(s.field_idx()).contains(qc, f));
    if elide_parent || any_has {
        return with_struct_fields2(
            m,
            StructFieldKind::other_parent(struct_name.clone()),
            lean_types::Option::none(),
            k,
            s,
        );
    }
    let in_subobject = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        lean_types::Option::some(struct_type.clone()),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let (sub, k2) = (in_subobject.clone(), k.clone());
    let kk: StructK<StructFieldInfo> = std::rc::Rc::new(move |m, info: StructFieldInfo, s| {
        assign_mvar(
            m.inner_mut(),
            crate::data::vocab::expr::mvar_id_bang(&sub),
            info.fvar().clone(),
        );
        k2(m, info, s)
    });
    with_struct_fields2(
        m,
        StructFieldKind::subobject(struct_name.clone()),
        lean_types::Option::some(in_subobject),
        kk,
        s,
    )
}

/// `withStructFields view sourceStructNames structType inSubobject? k`: the fields of the parent
/// `structType`, then its non-subobject parents, and `k` with the constructor application.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStructFields", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn with_struct_fields(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    source_struct_names: lean_types::List<Name>,
    struct_type: Expr,
    in_subobject_q: lean_types::Option<Expr>,
    k: Obj,
    s: StructState,
) -> StructR<Obj> {
    with_struct_fields_k(
        m,
        &view,
        &source_struct_names,
        struct_type,
        &in_subobject_q,
        struct_k_of_obj(k),
        s,
    )
}

fn with_struct_fields_k(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    source_struct_names: &lean_types::List<Name>,
    struct_type: Expr,
    in_subobject_q: &lean_types::Option<Expr>,
    k: StructK<Expr>,
    s: StructState,
) -> StructR<Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let struct_name =
        crate::meta::structure::exports::get_structure_name(m.inner_mut(), &struct_type)?;
    let head = crate::data::vocab::expr::get_app_fn(&struct_type);
    let ExprView::Const { us, .. } = head.view() else {
        let msg = unreachable_msg(
            "Lean.Elab.Structure",
            "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStructFields",
            703,
            43,
        );
        panic_meta_msg::<()>(msg)?;
        return k(m, struct_type, s);
    };
    let us = us.clone();
    let params = crate::data::vocab::expr::get_app_args(struct_type.clone());
    let sn = struct_name.clone();
    trace(m, ELAB_STRUCTURE.get(), move || {
        crate::m!(
            "withStructFields '",
            crate::data::vocab::message_format::of_const_name_port(sn, false),
            "'"
        )
    })?;
    let env = m.inner().inner().env();
    let fields = crate::env::structure::get_structure_fields(env.clone(), struct_name.clone());
    let parent_infos =
        crate::env::structure::get_structure_parent_info(env.clone(), struct_name.clone());
    let ctor_val = crate::env::structure::get_structure_ctor(env, struct_name.clone());
    let ctor = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(ctor_val.to_constant_val().name().clone(), us.clone()),
        &params,
    );
    let ctor_ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), ctor.clone())?;
    let tele = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m.inner_mut(),
        ctor_ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let field_mvars: LArray<Expr> = tele.fst().clone();
    if field_mvars.len() != fields.len() {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Elab.Structure"),
            &LString::new(
                "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withStructFields",
            ),
            lean_obj::Nat::from_u64(715),
            lean_obj::Nat::from_u64(2),
            &LString::new("assertion violation: fieldMVars.size == fields.size\n  "),
        );
        panic_meta_msg::<()>(msg)?;
    }
    let ctx = std::rc::Rc::new(WithStructFieldsCtx {
        view: view.clone(),
        source_struct_names: source_struct_names.clone(),
        in_subobject_q: in_subobject_q.clone(),
        struct_name,
        us,
        params,
        fields,
        parent_infos,
        ctor,
        field_mvars,
        k,
    });
    with_struct_fields_go_fields(m, ctx, 0, s)
}

struct WithStructFieldsCtx {
    view: lean_types::lean::elab::structure::StructView,
    source_struct_names: lean_types::List<Name>,
    in_subobject_q: lean_types::Option<Expr>,
    struct_name: Name,
    us: lean_types::List<lean_types::lean::level::Level>,
    params: LArray<Expr>,
    fields: LArray<Name>,
    parent_infos: LArray<lean_types::lean::structure::StructureParentInfo>,
    ctor: Expr,
    field_mvars: LArray<Expr>,
    k: StructK<Expr>,
}

/// `withStructFields.goFields i`.
fn with_struct_fields_go_fields(
    m: &mut TermM<'_>,
    c: std::rc::Rc<WithStructFieldsCtx>,
    i: usize,
    s: StructState,
) -> StructR<Obj> {
    let Some(field_name) = c.fields.get(i).cloned() else {
        let app = crate::data::vocab::expr::mk_app_n(c.ctor.clone(), &c.field_mvars);
        let sv = term::instantiate_mvars(m.inner_mut(), app);
        return with_struct_fields_go_parents(m, c, sv, 0, s);
    };
    let field_mvar = get_bang(&c.field_mvars, i, || {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    });
    let field_type =
        crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), field_mvar.clone())?;
    let c2 = c.clone();
    let kk: StructK<Expr> = std::rc::Rc::new(move |m, field_fvar: Expr, s| {
        assign_mvar(
            m.inner_mut(),
            crate::data::vocab::expr::mvar_id_bang(&field_mvar),
            field_fvar,
        );
        with_struct_fields_go_fields(m, c2.clone(), i + 1, s)
    });
    with_struct_field_k(
        m,
        &c.view,
        &c.source_struct_names,
        &c.in_subobject_q,
        &c.struct_name,
        &c.params,
        &field_name,
        field_type,
        kk,
        s,
    )
}

/// `withStructFields.goParents s i`.
fn with_struct_fields_go_parents(
    m: &mut TermM<'_>,
    c: std::rc::Rc<WithStructFieldsCtx>,
    sv: Expr,
    i: usize,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::structure::StructureParentInfoApi;
    let Some(parent_info) = c.parent_infos.get(i).cloned() else {
        return (c.k)(m, sv, s);
    };
    if parent_info.subobject() {
        return with_struct_fields_go_parents(m, c, sv, i + 1, s);
    }
    let field_name = slean_init::core_data::init::prelude::name_mk_simple(
        crate::data::data::name::get_string_bang(parent_info.proj_fn()),
    );
    let proj = crate::data::vocab::expr::mk_app(
        crate::data::vocab::expr::mk_app_n(
            crate::data::vocab::expr::mk_const(parent_info.proj_fn().clone(), c.us.clone()),
            &c.params,
        ),
        sv.clone(),
    );
    let field_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), proj)?;
    let names = lean_types::ListApi::cons(c.struct_name.clone(), c.source_struct_names.clone());
    let (c2, sv2) = (c.clone(), sv.clone());
    let kk: StructK<StructFieldInfo> = std::rc::Rc::new(move |m, _info, s| {
        with_struct_fields_go_parents(m, c2.clone(), sv2.clone(), i + 1, s)
    });
    with_struct_k(
        m,
        &c.view,
        &names,
        lean_types::lean::expr::BinderInfo::Default,
        &field_name,
        field_type,
        &c.in_subobject_q,
        kk,
        &field_name,
        &Syntax::missing(),
        s,
    )
}

/// `withParent view projRef rawStructFieldName structFieldName structType k`: a parent from the
/// `extends` clause (instance-implicit for a class parent of a class).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withParent", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn with_parent(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    proj_ref: Syntax,
    raw_struct_field_name: Name,
    struct_field_name: Name,
    struct_type: Expr,
    k: Obj,
    s: StructState,
) -> StructR<Obj> {
    with_parent_k(
        m,
        &view,
        &proj_ref,
        &raw_struct_field_name,
        &struct_field_name,
        struct_type,
        struct_k_of_obj(k),
        s,
    )
}

#[allow(clippy::too_many_arguments)]
fn with_parent_k(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    proj_ref: &Syntax,
    raw_struct_field_name: &Name,
    struct_field_name: &Name,
    struct_type: Expr,
    k: StructK<StructFieldInfo>,
    s: StructState,
) -> StructR<Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::StructViewApi;
    let env = m.inner().inner().env();
    let struct_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), struct_type)?;
    let struct_name =
        crate::meta::structure::exports::get_structure_name(m.inner_mut(), &struct_type)?;
    let binfo =
        if view.to_inductive_view().is_class() && crate::env::class::is_class(env, &struct_name) {
            lean_types::lean::expr::BinderInfo::InstImplicit
        } else {
            lean_types::lean::expr::BinderInfo::Default
        };
    let sfn = struct_field_name.clone();
    trace(m, ELAB_STRUCTURE.get(), move || {
        crate::m!(
            "binfo for ",
            sfn,
            " is ",
            crate::data::vocab::message::message_of_format(
                ::lean_types::lean::expr::lean_inst_repr_binder_info_repr::<
                    crate::data::derive_rt::Rt,
                >(
                    lean_types::lean::expr::BinderInfo::from_repr(binfo as u8),
                    &lean_obj::Nat::from_u64(0),
                )
            )
        )
    })?;
    with_struct_k(
        m,
        view,
        &lean_types::ListApi::from_vec(Vec::new()),
        binfo,
        struct_field_name,
        struct_type,
        &lean_types::Option::none(),
        k,
        raw_struct_field_name,
        proj_ref,
        s,
    )
}

/// `withParents view rs indFVar k`: the parents of the `extends` clause, each elaborated and added
/// (duplicates skipped), then `k`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withParents", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn with_parents(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::structure::StructView,
    rs: LArray<lean_types::lean::elab::mutual_inductive::ElabHeaderResult>,
    ind_fvar: Expr,
    k: Obj,
    s: StructState,
) -> StructR<Obj> {
    let kk: StructK<Obj> = {
        let k = k.clone();
        std::rc::Rc::new(move |m: &mut TermM<'_>, _unit: Obj, s: StructState| {
            let r = Closure::from_obj(k.clone())
                .call(m, vec![s.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(Prod::<Obj, StructState>::from_obj(r))
        })
    };
    let c = std::rc::Rc::new((view, rs, ind_fvar, kk));
    with_parents_go(m, c, 0, s)
}

type WithParentsCtx = (
    lean_types::lean::elab::structure::StructView,
    LArray<lean_types::lean::elab::mutual_inductive::ElabHeaderResult>,
    Expr,
    StructK<Obj>,
);

/// `withParents.go i`.
fn with_parents_go(
    m: &mut TermM<'_>,
    c: std::rc::Rc<WithParentsCtx>,
    i: usize,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::elab::mutual_inductive::ElabHeaderResultApi;
    use lean_types::lean::elab::structure::{
        StructFieldInfoApi, StructParentInfoApi, StructParentViewApi, StructViewApi,
    };
    let (view, k) = (&c.0, &c.3);
    let Some(parent_view) = view.parents().get(i).cloned() else {
        return k(m, unit(), s);
    };
    let rf = parent_view.r#ref().clone();
    let c2 = c.clone();
    let cell = std::cell::RefCell::new(Some(s));
    term::with_ref(m, &rf, move |m| -> StructR<Obj> {
        let s = cell.borrow_mut().take().expect("the state");
        let (view, rs, ind_fvar) = (&c2.0, &c2.1, &c2.2);
        let ty_stx = parent_view.r#type().clone();
        let ts = ty_stx.clone();
        let (elab, _scope_elab) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |m, _| {
            crate::elab::term::term_elab_m::elab_type(m, ts.clone())
                .map(|e| e.into_obj())
                .map_err(|e| e.into_obj())
        });
        let parent_type: Expr = ::lean_obj::retype(
            crate::elab::term::term_elab_m::without_auto_bound_implicit(m, elab.into_obj())?,
        );
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        let parent_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), parent_type)?;
        let head = crate::data::vocab::expr::get_app_fn(&parent_type);
        if slean_leanobj::expr_eq::expr_eqv(&head, ind_fvar) {
            let msg = {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                crate::data::vocab::message::message_of_format(Format::text(LString::new(
                    "Structure extends itself; skipping",
                )))
            };
            crate::core::rt::log::log_warning(m, msg)?;
            return with_parents_go(m, c2.clone(), i + 1, s);
        }
        if rs
            .iter()
            .any(|r| slean_leanobj::expr_eq::expr_eqv(r.ind_f_var(), &head))
        {
            return throw_error(
                m,
                text("Structure cannot extend types defined in the same mutual block"),
            );
        }
        let parent_struct_name = match crate::meta::structure::exports::get_structure_name(
            m.inner_mut(),
            &parent_type,
        ) {
            Ok(n) => n,
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let hint = crate::data::vocab::message::message_hint_prime(
                    crate::data::vocab::message::message_of_format(Format::text(LString::new(
                        "This error is possibly due to a change in the `structure` syntax. Now the syntax is `structure S : Type extends P` rather than `structure S extends P : Type`.\n\nThe purpose of the change is to accommodate `structure S extends toP : P` syntax for naming parent projections.",
                    ))),
                );
                let msg = cat(crate::env::exception::to_message_data(ex), hint);
                return throw_error_at(m, &ty_stx, msg);
            }
        };
        // Lean v4.38 (`Structure.lean`, lean4#16714): register level-mvar error info on parent.
        crate::elab::term::term_elab_m::register_level_mvar_error_expr_info(
            m,
            parent_type.clone(),
            parent_view.r#ref().clone(),
            lean_types::Option::some(crate::m!(
                "Failed to infer universe levels for parent `",
                crate::data::vocab::message_format::of_const_name_port(
                    parent_struct_name.clone(),
                    false
                ),
                "`"
            )),
        )?;
        let p = struct_parent_view_mk_to_parent_names(&parent_view, &parent_struct_name);
        let (raw_to_parent_name, to_parent_name) = (p.fst().clone(), p.snd().clone());
        if s.parents().iter().any(|q| {
            lean_types::externs::init::prelude::name_beq(q.struct_name(), &parent_struct_name)
        }) {
            let msg = crate::m!(
                "Duplicate parent structure `",
                crate::data::vocab::message_format::of_const_name_port(parent_struct_name, false),
                "`; skipping"
            );
            crate::core::rt::log::log_warning(m, msg)?;
            return with_parents_go(m, c2.clone(), i + 1, s);
        }
        if s.parents()
            .iter()
            .any(|q| lean_types::externs::init::prelude::name_beq(q.name(), &to_parent_name))
        {
            let msg = cat(
                crate::m!("Field `", to_parent_name, "` has already been declared"),
                to_parent_hint(),
            );
            return throw_error(m, msg);
        }
        let (pv, psn, tpn, c3) = (
            parent_view.clone(),
            parent_struct_name.clone(),
            to_parent_name.clone(),
            c2.clone(),
        );
        let kk: StructK<StructFieldInfo> = std::rc::Rc::new(move |m, info: StructFieldInfo, s| {
            let parent = lean_types::lean::elab::structure::StructParentInfo::mk(
                pv.proj_ref().clone(),
                pv.name_q().get().is_some(),
                info.fvar().clone(),
                psn.clone(),
                tpn.clone(),
                info.decl_name().clone(),
                struct_field_kind_is_subobject(info.kind()),
            );
            let s = add_parent_info(m, parent, s)?.snd().clone();
            with_parents_go(m, c3.clone(), i + 1, s)
        });
        with_parent_k(
            m,
            view,
            parent_view.proj_ref(),
            &raw_to_parent_name,
            &to_parent_name,
            parent_type,
            kk,
            s,
        )
    })
}

/// `withFields structParams views k`: the types of the declared fields elaborated and each added
/// as a local (redeclared inherited fields only set defaults), then `k`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.withFields", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_fields(
    m: &mut TermM<'_>,
    struct_params: LArray<Expr>,
    views: LArray<lean_types::lean::elab::structure::StructFieldView>,
    k: Obj,
    s: StructState,
) -> StructR<Obj> {
    let kk: StructK<Obj> =
        std::rc::Rc::new(move |m: &mut TermM<'_>, _unit: Obj, s: StructState| {
            let r = Closure::from_obj(k.clone())
                .call(m, vec![s.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(Prod::<Obj, StructState>::from_obj(r))
        });
    let c = std::rc::Rc::new((struct_params, views, kk));
    with_fields_go(m, c, 0, s)
}

type WithFieldsCtx = (
    LArray<Expr>,
    LArray<lean_types::lean::elab::structure::StructFieldView>,
    StructK<Obj>,
);

/// `withFields.go i`.
fn with_fields_go(
    m: &mut TermM<'_>,
    c: std::rc::Rc<WithFieldsCtx>,
    i: usize,
    s: StructState,
) -> StructR<Obj> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::structure::StructFieldViewApi;
    use lean_types::lean::environment::LeanEnvironmentApi;
    let Some(view) = c.1.get(i).cloned() else {
        return (c.2)(m, unit(), s);
    };
    let was_exporting = m.inner().inner().env().is_exporting();
    let private = crate::core::private_name::is_private_name(view.decl_name());
    let c2 = c.clone();
    let cell = std::rc::Rc::new(std::cell::RefCell::new(Some(s)));
    let r: Prod<Obj, StructState> = term::without_exporting_when(m, private, move |m| {
        let (view, c3, cell) = (view.clone(), c2.clone(), cell.clone());
        let rf = view.r#ref().clone();
        term::with_ref(m, &rf, move |m| {
            let s = cell.borrow_mut().take().expect("the state");
            with_fields_step(m, &view, c3.clone(), i, was_exporting, s)
        })
    })?;
    Ok(r)
}

fn with_fields_step(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructFieldView,
    c: std::rc::Rc<WithFieldsCtx>,
    i: usize,
    was_exporting: bool,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::elab::structure::{
        StructFieldInfoApi, StructFieldKind, StructFieldKindApi, StructFieldKindView,
        StructFieldViewApi, StructFieldViewDefaultView, StructParentInfoApi,
    };
    use slean_rt::containers::tree_map::TreeMapExt;
    let c_next = c.clone();
    let go_next = move |m: &mut TermM<'_>, s: StructState| -> StructR<Obj> {
        let (c, cell) = (
            c_next.clone(),
            std::rc::Rc::new(std::cell::RefCell::new(Some(s))),
        );
        term::with_exporting(m, was_exporting, move |m| {
            let s = cell.borrow_mut().take().expect("the state");
            with_fields_go(m, c.clone(), i + 1, s)
        })
    };
    if let Some(parent) = s
        .parents()
        .iter()
        .find(|p| lean_types::externs::init::prelude::name_beq(p.name(), view.name()))
    {
        let msg = crate::m!(
            "Field `",
            view.name().clone(),
            "` has already been declared as a projection for parent `",
            crate::data::vocab::message_format::of_const_name_port(
                parent.struct_name().clone(),
                false
            ),
            "`"
        );
        return throw_error(m, msg);
    }
    let info = name_map(s.field_idx())
        .get(qc, view.name())
        .map(|idx| field_at(&s, idx));
    let Some(info) = info else {
        let r = elab_field_type(m, c.0.clone(), view.clone(), s)?;
        let (p, s) = (r.fst().clone(), r.snd().clone());
        let (ty, overrides, num_binders) = (
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().clone(),
        );
        let v2 = view.clone();
        let cell = std::cell::RefCell::new(Some(s));
        return term::with_local_decl(
            m,
            view.raw_name().clone(),
            view.binder_info() as u8,
            ty,
            0,
            move |m, field_fvar| {
                let s = cell.borrow_mut().take().expect("the state");
                let info = StructFieldInfo::mk(
                    v2.name_id().clone(),
                    v2.name().clone(),
                    StructFieldKind::new_field(),
                    v2.decl_name().clone(),
                    v2.binder_info(),
                    overrides.clone(),
                    num_binders.clone(),
                    lean_types::ListApi::from_vec(Vec::new()),
                    field_fvar.clone(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    LArray::new(),
                    lean_types::Option::none(),
                );
                let s = add_field_info(m, info, s)?.snd().clone();
                crate::elab::term::term_elab_m::add_term_info_prime(
                    m,
                    v2.name_id().clone(),
                    field_fvar,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    Name::anonymous(),
                    true,
                    false,
                )?;

                go_next(m, s)
            },
        );
    };
    match info.kind().view() {
        StructFieldKindView::NewField => {
            let msg = crate::m!(
                "Field `",
                view.name().clone(),
                "` has already been declared"
            );
            throw_error(m, msg)
        }
        StructFieldKindView::Subobject { struct_name: n }
        | StructFieldKindView::OtherParent { struct_name: n } => {
            let parent_msgs: Vec<MessageData> = s
                .parents()
                .iter()
                .map(|p| {
                    crate::m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(
                            p.struct_name().clone(),
                            false
                        ),
                        "`"
                    )
                })
                .collect();
            let inheritance = if parent_msgs.len() == 1 {
                crate::m!("this structure's immediate parent ", parent_msgs[0].clone())
            } else {
                crate::m!(
                    "one of this structure's immediate parents ",
                    crate::data::vocab::message::message_or_list(lean_types::ListApi::from_vec(
                        parent_msgs
                    ))
                )
            };
            let msg = cat(
                crate::m!(
                    "Field `",
                    view.name().clone(),
                    "` has already been declared as a projection for an indirect parent structure `",
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                    "`"
                ),
                crate::data::vocab::message::message_note(crate::m!(
                    "This projection was inherited from ",
                    inheritance
                )),
            );
            throw_error(m, msg)
        }
        StructFieldKindView::CopiedField | StructFieldKindView::FromSubobject => {
            let Some(default) = view.default_q().get().cloned() else {
                let msg = crate::m!(
                    "Field `",
                    view.name().clone(),
                    "` has already been declared in a parent structure"
                );
                return throw_error(m, msg);
            };
            if let Some(proj_fn) = info.proj_fn_q().get() {
                let c = mk_const_with_level_params(m.inner_mut(), proj_fn.clone())?;
                crate::elab::term::term_elab_m::add_term_info_prime(
                    m,
                    view.r#ref().clone(),
                    c,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    Name::anonymous(),
                    false,
                    false,
                )?;
            }
            {
                use lean_types::lean::elab::info_tree::types::{FieldRedeclInfo, Info, InfoApi};
                let leaf = Info::of_field_redecl_info(FieldRedeclInfo::from_obj(
                    view.r#ref().clone().into_obj(),
                ));
                crate::elab::info_tree::main::push_info_leaf(m, leaf);
            }
            match default.view() {
                StructFieldViewDefaultView::OptParam { .. } => {
                    let r =
                        elab_param_info_updates_for_field(m, c.0.clone(), args(view.binders()), s)?;
                    let (p, s) = (r.fst().clone(), r.snd().clone());
                    let overrides = lean_types::lean_std::data::hash_map::basic::HashMap::<
                        Expr,
                        Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
                    >::from_obj(p.snd().clone());
                    let n = {
                        use slean_rt::containers::hash_map::HashMapExt;
                        overrides.size()
                    };
                    if n != 0 {
                        let list: lean_types::List<
                            lean_types::Prod<lean_types::lean::expr::Expr, lean_obj::Obj>,
                        > = ::lean_obj::retype(
                            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_to_list(
                                ::lean_obj::retype_ref(crate::lean_globals::lean::expr::EXPR_INST_B_EQ.get()),
                                ::lean_obj::retype_ref(crate::lean_globals::lean::expr::EXPR_INST_HASHABLE.get()),
                                ::lean_obj::retype(overrides),
                            ),
                        );
                        let items: Vec<MessageData> = list
                            .iter()
                            .map(|e| {
                                crate::data::vocab::message_format::of_expr_port(e.fst().clone())
                            })
                            .collect();
                        let params = crate::data::vocab::message::message_join_sep(
                            lean_types::ListApi::from_vec(items),
                            {
                                use lean_types::init::data::format::basic::{Format, FormatApi};
                                crate::data::vocab::message::message_of_format(Format::text(
                                    LString::new(", "),
                                ))
                            },
                        );
                        let msg = crate::m!(
                            "Cannot override structure parameter binder kinds when overriding the default value: ",
                            params
                        );
                        return throw_error(m, msg);
                    }
                    go_next(m, s)
                }
                StructFieldViewDefaultView::AutoParam { .. } => {
                    if let Some(ty) = view.type_q().get() {
                        let msg = crate::m!(
                            "Invalid field: Unexpected type for field `",
                            view.name().clone(),
                            "` when setting auto-param tactic for inherited field"
                        );
                        return throw_error_at(m, ty, msg);
                    }
                    if !args(view.binders()).is_empty() {
                        let msg = crate::m!(
                            "Invalid field: Unexpected binders for field `",
                            view.name().clone(),
                            "` when setting auto-param tactic for inherited field"
                        );
                        return throw_error_at(m, view.binders(), msg);
                    }
                    go_next(m, s)
                }
                _ => unreachable!(),
            }
        }
        _ => unreachable!(),
    }
}

static_names! {
    PARSER_TERM_TYPE_ASCRIPTION = "Lean.Parser.Term.typeAscription";
    PARSER_TERM_HYGIENIC_LPAREN = "Lean.Parser.Term.hygienicLParen";
    HYGIENE_INFO_KIND = "hygieneInfo";
    PARSER_TERM_FUN = "Lean.Parser.Term.fun";
    PARSER_TERM_BASIC_FUN = "Lean.Parser.Term.basicFun";
    NS_COMMAND_STRUCTURE = "Lean.Elab.Command.Structure";
    NS_TSYNTAX_COMPAT = "Lean.TSyntax.Compat";
    NS_META = "Lean.Meta";
}

/// `(($valStx:term : $fieldType:term))` as the quotation in `elabStructFieldDefaults` builds it
/// (its `hygieneInfo` identifier carries the file's open namespaces).
fn quote_type_ascription(m: &TermM<'_>, val_stx: Syntax, field_type: Syntax) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let rf = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
    let cold = CoreContextApi::to_cold(m.inner().inner().ctx());
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        Name::anonymous(),
        cold.curr_macro_scope().clone(),
    );
    let preresolved: lean_types::List<Preresolved> = lean_types::ListApi::from_vec(vec![
        Preresolved::namespace(NS_COMMAND_STRUCTURE.get().clone()),
        Preresolved::namespace(NS_TSYNTAX_COMPAT.get().clone()),
        Preresolved::namespace(NS_META.get().clone()),
    ]);
    let ident = <Syntax as SyntaxApi>::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("")),
        val,
        preresolved,
    );
    let hygiene = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        HYGIENE_INFO_KIND.get().clone(),
        ident,
    );
    let lparen = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        PARSER_TERM_HYGIENIC_LPAREN.get().clone(),
        Syntax::atom(info.clone(), LString::new("(")),
        hygiene,
    );
    let ty = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        name_of("null"),
        field_type,
    );
    slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        PARSER_TERM_TYPE_ASCRIPTION.get().clone(),
        lparen,
        val_stx,
        Syntax::atom(info.clone(), LString::new(":")),
        ty,
        Syntax::atom(info, LString::new(")")),
    )
}

/// `(fun $binders* => $valStx:term)` as the quotation in `elabStructFieldDefaults` builds it.
fn quote_fun(m: &TermM<'_>, binders: LArray<Syntax>, val_stx: Syntax) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    let rf = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
    let null =
        |args: LArray<Syntax>| <Syntax as SyntaxApi>::node(info.clone(), name_of("null"), args);
    let basic = slean_init::core_data::init::prelude::syntax_node4(
        info.clone(),
        PARSER_TERM_BASIC_FUN.get().clone(),
        null(binders),
        null(LArray::new()),
        Syntax::atom(info.clone(), LString::new("=>")),
        val_stx,
    );
    slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        PARSER_TERM_FUN.get().clone(),
        Syntax::atom(info.clone(), LString::new("fun")),
        basic,
    )
}

/// `elabStructFieldDefaults views`: the default values (and `autoParam` tactics) of the declared
/// fields, elaborated with all the fields in scope (but not the field itself or what depends on it).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.elabStructFieldDefaults",
    boxed
)]
pub fn elab_struct_field_defaults(
    m: &mut TermM<'_>,
    views: &LArray<lean_types::lean::elab::structure::StructFieldView>,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::elab::structure::StructFieldViewApi;
    let mut s = s;
    for view in views.iter() {
        if view.default_q().get().is_none() {
            continue;
        }
        let private = crate::core::private_name::is_private_name(view.decl_name());
        let (v2, cell) = (
            view.clone(),
            std::rc::Rc::new(std::cell::RefCell::new(Some(s))),
        );
        let r: Prod<Obj, StructState> = term::without_exporting_when(m, private, move |m| {
            let (view, cell) = (v2.clone(), cell.clone());
            let rf = view.r#ref().clone();
            term::with_ref(m, &rf, move |m| {
                let s = cell.borrow_mut().take().expect("the state");
                elab_struct_field_default(m, &view, s)
            })
        })?;
        s = r.snd().clone();
    }
    Ok(Prod::new(unit(), s))
}

fn elab_struct_field_default(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructFieldView,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::elab::structure::{
        StructFieldDefault, StructFieldDefaultApi, StructFieldInfoApi, StructFieldViewApi,
        StructFieldViewDefaultView,
    };
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_rt::containers::tree_map::TreeMapExt;
    let Some(info) = name_map(s.field_idx())
        .get(qc, view.name())
        .map(|idx| field_at(&s, idx))
    else {
        let msg = unreachable_msg(
            "Lean.Elab.Structure",
            "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.elabStructFieldDefaults",
            1094,
            51,
        );
        panic_meta_msg::<()>(msg)?;
        return Ok(Prod::new(unit(), s));
    };
    if info.default_q().get().is_some() {
        return throw_existing_default_value(m, info.name().clone(), &s);
    }
    let default = view.default_q().get().cloned().expect("a default");
    match default.view() {
        StructFieldViewDefaultView::OptParam { value: val_stx } => {
            let val_stx = val_stx.clone();
            let ty = crate::meta::infer_type::exports::infer_type_imp(
                m.inner_mut(),
                info.fvar().clone(),
            )?;
            let deps = crate::meta::binding::exports::collect_forward_deps(
                m.inner_mut(),
                LArray::from_vec(vec![info.fvar().clone()]),
                false,
                true,
            )?;
            // `withErasedFVars (fieldDeps.map (·.fvarId!))`
            let ids: Vec<lean_types::lean::expr::FVarId> = deps
                .iter()
                .map(crate::data::vocab::expr::fvar_id_bang)
                .collect();
            let mut lctx = m.inner().ctx().lctx().clone();
            for id in ids.iter() {
                lctx = crate::data::vocab::local_context::erase(lctx, id);
            }
            let insts: Vec<lean_types::lean::metavar_context::LocalInstance> = {
                use lean_types::lean::metavar_context::LocalInstanceApi;
                m.inner()
                    .ctx()
                    .local_instances()
                    .iter()
                    .filter(|li| {
                        let fid = crate::data::vocab::expr::fvar_id_bang(li.fvar());
                        !ids.iter().any(|id| fvar_id_eq(id, &fid))
                    })
                    .cloned()
                    .collect()
            };
            let ctx = MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
                LArray::from_vec(insts),
            );
            let (view2, info2, vs2) = (view.clone(), info.clone(), val_stx.clone());
            let value = term::with_meta_ctx(m, &ctx, move |m| -> R<Expr> {
                if struct_field_kind_is_from_subobject(info2.kind()) {
                    let mut stx = vs2.clone();
                    if let Some(field_type) = view2.type_q().get() {
                        stx = quote_type_ascription(m, stx, field_type.clone());
                    }
                    let binders = args(view2.binders());
                    if !binders.is_empty() {
                        stx = quote_fun(m, binders, stx);
                    }
                    crate::elab::term::term_elab_m::elab_term_ensuring_type(
                        m,
                        stx,
                        lean_types::Option::some(ty),
                        true,
                        true,
                        lean_types::Option::none(),
                    )
                } else {
                    let (tctx, xs, body) = term::forall_bounded_telescope_ctx(
                        m.inner_mut(),
                        ty,
                        info2.num_binders().to_u64().map(|n| n as usize),
                        false,
                        false,
                    )?;
                    let vs3 = vs2.clone();
                    term::with_meta_ctx(m, &tctx, move |m| {
                        let value = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                            m,
                            vs3,
                            lean_types::Option::some(body),
                            true,
                            true,
                            lean_types::Option::none(),
                        )?;
                        crate::meta::binding::exports::mk_lambda_fvars(
                            m.inner_mut(),
                            &xs,
                            value,
                            false,
                            true,
                            false,
                            true,
                            lean_types::lean::expr::BinderInfo::Implicit,
                        )
                    })
                }
            })?;
            let s = solve_parent_m_vars(m, value.clone(), s)?.snd().clone();
            register_failed_to_infer_default_value(m, view.name().clone(), value.clone(), val_stx)?;
            let info = info.with_default_q(lean_types::Option::some(
                StructFieldDefault::opt_param(value),
            ));
            replace_field_info(m, info, s)
        }
        StructFieldViewDefaultView::AutoParam { tactic } => {
            let name = crate::env::structure::mk_auto_param_fn_of_proj_fn(view.decl_name().clone());
            crate::elab::binders::declare_tactic_syntax(
                m,
                tactic.clone(),
                lean_types::Option::some(name.clone()),
            )?;
            let c =
                crate::data::vocab::expr::mk_const(name, lean_types::ListApi::from_vec(Vec::new()));
            let info =
                info.with_default_q(lean_types::Option::some(StructFieldDefault::auto_param(c)));
            replace_field_info(m, info, s)
        }
        _ => unreachable!(),
    }
}

fn fvar_id_eq(a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId) -> bool {
    use lean_types::lean::expr::FVarIdApi;
    lean_types::externs::init::prelude::name_beq(a.name(), b.name())
}

/// `resolveFieldDefaults structName`: each field's default (its own, else the inherited one of the
/// earliest structure in the resolution order).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.resolveFieldDefaults",
    boxed
)]
pub fn resolve_field_defaults(
    m: &mut TermM<'_>,
    struct_name: Name,
    s: StructState,
) -> StructR<Obj> {
    use lean_types::lean::elab::structure::{StructFieldInfoApi, StructParentInfoApi};
    use lean_types::lean::structure::StructureResolutionOrderResultApi;
    let parents: Vec<Name> = s
        .parents()
        .iter()
        .map(|p| p.struct_name().clone())
        .collect();
    let res = crate::env::structure::direct::merge_structure_resolution_orders(
        m.inner_mut(),
        &struct_name,
        &LArray::from_vec(parents),
        true,
    );
    let mut s = s;
    let order: Vec<Name> = res.resolution_order().iter().cloned().collect();
    // `resOrderMap : NameMap Nat` (`insert` keeps the last index of a name).
    let index_of = |n: &Name| -> u64 {
        match order
            .iter()
            .rposition(|x| lean_types::externs::init::prelude::name_beq(x, n))
        {
            Some(i) => i as u64,
            None => {
                let msg = LString::new("PANIC: NameMap.get! key not found");
                panic_with(msg, lean_obj::Nat::from_u64(0))
                    .to_u64()
                    .unwrap_or(0)
            }
        }
    };
    let fields: Vec<StructFieldInfo> = s.fields().iter().cloned().collect();
    for field_info in fields {
        if field_info.default_q().get().is_some() {
            let d = field_info.default_q().clone();
            s = replace_field_info(m, field_info.with_resolved_default_q(d), s)?
                .snd()
                .clone();
        } else if !field_info.inherited_defaults().is_empty() {
            let mut v: Vec<Prod<Name, lean_types::lean::elab::structure::StructFieldDefault>> =
                field_info.inherited_defaults().iter().cloned().collect();
            // `Array.insertionSort`: each element swapped back while it is less than its predecessor.
            for i in 1..v.len() {
                let mut j = i;
                while j > 0 && index_of(v[j].fst()) < index_of(v[j - 1].fst()) {
                    v.swap(j, j - 1);
                    j -= 1;
                }
            }
            let inherited = LArray::from_vec(v);
            let (n2, inh2) = (field_info.name().clone(), inherited.clone());
            trace(m, ELAB_STRUCTURE.get(), move || {
                crate::m!(
                    "inherited defaults for '",
                    n2,
                    "' are ",
                    crate::data::vocab::message::message_of_format(
                        // `repr inheritedDefaults` (`Array.repr` on the pairs' `Repr`)
                        slean_init::core_data::init::data::array::basic::array_repr(
                            ::lean_obj::retype(slean_init::core_data::init::data::repr::inst_repr_prod_of_repr_tuple(
                                ::lean_obj::retype(slean_init::lean_globals::init::meta::defs::NAME_INST_REPR.get().clone()),
                                slean_init::core_data::init::data::repr::inst_repr_tuple_of_repr(
                                    ::lean_obj::retype(crate::lean_globals::lean::elab::structure::INST_REPR_STRUCT_FIELD_DEFAULT
                                        .get()
                                        .clone()),
                                ),
                            )),
                            ::lean_obj::retype(inh2),
                        )
                    )
                )
            })?;
            let resolved = match inherited.get(0) {
                Some(p) => lean_types::Option::some(p.snd().clone()),
                None => lean_types::Option::none(),
            };
            let info = field_info
                .with_inherited_defaults(inherited)
                .with_resolved_default_q(resolved);
            s = replace_field_info(m, info, s)?.snd().clone();
        }
    }
    Ok(Prod::new(unit(), s))
}

/// `runStructElabM k init`: `k` run from the state `init`, its final state dropped.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.runStructElabM", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn run_struct_elab_m(m: &mut TermM<'_>, k: Obj, init: StructState) -> R<Obj> {
    let r = Closure::from_obj(k)
        .call(m, vec![init.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(Prod::<Obj, StructState>::from_obj(r).fst().clone())
}

/// `Expr.collectFVars e` on the `StateRefT CollectFVars.State MetaM` state `r`.
fn collect_fvars_ref(m: &mut MetaM<'_>, r: &Obj, e: Expr) {
    let e = term::instantiate_mvars(m, e);
    let cell =
        lean_obj::monad::LeanRef::<lean_types::lean::util::collect_f_vars::State>::new(r.clone())
            .expect("a StateRefT state");
    let used = cell.get();
    cell.set(crate::data::util::collect_fvars::collect_fvars(used, e));
}

/// `collectUsedFVars lctx localInsts fieldInfos` (`StateRefT CollectFVars.State MetaM`, state
/// `r`): the free variables of the fields' types and default values.
pub fn collect_used_f_vars(
    m: &mut MetaM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    field_infos: LArray<StructFieldInfo>,
    st: &lean_types::init::system::st::Ref<Obj, lean_types::lean::util::collect_f_vars::State>,
) -> R<()> {
    let r = st.as_obj().clone();
    use lean_types::lean::elab::structure::{StructFieldDefaultView, StructFieldInfoApi};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.ctx().clone(), lctx),
        local_insts,
    );
    m.with_ctx(&ctx, move |m| {
        for info in field_infos.iter() {
            let ty = crate::meta::infer_type::exports::infer_type_imp(m, info.fvar().clone())?;
            collect_fvars_ref(m, &r, ty);
            if let Some(StructFieldDefaultView::OptParam { value }) =
                info.default_q().get().map(|d| d.view())
            {
                collect_fvars_ref(m, &r, value.clone());
            }
        }
        Ok(())
    })
}

/// `collectExtraHeaderLMVars fieldInfos` (`StateRefT CollectLevelMVars.State MetaM`, state `r`):
/// the level metavariables of the parents' types.
pub fn collect_extra_header_l_m_vars(
    m: &mut MetaM<'_>,
    field_infos: LArray<StructFieldInfo>,
    st: &lean_types::init::system::st::Ref<
        Obj,
        lean_types::lean::util::collect_level_m_vars::State,
    >,
) -> R<()> {
    let r = st.as_obj().clone();
    use lean_types::lean::elab::structure::StructFieldInfoApi;
    for info in field_infos.iter() {
        if struct_field_kind_is_parent(info.kind()) {
            let ty = crate::meta::infer_type::exports::infer_type_imp(m, info.fvar().clone())?;
            let parent_type = term::instantiate_mvars(m, ty);
            let cell = lean_obj::monad::LeanRef::<
                lean_types::lean::util::collect_level_m_vars::State,
            >::new(r.clone())
            .expect("a StateRefT state");
            let st = cell.get();
            cell.set(crate::data::util::collect_level_mvars::collect_level_mvars(
                st,
                parent_type,
            ));
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ elabStructureCommand

lean_obj::import! {
    /// `elabStructureCommand`'s `mkInductiveView`: the descriptor's only closure.
    pap fn struct_descr_mk_inductive_view_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_Structure_elabStructureCommand___lam__9___boxed" / 9;
}

/// `elabStructureCommand` (`@[builtin_inductive_elab Lean.Parser.Command.«structure»]`), built
/// here (spec 002 FR16) as an `import!` pap of its ported `mkInductiveView` (a closure stored in
/// an attribute); its registration (startup code) is compiler-ir's.
#[lean_obj::builtin_inductive_elab(
    "Lean.Parser.Command.structure",
    decl = "Lean.Elab.Command.Structure.elabStructureCommand",
    lean_src = "Lean/Elab/Structure.lean:1520"
)]
#[lean_obj::lean_export(
    "Lean.Elab.Command.Structure.elabStructureCommand",
    module = "Lean.Elab.Structure"
)]
pub fn elab_structure_command() -> lean_types::lean::elab::mutual_inductive::InductiveElabDescr {
    use lean_types::lean::elab::mutual_inductive::{InductiveElabDescr, InductiveElabDescrApi};
    InductiveElabDescr::mk(struct_descr_mk_inductive_view_pap().into_obj())
}

/// `elabStructureCommand`'s `mkInductiveView modifiers stx` (`elabStructureCommand._lam_8`): the
/// structure's view, and its `elabCtors`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.Structure.elabStructureCommand._lam_9",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn elab_structure_command_mk_inductive_view(
    m: &mut TermM<'_>,
    modifiers: Obj,
    stx: Obj,
) -> R<Obj> {
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResult, InductiveElabStep1, InductiveElabStep1Api,
    };
    use lean_types::lean::elab::structure::StructViewApi;
    let view = structure_syntax_to_view(m, Modifiers::from_obj(modifiers), Syntax::from_obj(stx))?;
    let level_names = view.to_inductive_view().level_names().clone();
    trace(m, &name_of("Elab.structure"), || {
        let names: Vec<MessageData> = level_names
            .iter()
            .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
            .collect();
        cat(
            text("view.levelNames: "),
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(names)),
        )
    })?;
    // kept in the step, run later by the mutual-inductive driver: the view is a capture (spec 003
    // FR13)
    let elab_ctors = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![view.clone().into_obj()],
        3,
        |m, caps, args| {
            let v2 = lean_types::lean::elab::structure::StructView::cast_ref(&caps[0]).clone();
            let mut it = args.into_iter();
            let rs = LArray::<ElabHeaderResult>::from_obj(it.next().expect("the header results"));
            let r = ElabHeaderResult::from_obj(it.next().expect("the header result"));
            let params = LArray::<Expr>::from_obj(it.next().expect("the parameters"));
            structure_elab_ctors(m, &v2, rs, r, params)
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    Ok(InductiveElabStep1::mk(view.to_inductive_view().clone(), elab_ctors.into_obj()).into_obj())
}

/// `{}`: the initial `StructElabM` state.
fn struct_state_empty() -> StructState {
    use slean_rt::containers::TreeMapExt as _;
    StructState::mk(
        LArray::new(),
        LArray::new(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_obj::Nat>::empty()
            .into_obj(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_obj::Nat>::empty()
            .into_obj(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::<
            lean_types::lean::expr::FVarId,
            lean_obj::Nat,
        >::empty()
        .into_obj(),
    )
}

/// A `StructElabM` closure over a Rust body (`fun s => body s` returning `(a, s')`), run before
/// `runStructElabM` returns (a scoped closure, spec 003 FR13: valid while the guard lives).
fn struct_m(
    f: impl Fn(&mut TermM<'_>, StructState) -> StructR<Obj> + 'static,
) -> (Closure, crate::elab::scoped::ScopeGuard) {
    crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
        let s = StructState::from_obj(args.into_iter().next().expect("the state"));
        f(m, s).map(Value::into_obj).map_err(|e| e.into_obj())
    })
}

/// `elabStructureCommand`'s `elabCtors rs r params`: `runStructElabM do withParents view rs
/// r.indFVar do withFields params view.fields do withRef view.ref do ...`.
fn structure_elab_ctors(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    rs: LArray<lean_types::lean::elab::mutual_inductive::ElabHeaderResult>,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    params: LArray<Expr>,
) -> R<lean_types::lean::elab::mutual_inductive::InductiveElabStep2> {
    use lean_types::lean::elab::mutual_inductive::{ElabHeaderResultApi, InductiveElabStep2};
    use lean_types::lean::elab::structure::StructViewApi;
    let (v2, r2, p2) = (view.clone(), r.clone(), params.clone());
    let (body, _scope_body) = struct_m(move |m, s| {
        structure_elab_ctors_body(m, &v2, &r2, &p2, s)
            .map(|p| Prod::new(p.fst().clone().into_obj(), p.snd().clone()))
    });
    let (p3, fields) = (params.clone(), view.fields().clone());
    let (in_fields, _scope_in_fields) = struct_m(move |m, s| {
        with_fields(m, p3.clone(), fields.clone(), body.clone().into_obj(), s)
    });
    let (v4, rs4, ind_fvar) = (view.clone(), rs.clone(), r.ind_f_var().clone());
    let (in_parents, _scope_in_parents) = struct_m(move |m, s| {
        with_parents(
            m,
            v4.clone(),
            rs4.clone(),
            ind_fvar.clone(),
            in_fields.clone().into_obj(),
            s,
        )
    });
    let r = run_struct_elab_m(m, in_parents.into_obj(), struct_state_empty())?;
    Ok(InductiveElabStep2::from_obj(r))
}

/// The body of `elabCtors` (under `withRef view.ref`): the field defaults elaborated and resolved,
/// the constructor built, and the hooks of the later steps over the final state.
fn structure_elab_ctors_body(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    r: &lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    params: &LArray<Expr>,
    s: StructState,
) -> StructR<lean_types::lean::elab::mutual_inductive::InductiveElabStep2> {
    use lean_types::lean::elab::mutual_inductive::{InductiveElabStep2, InductiveElabStep2Api};
    use lean_types::lean::elab::structure::StructViewApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let vref = view.to_inductive_view().r#ref().clone();
    let (view, r, params) = (view.clone(), r.clone(), params.clone());
    term::with_ref(m, &vref, move |m| {
        let s = elab_struct_field_defaults(m, view.fields(), s)?
            .snd()
            .clone();
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        let decl_name = view.to_inductive_view().decl_name().clone();
        let s = resolve_field_defaults(m, decl_name, s)?.snd().clone();
        let state = s.clone();
        let parents = state.parents().clone();
        let field_infos = state.fields().clone();
        let lctx = m.inner().ctx().lctx().clone();
        let local_insts = m.inner().ctx().local_instances().clone();
        let p = mk_ctor(m, view.clone(), r.clone(), params.clone(), s)?;
        let (ctor, s) = (p.fst().clone(), p.snd().clone());
        // kept in the elaboration steps, run later by the mutual-inductive driver: their Lean values
        // are captures (spec 003 FR13), packed (lctx, local instances, field infos first)
        let base = || {
            vec![
                lctx.clone().into_obj(),
                local_insts.clone().into_obj(),
                field_infos.clone().into_obj(),
            ]
        };
        type LocalInsts = LArray<lean_types::lean::metavar_context::LocalInstance>;
        let collect_used_fvars = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            pack_captures(base()),
            1,
            |m, caps, args| {
                let (l, i, f): (
                    lean_types::lean::local_context::LocalContext,
                    LocalInsts,
                    LArray<StructFieldInfo>,
                ) = (captured(caps, 0), captured(caps, 1), captured(caps, 2));
                let st = lean_types::init::system::st::Ref::from_obj(
                    args.into_iter().next().expect("the state"),
                );
                collect_used_f_vars(m, l, i, f, &st)
                    .map(|_| unit())
                    .map_err(|e| e.into_obj())
            },
        );
        let collect_extra_header_lmvars = Closure::from_monadic_fn_with::<
            lean_types::monad::MetaFamily,
        >(pack_captures(base()), 1, |m, caps, args| {
            let (l, i, f): (
                lean_types::lean::local_context::LocalContext,
                LocalInsts,
                LArray<StructFieldInfo>,
            ) = (captured(caps, 0), captured(caps, 1), captured(caps, 2));
            let st = lean_types::init::system::st::Ref::from_obj(
                args.into_iter().next().expect("the state"),
            );
            let ctx = m.ctx().clone().with_lctx(l).with_local_instances(i);
            let mut m2 = m.rebind(&ctx);
            collect_extra_header_l_m_vars(&mut m2, f, &st)
                .map(|_| unit())
                .map_err(|e| e.into_obj())
        });
        let check_universes = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            pack_captures(base()),
            2,
            |m, caps, args| {
                let (l, i, f): (
                    lean_types::lean::local_context::LocalContext,
                    LocalInsts,
                    LArray<StructFieldInfo>,
                ) = (captured(caps, 0), captured(caps, 1), captured(caps, 2));
                let u = Level::from_obj(args.into_iter().nth(1).expect("the universe"));
                term::with_lctx(m, l, i, |m| check_resulting_universes_for_fields(m, &f, u))
                    .map(|_| unit())
                    .map_err(|e| e.into_obj())
            },
        );
        let finalize_term_elab = {
            let mut caps = base();
            caps.push(parents.clone().into_obj());
            Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                pack_captures(caps),
                0,
                |m, caps, _| {
                    let (l, i, f, ps): (
                        lean_types::lean::local_context::LocalContext,
                        LocalInsts,
                        LArray<StructFieldInfo>,
                        LArray<lean_types::lean::elab::structure::StructParentInfo>,
                    ) = (
                        captured(caps, 0),
                        captured(caps, 1),
                        captured(caps, 2),
                        captured(caps, 3),
                    );
                    term::with_lctx(m, l, i, |m| {
                        check_other_parents(m, &ps)?;
                        check_defaults(m, &f)
                    })
                    .map(|_| unit())
                    .map_err(|e| e.into_obj())
                },
            )
        };
        let prefinalize = {
            let mut caps = base();
            caps.extend([
                view.clone().into_obj(),
                r.clone().into_obj(),
                state.clone().into_obj(),
                parents.clone().into_obj(),
            ]);
            Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                pack_captures(caps),
                3,
                |m, caps, args| {
                    let mut it = args.into_iter();
                    let level_params = lean_types::List::<Name>::from_obj(
                        it.next().expect("the level parameters"),
                    );
                    let params = LArray::<Expr>::from_obj(it.next().expect("the parameters"));
                    let replace_ind_fvars = it.next().expect("replaceIndFVars");
                    let cx = PrefinalizeCx {
                        lctx: captured(caps, 0),
                        local_insts: captured(caps, 1),
                        field_infos: captured(caps, 2),
                        view: captured(caps, 3),
                        r: captured(caps, 4),
                        state: captured(caps, 5),
                        parents: captured(caps, 6),
                    };
                    structure_prefinalize(m, cx, level_params, params, replace_ind_fvars)
                        .map(Value::into_obj)
                        .map_err(|e| e.into_obj())
                },
            )
        };
        let step2 = InductiveElabStep2::mk(
            lean_types::List::from_vec(vec![ctor]),
            collect_used_fvars.into_obj(),
            collect_extra_header_lmvars.into_obj(),
            check_universes.into_obj(),
            finalize_term_elab.into_obj(),
            prefinalize.into_obj(),
        );
        Ok(Prod::new(step2, s))
    })
}

/// What `elabStructureCommand`'s `prefinalize` closes over.
#[derive(Clone)]
struct PrefinalizeCx {
    view: lean_types::lean::elab::structure::StructView,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    state: StructState,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    field_infos: LArray<StructFieldInfo>,
    parents: LArray<lean_types::lean::elab::structure::StructParentInfo>,
}

/// `elabStructureCommand`'s `prefinalize levelParams params replaceIndFVars`: projections,
/// the structure's registration, the flat constructor, defaults and remaining projections,
/// parents and resolution order; its `finalize` over the results.
fn structure_prefinalize(
    m: &mut TermM<'_>,
    cx: PrefinalizeCx,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    replace_ind_fvars: Obj,
) -> R<lean_types::lean::elab::mutual_inductive::InductiveElabStep3> {
    use lean_types::lean::elab::mutual_inductive::{InductiveElabStep3, InductiveElabStep3Api};
    use lean_types::lean::elab::structure::StructViewApi;
    let decl_name = cx.view.to_inductive_view().decl_name().clone();
    {
        let (cx, level_params, params, replace_ind_fvars, decl_name) = (
            cx.clone(),
            level_params.clone(),
            params.clone(),
            replace_ind_fvars.clone(),
            decl_name.clone(),
        );
        term::with_lctx(
            m,
            cx.lctx.clone(),
            cx.local_insts.clone(),
            move |m| -> R<()> {
                term::without_sorry_warning(m, |m| {
                    add_projections(m, params.clone(), cx.r.clone(), &cx.field_infos)
                })?;
                register_structure(m, decl_name.clone(), &cx.field_infos)?;
                let ctor_private = crate::core::private_name::is_private_name(
                    struct_view_ctor(&cx.view).decl_name(),
                );
                let (k, _scope_k) = struct_m(move |m, s| {
                    let (lp, ps, dn, rif) = (
                        level_params.clone(),
                        params.clone(),
                        decl_name.clone(),
                        replace_ind_fvars.clone(),
                    );
                    // `withExporting (isExporting := !isPrivateName view.ctor.declName) do
                    // mkFlatCtor …; addDefaults …` (Lean/Elab/Structure.lean:1551): the default
                    // value functions are added in the same exporting mode as the flat
                    // constructor, so a structure with a private constructor (a private field)
                    // exports them as axioms, as Lean does.
                    term::with_exporting(m, !ctor_private, move |m| {
                        let (lp, ps, dn, rif, s) =
                            (lp.clone(), ps.clone(), dn.clone(), rif.clone(), s.clone());
                        let p = {
                            let (lp, ps, rif) = (lp.clone(), ps.clone(), rif.clone());
                            term::without_sorry_warning(m, move |m| {
                                mk_flat_ctor(m, lp, ps, dn, rif, s)
                            })?
                        };
                        add_defaults(m, lp, ps, rif, p.snd().clone())
                    })
                });
                run_struct_elab_m(m, k.into_obj(), cx.state.clone())?;
                Ok(())
            },
        )?;
    }
    let parent_infos = {
        let (view, level_params, params) = (cx.view.clone(), level_params.clone(), params.clone());
        let (k, _scope_k) = struct_m(move |m, s| {
            let (lp, ps, v) = (level_params.clone(), params.clone(), view.clone());
            term::without_sorry_warning(m, move |m| mk_remaining_projections(m, lp, ps, v, s))
                .map(|p| Prod::new(p.fst().clone().into_obj(), p.snd().clone()))
        });
        let state = cx.state.clone();
        let r = term::with_lctx(m, cx.lctx.clone(), cx.local_insts.clone(), move |m| {
            run_struct_elab_m(m, k.into_obj(), state)
        })?;
        LArray::<lean_types::lean::structure::StructureParentInfo>::from_obj(r)
    };
    crate::env::structure::direct::set_structure_parents(
        m.inner_mut(),
        &decl_name,
        parent_infos.clone(),
        &mut crate::core::rt::monad_env::default_add,
    )?;
    check_resolution_order(m, decl_name)?;
    // kept in the step, run later by the mutual-inductive driver: captures (spec 003 FR13)
    let caps = pack_captures(vec![
        cx.view.clone().into_obj(),
        cx.field_infos.clone().into_obj(),
        cx.parents.clone().into_obj(),
        parent_infos.clone().into_obj(),
    ]);
    let finalize =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |m, caps, _| {
            let (view, field_infos, parents, parent_infos) = (
                captured(caps, 0),
                captured(caps, 1),
                captured(caps, 2),
                captured(caps, 3),
            );
            structure_finalize(m, &view, &field_infos, &parents, &parent_infos)
                .map(|_| unit())
                .map_err(|e| e.into_obj())
        });
    Ok(InductiveElabStep3::mk(finalize.into_obj()))
}

/// `elabStructureCommand`'s `finalize`: realizations for the constructor's projections, the
/// class parents' instances and reducibility, the fields' docstrings, then the fields' and
/// parents' term info.
fn structure_finalize(
    m: &mut TermM<'_>,
    view: &lean_types::lean::elab::structure::StructView,
    field_infos: &LArray<StructFieldInfo>,
    parents: &LArray<lean_types::lean::elab::structure::StructParentInfo>,
    parent_infos: &LArray<lean_types::lean::structure::StructureParentInfo>,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::structure::{
        StructFieldViewApi, StructParentInfoApi, StructViewApi,
    };
    for fi in field_infos.iter() {
        if struct_field_kind_is_in_ctor(fi.kind()) {
            crate::env::core_m_ops::core_enable_realizations_for_const(
                m.inner_mut().inner_mut(),
                fi.decl_name().clone(),
            )?;
        }
    }
    if view.to_inductive_view().is_class() {
        for fi in field_infos.iter() {
            if let StructFieldKindView::Subobject { struct_name } = fi.kind().view() {
                let env = m.inner().inner().env().clone();
                if crate::env::class::is_class(env, struct_name) {
                    set_reducibility_status(
                        m.inner_mut(),
                        fi.decl_name().clone(),
                        lean_types::lean::reducibility_attrs::ReducibilityStatus::InstanceReducible
                            as u8,
                    );
                }
            }
        }
        add_parent_instances(m.inner_mut(), parent_infos)?;
    }
    for field in view.fields().iter() {
        // The field's docstring and term info, `withoutExporting (when := isPrivateName
        // field.declName)` (Lean/Elab/Structure.lean).
        let private = crate::core::private_name::is_private_name(field.decl_name());
        let f2 = field.clone();
        term::without_exporting_when(m, private, move |m| {
            let env = m.inner().inner().env().clone();
            if crate::env::environment::contains(env, f2.decl_name().clone(), true) {
                if let Some(doc) = f2.modifiers().doc_string_q().get() {
                    crate::doc::doc_string::add::add_doc_string(
                        m,
                        f2.decl_name().clone(),
                        f2.binders().clone(),
                        doc.clone(),
                    )?;
                }
            }
            Ok(unit())
        })?;
    }
    let (fields, parents) = (view.fields().clone(), parents.clone());
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            (|| -> R<()> {
                for field in fields.iter() {
                    let private = crate::core::private_name::is_private_name(field.decl_name());
                    let f2 = field.clone();
                    term::without_exporting_when(m, private, move |m| {
                        let env = m.inner().inner().env().clone();
                        if crate::env::environment::contains(env, f2.decl_name().clone(), true) {
                            let c =
                                mk_const_with_level_params(m.inner_mut(), f2.decl_name().clone())?;
                            crate::elab::term::term_elab_m::add_term_info_prime(
                                m,
                                f2.r#ref().clone(),
                                c,
                                lean_types::Option::none(),
                                lean_types::Option::none(),
                                Name::anonymous(),
                                true,
                                false,
                            )?;
                        }
                        Ok(unit())
                    })?;
                }
                for parent in parents.iter() {
                    if parent.add_term_info() {
                        let c =
                            mk_const_with_level_params(m.inner_mut(), parent.decl_name().clone())?;
                        crate::elab::term::term_elab_m::add_term_info_prime(
                            m,
                            parent.r#ref().clone(),
                            c,
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            Name::anonymous(),
                            true,
                            false,
                        )?;
                    }
                }
                Ok(())
            })()
            .map(|_| unit())
            .map_err(|e| e.into_obj())
        });
    crate::elab::log::term_with_save_info_context(m, k.into_obj())?;
    Ok(())
}

// ----- `instance : Inhabited (StructElabM α) := ⟨throw default⟩`

/// `instInhabitedStructElabM._redArg._lam_0 ex s …`: `throw ex` in `StructElabM`
/// (`StateT State TermElabM`), the result `EST.Out.error ex` whatever the state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.instInhabitedStructElabM._redArg._lam_0",
    world,
    boxed
)]
pub fn inst_inhabited_struct_elab_m_lam_0(
    ex: lean_obj::Obj,
    _s: &lean_obj::Obj,
    _term_ctx: &lean_obj::Obj,
    _term_st: &lean_obj::Obj,
    _meta_ctx: &lean_obj::Obj,
    _meta_st: &lean_obj::Obj,
    _core_ctx: &lean_obj::Obj,
    _core_st: &lean_obj::Obj,
) -> lean_obj::Obj {
    // `EST.Out.error ex`: constructor 1 with the exception
    lean_obj::Obj::new_ctor(1, [ex], 0).finish()
}

lean_obj::import! {
    pap fn struct_elab_m_throw_pap(ex: lean_types::lean::exception::Exception) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_Structure_0__Lean_Elab_Command_Structure_instInhabitedStructElabM___redArg___lam__0___boxed" / 9;
}

/// The instance's value, built once (spec 002 FR16): `throw default`, `default` being
/// `Exception.error .missing default`.
static INST_INHABITED_STRUCT_ELAB_M: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::SyntaxApi as _;
        use lean_types::lean::exception::{Exception, ExceptionApi as _};
        let ex = Exception::error(
            lean_types::init::prelude::Syntax::missing(),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone(),
        );
        struct_elab_m_throw_pap(ex).into_obj()
    });

/// `instInhabitedStructElabM`: `⟨throw default⟩`.
#[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.instInhabitedStructElabM", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_struct_elab_m() -> lean_types::init::prelude::Inhabited<lean_obj::Obj> {
    lean_types::init::prelude::Inhabited::from_obj(INST_INHABITED_STRUCT_ELAB_M.get().clone())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "structure/derived.rs"]
pub mod derived;
