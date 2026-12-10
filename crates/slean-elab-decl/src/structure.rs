//! Port of Lean v4.36.0's `src/Lean/Elab/Structure.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `structure` command's helpers that run in `TermElabM`, `MetaM` or none (field kinds,
//! messages, projection names, universe checks, registration).
//! Stay compiled for now: the `StructElabM` (`StateT State TermElabM`) definitions, whose
//! value-passed state the generated glue has no handle for, the view construction from syntax
//! (quotations and hints), and the `@[builtin_inductive_elab]` descriptor.

use crate::term;
use crate::util::*;
use lean_obj::Value;
use lean_obj::closure::Closure;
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
use lean_types::monad::{MetaM, TermM};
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

/// `addProjections params r fieldInfos`: the projections of the constructor's fields (with the
/// parameters' binder updates), and the subobject fields' declaration ranges.
pub fn add_projections(
    m: &mut TermM<'_>,
    params: LArray<Expr>,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
    field_infos: &LArray<StructFieldInfo>,
) -> R<()> {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResultApi, InductiveViewApi, PreElabHeaderResultApi,
    };
    use lean_types::lean::meta::structure::{StructProjDecl, StructProjDeclApi};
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
            if acc.is_none() && !params.iter().any(|q| lean_calls::lean::expr::eqv(q, p)) {
                Some((v.fst().clone(), p.clone()))
            } else {
                acc
            }
        });
        if let Some((rf, p)) = bad {
            let msg = cat(
                text("Invalid parameter binder update: Not a parameter:"),
                lean_calls::lean::message::indent_expr(p),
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
    lean_calls::lean::meta::structure::mk_projections(
        m.inner_mut(),
        view.decl_name().clone(),
        LArray::from_vec(proj_decls),
        view.is_class(),
    )?;
    for field_info in field_infos.iter() {
        if struct_field_kind_is_subobject(field_info.kind()) {
            lean_calls::lean::elab::structure::add_declaration_ranges_from_syntax_at_expand_ctor(
                m,
                field_info.decl_name().clone(),
                view.r#ref(),
                field_info.r#ref(),
            )?;
        }
    }
    Ok(())
}

/// `checkDefaults fieldInfos`: unassigned metavariables in the resolved default values are logged
/// (the defaults are later omitted).
pub fn check_defaults(m: &mut TermM<'_>, field_infos: &LArray<StructFieldInfo>) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    let mut mvars = lean_calls::lean::util::collect_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let mut lmvars = lean_calls::lean::util::collect_level_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for field_info in field_infos.iter() {
        if let Some(d) = field_info.resolved_default_q().get() {
            if let StructFieldDefaultView::OptParam { value } = d.view() {
                let value = term::instantiate_mvars(m.inner_mut(), value.clone());
                mvars =
                    lean_calls::lean::util::collect_m_vars::collect_m_vars(mvars, value.clone());
                lmvars = lean_calls::lean::util::collect_level_m_vars::collect_level_m_vars(
                    lmvars, value,
                );
            }
        }
    }
    if lean_calls::lean::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        mvars.result(),
        lean_types::Option::none(),
    )? {
        return Ok(());
    }
    lean_calls::lean::elab::term::term_elab_m::log_unassigned_level_m_vars_using_error_infos(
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
pub fn check_resolution_order(m: &mut TermM<'_>, struct_name: Name) -> R<()> {
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::structure::{
        StructureResolutionOrderConflictApi, StructureResolutionOrderResultApi,
    };
    use slean_core::rt::CoreOps;
    let opt = lean_calls::lean::elab::structure::STRICT_RESOLUTION_ORDER.get();
    let strict = slean_core::rt::options::get_bool(
        m.inner().inner().options(),
        opt.name(),
        opt.def_value().get(),
    );
    let result =
        lean_calls::lean::elab::structure::compute_structure_resolution_order_at_check_resolution_order(
            m,
            struct_name,
            !strict,
        )?;
    let ro = result.resolution_order().clone();
    trace(m, ELAB_STRUCTURE_RESOLUTION_ORDER.get(), move || {
        let ms: Vec<MessageData> = ro
            .iter()
            .map(|n| lean_calls::lean::message::of_name(n.clone()))
            .collect();
        cat(
            text("computed resolution order: "),
            lean_calls::lean::message::of_list(lean_types::ListApi::from_vec(ms)),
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
                slean_core::m!(
                    lean_calls::lean::message::string_to_message_data(LString::new(parent_kind(
                        is_direct
                    ))),
                    " `",
                    lean_calls::lean::message::of_const_name(c.snd().clone(), false),
                    "`"
                )
            })
            .collect();
        defects.push(slean_core::m!(
            "- ",
            lean_calls::lean::message::string_to_message_data(LString::new(parent_kind(
                conflict.is_direct_parent()
            ))),
            " `",
            lean_calls::lean::message::of_const_name(conflict.bad_parent().clone(), false),
            "` must come after ",
            lean_calls::lean::message::and_list(lean_types::ListApi::from_vec(conflicts))
        ));
    }
    let sep = lean_calls::lean::message::of_format(
        <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
            LString::new("\n"),
        ),
    );
    let msg = cat(
        text("Failed to compute strict resolution order:\n"),
        lean_calls::lean::message::join_sep(lean_types::ListApi::from_vec(defects), sep),
    );
    lean_calls::lean::elab::structure::log_warning_at_check_resolution_order(m, msg)?;
    Ok(())
}

/// `addParentInstances parents`: each class parent's projection registered as an instance,
/// unless the parent is an ancestor of another class parent.
pub fn add_parent_instances(
    m: &mut MetaM<'_>,
    parents: &LArray<lean_types::lean::structure::StructureParentInfo>,
) -> R<()> {
    use lean_types::lean::structure::StructureParentInfoApi;
    use slean_core::rt::CoreOps;
    let env = m.inner().env();
    let inst_parents: Vec<lean_types::lean::structure::StructureParentInfo> = parents
        .iter()
        .filter(|p| lean_calls::lean::class::is_class(env.clone(), p.struct_name()))
        .cloned()
        .collect();
    let mut res_orders: Vec<LArray<Name>> = Vec::new();
    for p in &inst_parents {
        res_orders.push(
            lean_calls::lean::elab::structure::get_structure_resolution_order_at_add_parent_instances(
                m,
                p.struct_name().clone(),
            )?,
        );
    }
    for p in inst_parents.iter().filter(|p| {
        !res_orders
            .iter()
            .any(|ro| ro.iter().skip(1).any(|n| name_eq(n, p.struct_name())))
    }) {
        lean_calls::lean::meta::instances::register_instance(
            m,
            p.proj_fn().clone(),
            0,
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
    lean_containers::name::quick_cmp(a, b)
}

fn fvar_qc(
    a: &lean_types::lean::expr::FVarId,
    b: &lean_types::lean::expr::FVarId,
) -> core::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

fn field_at(s: &StructState, idx: &lean_obj::Nat) -> StructFieldInfo {
    get_bang(s.fields(), nat_usize(idx), || {
        lean_calls::lean::elab::structure::INST_INHABITED_STRUCT_FIELD_INFO_DEFAULT
            .get()
            .clone()
    })
}

/// `addParentInfo parent`.
pub fn add_parent_info(
    _m: &mut TermM<'_>,
    parent: lean_types::lean::elab::structure::StructParentInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    let parents = s.parents().clone().push(parent);
    Ok(Prod::new(unit(), s.with_parents(parents)))
}

/// `findFieldInfo? fieldName`.
pub fn find_field_info_q(
    _m: &mut TermM<'_>,
    field_name: &Name,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use lean_containers::tree_map::TreeMapExt;
    let r = match name_map(s.field_idx()).get(qc, field_name) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `hasFieldName fieldName`.
pub fn has_field_name(
    _m: &mut TermM<'_>,
    field_name: &Name,
    s: StructState,
) -> StructR<lean_types::Boxed<bool>> {
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::BoxedApi;
    let r = name_map(s.field_idx()).contains(qc, field_name);
    Ok(Prod::new(lean_types::Boxed::new(r), s))
}

/// `findFieldInfoByFVarId? fvarId`.
pub fn find_field_info_by_f_var_id_q(
    _m: &mut TermM<'_>,
    fvar_id: &lean_types::lean::expr::FVarId,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use lean_containers::tree_map::TreeMapExt;
    let r = match fvar_map(s.fvar_id_field_idx()).get(fvar_qc, fvar_id) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `addFieldInfo info`: a new field (Lean's internal error when its name exists).
pub fn add_field_info(
    m: &mut TermM<'_>,
    info: StructFieldInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use lean_containers::tree_map::TreeMapExt;
    if name_map(s.field_idx()).contains(qc, info.name()) {
        let msg = slean_core::m!(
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
        lean_calls::lean::expr::fvar_id_bang(info.fvar()),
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
pub fn find_parent_field_info_q(
    _m: &mut TermM<'_>,
    struct_name: &Name,
    s: StructState,
) -> StructR<lean_types::Option<StructFieldInfo>> {
    use lean_containers::tree_map::TreeMapExt;
    let r = match name_map(s.ancestor_field_idx()).get(qc, struct_name) {
        Some(idx) => lean_types::Option::some(field_at(&s, idx)),
        None => lean_types::Option::none(),
    };
    Ok(Prod::new(r, s))
}

/// `replaceFieldInfo info`: the field's info replaced (Lean's internal error when it is missing).
pub fn replace_field_info(
    m: &mut TermM<'_>,
    info: StructFieldInfo,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use lean_containers::tree_map::TreeMapExt;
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
            let msg = slean_core::m!(
                "Internal error in replaceFieldInfo: Structure field `",
                info.name().clone(),
                "` does not already exist"
            );
            throw_error(m, msg)
        }
    }
}

/// `addFieldInheritedDefault fieldName structName d`.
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
        let msg = slean_core::m!(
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
pub fn solve_parent_m_vars(m: &mut TermM<'_>, e: Expr, s: StructState) -> StructR<lean_obj::Obj> {
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
    let mvars = lean_calls::lean::meta::collect_m_vars::get_m_vars_no_delayed(m.inner_mut(), e)?;
    if !mvars.is_empty() {
        lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars(m, 0, false)?;
        for mvar in mvars.iter() {
            if lean_calls::lean::elab::term::term_elab_m::term_mvar_id_is_assigned(m, mvar)? {
                continue;
            }
            let decl =
                lean_calls::lean::meta::basic::m_var_id_get_decl(m.inner_mut(), mvar.clone())?;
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
                let t = lean_calls::lean::meta::basic::whnf(m.inner_mut(), ty)?;
                let head = lean_calls::lean::expr::get_app_fn(&t);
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
                let mty =
                    lean_calls::lean::meta::tactic::util::get_type(m.inner_mut(), mv.clone())?;
                let pty = lean_calls::lean::meta::basic::infer_type(
                    m.inner_mut(),
                    parent_info.fvar().clone(),
                )?;
                if lean_calls::lean::meta::basic::is_expr_def_eq(m.inner_mut(), mty, pty)? {
                    lean_calls::lean::meta::basic::checked_assign(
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
pub fn elab_param_info_updates_for_field(
    m: &mut TermM<'_>,
    struct_params: LArray<Expr>,
    binders: LArray<Syntax>,
    s: StructState,
) -> StructR<Prod<LArray<Syntax>, lean_obj::Obj>> {
    use lean_containers::tree_map::TreeMapExt;
    let fvars = fvar_map(s.fvar_id_field_idx());
    let maybe_param =
        Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |_, args| {
            let id = lean_types::lean::expr::FVarId::from_obj(
                args.into_iter().next().expect("a free variable"),
            );
            Ok(lean_obj::Obj::boxed(!fvars.contains(fvar_qc, &id) as usize))
        });
    let r = lean_calls::lean::elab::inductive::elab_param_info_updates_at_elab_ctors(
        m,
        struct_params,
        binders,
        maybe_param.into_obj(),
    )?;
    Ok(Prod::new(r, s))
}

/// `throwExistingDefaultValue name`.
pub fn throw_existing_default_value(
    m: &mut TermM<'_>,
    name: Name,
    _s: StructState,
) -> StructR<lean_obj::Obj> {
    let msg = slean_core::m!(
        "A default value for field `",
        name,
        "` has already been set for this structure"
    );
    throw_error(m, msg)
}

/// `elabFieldType structParams view`: the field's type over its own binders (auto-bound implicits
/// included), its parameter binder updates and the number of its binders.
pub fn elab_field_type(
    m: &mut TermM<'_>,
    struct_params: LArray<Expr>,
    view: lean_types::lean::elab::structure::StructFieldView,
    s: StructState,
) -> StructR<Prod<Expr, Prod<lean_obj::Obj, lean_obj::Nat>>> {
    use lean_types::lean::elab::structure::StructFieldViewApi;
    let private = slean_elab::decl_modifiers::modifiers_is_private(view.modifiers());
    let r = term::without_exporting_when(m, private, move |m| {
        let state = s.clone();
        let binders = args(view.binders());
        let p =
            elab_param_info_updates_for_field(m, struct_params.clone(), binders, state.clone())?;
        let (binders, overrides) = (p.fst().fst().clone(), p.fst().snd().clone());
        let state = p.snd().clone();
        let view2 = view.clone();
        let st2 = state.clone();
        let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
            let params = LArray::<Expr>::from_obj(args.into_iter().next().expect("the binders"));
            elab_field_type_body(m, &view2, &st2, params)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        });
        let elab = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            lean_calls::lean::elab::binders::elab_binders::<lean_obj::Obj>(
                m,
                binders.clone(),
                k.clone().into_obj(),
            )
            .map_err(|e| e.into_obj())
        });
        let name = view.name().clone();
        let pred = Closure::from_fn(1, move |args| {
            let n = Name::from_obj(args.into_iter().next().expect("a name"));
            lean_obj::Obj::boxed(name_eq(&name, &n) as usize)
        });
        let forbidden = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
            0,
            move |m, _| {
                lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit_forbidden_pred::<lean_obj::Obj>(
                m,
                pred.clone().into_obj(),
                elab.clone().into_obj(),
            )
            .map_err(|e| e.into_obj())
            },
        );
        let r = lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit::<lean_obj::Obj>(
            m,
            forbidden.into_obj(),
        )?;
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
            let ty = lean_calls::lean::elab::term::term_elab_m::elab_type(m, type_stx.clone())?;
            solve_parent_m_vars(m, ty.clone(), state.clone())?;
            register_failed_to_infer_field_type(m, view.name().clone(), ty.clone(), type_stx)?;
            ty
        }
        None => {
            let ty = lean_calls::lean::meta::basic::mk_fresh_type_m_var(
                m.inner_mut(),
                lean_types::lean::metavar_context::MetavarKind::Natural as u8,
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
    lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(m, false)?;
    let pos = lean_calls::init::prelude::syntax_get_tail_pos_q(view.name_id(), true);
    let params =
        lean_calls::lean::elab::term::term_elab_m::add_auto_bound_implicits(m, &params, pos)?;
    let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
        m.inner_mut(),
        &params,
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )?;
    Ok(Prod::new(ty, lean_obj::Nat::from_u64(params.len() as u64)))
}

/// `reduceFieldProjs e zetaDelta`: projections of constructors (or of parent fields, zeta-reduced
/// when `zetaDelta`) of structures that appeared as parents reduced.
pub fn reduce_field_projs(
    m: &mut TermM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: StructState,
) -> StructR<Expr> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    let e = term::instantiate_mvars(m.inner_mut(), e);
    let s2 = s.clone();
    let pre = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |_, _| {
        Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj())
    });
    let post = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
        let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
        reduce_field_projs_post(m, e, zeta_delta, &s2)
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    });
    let r = lean_calls::lean::elab::r#match::transform_at_elab_discrs(
        m,
        e,
        pre.into_obj(),
        post.into_obj(),
        false,
        false,
    )?;
    Ok(Prod::new(r, s))
}

/// `reduceFieldProjs.postVisit e`.
fn reduce_field_projs_post(
    m: &mut TermM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: &StructState,
) -> R<lean_types::lean::meta::transform::TransformStep> {
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
    use slean_core::rt::CoreOps;
    let cont = || TransformStep::r#continue(lean_types::Option::none());
    let f = lean_calls::lean::expr::get_app_fn(&e);
    let ExprView::Const {
        decl_name: proj_name,
        ..
    } = f.view()
    else {
        return Ok(cont());
    };
    let env = m.inner().inner().env();
    let Some(proj_info) = lean_calls::lean::proj_fns::environment_get_projection_fn_info_q(
        env.clone(),
        proj_name.clone(),
    )
    .get()
    .cloned() else {
        return Ok(cont());
    };
    let cinfo = lean_calls::lean::environment::environment_find_q_(
        env,
        proj_info.ctor_name().clone(),
        false,
    );
    let cval = match cinfo.get().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
        _ => {
            let msg = unreachable_msg(
                "Lean.Elab.Structure",
                "_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.reduceFieldProjs",
                568,
                79,
            );
            // `unreachable!`: the panic reported, then the monad's default action (an error).
            lean_calls::lean::elab::r#match::panic_at_to_pattern(m.inner_mut(), msg)?;
            return Ok(cont());
        }
    };
    let Some(idx) = name_map(s.ancestor_field_idx())
        .get(qc, cval.induct())
        .cloned()
    else {
        return Ok(cont());
    };
    let info = field_at(s, &idx);
    let args = lean_calls::lean::expr::get_app_args(e.clone());
    let np = nat_usize(proj_info.num_params());
    let Some(major) = args.get(np).cloned() else {
        return Ok(cont());
    };
    let major = if zeta_delta && lean_calls::lean::expr::eqv(&major, info.fvar()) {
        let id = lean_calls::lean::expr::fvar_id_bang(&major);
        match lean_calls::lean::meta::basic::get_value_q(m.inner_mut(), id, false)?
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
    if !lean_calls::lean::expr::is_app_of_arity(
        &major,
        proj_info.ctor_name(),
        lean_obj::Nat::from_u64(arity as u64),
    ) {
        return Ok(cont());
    }
    let major_args = lean_calls::lean::expr::get_app_args(major);
    let Some(a) = major_args.get(np + nat_usize(proj_info.i())).cloned() else {
        return Ok(cont());
    };
    let rest: Vec<Expr> = args.iter().skip(np + 1).cloned().collect();
    Ok(TransformStep::visit(lean_calls::lean::expr::mk_app_n(
        a,
        &LArray::from_vec(rest),
    )))
}

/// `fieldNormalizeExpr e zetaDelta`: parent projections reduced (`reduceFieldProjs`), then parent
/// constructors eta-reduced.
pub fn field_normalize_expr(
    m: &mut TermM<'_>,
    e: Expr,
    zeta_delta: bool,
    s: StructState,
) -> StructR<Expr> {
    let ancestors = name_map(s.ancestor_field_idx());
    let r = reduce_field_projs(m, e, zeta_delta, s)?;
    let (e, s) = (r.fst().clone(), r.snd().clone());
    let p = Closure::from_fn(1, move |args| {
        use lean_containers::tree_map::TreeMapExt;
        let n = Name::from_obj(args.into_iter().next().expect("a name"));
        lean_obj::Obj::boxed(ancestors.contains(qc, &n) as usize)
    });
    let e = lean_calls::lean::meta::structure::eta_struct_reduce(m.inner_mut(), e, p.into_obj())?;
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
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::lean::local_context::{LocalContextApi, LocalDeclKind, LocalDeclView};
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::lean::expr::FVarId,
        Name,
    >::from_obj(lctx.aux_decl_to_full_name().clone());
    let mut out = lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
        .get()
        .clone();
    let decls = lean_calls::lean::data::persistent_array::to_array(lctx.decls());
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
                            lean_calls::init::data::to_string::name::to_string(
                                user_name.clone(),
                                true
                            )
                            .as_str()
                        ));
                        let msg = lean_calls::init::util::mk_panic_message_with_decl(
                            &LString::new("Lean.MetavarContext"),
                            &LString::new("Lean.instantiateLCtxMVars"),
                            lean_obj::Nat::from_u64(674),
                            lean_obj::Nat::from_u64(12),
                            &text,
                        );
                        // `panic!` in the monad: the message reported, then its default action (an error).
                        lean_calls::lean::elab::r#match::panic_at_to_pattern(m, msg)?;
                        return Ok(out);
                    };
                    out = lean_calls::lean::local_context::mk_aux_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        full_name,
                    );
                } else {
                    out = lean_calls::lean::local_context::mk_local_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        bi as u8,
                        kind as u8,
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
                out = lean_calls::lean::local_context::mk_let_decl(
                    out,
                    fvar_id.clone(),
                    user_name.clone(),
                    ty,
                    v,
                    nondep,
                    kind as u8,
                );
            }
            _ => unreachable!(),
        }
    }
    Ok(out)
}

/// `mkCtorLCtx`: the local context of the constructor: non-constructor fields eliminated (their
/// values substituted), subobject fields as assumptions, `autoParam` defaults on the types.
pub fn mk_ctor_l_ctx(
    m: &mut TermM<'_>,
    s: StructState,
) -> StructR<lean_types::lean::local_context::LocalContext> {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::elab::structure::StructFieldDefaultView;
    use lean_types::lean::local_context::{LocalDecl, LocalDeclApi, LocalDeclView};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    type ExprMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>;
    let field_infos = s.fields().clone();
    let mut fvar_map: ExprMap = ExprMap::empty();
    let lctx0 = m.inner().ctx().lctx().clone();
    let mut lctx = instantiate_lctx_mvars(m.inner_mut(), &lctx0)?;
    let replace = |fvar_map: &ExprMap, e: &Expr| -> Expr {
        let map = fvar_map.clone();
        let f = Closure::from_fn(1, move |args| {
            let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
            match map.get(&e) {
                Some(v) => lean_types::Option::some(v.clone()).into_obj(),
                None => lean_types::Option::<Expr>::none().into_obj(),
            }
        });
        lean_calls::lean::util::replace_expr::replace(&f.into_obj(), e)
    };
    for field in field_infos.iter() {
        let fvar_id = lean_calls::lean::expr::fvar_id_bang(field.fvar());
        if !struct_field_kind_is_in_ctor(field.kind()) {
            lctx = lean_calls::lean::local_context::erase(lctx, &fvar_id);
            let e = match field.proj_expr_q().get().cloned() {
                Some(e) => Some(e),
                None => lean_calls::lean::meta::basic::get_value_q(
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
            let f = Closure::from_fn(1, move |args| {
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
                        let g = Closure::from_fn(1, move |args| {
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
                            lean_calls::lean::util::replace_expr::replace(&g.into_obj(), r#type),
                            binfo,
                            kind,
                        )
                    }
                    _ => unreachable!(),
                };
                r.into_obj()
            });
            lctx = lean_calls::lean::local_context::modify_local_decl(
                lctx,
                fvar_id.clone(),
                f.into_obj(),
            );
            if let Some(d) = field.resolved_default_q().get() {
                if let StructFieldDefaultView::AutoParam { tactic } = d.view() {
                    let fty = lean_calls::lean::meta::basic::infer_type(
                        m.inner_mut(),
                        field.fvar().clone(),
                    )?;
                    let u = lean_calls::lean::meta::infer_type::get_level(m.inner_mut(), fty)?;
                    let tactic = tactic.clone();
                    let g = Closure::from_fn(1, move |args| {
                        let decl =
                            LocalDecl::from_obj(args.into_iter().next().expect("a declaration"));
                        let ty = lean_calls::lean::local_context::r_type(&decl);
                        let c = lean_calls::lean::expr::mk_const(
                            AUTO_PARAM.get().clone(),
                            lean_types::ListApi::from_vec(vec![u.clone()]),
                        );
                        let ty = lean_calls::lean::expr::mk_app2(c, ty, tactic.clone());
                        lean_calls::lean::local_context::local_decl_set_type(decl, ty).into_obj()
                    });
                    lctx = lean_calls::lean::local_context::modify_local_decl(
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
    let empty = lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.inner_mut().state().update(|s| s.with_cache(empty));
    let r = x(m);
    m.inner_mut().state().update(|s| s.with_cache(saved));
    r
}

/// `mkCtor view r params`: the constructor of the structure over its constructor fields, in
/// "field normal form", with the parameters' binder updates.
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
    let private = lean_calls::lean::private_name::is_private_name(ctor.decl_name());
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
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::declaration::{Constructor, ConstructorApi};
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, ElabHeaderResultApi};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctor = struct_view_ctor(view);
    let always = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |_, _| {
        Ok(lean_obj::Obj::boxed(1))
    });
    let p = lean_calls::lean::elab::inductive::elab_param_info_updates_at_elab_ctors(
        m,
        params.clone(),
        args(ctor.binders()),
        always.into_obj(),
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
            lean_calls::lean::message::of_syntax(cb),
        )
    })?;
    let lr = mk_ctor_l_ctx(m, s)?;
    let (lctx, s) = (lr.fst().clone(), lr.snd().clone());
    let ty = term::instantiate_mvars(
        m.inner_mut(),
        lean_calls::lean::expr::mk_app_n(r.ind_f_var().clone(), params),
    );
    let field_ctor_fvars: Vec<Expr> = s
        .fields()
        .iter()
        .filter(|f| struct_field_kind_is_in_ctor(f.kind()))
        .map(|f| f.fvar().clone())
        .collect();
    let ty = lean_calls::lean::local_context::mk_forall(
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
                    lean_calls::lean::message::indent_expr(t2),
                )
            })?;
            let r = field_normalize_expr(m, ty, true, s2)?;
            let ty = r.fst().clone();
            let t2 = ty.clone();
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("constructor type after reductions:"),
                    lean_calls::lean::message::indent_expr(t2),
                )
            })?;
            let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
                m.inner_mut(),
                &params,
                ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit as u8,
            )?;
            let ty = term::instantiate_mvars(m.inner_mut(), ty);
            let ty = lean_calls::lean::expr::infer_implicit(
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
            let ty = lean_calls::lean::expr::update_forall_binder_infos(
                ty,
                &lean_types::ListApi::from_vec(infos),
            );
            let t2 = ty.clone();
            trace(m, ELAB_STRUCTURE.get(), move || {
                cat(
                    text("full constructor type:"),
                    lean_calls::lean::message::indent_expr(t2),
                )
            })?;
            Ok(ty)
        })
    })?;
    Ok(Prod::new(Constructor::mk(decl_name, ty), s))
}

/// `mkFlatCtorExpr levelParams params ctor replaceIndFVars`: the flat constructor, taking every
/// non-parent field directly (parent fields zeta-reduced, `autoParam` defaults kept).
pub fn mk_flat_ctor_expr(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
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
        .map(|n| lean_calls::lean::level::mk_level_param(n.clone()))
        .collect();
    let mut val = lean_calls::lean::expr::mk_app_n(
        lean_calls::lean::expr::mk_const(
            ctor.to_constant_val().name().clone(),
            lean_types::ListApi::from_vec(levels),
        ),
        &params,
    );
    let field_infos = s.fields().clone();
    for fi in field_infos.iter() {
        if struct_field_kind_is_in_ctor(fi.kind()) {
            val = lean_calls::lean::expr::mk_app(val, fi.fvar().clone());
        }
    }
    let parent_fvars: LArray<lean_types::lean::expr::FVarId> = LArray::from_vec(
        field_infos
            .iter()
            .filter(|f| struct_field_kind_is_parent(f.kind()))
            .map(|f| lean_calls::lean::expr::fvar_id_bang(f.fvar()))
            .collect(),
    );
    let v = term::instantiate_mvars(m.inner_mut(), val);
    val = lean_calls::lean::meta::transform::zeta_delta_f_vars(
        m.inner_mut(),
        v,
        parent_fvars.clone(),
    )?;
    let fields2: Vec<StructFieldInfo> = field_infos
        .iter()
        .filter(|f| !struct_field_kind_is_parent(f.kind()))
        .cloned()
        .collect();
    for fi in fields2.iter().rev() {
        let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(
            m.inner_mut(),
            lean_calls::lean::expr::fvar_id_bang(fi.fvar()),
        )?;
        let dty = lean_calls::lean::local_context::r_type(&decl);
        let ty = match fi.resolved_default_q().get().map(|d| d.view()) {
            Some(StructFieldDefaultView::AutoParam { tactic }) => {
                lean_calls::lean::meta::app_builder::mk_app_m(
                    m.inner_mut(),
                    AUTO_PARAM.get().clone(),
                    LArray::from_vec(vec![dty, tactic.clone()]),
                )?
            }
            _ => dty,
        };
        let t = term::instantiate_mvars(m.inner_mut(), ty);
        let ty = lean_calls::lean::meta::transform::zeta_delta_f_vars(
            m.inner_mut(),
            t,
            parent_fvars.clone(),
        )?;
        let ty = replace(m, ty)?;
        let body =
            lean_calls::lean::expr::r_abstract(&val, &LArray::from_vec(vec![fi.fvar().clone()]));
        val = lean_calls::lean::expr::mk_lambda(
            lean_calls::init::prelude::erase_macro_scopes(
                &lean_calls::lean::local_context::user_name(&decl),
            ),
            lean_calls::lean::local_context::binder_info(&decl),
            ty,
            body,
        );
    }
    val = lean_calls::lean::meta::basic::mk_lambda_f_vars(
        m.inner_mut(),
        &params,
        val,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )?;
    let val = replace(m, val)?;
    field_normalize_expr(m, val, true, s)
}

/// `mkFlatCtor levelParams params structName replaceIndFVars`: the flat constructor added as an
/// abbreviation.
pub fn mk_flat_ctor(
    m: &mut TermM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    struct_name: Name,
    replace_ind_f_vars: lean_obj::Obj,
    s: StructState,
) -> StructR<lean_obj::Obj> {
    use lean_types::lean::declaration::{
        ConstantValApi, ConstructorValApi, Declaration, DeclarationApi, DefinitionVal,
        DefinitionValApi,
    };
    use slean_core::rt::CoreOps;
    let env = m.inner().inner().env();
    let ctor = lean_calls::lean::structure::get_structure_ctor(env, struct_name);
    let ctor_name = ctor.to_constant_val().name().clone();
    let private = lean_calls::lean::private_name::is_private_name(&ctor_name);
    term::without_exporting_when(m, private, move |m| {
        let r = mk_flat_ctor_expr(
            m,
            level_params.clone(),
            params.clone(),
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
                    lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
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
                    lean_calls::lean::message::indent_expr(v2),
                )
            })
        })?;
        let flat_ctor_name =
            lean_calls::lean::structure::mk_flat_ctor_of_struct_ctor_name(ctor_name.clone());
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), val.clone())?;
        let ty = term::instantiate_mvars(m.inner_mut(), ty);
        let r = Closure::from_obj(replace_ind_f_vars.clone())
            .call(m.inner_mut(), vec![ty.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        let val_type = lean_calls::lean::expr::infer_implicit(
            Expr::from_obj(r),
            &lean_obj::Nat::from_u64(params.len() as u64),
            true,
        );
        let env = m.inner().inner().env();
        let unsafe_ = lean_calls::lean::environment::has_unsafe(env.clone(), &val_type)
            || lean_calls::lean::environment::has_unsafe(env, &val);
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
        lean_calls::lean::add_decl::lean_add_decl(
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
        lctx = lean_calls::lean::local_context::local_context_set_binder_info(
            lctx,
            lean_calls::lean::expr::fvar_id_bang(p),
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        );
    }
    let parent_fvar_ids: LArray<lean_types::lean::expr::FVarId> = LArray::from_vec(
        field_infos
            .iter()
            .filter(|f| struct_field_kind_is_parent(f.kind()))
            .map(|f| lean_calls::lean::expr::fvar_id_bang(f.fvar()))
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
                let private = lean_calls::lean::private_name::is_private_name(fi.decl_name());
                let decl_name =
                    lean_calls::lean::structure::mk_default_fn_of_proj_fn(fi.decl_name().clone());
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
                let decl_name = lean_calls::lean::structure::mk_inherited_default_fn_of_proj_fn(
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
    use lean_types::lean::declaration::{
        Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
    };
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_core::rt::CoreOps;
    let value = term::instantiate_mvars(m.inner_mut(), value);
    if lean_calls::lean::expr::has_m_var(&value)
        || lean_calls::lean::util::sorry::expr_has_synthetic_sorry(&value)
    {
        return Ok(());
    }
    let value = lean_calls::lean::meta::app_builder::mk_id(m.inner_mut(), value)?;
    let mut value = lean_calls::lean::meta::transform::zeta_delta_f_vars(
        m.inner_mut(),
        value,
        parent_fvar_ids.clone(),
    )?;
    for fi in fields.iter().rev() {
        let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(
            m.inner_mut(),
            lean_calls::lean::expr::fvar_id_bang(fi.fvar()),
        )?;
        let ty = lean_calls::lean::meta::transform::zeta_delta_f_vars(
            m.inner_mut(),
            lean_calls::lean::local_context::r_type(&decl),
            parent_fvar_ids.clone(),
        )?;
        let val2 =
            lean_calls::lean::expr::r_abstract(&value, &LArray::from_vec(vec![fi.fvar().clone()]));
        if lean_calls::lean::expr::has_loose_b_var(&val2, &lean_obj::Nat::from_u64(0)) {
            value = lean_calls::lean::expr::mk_lambda(
                lean_calls::lean::local_context::user_name(&decl),
                lean_types::lean::expr::BinderInfo::Default as u8,
                ty,
                val2,
            );
        }
    }
    let value = lean_calls::lean::meta::basic::mk_lambda_f_vars(
        m.inner_mut(),
        params,
        value,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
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
            lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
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
                lean_calls::lean::message::indent_expr(v2),
            )
        })
    })?;
    if lean_calls::lean::expr::expr_has_f_var(&value) {
        let v2 = value.clone();
        term::with_meta_ctx(m, &empty, move |m| {
            let msg = cat(
                text("Internal error: Default value contains fvars"),
                lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(v2)),
            );
            lean_calls::lean::elab::r#match::log_error_at_report_matcher_result_errors(m, msg)?;
            Ok(())
        })?;
    }
    let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), value.clone())?;
    let env = m.inner().inner().env();
    let unsafe_ = lean_calls::lean::environment::has_unsafe(env.clone(), &ty)
        || lean_calls::lean::environment::has_unsafe(env, &value);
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
    lean_calls::lean::add_decl::lean_add_decl(
        m.inner_mut().inner_mut(),
        Declaration::defn_decl(dval),
        false,
    )?;
    Ok(())
}

/// `mkCoercionToCopiedParent levelParams params view source parent parentType parentVal`: the
/// projection to a parent that is not a subobject (a theorem or opaque for propositions).
#[allow(clippy::too_many_arguments)]
pub fn mk_coercion_to_copied_parent(
    m: &mut MetaM<'_>,
    level_params: lean_types::List<Name>,
    params: LArray<Expr>,
    view: lean_types::lean::elab::structure::StructView,
    source: Expr,
    parent: lean_types::lean::elab::structure::StructParentInfo,
    parent_type: Expr,
    parent_val: Expr,
) -> R<lean_types::lean::structure::StructureParentInfo> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
        OpaqueVal, OpaqueValApi, TheoremVal, TheoremValApi,
    };
    use lean_types::lean::elab::mutual_inductive::InductiveViewApi;
    use lean_types::lean::elab::structure::{StructParentInfoApi, StructViewApi};
    use lean_types::lean::structure::{StructureParentInfo, StructureParentInfoApi};
    use slean_core::rt::CoreOps;
    let iv = view.to_inductive_view().clone();
    let is_prop = lean_calls::lean::meta::infer_type::is_prop(m, parent_type.clone())?;
    let env = m.inner().env();
    let class_parent =
        iv.is_class() && lean_calls::lean::class::is_class(env, parent.struct_name());
    let inner = lean_calls::lean::meta::basic::mk_forall_f_vars(
        m,
        &LArray::from_vec(vec![source.clone()]),
        parent_type.clone(),
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )?;
    let outer = lean_calls::lean::meta::basic::mk_forall_f_vars(
        m,
        &params,
        inner,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )?;
    let mut decl_type = term::instantiate_mvars(m, outer);
    if class_parent {
        decl_type = set_source_inst_implicit(decl_type);
    }
    let decl_type = lean_calls::lean::expr::infer_implicit(
        decl_type,
        &lean_obj::Nat::from_u64(params.len() as u64),
        true,
    );
    let inner = lean_calls::lean::meta::basic::mk_lambda_f_vars(
        m,
        &LArray::from_vec(vec![source]),
        parent_val,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )?;
    let outer = lean_calls::lean::meta::basic::mk_lambda_f_vars(
        m,
        &params,
        inner,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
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
        lean_calls::lean::add_decl::lean_add_decl(m.inner_mut(), decl, false)?;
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
        lean_calls::lean::add_decl::add_and_compile(
            m.inner_mut(),
            Declaration::defn_decl(dval),
            true,
            false,
        )?;
    }
    if !class_parent && !lean_calls::lean::meta::infer_type::is_prop(m, parent_type)? {
        let dn = decl_name.clone();
        term::meta_modify_env(m, move |env| {
            lean_calls::lean::reducibility_attrs::set_reducibility_status_core(
                env,
                dn,
                lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible as u8,
                0,
                Name::anonymous(),
            )
        });
    }
    lean_calls::lean::elab::structure::add_declaration_ranges_from_syntax_at_mk_coercion_to_copied_parent(
        m,
        decl_name.clone(),
        iv.r#ref(),
        parent.r#ref(),
    )?;
    let (dn, np, sn, ic) = (
        decl_name.clone(),
        params.len(),
        parent.struct_name().clone(),
        iv.is_class(),
    );
    term::meta_modify_env(m, move |env| {
        let from_class = ic && lean_calls::lean::class::is_class(env.clone(), &sn);
        lean_calls::lean::proj_fns::add_aux_parent_projection_info(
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
        .map(|n| lean_calls::lean::level::mk_level_param(n.clone()))
        .collect();
    let us: lean_types::List<lean_types::lean::level::Level> = lean_types::ListApi::from_vec(us);
    let struct_type = lean_calls::lean::expr::mk_app_n(
        lean_calls::lean::expr::mk_const(view.to_inductive_view().decl_name().clone(), us.clone()),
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
            use lean_containers::hash_map::HashMapExt;
            type ExprMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>;
            let replace = |map: &ExprMap, e: &Expr| -> Expr {
                let map = map.clone();
                let f = Closure::from_fn(1, move |args| {
                    let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
                    match map.get(&e) {
                        Some(v) => lean_types::Option::some(v.clone()).into_obj(),
                        None => lean_types::Option::<Expr>::none().into_obj(),
                    }
                });
                lean_calls::lean::util::replace_expr::replace(&f.into_obj(), e)
            };
            let mut fvar_to_const = ExprMap::empty();
            for field in s2.fields().iter() {
                if struct_field_kind_is_in_ctor(field.kind()) {
                    let proj = lean_calls::lean::expr::mk_app(
                        lean_calls::lean::expr::mk_app_n(
                            lean_calls::lean::expr::mk_const(field.decl_name().clone(), us.clone()),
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
                    None => lean_calls::lean::meta::basic::get_value_q(
                        m.inner_mut(),
                        lean_calls::lean::expr::fvar_id_bang(field.fvar()),
                        false,
                    )?
                    .get()
                    .cloned(),
                };
                let Some(val) = val else {
                    let msg = slean_core::m!(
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
                    use lean_containers::tree_map::TreeMapExt;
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
                        lean_calls::lean::elab::r#match::panic_at_to_pattern(m.inner_mut(), msg)?;
                        continue;
                    };
                    let info = field_at(&s2, &idx);
                    parent_infos.push(StructureParentInfo::mk(
                        parent.struct_name().clone(),
                        true,
                        info.decl_name().clone(),
                    ));
                } else {
                    let ty = lean_calls::lean::meta::basic::infer_type(
                        m.inner_mut(),
                        parent.fvar().clone(),
                    )?;
                    let ty = term::instantiate_mvars(m.inner_mut(), ty);
                    let parent_type = replace(&fvar_to_const, &ty);
                    let parent_type = field_normalize_expr(m, parent_type, false, s2.clone())?
                        .fst()
                        .clone();
                    let parent_value = match fvar_to_const.get(parent.fvar()).cloned() {
                        Some(v) => v,
                        None => {
                            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                                &LString::new("Std.Data.DHashMap.Internal.AssocList.Basic"),
                                &LString::new("Std.DHashMap.Internal.AssocList.get!"),
                                lean_obj::Nat::from_u64(163),
                                lean_obj::Nat::from_u64(11),
                                &LString::new("key is not present in hash table"),
                            );
                            panic_with(msg, {
                                use lean_types::init::prelude::InhabitedApi;
                                lean_calls::lean::expr::INST_INHABITED_EXPR
                                    .get()
                                    .default()
                                    .clone()
                            })
                        }
                    };
                    let info = mk_coercion_to_copied_parent(
                        m.inner_mut(),
                        level_params.clone(),
                        params.clone(),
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
    let cinfo = lean_calls::lean::meta::basic::get_const_info_at_mk_const_with_fresh_mvar_levels(
        m.inner_mut(),
        default_fn,
    )?;
    let us = lean_calls::lean::meta::basic::mk_fresh_level_m_vars_for(m.inner_mut(), &cinfo)?;
    let n_params = lean_calls::lean::declaration::level_params(&cinfo)
        .iter()
        .count();
    if us.iter().count() != n_params {
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Meta.Structure"),
            &LString::new("Lean.Meta.instantiateStructDefaultValueFn?"),
            lean_obj::Nat::from_u64(202),
            lean_obj::Nat::from_u64(2),
            &LString::new("assertion violation: us.length == cinfo.levelParams.length\n  "),
        );
        lean_calls::lean::elab::r#match::panic_at_to_pattern(m.inner_mut(), msg)?;
        return Ok(None);
    }
    let mut val = lean_calls::lean::core_m::instantiate_value_level_params(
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
        let pty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), param.clone())?;
        if !lean_calls::lean::meta::basic::is_expr_def_eq(m.inner_mut(), pty, t)? {
            return Ok(None);
        }
        val = lean_calls::lean::expr::instantiate1(&b, param);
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
                let vty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), v.clone())?;
                if !lean_calls::lean::meta::basic::is_expr_def_eq(m.inner_mut(), vty, d)? {
                    return Ok(None);
                }
                val = lean_calls::lean::expr::instantiate1(&b, &v);
            }
            _ => {
                if lean_calls::lean::expr::is_app_of_arity(
                    &val,
                    ID_NAME.get(),
                    lean_obj::Nat::from_u64(2),
                ) {
                    let args = lean_calls::lean::expr::get_app_args(val.clone());
                    return Ok(args.get(1).cloned());
                }
                return Ok(Some(val));
            }
        }
    }
}

/// `getFieldDefaultValue? structName params fieldName`: the default value of the field set at
/// `structName`, instantiated with the field fvars (a warning when it cannot be).
pub fn get_field_default_value_q(
    m: &mut TermM<'_>,
    struct_name: Name,
    params: LArray<Expr>,
    field_name: Name,
    s: StructState,
) -> StructR<lean_types::Option<Expr>> {
    use lean_containers::tree_map::TreeMapExt;
    use slean_core::rt::CoreOps;
    let env = m.inner().inner().env();
    let Some(def_fn) = lean_calls::lean::structure::get_default_fn_for_field_q(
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
            let msg = slean_core::m!(
                "Default value for field `",
                field_name,
                "` of structure `",
                lean_calls::lean::message::of_const_name(struct_name, false),
                "` could not be instantiated; ignoring"
            );
            lean_calls::lean::elab::structure::log_warning_at_check_resolution_order(m, msg)?;
            Ok(Prod::new(lean_types::Option::none(), s))
        }
    }
}

/// `getFieldDefault? structName params fieldName`: the field's default value at `structName`, else
/// its `autoParam` tactic.
pub fn get_field_default_q(
    m: &mut TermM<'_>,
    struct_name: Name,
    params: LArray<Expr>,
    field_name: Name,
    s: StructState,
) -> StructR<lean_types::Option<lean_types::lean::elab::structure::StructFieldDefault>> {
    use lean_types::lean::elab::structure::{StructFieldDefault, StructFieldDefaultApi};
    use slean_core::rt::CoreOps;
    let r = get_field_default_value_q(m, struct_name.clone(), params, field_name.clone(), s)?;
    let (val, s) = (r.fst().clone(), r.snd().clone());
    if let Some(val) = val.get().cloned() {
        let (fn2, sn2, v2) = (field_name.clone(), struct_name.clone(), val.clone());
        trace(m, ELAB_STRUCTURE.get(), move || {
            slean_core::m!(
                "found default value for '",
                fn2,
                "' from '",
                lean_calls::lean::message::of_const_name(sn2, false),
                "'",
                lean_calls::lean::message::indent_expr(v2)
            )
        })?;
        return Ok(Prod::new(
            lean_types::Option::some(StructFieldDefault::opt_param(val)),
            s,
        ));
    }
    let env = m.inner().inner().env();
    if let Some(f) = lean_calls::lean::structure::get_auto_param_fn_for_field_q(
        env,
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned()
    {
        let (fn2, sn2) = (field_name.clone(), struct_name.clone());
        trace(m, ELAB_STRUCTURE.get(), move || {
            slean_core::m!(
                "found autoparam for '",
                fn2,
                "' from '",
                lean_calls::lean::message::of_const_name(sn2, false),
                "'"
            )
        })?;
        let tactic = lean_calls::lean::expr::mk_const(f, lean_types::ListApi::from_vec(Vec::new()));
        return Ok(Prod::new(
            lean_types::Option::some(StructFieldDefault::auto_param(tactic)),
            s,
        ));
    }
    Ok(Prod::new(lean_types::Option::none(), s))
}

/// `toModifiers fieldInfo`: the modifiers of an inherited field (protection and visibility).
pub fn to_modifiers(
    m: &mut lean_types::monad::CoreM<'_>,
    field_info: lean_types::lean::structure::StructureFieldInfo,
) -> R<lean_types::lean::elab::decl_modifiers::Modifiers> {
    use lean_types::lean::elab::decl_modifiers::{
        ComputeKind, Modifiers, ModifiersApi, RecKind, Visibility,
    };
    use lean_types::lean::structure::StructureFieldInfoApi;
    use slean_core::rt::CoreOps;
    let proj_fn = field_info.proj_fn().clone();
    let is_protected = lean_calls::lean::modifiers::is_protected(m.env(), proj_fn.clone());
    let visibility = if lean_calls::lean::private_name::is_private_name(&proj_fn) {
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
