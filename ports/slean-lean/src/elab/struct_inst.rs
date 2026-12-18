//! Port of Lean v4.37.0's `src/Lean/Elab/StructInst.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): structure instance notation `{ x := e, .. }` on the safe API, in `StructInstM`
//! (`ReaderT StructInstContext (StateRefT StructInstState TermElabM)`). Ported so far: the state
//! save/restore, initialization, and the field bookkeeping; the field loop, default values and
//! parent instances stay compiled for now.

use crate::elab::options::name_of;
use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::struct_inst::{
    SavedState, SavedStateApi, StructInstContextApi as _, StructInstStateApi as _,
    StructInstViewApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::StructInstM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

static ELAB_STRUCT_INST: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "structInst"]));

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

/// `withRef ref x` in `StructInstM`.
fn with_ref<R>(
    m: &mut StructInstM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut StructInstM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(
        |term| term.map_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx))),
        |m| f(m),
    )
}

fn run(m: &mut StructInstM<'_>, x: &Obj) -> Result<Obj> {
    Closure::cast_ref(x)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `saveState`: the term state and the structure instance state.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn save_state(m: &mut StructInstM<'_>) -> Result<SavedState> {
    let term_state = crate::elab::term::term_elab_m::save_state(m.inner_mut())?;
    let state = m.with_state(|s| s.clone());
    Ok(SavedState::mk(term_state, state))
}

/// `SavedState.restore s`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.SavedState.restore", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn saved_state_restore(m: &mut StructInstM<'_>, s: SavedState) -> Result<()> {
    crate::elab::term::term_elab_m::saved_state_restore(
        m.inner_mut(),
        s.term_state().clone(),
        false,
    )?;
    m.state().set(s.state().clone());
    Ok(())
}

/// `initializeState`: the names of the structure and its parents.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.initializeState",
    boxed
)]
pub fn initialize_state(m: &mut StructInstM<'_>) -> Result<()> {
    let struct_name = m.ctx().struct_name().clone();
    let order = get_structure_resolution_order(m, struct_name)?;
    let set = crate::data::data::name_map::basic::name_set_of_array(&order);
    let s = m.with_state(|s| s.clone()).with_struct_name_set(set);
    m.state().set(s);
    Ok(())
}

/// `withViewRef x`: `x` at the structure instance's syntax.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.withViewRef", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_view_ref(m: &mut StructInstM<'_>, x: Obj) -> Result<Obj> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, |m| run(m, &x))
}

/// `isFieldNotSolved? fieldName`: the metavariable of a visited field not solved yet.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.isFieldNotSolved?",
    boxed
)]
pub fn is_field_not_solved_q(
    m: &mut StructInstM<'_>,
    field_name: &Name,
) -> Result<LOption<MVarId>> {
    let field_map = m.with_state(|s| s.field_map().clone());
    let Some(val) =
        crate::data::data::name_map::basic::name_map_find_q_as::<Expr>(&field_map, field_name)
            .get()
            .cloned()
    else {
        return Ok(LOption::none());
    };
    let val = crate::elab::term::term_elab_m::instantiate_mvars_spec(m.inner_mut(), val)?;
    match val.view() {
        ExprView::Mvar { mvar_id } => Ok(LOption::some(mvar_id.clone())),
        _ => Ok(LOption::none()),
    }
}

/// `addStructFieldAux fieldName e`: `e` as the next field.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.addStructFieldAux",
    boxed
)]
pub fn add_struct_field_aux(m: &mut StructInstM<'_>, field_name: Name, e: Expr) -> Result<()> {
    let (n2, e2) = (field_name.clone(), e.clone());
    crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("field "),
                    crate::data::vocab::message::message_of_name(n2),
                ),
                text(" := "),
            ),
            crate::data::vocab::message::nest_d(crate::data::vocab::message_format::of_expr_port(
                e2,
            )),
        )
    })?;
    let s = m.with_state(|s| s.clone());
    let ty = crate::data::vocab::expr::binding_body_bang(s.r#type());
    let fields = s.fields().clone().push(e.clone());
    let field_map = crate::data::data::name_map::basic::name_map_insert_as(
        s.field_map().clone(),
        field_name,
        e,
    );
    let s = s
        .with_type(ty)
        .with_fields(fields)
        .with_field_map(field_map.into_obj());
    m.state().set(s);
    Ok(())
}

/// `addStructFieldMVar fieldName ty kind`: a fresh metavariable of the normalized type as the next
/// field.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.addStructFieldMVar", boxed, repr(x2 = u8))]
pub fn add_struct_field_mvar(
    m: &mut StructInstM<'_>,
    field_name: Name,
    ty: Expr,
    kind: lean_types::lean::metavar_context::MetavarKind,
) -> Result<Expr> {
    let ty = normalize_expr(m, ty, true)?;
    let e = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut().inner_mut(),
        LOption::some(ty),
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        Name::anonymous(),
    )?;
    add_struct_field_aux(m, field_name, e.clone())?;
    Ok(e)
}

/// `normalizeExpr e zetaDeltaImpl`: implementation-detail `let`s unfolded in propositions, field
/// projections reduced and structure eta applied.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.normalizeExpr",
    boxed
)]
pub fn normalize_expr(m: &mut StructInstM<'_>, e: Expr, zeta_delta_impl: bool) -> Result<Expr> {
    let names = m.with_state(|s| s.struct_name_set().clone());
    normalize_expr_in(m.inner_mut().inner_mut(), &names, e, zeta_delta_impl)
}

/// `getFieldDefaultValueUsingInhabited fieldType`: with `useInhabited`, `default` at the field's
/// type.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getFieldDefaultValueUsingInhabited", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_field_default_value_using_inhabited(
    m: &mut StructInstM<'_>,
    field_type: Expr,
) -> Result<
    LOption<lean_types::Prod<lean_types::lean_std::data::tree_set::basic::TreeSet<Name>, Expr>>,
> {
    if !m.ctx().use_inhabited() {
        return Ok(LOption::none());
    }
    match crate::meta::app_builder::exports::mk_default(m.inner_mut().inner_mut(), field_type) {
        Ok(val) => {
            let empty =
                crate::data::data::name_map::basic::name_set_of_array(&lean_obj::LArray::new());
            Ok(LOption::some(lean_types::Prod::new(empty, val)))
        }
        Err(e)
            if crate::env::exception::is_interrupt(&e)
                || crate::env::core_m::is_runtime(e.clone()) =>
        {
            Err(e)
        }
        Err(_) => Ok(LOption::none()),
    }
}

/// `registerFieldMVarError e ref fieldName`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.registerFieldMVarError", boxed, red_arg(x0 borrowed, x1, x2, x6 borrowed, void), red_arg_boxed)]
pub fn register_field_mvar_error(
    m: &mut StructInstM<'_>,
    e: &Expr,
    r: Syntax,
    field_name: Name,
) -> Result<()> {
    let msg = MessageData::compose(
        MessageData::compose(
            text("Cannot synthesize placeholder for field `"),
            crate::data::vocab::message::message_of_name(field_name),
        ),
        text("`"),
    );
    crate::elab::term::term_elab_m::register_custom_error_if_mvar(m.inner_mut(), e, r, msg)?;
    Ok(())
}

/// `elabStructField fieldName stx fieldType`: the field's value elaborated against its normalized
/// type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.elabStructField",
    boxed
)]
pub fn elab_struct_field(
    m: &mut StructInstM<'_>,
    field_name: Name,
    stx: lean_types::init::prelude::TSyntax,
    field_type: Expr,
) -> Result<Expr> {
    let stx = stx.raw().clone();
    let field_type = normalize_expr(m, field_type, true)?;
    let ft = field_type.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            Ok(MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text("elaborating field `"),
                        crate::data::vocab::message::message_of_name(field_name),
                    ),
                    text("` : "),
                ),
                crate::data::vocab::message_format::of_expr_port(ft),
            ))
        },
        move |m| {
            crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m.inner_mut(),
                stx,
                LOption::some(field_type),
                true,
                true,
                LOption::none(),
            )
        },
        true,
        "",
    )
}

/// `finalize`: the constructor application with the elaborated fields, instance arguments and
/// default values synthesized, compacted, and the lifted `let`s bound (or zeta-reduced in
/// patterns).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.finalize",
    boxed
)]
pub fn finalize(m: &mut StructInstM<'_>) -> Result<Expr> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, |m| {
        crate::core::rt::trace::with_trace_node(
            m,
            ELAB_STRUCT_INST.get(),
            crate::core::rt::trace::default_trace_result,
            |_, res: &Result<Expr>| {
                Ok(match res {
                    Ok(e) => MessageData::compose(
                        text("finalized: "),
                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                    ),
                    Err(ex) => MessageData::compose(
                        text("finalization failure: "),
                        crate::env::exception::to_message_data(ex.clone()),
                    ),
                })
            },
            finalize_body,
            true,
            "",
        )
    })
}

fn finalize_body(m: &mut StructInstM<'_>) -> Result<Expr> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let trace_val = |m: &mut StructInstM<'_>, header: &'static str, val: &Expr| {
        let v = val.clone();
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            MessageData::compose(
                text(header),
                crate::data::vocab::message_format::indent_expr_port(v),
            )
        })
    };
    let fields = m.with_state(|s| s.fields().clone());
    let val = crate::data::vocab::expr2::beta(m.ctx().val().clone(), fields);
    trace_val(m, "constructor", &val)?;
    let inst_mvars = m.with_state(|s| s.inst_m_vars().clone());
    crate::elab::app::synthesize_app_inst_mvars(m.inner_mut(), &inst_mvars, val.clone())?;
    trace_val(m, "constructor after synthesizing instMVars", &val)?;
    synth_opt_param_fields(m)?;
    trace_val(m, "constructor after synthesizing defaults", &val)?;
    let val = eta_struct_reduce_prime(m, val)?;
    let lifted = m.with_state(|s| s.lifted_f_vars().clone());
    if m.inner().ctx().in_pattern() {
        let val = crate::elab::term::term_elab_m::instantiate_mvars_spec(m.inner_mut(), val)?;
        let fvar_ids: Vec<lean_types::lean::expr::FVarId> = lifted
            .iter()
            .map(|x| match x.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => panic!("liftedFVars holds free variables"),
            })
            .collect();
        crate::meta::transform::exports::zeta_delta_fvars(
            m.inner_mut().inner_mut(),
            val,
            lean_obj::LArray::from_vec(fvar_ids),
        )
    } else {
        crate::meta::binding::exports::mk_let_fvars(
            m.inner_mut().inner_mut(),
            &lifted,
            val,
            true,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )
    }
}

/// `loop`: the structure's fields in order: a value inferred from a parent instance, a provided
/// field (`processField`), or an absent one (`processNoField`); then `finalize`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.loop",
    boxed
)]
pub fn r#loop(m: &mut StructInstM<'_>) -> Result<Expr> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, loop_body)
}

fn loop_closure() -> Obj {
    crate::elab::port_util::closure_monadic_fn::<lean_types::monad::StructInstFamily>(0, |m, _| {
        r#loop(m).map(Value::into_obj).map_err(|e| e.into_obj())
    })
    .into_obj()
}

fn loop_body(m: &mut StructInstM<'_>) -> Result<Expr> {
    let ty = m.with_state(|s| s.r#type().clone());
    let ExprView::ForallE {
        binder_name: field_name,
        binder_type: field_type,
        binder_info: binfo,
        ..
    } = ty.view()
    else {
        return finalize(m);
    };
    let (field_name, field_type) = (field_name.clone(), field_type.clone());
    let fields = m.with_state(|s| s.fields().clone());
    let n = lean_obj::Nat::from_u64(fields.len() as u64);
    let field_type = crate::meta::infer_type::exports::instantiate_beta_rev_range(
        field_type,
        &lean_obj::Nat::from_u64(0),
        &n,
        &fields,
    );
    let field_map = m.with_state(|s| s.field_map().clone());
    if let Some(field_value) =
        crate::data::data::name_map::basic::name_map_find_q_as::<Expr>(&field_map, &field_name)
            .get()
            .cloned()
    {
        let (n2, t2, v2) = (field_name.clone(), field_type.clone(), field_value.clone());
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            let parts = [
                text("processing inferred field `"),
                crate::data::vocab::message::message_of_name(n2),
                text("` : "),
                crate::data::vocab::message_format::of_expr_port(t2),
                text("\ninferred value:"),
                crate::data::vocab::message_inline::inline_expr_trailing(
                    v2,
                    lean_obj::Nat::from_u64(30),
                ),
            ];
            parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty")
        })?;
        let value_type = crate::meta::infer_type::exports::infer_type_imp(
            m.inner_mut().inner_mut(),
            field_value.clone(),
        )?;
        if !crate::meta::meta_basic::exports::is_expr_def_eq(
            m.inner_mut().inner_mut(),
            field_type.clone(),
            value_type.clone(),
        )? {
            let has_type = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                m.inner_mut().inner_mut(),
                value_type,
                field_type,
                LOption::none(),
                &lean_obj::LArray::new(),
            )?;
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text("field `"),
                        crate::data::vocab::message::message_of_name(field_name),
                    ),
                    text("` inferred from a parent class "),
                ),
                has_type,
            );
            return crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)
                .map(|_| unreachable!("throwError returns no value"));
        }
        add_struct_field_aux(m, field_name, field_value)?;
        return r#loop(m);
    }
    let field_views = m.ctx().field_views().clone();
    if let Some(field) = crate::data::data::name_map::basic::name_map_find_q_as::<
        lean_types::lean::elab::struct_inst::ExpandedField,
    >(&field_views, &field_name)
    .get()
    .cloned()
    {
        return process_field(m, loop_closure(), field, field_type).map(Expr::from_obj);
    }
    process_no_field(m, loop_closure(), field_name, binfo, field_type).map(Expr::from_obj)
}

static TERM_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static TERM_PROJ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "proj"]));

/// `main`: the state initialized, parent instance fields added (when enabled), then the field
/// loop.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.main",
    boxed
)]
pub fn main(m: &mut StructInstM<'_>) -> Result<Expr> {
    initialize_state(m)?;
    if m.ctx().use_parent_instance_fields() {
        add_parent_instance_fields(m)?;
    }
    r#loop(m)
}

/// `getParentStructType parentStructName`: the parent's type computed from the structure's (with
/// the last projection to it), else the parent applied to fresh metavariables.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getParentStructType",
    boxed
)]
pub fn get_parent_struct_type(
    m: &mut StructInstM<'_>,
    parent_struct_name: Name,
) -> Result<lean_types::Prod<Expr, LOption<Name>>> {
    if let Some(res) = get_parent_struct_type_q(m, parent_struct_name.clone())?
        .get()
        .cloned()
    {
        return Ok(res);
    }
    use lean_types::ProdApi;
    let meta = m.inner_mut().inner_mut();
    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
        meta,
        parent_struct_name,
    )?;
    let ty = crate::meta::infer_type::exports::infer_type_imp(meta, c.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        meta,
        ty,
        LOption::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let args = r.fst().clone();
    Ok(lean_types::Prod::new(
        crate::data::vocab::expr::mk_app_n(c, &args),
        LOption::none(),
    ))
}

/// `mkProjStx s fieldName`: `@s.fieldName` with `s`'s source information.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.mkProjStx")]
pub fn mk_proj_stx(s: Syntax, field_name: Name) -> Syntax {
    let proj = slean_init::core_data::init::prelude::mk_node(
        TERM_PROJ.get().clone(),
        lean_obj::LArray::from_vec(vec![
            s.clone(),
            slean_init::core_data::init::prelude::mk_atom_from(
                &s,
                lean_obj::LString::new("."),
                false,
            ),
            slean_init::core_data::init::meta::defs::mk_ident_from(&s, field_name, false)
                .raw()
                .clone(),
        ]),
    );
    slean_init::core_data::init::prelude::mk_node(
        TERM_EXPLICIT.get().clone(),
        lean_obj::LArray::from_vec(vec![
            slean_init::core_data::init::prelude::mk_atom_from(
                &s,
                lean_obj::LString::new("@"),
                false,
            ),
            proj.raw().clone(),
        ]),
    )
    .raw()
    .clone()
}

/// `getStructName expectedType? sourceView`: the structure of the expected type (postponing while
/// it is unknown), else that of the first explicit source.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getStructName",
    boxed
)]
pub fn get_struct_name(
    m: &mut lean_types::monad::TermM<'_>,
    expected_type_q: LOption<Expr>,
    source_view: &lean_types::lean::elab::struct_inst::SourcesView,
) -> Result<lean_types::Prod<Name, LOption<Expr>>> {
    use lean_types::lean::core_m::StateApi as _;
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let use_source = |m: &mut lean_types::monad::TermM<'_>| {
        get_struct_name_use_source(m, expected_type_q.clone(), source_view, Obj::boxed(0))
    };
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return use_source(m);
    };
    let expected_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), expected_type)?;
    let head = crate::data::vocab::expr::get_app_fn(&expected_type);
    let ExprView::Const {
        decl_name: const_name,
        ..
    } = head.view()
    else {
        return use_source(m);
    };
    let env = m.inner().inner().with_state(|s| s.env().clone());
    if !crate::env::structure::is_structure(env, const_name.clone()) {
        let msg = MessageData::compose(
            text("invalid {...} notation, structure type expected"),
            crate::data::vocab::message_format::indent_expr_port(expected_type),
        );
        return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    Ok(lean_types::Prod::new(
        const_name.clone(),
        LOption::some(expected_type),
    ))
}

/// `elabStructInstDefault`: `struct_inst_default%`, the structure built from default values and
/// `Inhabited` instances.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.structInstDefault",
    decl = "Lean.Elab.Term.StructInst.elabStructInstDefault",
    lean_src = "Lean/Elab/StructInst.lean:1409"
)]
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.elabStructInstDefault", boxed)]
pub fn elab_struct_inst_default(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::struct_inst::{
        SourcesView, SourcesViewApi, StructInstView, StructInstViewApi,
    };
    let sources_view = SourcesView::mk(lean_obj::LArray::new(), LOption::none(), true);
    let r = get_struct_name(m, expected_type_q, &sources_view)?;
    let (struct_name, struct_type_q) = (r.fst().clone(), r.snd().clone());
    let sn = struct_name.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, res: &Result<Expr>| {
            let head = MessageData::compose(
                MessageData::compose(
                    text("default value elaboration for `"),
                    crate::data::vocab::message_format::of_const_name_port(sn, false),
                ),
                text("`"),
            );
            Ok(match res {
                Ok(e) => MessageData::compose(
                    MessageData::compose(head, text(":")),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                    ),
                ),
                Err(ex) => MessageData::compose(
                    MessageData::compose(head, text(" failed: ")),
                    crate::env::exception::to_message_data(ex.clone()),
                ),
            })
        },
        move |m| {
            let s = StructInstView::mk(stx, lean_obj::LArray::new(), sources_view);
            crate::elab::synthetic_m_vars::with_synthesize(
                m,
                |m| elab_struct_inst_view(m, s, struct_name, struct_type_q),
                0,
            )
        },
        true,
        "",
    )
}

static STRUCT_INST_FIELD_DEF: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstFieldDef"]));
static STRUCT_INST_ARRAY_REF: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstArrayRef"]));

fn sarg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::from_u64(i))
}

fn kind_is(stx: &Syntax, k: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(
        &slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()),
        k,
    )
}

/// `mkSourcesWithSyntax sources`: the `s₁, ..., sₙ with` part of structure instance notation.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.mkSourcesWithSyntax",
    boxed
)]
pub fn mk_sources_with_syntax(sources: &lean_obj::LArray<Syntax>) -> Syntax {
    let r = sources.get(0).cloned().unwrap_or_else(Syntax::missing);
    let stx = slean_init::core_data::init::meta::defs::syntax_mk_sep(
        sources,
        slean_init::core_data::init::prelude::mk_atom_from(&r, lean_obj::LString::new(", "), false),
    );
    slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        stx,
        slean_init::core_data::init::prelude::mk_atom_from(
            &r,
            lean_obj::LString::new("with "),
            false,
        ),
    ]))
}

/// `getStructSources structStx`: the explicit sources (local variables, with their structures)
/// and the `..` of structure instance notation.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getStructSources",
    boxed
)]
pub fn get_struct_sources(
    m: &mut lean_types::monad::TermM<'_>,
    struct_stx: &Syntax,
) -> Result<lean_types::lean::elab::struct_inst::SourcesView> {
    use lean_types::lean::elab::struct_inst::{
        ExplicitSourceView, ExplicitSourceViewApi, SourcesView, SourcesViewApi,
    };
    crate::elab::term::term_elab_m::with_ref(m, struct_stx, |m| {
        let explicit_source = sarg(struct_stx, 1);
        let implicit_source = sarg(struct_stx, 3);
        let mut explicit = Vec::new();
        if !slean_init::core_data::init::meta::defs::syntax_is_none(&explicit_source) {
            for stx in slean_init::core_data::init::meta::defs::syntax_get_sep_args(&sarg(
                &explicit_source,
                0,
            ))
            .iter()
            {
                let src = crate::elab::term::term_elab_m::is_local_ident_q(m, stx.clone())?
                    .get()
                    .cloned()
                    .expect("getStructSources: explicit sources are local variables (expandNonAtomicExplicitSources)");
                crate::elab::term::term_elab_m::add_term_info_prime(
                    m,
                    stx.clone(),
                    src.clone(),
                    LOption::none(),
                    LOption::none(),
                    Name::anonymous(),
                    false,
                    false,
                )?;
                let src_type =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), src.clone())?;
                let src_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), src_type)?;
                crate::elab::term::term_elab_m::try_postpone_if_mvar(m, src_type.clone())?;
                let struct_name =
                    crate::meta::structure::exports::get_structure_name(m.inner_mut(), &src_type)?;
                explicit.push(ExplicitSourceView::mk(stx.clone(), src, struct_name));
            }
        }
        let implicit = if slean_init::core_data::init::meta::defs::syntax_is_none(&sarg(
            &implicit_source,
            0,
        )) {
            LOption::none()
        } else {
            LOption::some(implicit_source)
        };
        Ok(SourcesView::mk(
            lean_obj::LArray::from_vec(explicit),
            implicit,
            false,
        ))
    })
}

/// `isModifyOp? stx`: the single `[i] := v` array update of a structure instance, if that is all
/// it has (mixing it with fields, or two of them, is an error).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.isModifyOp?",
    boxed
)]
pub fn is_modify_op_q(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> Result<LOption<Syntax>> {
    let array_ref = STRUCT_INST_ARRAY_REF.get();
    let throw_at =
        |m: &mut lean_types::monad::TermM<'_>, r: &Syntax, msg: &str| -> Result<LOption<Syntax>> {
            crate::elab::log::term_throw_error_at::<lean_obj::Obj>(m, r, text(msg))?;
            unreachable!("throwErrorAt returns no value")
        };
    let mut s_q: Option<Syntax> = None;
    for arg in
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&sarg(&sarg(stx, 2), 0)).iter()
    {
        if !kind_is(&sarg(&sarg(arg, 1), 2), STRUCT_INST_FIELD_DEF.get()) {
            continue;
        }
        let lval = sarg(arg, 0);
        let is_array_ref = kind_is(&sarg(&lval, 0), array_ref);
        match &s_q {
            None => s_q = Some(arg.clone()),
            Some(s) => {
                let s_is_array_ref = kind_is(&sarg(&sarg(s, 0), 0), array_ref);
                if is_array_ref {
                    if s_is_array_ref {
                        return throw_at(
                            m,
                            arg,
                            "invalid {...} notation, can have at most one `[..]` at a given level",
                        );
                    }
                    return throw_at(
                        m,
                        arg,
                        "invalid {...} notation, can't mix field and `[..]` at a given level",
                    );
                } else if s_is_array_ref {
                    return throw_at(
                        m,
                        arg,
                        "invalid {...} notation, can't mix field and `[..]` at a given level",
                    );
                }
            }
        }
    }
    match s_q {
        Some(s) if kind_is(&sarg(&sarg(&s, 0), 0), array_ref) => Ok(LOption::some(s)),
        _ => Ok(LOption::none()),
    }
}

/// `mkCtorHeader ctorVal structureType?`: the flat constructor at fresh universe levels applied to
/// fresh parameter metavariables (instance parameters synthesized), unified with the expected
/// structure type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.mkCtorHeader",
    boxed
)]
pub fn mk_ctor_header(
    m: &mut lean_types::monad::TermM<'_>,
    ctor_val: lean_types::lean::declaration::ConstructorVal,
    structure_type_q: LOption<Expr>,
) -> Result<lean_types::lean::elab::struct_inst::CtorHeaderResult> {
    use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
    use lean_types::lean::elab::struct_inst::{CtorHeaderResult, CtorHeaderResultApi};
    use lean_types::lean::expr::BinderInfo;
    use lean_types::lean::metavar_context::MetavarKind;
    let cval = ctor_val.to_constant_val();
    let flat_ctor_name =
        crate::env::structure::mk_flat_ctor_of_struct_ctor_name(cval.name().clone());
    let cinfo = crate::elab::log::term_get_const_info(m, &flat_ctor_name)?;
    let n_levels = cval.level_params().iter().count();
    let us = crate::meta::meta_basic::exports::mk_fresh_level_mvars(
        m.inner_mut(),
        lean_obj::Nat::from_u64(n_levels as u64),
    )?;
    let mut ty = crate::env::core_m_ops::instantiate_type_level_params(
        m.inner_mut().inner_mut(),
        crate::data::vocab::declaration::to_constant_val(&cinfo),
        us.clone(),
    )?;
    let mut params: Vec<Expr> = Vec::new();
    let mut inst_mvars: Vec<MVarId> = Vec::new();
    let num_params = ctor_val
        .num_params()
        .to_u64()
        .expect("parameter count fits") as usize;
    for _ in 0..num_params {
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            binder_info: bi,
            ..
        } = ty.view()
        else {
            return crate::elab::term::term_elab_m::throw_error_spec(
                m,
                text("unexpected constructor type"),
            )
            .map(|_| unreachable!("throwError returns no value"));
        };
        let (d, b) = (d.clone(), b.clone());
        let ps = lean_obj::LArray::from_vec(params.clone());
        let d = crate::meta::infer_type::exports::instantiate_beta_rev_range(
            d,
            &lean_obj::Nat::from_u64(0),
            &lean_obj::Nat::from_u64(params.len() as u64),
            &ps,
        );
        let param = if bi == BinderInfo::InstImplicit {
            let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                m.inner_mut(),
                LOption::some(d),
                MetavarKind::Synthetic,
                Name::anonymous(),
            )?;
            if let ExprView::Mvar { mvar_id } = mvar.view() {
                inst_mvars.push(mvar_id.clone());
            }
            mvar
        } else {
            crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                m.inner_mut(),
                LOption::some(d),
                MetavarKind::Natural,
                Name::anonymous(),
            )?
        };
        params.push(param);
        ty = b;
    }
    let ps = lean_obj::LArray::from_vec(params);
    let ty = crate::meta::infer_type::exports::instantiate_beta_rev_range(
        ty,
        &lean_obj::Nat::from_u64(0),
        &lean_obj::Nat::from_u64(ps.len() as u64),
        &ps,
    );
    let struct_type = crate::data::vocab::expr::mk_app_n(
        Expr::r#const(ctor_val.induct().clone(), us.clone()),
        &ps,
    );
    if let Some(structure_type) = structure_type_q.get().cloned() {
        crate::meta::meta_basic::exports::is_expr_def_eq(
            m.inner_mut(),
            structure_type,
            struct_type.clone(),
        )?;
    }
    let val = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &cinfo,
        us.clone(),
        false,
    )?;
    let val = crate::data::vocab::expr2::beta(val, ps.clone());
    crate::elab::app::synthesize_app_inst_mvars(
        m,
        &lean_obj::LArray::from_vec(inst_mvars),
        val.clone(),
    )?;
    Ok(CtorHeaderResult::mk(val, ty, struct_type, us, ps))
}

/// `addSourceFields structName sources fields`: each missing field taken from the first source
/// providing it, and the sources added to the nested fields.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.addSourceFields",
    boxed
)]
pub fn add_source_fields(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    sources: &lean_obj::LArray<lean_types::lean::elab::struct_inst::ExplicitSourceView>,
    fields: Obj,
) -> Result<Obj> {
    use crate::data::data::name_map::basic::{
        name_map_find_q_as as find_q, name_map_insert_as as name_map_insert,
    };
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::struct_inst::{
        ExpandedField, ExpandedFieldApi, ExpandedFieldVal, ExpandedFieldValApi,
        ExpandedFieldValView, ExplicitSourceViewApi,
    };
    let env = m.inner().with_state(|s| s.env().clone());
    let field_names =
        crate::env::structure::get_structure_fields_flattened(env.clone(), struct_name, false);
    let contains = |names: &lean_obj::LArray<Name>, n: &Name| {
        names
            .iter()
            .any(|x| lean_types::externs::init::prelude::name_beq(x, n))
    };
    let mut fields = fields;
    for source in sources.iter() {
        let source_field_names = crate::env::structure::get_structure_fields_flattened(
            env.clone(),
            source.struct_name().clone(),
            false,
        );
        for field_name in source_field_names.iter() {
            if !contains(&field_names, field_name) {
                continue;
            }
            match find_q::<ExpandedField>(&fields, field_name).get().cloned() {
                None => {
                    let val = ExpandedFieldVal::source(source.fvar().clone());
                    let f = ExpandedField::mk(
                        slean_init::core_data::init::meta::defs::syntax_mk_synthetic(
                            source.stx().clone(),
                        ),
                        field_name.clone(),
                        val,
                    );
                    fields = name_map_insert(fields, field_name.clone(), f).into_obj();
                }
                Some(field) => {
                    if let ExpandedFieldValView::Nested {
                        field_views,
                        sources: sources2,
                        extra_refs,
                    } = field.val().view()
                    {
                        let val = ExpandedFieldVal::nested(
                            field_views.clone(),
                            sources2.clone().push(source.clone()),
                            extra_refs.clone(),
                        );
                        let f = field.clone().with_val(val);
                        fields = name_map_insert(fields, field_name.clone(), f).into_obj();
                    }
                }
            }
        }
    }
    Ok(fields)
}

/// `expandFields structName fieldViews recover allOptional`: the normalized field views grouped by
/// field (nested fields merged, parent fields spread to their own fields), whether errors were
/// logged (see `normalizeField` for `allOptional`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.expandFields",
    boxed
)]
pub fn expand_fields(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_views: &lean_obj::LArray<lean_types::lean::elab::struct_inst::FieldView>,
    recover: bool,
    all_optional: bool,
) -> Result<lean_types::Prod<lean_types::Boxed<bool>, Obj>> {
    use crate::data::data::name_map::basic::{
        name_map_find_q_as as find_q, name_map_insert_as as name_map_insert,
    };
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::struct_inst::{
        ExpandedField, ExpandedFieldApi, ExpandedFieldVal, ExpandedFieldValApi,
        ExpandedFieldValView, FieldLHSView, FieldViewApi,
    };
    use lean_types::{BoxedApi, ListApi};
    let field_msg = |prefix: &str, name: Name, suffix: &str| {
        MessageData::compose(
            MessageData::compose(
                text(prefix),
                crate::data::vocab::message::message_of_name(name),
            ),
            text(suffix),
        )
    };
    let mut fields: Obj = crate::data::data::name_map::basic::mk_name_map();
    let mut errors = false;
    for field_view in field_views.iter() {
        // The body of `try`: on an exception, its updates of `fields` are discarded.
        let step = (|| -> Result<Obj> {
            let mut fields = fields.clone();
            let fv = crate::elab::struct_inst::normalize_field(
                m,
                struct_name.clone(),
                field_view.clone(),
                all_optional,
            )?;
            let lhs: Vec<lean_types::lean::elab::struct_inst::FieldLHS> =
                fv.lhs().iter().cloned().collect();
            let rest = || lean_types::List::from_vec(lhs[1..].to_vec());
            match lhs.first().map(|h| h.view()) {
                Some(FieldLHSView::FieldName { ident }) => {
                    let ident = ident.clone();
                    let name = slean_init::core_data::init::prelude::syntax_get_id(&ident);
                    let rest_empty = lhs.len() == 1;
                    if let Some(field) = find_q::<ExpandedField>(&fields, &name).get().cloned() {
                        let nested =
                            matches!(field.val().view(), ExpandedFieldValView::Nested { .. });
                        if rest_empty || !nested {
                            let msg = field_msg("field `", name, "` has already been specified");
                            crate::elab::log::meta_throw_error_at::<lean_obj::Obj>(m, &ident, msg)?;
                            unreachable!("throwErrorAt returns no value");
                        }
                        let ExpandedFieldValView::Nested {
                            field_views: views,
                            sources,
                            extra_refs,
                        } = field.val().view()
                        else {
                            unreachable!("checked nested");
                        };
                        let views = views.clone().push(fv.clone().with_lhs(rest()));
                        let val = ExpandedFieldVal::nested(
                            views,
                            sources.clone(),
                            extra_refs.clone().push(ident.clone()),
                        );
                        fields =
                            name_map_insert(fields, name, field.clone().with_val(val)).into_obj();
                    } else if rest_empty {
                        let f = ExpandedField::mk(
                            ident.clone(),
                            name.clone(),
                            ExpandedFieldVal::term(fv.val().clone()),
                        );
                        fields = crate::data::data::name_map::basic::name_map_insert(
                            fields,
                            name,
                            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(f)),
                        )
                        .into_obj();
                    } else {
                        let fv2 = fv.clone().with_lhs(rest());
                        let val = ExpandedFieldVal::nested(
                            lean_obj::LArray::from_vec(vec![fv2]),
                            lean_obj::LArray::new(),
                            lean_obj::LArray::new(),
                        );
                        fields = crate::data::data::name_map::basic::name_map_insert(
                            fields,
                            name.clone(),
                            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                                ExpandedField::mk(ident.clone(), name, val),
                            )),
                        )
                        .into_obj();
                    }
                }
                Some(FieldLHSView::ParentFieldName {
                    r#ref,
                    struct_name: parent_struct_name,
                    name,
                }) if lhs.len() == 1 => {
                    let (r, parent_struct_name, name) =
                        (r#ref.clone(), parent_struct_name.clone(), name.clone());
                    let fvar_id = crate::elab::log::meta_mk_fresh_fvar_id(m);
                    let env = m.inner().with_state(|s| s.env().clone());
                    for parent_field in crate::env::structure::get_structure_fields_flattened(
                        env,
                        parent_struct_name.clone(),
                        false,
                    )
                    .iter()
                    {
                        if crate::data::data::name_map::basic::name_map_contains(
                            &fields,
                            parent_field,
                        ) {
                            let msg = MessageData::compose(
                                MessageData::compose(
                                    field_msg("field `", name.clone(), "` from structure `"),
                                    crate::data::vocab::message_format::of_const_name_port(
                                        parent_struct_name.clone(),
                                        false,
                                    ),
                                ),
                                text("` has already been specified"),
                            );
                            crate::elab::log::meta_throw_error_at::<lean_obj::Obj>(m, &r, msg)?;
                            unreachable!("throwErrorAt returns no value");
                        }
                        let val = ExpandedFieldVal::proj(
                            fvar_id.clone(),
                            fv.val().clone(),
                            parent_struct_name.clone(),
                            name.clone(),
                        );
                        let f = ExpandedField::mk(r.clone(), parent_field.clone(), val);
                        fields = crate::data::data::name_map::basic::name_map_insert(
                            fields,
                            parent_field.clone(),
                            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(f)),
                        )
                        .into_obj();
                    }
                }
                _ => panic!("expandFields: normalizeField returns a field name or a parent field"),
            }
            Ok(fields)
        })();
        match step {
            Ok(f) => fields = f,
            Err(ex)
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone()) =>
            {
                return Err(ex);
            }
            Err(ex) => {
                if recover {
                    crate::elab::log::log_exception(m, &ex)?;
                    errors = true;
                } else {
                    return Err(ex);
                }
            }
        }
    }
    Ok(lean_types::Prod::new(
        lean_types::Boxed::new(errors),
        fields,
    ))
}

/// `normalizeField structName fieldView allOptional`: the head of the field's left-hand side as a
/// field name (an index resolved, nonterminal parent projections consumed) or a parent field, with
/// field completion info; an error for a non-field. A deprecated field is reported only when it
/// can be omitted (`allOptional`, or it has a default value or an autoParam).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.normalizeField",
    boxed
)]
pub fn normalize_field(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_view: lean_types::lean::elab::struct_inst::FieldView,
    all_optional: bool,
) -> Result<lean_types::lean::elab::struct_inst::FieldView> {
    use lean_types::ListApi;
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    use lean_types::lean::elab::struct_inst::{FieldLHS, FieldLHSApi, FieldLHSView, FieldViewApi};
    use lean_types::lean::meta::basic::ContextApi as _;
    let (mut struct_name, mut field_view) = (struct_name, field_view);
    loop {
        let env = m.inner().with_state(|s| s.env().clone());
        let lhs: Vec<FieldLHS> = field_view.lhs().iter().cloned().collect();
        let rest = lean_types::List::from_vec(lhs.iter().skip(1).cloned().collect());
        let throw_at = |m: &mut lean_types::monad::MetaM<'_>,
                        r: &Syntax,
                        msg: MessageData|
         -> Result<lean_types::lean::elab::struct_inst::FieldView> {
            crate::elab::log::meta_throw_error_at::<lean_obj::Obj>(m, r, msg)?;
            unreachable!("throwErrorAt returns no value")
        };
        match lhs.first().map(|h| h.view()) {
            Some(FieldLHSView::FieldIndex { r#ref, idx }) => {
                let (r, idx) = (r#ref.clone(), idx.clone());
                if idx == lean_obj::Nat::from_u64(0) {
                    return throw_at(
                        m,
                        &r,
                        text("invalid field index, index must be greater than 0"),
                    );
                }
                let field_names =
                    crate::env::structure::get_structure_fields(env, struct_name.clone());
                let size = lean_obj::Nat::from_u64(field_names.len() as u64);
                if idx > size {
                    let parts = [
                        text("invalid field index, structure `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            struct_name.clone(),
                            false,
                        ),
                        text("` has only "),
                        crate::data::vocab::message::message_of_format(Format::text(
                            lean_obj::LString::new(&size.to_string()),
                        )),
                        text(" fields"),
                    ];
                    return throw_at(
                        m,
                        &r,
                        parts
                            .into_iter()
                            .reduce(MessageData::compose)
                            .expect("nonempty"),
                    );
                }
                let i = idx.to_u64().expect("field index fits") as usize - 1;
                let fname = field_names
                    .get(i)
                    .cloned()
                    .expect("index checked against the field count");
                let field = FieldLHS::field_name(
                    slean_init::core_data::init::meta::defs::mk_ident_from(&r, fname, false)
                        .raw()
                        .clone(),
                );
                let mut lhs2 = vec![field];
                lhs2.extend(rest.iter().cloned());
                field_view = field_view.with_lhs(lean_types::List::from_vec(lhs2));
            }
            Some(FieldLHSView::FieldName { ident }) => {
                let ident = ident.clone();
                let name = slean_init::core_data::init::prelude::syntax_get_id(&ident);
                let lctx = m.ctx().lctx().clone();
                let info = CompletionInfo::field_id(
                    ident.clone(),
                    LOption::some(name.clone()),
                    lctx,
                    struct_name.clone(),
                );
                crate::elab::info_tree::main::add_completion_info(m, info);
                if let Some(parent_name) = crate::env::structure::find_parent_proj_struct_q(
                    env.clone(),
                    struct_name.clone(),
                    &name,
                )
                .get()
                .cloned()
                {
                    if lhs.len() == 1 {
                        let lhs2 = vec![FieldLHS::parent_field_name(ident, parent_name, name)];
                        return Ok(field_view.with_lhs(lean_types::List::from_vec(lhs2)));
                    }
                    struct_name = parent_name;
                    field_view = field_view.with_lhs(rest);
                } else if let Some(field_struct_name) =
                    crate::env::structure::find_field_q(env.clone(), struct_name.clone(), &name)
                        .get()
                        .cloned()
                {
                    let optional = all_optional
                        || crate::env::structure::get_effective_default_fn_for_field_q(
                            env.clone(),
                            struct_name.clone(),
                            name.clone(),
                        )
                        .get()
                        .is_some()
                        || crate::env::structure::get_auto_param_fn_for_field_q(
                            env.clone(),
                            struct_name.clone(),
                            name.clone(),
                        )
                        .get()
                        .is_some();
                    if let Some(proj_fn) = crate::env::structure::get_proj_fn_for_field_q(
                        env.clone(),
                        field_struct_name,
                        name.clone(),
                    )
                    .get()
                    .cloned()
                        && optional
                    {
                        use lean_types::lean::linter::deprecated::{
                            DeprecationHint, DeprecationHintApi as _,
                        };
                        let mk = crate::elab::linter::deprecated::same_namespace_field_hint(
                            &ident, &proj_fn, "",
                        );
                        crate::elab::linter::deprecated::check_deprecated_at(
                            m,
                            &ident,
                            &proj_fn,
                            DeprecationHint::custom(lean_obj::Value::into_obj(mk)),
                        )?;
                    }
                    return Ok(field_view);
                } else {
                    let parts = [
                        text("`"),
                        crate::data::vocab::message::message_of_name(name),
                        text("` is not a field of structure `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            struct_name.clone(),
                            false,
                        ),
                        text("`"),
                    ];
                    return throw_at(
                        m,
                        &ident,
                        parts
                            .into_iter()
                            .reduce(MessageData::compose)
                            .expect("nonempty"),
                    );
                }
            }
            _ => panic!("normalizeField: a field name or index heads the left-hand side"),
        }
    }
}

static STRUCT_INST_LVAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstLVal"]));

/// `FieldLHS.toSyntax first lhs`: a field left-hand side component back as syntax (`.x` when not
/// first).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.FieldLHS.toSyntax",
    boxed
)]
pub fn field_lhs_to_syntax(
    first: bool,
    lhs: lean_types::lean::elab::struct_inst::FieldLHS,
) -> Syntax {
    use lean_types::lean::elab::struct_inst::FieldLHSView;
    let dot_group = |r: &Syntax, s: Syntax| {
        slean_init::core_data::init::meta::defs::mk_group_node(lean_obj::LArray::from_vec(vec![
            slean_init::core_data::init::prelude::mk_atom_from(
                r,
                lean_obj::LString::new("."),
                false,
            ),
            s,
        ]))
    };
    match lhs.view() {
        FieldLHSView::ModifyOp { r#ref, .. } => r#ref.clone(),
        FieldLHSView::FieldName { ident } => {
            if first {
                ident.clone()
            } else {
                dot_group(ident, ident.clone())
            }
        }
        FieldLHSView::ParentFieldName { r#ref, name, .. } => {
            let id =
                slean_init::core_data::init::meta::defs::mk_ident_from(r#ref, name.clone(), false)
                    .raw()
                    .clone();
            if first { id } else { dot_group(r#ref, id) }
        }
        FieldLHSView::FieldIndex { r#ref, .. } => {
            if first {
                r#ref.clone()
            } else {
                dot_group(r#ref, r#ref.clone())
            }
        }
        _ => unreachable!("FieldLHS has four constructors"),
    }
}

/// `FieldView.toSyntax field`: a `structInstField` from the field's syntax with its value and
/// left-hand side replaced.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.FieldView.toSyntax"
)]
pub fn field_view_to_syntax(field: lean_types::lean::elab::struct_inst::FieldView) -> Syntax {
    use lean_types::ListApi;
    use lean_types::lean::elab::struct_inst::FieldViewApi;
    let n = |i: u64| lean_obj::Nat::from_u64(i);
    let stx = field.r#ref().clone();
    let a1 = sarg(&stx, 1);
    let a12 = sarg(&a1, 2);
    let a12 =
        slean_init::core_data::init::syntax::syntax_set_arg(a12, &n(2), field.val().raw().clone());
    let a1 = slean_init::core_data::init::syntax::syntax_set_arg(a1, &n(2), a12);
    let stx = slean_init::core_data::init::syntax::syntax_set_arg(stx, &n(1), a1);
    let lhs: Vec<lean_types::lean::elab::struct_inst::FieldLHS> =
        field.lhs().iter().cloned().collect();
    let (first, rest) = lhs
        .split_first()
        .expect("FieldView.toSyntax: the left-hand side is nonempty");
    let rest: Vec<Syntax> = rest
        .iter()
        .map(|l| field_lhs_to_syntax(false, l.clone()))
        .collect();
    let lval = slean_init::core_data::init::prelude::mk_node(
        STRUCT_INST_LVAL.get().clone(),
        lean_obj::LArray::from_vec(vec![
            field_lhs_to_syntax(true, first.clone()),
            slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(rest)),
        ]),
    );
    slean_init::core_data::init::syntax::syntax_set_arg(stx, &n(0), lval.raw().clone())
}

/// `addStructField fieldView e`: `e` as the next field, with field info at each of the field's
/// references.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.addStructField",
    boxed
)]
pub fn add_struct_field(
    m: &mut StructInstM<'_>,
    field_view: lean_types::lean::elab::struct_inst::ExpandedField,
    e: Expr,
) -> Result<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{FieldInfo, FieldInfoApi, Info, InfoApi};
    use lean_types::lean::elab::struct_inst::ExpandedFieldApi;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::structure::StructureFieldInfoApi;
    let field_name = field_view.name().clone();
    add_struct_field_aux(m, field_name.clone(), e.clone())?;
    let env = m.inner().inner().inner().with_state(|s| s.env().clone());
    let Some(struct_name) = crate::env::structure::find_field_q(
        env.clone(),
        m.ctx().struct_name().clone(),
        &field_name,
    )
    .get()
    .cloned() else {
        return Ok(());
    };
    let Some(field_info) =
        crate::env::structure::get_field_info_q(env, struct_name, field_name.clone())
            .get()
            .cloned()
    else {
        return Ok(());
    };
    expanded_field_for_refs_m(&field_view, |r| {
        let lctx = m.inner().inner().ctx().lctx().clone();
        let info = Info::of_field_info(FieldInfo::mk(
            field_info.proj_fn().clone(),
            field_name.clone(),
            lctx,
            e.clone(),
            r,
        ));
        crate::elab::info_tree::main::push_info_leaf(m.inner_mut(), info);
        Ok::<(), Exception>(())
    })
}

/// `ExpandedField.forRefsM field f`: `f` on the field's reference, then on a nested field's
/// extra references.
fn expanded_field_for_refs_m<E>(
    field: &lean_types::lean::elab::struct_inst::ExpandedField,
    mut f: impl FnMut(Syntax) -> core::result::Result<(), E>,
) -> core::result::Result<(), E> {
    use lean_types::lean::elab::struct_inst::{ExpandedFieldApi, ExpandedFieldValView};
    f(field.r#ref().clone())?;
    if let ExpandedFieldValView::Nested { extra_refs, .. } = field.val().view() {
        for r in extra_refs.iter() {
            f(r.clone())?;
        }
    }
    Ok(())
}

/// `getFieldDefaultValue? fieldName`: the field's effective default value instantiated at the
/// structure's levels and parameters and the fields elaborated so far (with the fields it uses).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getFieldDefaultValue?",
    boxed
)]
pub fn get_field_default_value_q(
    m: &mut StructInstM<'_>,
    field_name: Name,
) -> Result<
    LOption<lean_types::Prod<lean_types::lean_std::data::tree_set::basic::TreeSet<Name>, Expr>>,
> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().inner().with_state(|s| s.env().clone());
    let struct_name = m.ctx().struct_name().clone();
    let Some(def_fn) = crate::env::structure::get_effective_default_fn_for_field_q(
        env,
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned() else {
        return Ok(LOption::none());
    };
    let field_map = m.with_state(|s| s.field_map().clone()).into_obj();
    let levels = m.ctx().levels().clone();
    let params = m.ctx().params().clone();
    let r = instantiate_default_value_fn_q(m, def_fn, levels, &params, &field_map)?;
    let Some((used, val)) = r else {
        let parts = [
            text("default value for field `"),
            crate::data::vocab::message::message_of_name(field_name),
            text("` of structure `"),
            crate::data::vocab::message_format::of_const_name_port(struct_name, false),
            text("` could not be instantiated, ignoring"),
        ];
        crate::elab::log::log_error(
            m,
            parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty"),
        )?;
        return Ok(LOption::none());
    };
    Ok(LOption::some(lean_types::Prod::new(used, val)))
}

/// `elabStructInstView s structName structType?`: the structure instance elaborated by `main` in
/// `StructInstM`, over the constructor header and the expanded fields.

#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.elabStructInstView",
    boxed
)]
pub fn elab_struct_inst_view(
    m: &mut lean_types::monad::TermM<'_>,
    s: lean_types::lean::elab::struct_inst::StructInstView,
    struct_name: Name,
    struct_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
    use lean_types::lean::elab::struct_inst::{
        CtorHeaderResultApi, SourcesViewApi, StructInstContext, StructInstContextApi,
        StructInstState, StructInstStateApi, StructInstViewApi,
    };
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::{OptionApi as _, ProdApi};
    let r = s.r#ref().clone();
    crate::elab::term::term_elab_m::with_ref(m, &r, move |m| {
        let env = m.inner().inner().with_state(|st| st.env().clone());
        let ctor_val = crate::env::structure::get_structure_ctor(env, struct_name.clone());
        if crate::core::rt::monad_env::is_inaccessible_private_name(
            m,
            ctor_val.to_constant_val().name(),
        )? {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("invalid {...} notation, constructor for `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        struct_name.clone(),
                        false,
                    ),
                ),
                text("` is marked as private"),
            );
            return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                .map(|_| unreachable!("throwError returns no value"));
        }
        let hdr = mk_ctor_header(m, ctor_val, struct_type_q)?;
        // With sources or `..`, any field may be omitted. Patterns only read fields.
        let all_optional = !s.sources().explicit().is_empty()
            || s.sources().implicit().get().is_some()
            || m.ctx().in_pattern();
        let recover = m.ctx().err_to_sorry();
        let expanded = expand_fields(
            m.inner_mut(),
            struct_name.clone(),
            s.fields(),
            recover,
            all_optional,
        )?;
        let fields = add_source_fields(
            m.inner_mut(),
            struct_name.clone(),
            s.sources().explicit(),
            expanded.snd().clone(),
        )?;
        let f2 = fields.clone();
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            // `fields.toList`: the field map's entries in key order (its `foldr` consing).
            let list: lean_types::List<
                lean_types::Prod<Name, lean_types::lean::elab::struct_inst::ExpandedField>,
            > = lean_types::List::from_vec(slean_rt::containers::tree_map::raw::foldl(
                &f2,
                Vec::new(),
                |mut v, k, x| {
                    v.push(<lean_types::Prod<
                        Name,
                        lean_types::lean::elab::struct_inst::ExpandedField,
                    > as lean_types::ProdApi<_, _>>::new(
                        Name::from_obj(k.clone()),
                        lean_types::lean::elab::struct_inst::ExpandedField::from_obj(x.clone()),
                    ));
                    v
                },
            ));
            use lean_types::lean::message::MessageDataApi as _;
            let inst =
                crate::lean_globals::lean::elab::struct_inst::INST_TO_MESSAGE_DATA_EXPANDED_FIELD
                    .get()
                    .clone();
            use lean_types::lean::message::ToMessageDataApi as _;
            let to_msg = Closure::cast_ref(inst.to_message_data()).clone();
            let items: Vec<MessageData> = list
                .iter()
                .map(|p| {
                    let fm = MessageData::from_obj(to_msg.apply1(p.snd().clone().into_obj()));
                    MessageData::group(MessageData::compose(
                        text("- "),
                        MessageData::nest(lean_obj::Nat::from_u64(2), fm),
                    ))
                })
                .collect();
            MessageData::compose(
                text("expanded fields:\n"),
                crate::data::vocab::message::message_join_sep(
                    lean_types::List::from_vec(items),
                    text("\n"),
                ),
            )
        })?;
        let ellipsis = s.sources().implicit().get().is_some();
        let use_inhabited = s.sources().use_inhabited();
        let in_pattern = m.ctx().in_pattern();
        let ctx = StructInstContext::mk(
            s.clone(),
            !in_pattern || use_inhabited,
            !in_pattern || use_inhabited,
            use_inhabited,
            ellipsis,
            struct_name,
            hdr.struct_type().clone(),
            hdr.levels().clone(),
            hdr.params().clone(),
            hdr.ctor_fn().clone(),
            fields,
        );
        let empty_set =
            crate::data::data::name_map::basic::name_set_of_array(&lean_obj::LArray::new());
        let st = StructInstState::mk(
            hdr.ctor_fn_type().clone(),
            empty_set,
            crate::data::data::name_map::basic::mk_name_map(),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
            crate::data::data::name_map::basic::mk_name_map(),
            lean_obj::LArray::new(),
        );
        let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            main(&mut m3)
        });
        r
    })
}

/// `PendingField.isReady pendingField hasDep` (private in Lean): the field has a default value
/// whose dependencies all satisfy `hasDep`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.PendingField.isReady",
    boxed
)]
pub fn pending_field_is_ready(
    pending_field: lean_types::lean::elab::struct_inst::PendingField,
    has_dep: Obj,
) -> bool {
    use lean_types::ProdApi as _;
    use lean_types::lean::elab::struct_inst::PendingFieldApi as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let Some(val) = pending_field.val_q().get() else {
        return false;
    };
    let has_dep = Closure::cast_ref(&has_dep);
    val.fst().foldl(true, |all, n| {
        all && has_dep.apply1(n.clone().into_obj()).unbox() == Some(1)
    })
}
// ---------------------------------------------------------------------------------------------
// The field normalizations, default values' bookkeeping and the pending fields (docstring track).

/// `reduceFieldProjs e`: projections of the structures of `structNameSet` applied to their
/// constructor reduced to the field.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.reduceFieldProjs",
    boxed
)]
pub fn reduce_field_projs(m: &mut StructInstM<'_>, e: Expr) -> Result<Expr> {
    let names = m.with_state(|s| s.struct_name_set().clone());
    reduce_field_projs_in(m.inner_mut().inner_mut(), &names, e)
}

/// [`reduce_field_projs`] in `MetaM`, over the state's `structNameSet` (which it only reads).
fn reduce_field_projs_in(
    m: &mut lean_types::monad::MetaM<'_>,
    names: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    e: Expr,
) -> Result<Expr> {
    use crate::core::rt::CoreOps;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    let e = m.instantiate_mvars(e);
    let mut pre = crate::meta::transform::meta_continue;
    let mut post = |m: &mut lean_types::monad::MetaM<'_>,
                    e: &Expr|
     -> Result<crate::meta::transform::Step> {
        use crate::meta::transform::Step;
        let f = crate::data::vocab::expr::get_app_fn(e);
        if let ExprView::Const {
            decl_name: proj_name,
            ..
        } = f.view()
        {
            let env = m.inner().env();
            if let Some(proj_info) =
                crate::core::proj_fns::get_projection_fn_info_q(env.clone(), proj_name.clone())
                    .get()
            {
                let ci = crate::env::environment::find_q(
                    env.clone(),
                    proj_info.ctor_name().clone(),
                    false,
                )
                .get()
                .cloned();
                let cval = match ci.as_ref().map(|c| c.view()) {
                    Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
                    _ => {
                        panic_unit(
                            "reduceFieldProjs",
                            686,
                            79,
                            "unreachable code has been reached",
                        );
                        return Ok(Step::Continue(None));
                    }
                };
                if crate::data::data::name_map::basic::name_set_contains(names, cval.induct()) {
                    let args = crate::data::vocab::expr::get_app_args(e.clone());
                    let np = proj_info.num_params().to_small().unwrap_or(usize::MAX);
                    if let Some(major) = args.iter().nth(np) {
                        // An application has far fewer than `usize::MAX` arguments.
                        let arity =
                            match (cval.num_params().to_small(), cval.num_fields().to_small()) {
                                (Some(a), Some(b)) => a.checked_add(b),
                                _ => None,
                            };
                        if arity.is_some_and(|n| {
                            crate::data::vocab::expr::is_app_of_arity(
                                major,
                                proj_info.ctor_name(),
                                lean_obj::Nat::small(n),
                            )
                        }) {
                            let i = proj_info.i().to_small().unwrap_or(usize::MAX);
                            let margs = crate::data::vocab::expr::get_app_args(major.clone());
                            if let Some(arg) = np.checked_add(i).and_then(|k| margs.iter().nth(k)) {
                                let rest: Vec<Expr> = args.iter().skip(np + 1).cloned().collect();
                                return Ok(Step::Visit(crate::data::vocab::expr::mk_app_n(
                                    arg.clone(),
                                    &lean_obj::LArray::from_vec(rest),
                                )));
                            }
                        }
                    }
                }
            }
        }
        Ok(Step::Continue(None))
    };
    crate::meta::transform::transform(m, &e, &mut pre, &mut post, false, false)
}

/// `panic! msg` (or `unreachable!`) in the private declaration `decl` of this module, at Lean's line
/// and column, of a `Unit`-valued action: the message is printed and the action does nothing.
fn panic_unit(decl: &str, line: u64, col: u64, msg: &str) {
    let m = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.StructInst"),
        &lean_obj::LString::new(&format!(
            "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.{decl}"
        )),
        lean_obj::Nat::small(line as usize),
        lean_obj::Nat::small(col as usize),
        &lean_obj::LString::new(msg),
    );
    let _ = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::<Obj>::mk(Obj::boxed(0)),
        m,
    );
}

/// `zetaDeltaImplDetailsInProps e`: in the propositions of `e`, the `let` variables that are
/// implementation details replaced by their values.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.zetaDeltaImplDetailsInProps",
    boxed
)]
pub fn zeta_delta_impl_details_in_props(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Result<Expr> {
    use crate::meta::basic::MetaOps;
    use crate::meta::transform::Step;
    let mut unfold_pre = |m: &mut lean_types::monad::MetaM<'_>, e: &Expr| -> Result<Step> {
        let f = crate::data::vocab::expr::get_app_fn(e);
        if !matches!(f.view(), ExprView::Fvar { .. }) {
            return Ok(Step::Continue(None));
        }
        let decl = m.get_fvar_local_decl(&f)?;
        // `LocalDeclKind.implDetail`.
        if crate::data::vocab::local_context::is_let(&decl, false)
            && (crate::data::vocab::local_context::kind(&decl) as u8) == 1
        {
            let v = m.instantiate_mvars(crate::data::vocab::local_context::value(&decl, false));
            let args = crate::data::vocab::expr::get_app_args(e.clone());
            Ok(Step::Visit(crate::data::vocab::expr2::beta(v, args)))
        } else {
            Ok(Step::Continue(None))
        }
    };
    let mut pre = |m: &mut lean_types::monad::MetaM<'_>, e: &Expr| -> Result<Step> {
        if crate::meta::infer_type::is_prop(m, e)? {
            let mut post = crate::meta::transform::meta_done;
            let e =
                crate::meta::transform::transform(m, e, &mut unfold_pre, &mut post, false, false)?;
            Ok(Step::Done(e))
        } else {
            Ok(Step::Continue(None))
        }
    };
    let mut post = crate::meta::transform::meta_done;
    let e = m.instantiate_mvars(e);
    crate::meta::transform::transform(m, &e, &mut pre, &mut post, false, false)
}

/// `etaStructReduce' e`: structure eta for the structures of `structNameSet`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.etaStructReduce'", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eta_struct_reduce_prime(m: &mut StructInstM<'_>, e: Expr) -> Result<Expr> {
    let names = m.with_state(|s| s.struct_name_set().clone());
    eta_struct_reduce_in(m.inner_mut().inner_mut(), names, e)
}

/// [`eta_struct_reduce_prime`] in `MetaM`, over the state's `structNameSet`.
fn eta_struct_reduce_in(
    m: &mut lean_types::monad::MetaM<'_>,
    names: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    e: Expr,
) -> Result<Expr> {
    let names = lean_obj::Shared::new(names);
    let p = crate::elab::port_util::closure_fn(1, move |args| {
        let n = Name::cast_ref(&args[0]);
        Obj::boxed(crate::data::data::name_map::basic::name_set_contains(names.get(), n) as usize)
    });
    crate::meta::structure::exports::eta_struct_reduce(m, e, p.into_obj())
}

/// `normalizeExpr e zetaDeltaImpl` in `MetaM`, over the state's `structNameSet` (which it only reads).
fn normalize_expr_in(
    m: &mut lean_types::monad::MetaM<'_>,
    names: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    e: Expr,
    zeta_delta_impl: bool,
) -> Result<Expr> {
    let e = if zeta_delta_impl {
        zeta_delta_impl_details_in_props(m, e)?
    } else {
        e
    };
    let e = reduce_field_projs_in(m, names, e)?;
    eta_struct_reduce_in(m, names.clone(), e)
}

/// `PendingField.val! f`: the pending field's default value (a panic without one).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.PendingField.val!",
    boxed
)]
pub fn pending_field_val_bang(f: &lean_types::lean::elab::struct_inst::PendingField) -> Expr {
    use lean_types::lean::elab::struct_inst::PendingFieldApi as _;
    match f.val_q().get() {
        Some(p) => p.snd().clone(),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Lean.Elab.StructInst"),
                &lean_obj::LString::new(
                    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.PendingField.val!",
                ),
                lean_obj::Nat::small(814),
                lean_obj::Nat::small(21),
                &lean_obj::LString::new("PendingField has no value"),
            );
            lean_types::externs::init::prelude::panic_core(
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                msg,
            )
        }
    }
}

/// `ExpandedField.isNested f`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.ExpandedField.isNested",
    boxed
)]
pub fn expanded_field_is_nested(f: &lean_types::lean::elab::struct_inst::ExpandedField) -> bool {
    use lean_types::lean::elab::struct_inst::{ExpandedFieldApi as _, ExpandedFieldValView};
    matches!(f.val().view(), ExpandedFieldValView::Nested { .. })
}

/// `getConstInfo n` in `MetaM`.
fn meta_get_const_info(
    m: &mut lean_types::monad::MetaM<'_>,
    n: &Name,
) -> Result<lean_types::lean::declaration::ConstantInfo> {
    use crate::core::rt::CoreOps;
    match crate::meta::imports::environment_find_q(&m.inner().env(), n) {
        Some(c) => Ok(c),
        None => crate::meta::imports::throw_unknown_constant(m, n.clone()),
    }
}

/// What `reduceSelfProjs` reads of the state: `structNameSet` and `fieldMap`.
struct SelfProjs {
    names: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    field_map: Obj,
}

/// `reduceSelfProjs.parentProjInfo? e`: for a subobject projection of a structure of
/// `structNameSet`, the parent structure and the projected object.
fn reduce_self_projs_parent_proj_info_in(
    m: &mut lean_types::monad::MetaM<'_>,
    st: &SelfProjs,
    e: &Expr,
) -> Option<(Name, Expr)> {
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    let env = m.inner().env();
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name: c, .. } = f.view() else {
        return None;
    };
    let NameView::Str { str: field, .. } = c.view() else {
        return None;
    };
    let info = crate::core::proj_fns::get_projection_fn_info_q(env.clone(), c.clone())
        .get()
        .cloned()?;
    let ci = crate::env::environment::find_q(env.clone(), info.ctor_name().clone(), false)
        .get()
        .cloned()?;
    let ConstantInfoView::CtorInfo { val: cval } = ci.view() else {
        return None;
    };
    let num_args = crate::data::vocab::expr::get_app_num_args(e);
    if num_args.to_small().is_none()
        || num_args.to_small() != cval.num_params().to_small().and_then(|n| n.checked_add(1))
    {
        return None;
    }
    if !crate::data::data::name_map::basic::name_set_contains(&st.names, cval.induct()) {
        return None;
    }
    let parent = crate::env::structure::is_subobject_field_q(
        env,
        cval.induct().clone(),
        slean_init::core_data::init::prelude::name_mk_simple(field.clone()),
    )
    .get()
    .cloned()?;
    Some((parent, crate::data::vocab::expr::app_arg_bang(e)))
}

/// `reduceSelfProjs.withoutParentProj? e`: [`reduce_self_projs_parent_proj_info_in`] down to the
/// innermost projected object.
fn reduce_self_projs_without_parent_proj_in(
    m: &mut lean_types::monad::MetaM<'_>,
    st: &SelfProjs,
    e: &Expr,
) -> Option<(Name, Expr)> {
    let (field, e1) = reduce_self_projs_parent_proj_info_in(m, st, e)?;
    match reduce_self_projs_without_parent_proj_in(
        m,
        st,
        &crate::data::vocab::expr::app_arg_bang(e),
    ) {
        None => Some((field, e1)),
        Some((_, e2)) => Some((field, e2)),
    }
}

/// `reduceSelfProjs.replaceParentProj e`: a projection of `self` to a parent whose fields are all
/// defined, replaced by the parent's flat constructor applied to them.
fn reduce_self_projs_replace_parent_proj_in(
    m: &mut lean_types::monad::MetaM<'_>,
    st: &SelfProjs,
    self_: &Expr,
    e: &Expr,
) -> Result<crate::meta::transform::Step> {
    use crate::core::rt::CoreOps;
    use crate::meta::transform::Step;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::declaration::ConstructorValApi as _;
    let Some((parent_name, x)) = reduce_self_projs_without_parent_proj_in(m, st, e) else {
        return Ok(Step::Continue(None));
    };
    if !slean_leanobj::expr_eq::expr_eqv(&x, self_) {
        return Ok(Step::Continue(None));
    }
    let env = m.inner().env();
    let parent_fields = crate::env::structure::get_structure_fields_flattened(
        env.clone(),
        parent_name.clone(),
        false,
    );
    let all = parent_fields.iter().all(|n| {
        crate::data::data::name_map::basic::name_map_find_q(&st.field_map, n)
            .get()
            .is_some()
    });
    if !all {
        return Ok(Step::Done(e.clone()));
    }
    let ty = crate::meta::imports::infer_type(m, e.clone())?;
    let ty = crate::meta::imports::whnf(m, ty)?;
    let ty_fn = crate::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const { us, .. } = ty_fn.view() else {
        return Ok(Step::Done(e.clone()));
    };
    let us = us.clone();
    let params = crate::data::vocab::expr::get_app_args(ty.clone());
    let ctor = crate::env::structure::get_structure_ctor(m.inner().env(), parent_name);
    if Some(params.len()) != ctor.num_params().to_small() {
        return Ok(Step::Done(e.clone()));
    }
    let flat_ctor_name = crate::env::structure::mk_flat_ctor_of_struct_ctor_name(
        ctor.to_constant_val().name().clone(),
    );
    let cinfo = meta_get_const_info(m, &flat_ctor_name)?;
    let ctor_val =
        crate::env::core_m_ops::instantiate_value_level_params(m.inner_mut(), &cinfo, us, false)?;
    let field_args: Vec<Expr> = parent_fields
        .iter()
        .map(|n| name_map_get_bang(&st.field_map, n))
        .collect();
    let mut nparams = Vec::with_capacity(params.len());
    for p in params.iter() {
        nparams.push(normalize_expr_in(m, &st.names, p.clone(), true)?);
    }
    let e1 = crate::data::vocab::expr2::beta(ctor_val, lean_obj::LArray::from_vec(nparams));
    let e1 = crate::data::vocab::expr2::beta(e1, lean_obj::LArray::from_vec(field_args));
    Ok(Step::Continue(Some(e1)))
}

/// `m.get! k` on a `NameMap Expr`: the panic's default when missing.
fn name_map_get_bang(map: &Obj, k: &Name) -> Expr {
    match crate::data::data::name_map::basic::name_map_find_q_as::<Expr>(map, k).get() {
        Some(v) => v.clone(),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Std.Data.DTreeMap.Internal.Queries"),
                &lean_obj::LString::new("Std.DTreeMap.Internal.Impl.Const.get!"),
                lean_obj::Nat::small(227),
                lean_obj::Nat::small(13),
                &lean_obj::LString::new("Key is not present in map"),
            );
            lean_types::externs::init::prelude::panic_core(
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                msg,
            )
        }
    }
}

/// `reduceSelfProjs self e`: the subobject projections of `self` to parents whose fields are all
/// defined replaced by constructor applications.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.reduceSelfProjs",
    boxed
)]
pub fn reduce_self_projs(m: &mut StructInstM<'_>, self_: Expr, e: Expr) -> Result<Expr> {
    let st = m.with_state(|s| SelfProjs {
        names: s.struct_name_set().clone(),
        field_map: s.field_map().clone(),
    });
    reduce_self_projs_in(m.inner_mut().inner_mut(), &st, &self_, e)
}

/// [`reduce_self_projs`] in `MetaM`, over the state's `structNameSet` and `fieldMap`.
fn reduce_self_projs_in(
    meta: &mut lean_types::monad::MetaM<'_>,
    st: &SelfProjs,
    self_: &Expr,
    e: Expr,
) -> Result<Expr> {
    use crate::meta::basic::MetaOps;
    let e = meta.instantiate_mvars(e);
    let mut pre = |m: &mut lean_types::monad::MetaM<'_>, e: &Expr| {
        reduce_self_projs_replace_parent_proj_in(m, st, self_, e)
    };
    let mut post = crate::meta::transform::meta_done;
    crate::meta::transform::transform(meta, &e, &mut pre, &mut post, false, true)
}

/// `getParentStructType? parentStructName`: the parent's type computed from the structure's
/// through the projections to it (with the last one), unless it depends on the structure's own
/// fields.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getParentStructType?",
    boxed
)]
pub fn get_parent_struct_type_q(
    m: &mut StructInstM<'_>,
    parent_struct_name: Name,
) -> Result<LOption<lean_types::Prod<Expr, LOption<Name>>>> {
    use crate::core::rt::CoreOps;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::elab::struct_inst::StructInstContextApi as _;
    let env = m.inner().inner().inner().env();
    let struct_name = m.ctx().struct_name().clone();
    let struct_type = m.ctx().struct_type().clone();
    let st = m.with_state(|s| SelfProjs {
        names: s.struct_name_set().clone(),
        field_map: s.field_map().clone(),
    });
    let Some(path) =
        crate::env::structure::get_path_to_base_structure_q(env, &parent_struct_name, struct_name)
            .get()
            .cloned()
    else {
        return Ok(LOption::none());
    };
    let self_name = name_of(&["self"]);
    m.inner_mut().inner_mut().with_local_decl(
        self_name,
        lean_types::lean::expr::BinderInfo::Default,
        struct_type,
        |meta, self_| {
            let mut proj = self_.clone();
            for proj_fn in path.iter() {
                let ty = crate::meta::imports::infer_type(meta, proj.clone())?;
                let ty = crate::meta::imports::whnf(meta, ty)?;
                let f = crate::data::vocab::expr::get_app_fn(&ty);
                let us = match f.view() {
                    ExprView::Const { us, .. } => us.clone(),
                    _ => {
                        // `unreachable!` in the fold: the panic's message, then `default`
                        // (`Expr`'s, the action's value).
                        panic_unit(
                            "getParentStructType?",
                            1010,
                            39,
                            "unreachable code has been reached",
                        );
                        proj = {
                            use lean_types::init::prelude::InhabitedApi as _;
                            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                                .get()
                                .default()
                                .clone()
                        };
                        continue;
                    }
                };
                let params = crate::data::vocab::expr::get_app_args(ty);
                proj = crate::data::vocab::expr::mk_app(
                    crate::data::vocab::expr::mk_app_n(
                        crate::data::vocab::expr::mk_const(proj_fn.clone(), us),
                        &params,
                    ),
                    proj,
                );
            }
            let proj_ty = crate::meta::imports::infer_type(meta, proj)?;
            let proj_ty = crate::meta::imports::whnf(meta, proj_ty)?;
            let proj_ty = normalize_expr_in(meta, &st.names, proj_ty, true)?;
            let proj_ty = reduce_self_projs_in(meta, &st, &self_, proj_ty)?;
            let proj_ty = normalize_expr_in(meta, &st.names, proj_ty, true)?;
            let self_fvar = crate::data::vocab::expr::fvar_id_bang(&self_);
            if crate::data::vocab::expr2::contains_fvar(&proj_ty, &self_fvar) {
                let (n, s, t) = (parent_struct_name.clone(), self_.clone(), proj_ty.clone());
                crate::core::rt::trace::trace(meta, ELAB_STRUCT_INST.get(), move || {
                    crate::m!(
                        "getParentStructType? `",
                        crate::data::vocab::message::message_of_name(n),
                        "`, failed, computed type depends on ",
                        crate::data::vocab::message_format::of_expr_port(s),
                        crate::data::vocab::message_format::indent_expr_port(t)
                    )
                })?;
                return Ok(LOption::none());
            }
            let last = match path.iter().last() {
                Some(n) => LOption::some(n.clone()),
                None => LOption::none(),
            };
            Ok(LOption::some(lean_types::Prod::new(proj_ty, last)))
        },
    )
}

static STRUCT_INST_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInst"]));
static STRUCT_INST_FIELDS_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstFields"]));
static OPT_ELLIPSIS_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "optEllipsis"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

/// `xs.getElems` of a `$xs,*` splice: the elements with `mkAtom ","` separators (no source
/// information, as `Syntax.SepArray.ofElems` makes them).
fn sep_elems(elems: Vec<Syntax>) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(elems.len() * 2);
    for (i, e) in elems.into_iter().enumerate() {
        if i > 0 {
            out.push(slean_init::core_data::init::prelude::mk_atom(
                lean_obj::LString::new(","),
            ));
        }
        out.push(e);
    }
    out
}

/// `{ $sourceStxs,* with $fieldStxs,* $[..%$ellipsis]? }`, the quotation's syntax at the current
/// reference.
fn struct_inst_quote(
    r: &Syntax,
    sources: Vec<Syntax>,
    fields: Vec<Syntax>,
    ellipsis: Option<&Syntax>,
) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(r, false);
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let node = |k: &Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
    };
    let srcs = node(
        NULL_KIND.get(),
        vec![node(NULL_KIND.get(), sep_elems(sources)), atom("with")],
    );
    let flds = node(
        STRUCT_INST_FIELDS_KIND.get(),
        vec![node(NULL_KIND.get(), sep_elems(fields))],
    );
    let dots: Vec<Syntax> = match ellipsis {
        Some(e) => vec![Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(e, true),
            lean_obj::LString::new(".."),
        )],
        None => Vec::new(),
    };
    let ell = node(OPT_ELLIPSIS_KIND.get(), vec![node(NULL_KIND.get(), dots)]);
    node(
        STRUCT_INST_KIND.get(),
        vec![
            atom("{"),
            srcs,
            flds,
            ell,
            node(NULL_KIND.get(), vec![]),
            atom("}"),
        ],
    )
}

/// The current reference (`getRef`).
fn get_ref(m: &StructInstM<'_>) -> Syntax {
    use lean_types::lean::core_m::ContextApi as _;
    m.inner().inner().inner().ctx().r#ref().clone()
}

/// `processField loop field fieldType`: the provided field elaborated (a term, a nested structure
/// instance over the projected sources, a source's projection, or a parent's projection), added,
/// then `loop`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.processField", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn process_field(
    m: &mut StructInstM<'_>,
    r#loop: Obj,
    field: lean_types::lean::elab::struct_inst::ExpandedField,
    field_type: Expr,
) -> Result<Obj> {
    use lean_types::lean::elab::struct_inst::{
        ExpandedFieldApi as _, ExpandedFieldValView, ExplicitSourceViewApi as _,
        SourcesViewApi as _,
    };
    let fref = field.r#ref().clone();
    with_ref(m, &fref, |m| {
        let field_type = crate::data::vocab::expr2::consume_type_annotations(field_type.clone());
        let (n, t) = (field.name().clone(), field_type.clone());
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            crate::m!(
                "processing provided field `",
                crate::data::vocab::message::message_of_name(n),
                "` : ",
                crate::data::vocab::message_format::of_expr_port(t)
            )
        })?;
        match field.val().view() {
            ExpandedFieldValView::Term { stx: val } => {
                let val = val.clone();
                with_ref(m, &val.raw().clone(), |m| {
                    let e = elab_struct_field(
                        m,
                        field.name().clone(),
                        val.clone(),
                        field_type.clone(),
                    )?;
                    add_struct_field(m, field.clone(), e)?;
                    run(m, &r#loop)
                })
            }
            ExpandedFieldValView::Nested {
                field_views,
                sources,
                ..
            } => {
                let source_stxs: Vec<Syntax> = sources
                    .iter()
                    .map(|s| mk_proj_stx(s.stx().clone(), field.name().clone()))
                    .collect();
                let field_stxs: Vec<Syntax> = field_views
                    .iter()
                    .map(|f| field_view_to_syntax(f.clone()))
                    .collect();
                let ellipsis = m.ctx().view_().sources().implicit().get().cloned();
                let stx =
                    struct_inst_quote(&get_ref(m), source_stxs, field_stxs, ellipsis.as_ref());
                let e = elab_struct_field(
                    m,
                    field.name().clone(),
                    lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
                    field_type.clone(),
                )?;
                add_struct_field(m, field.clone(), e)?;
                run(m, &r#loop)
            }
            ExpandedFieldValView::Source { fvar } => {
                let e = crate::meta::app_builder::exports::mk_projection(
                    m.inner_mut().inner_mut(),
                    fvar.clone(),
                    field.name().clone(),
                )?;
                let e = crate::elab::term::term_elab_m::ensure_has_type(
                    m.inner_mut(),
                    LOption::some(field_type.clone()),
                    e,
                    LOption::none(),
                    LOption::none(),
                )?;
                add_struct_field_aux(m, field.name().clone(), e)?;
                run(m, &r#loop)
            }
            ExpandedFieldValView::Proj {
                fvar_id,
                stx: val,
                parent_struct_name,
                parent_field_name,
            } => process_field_proj(
                m,
                r#loop.clone(),
                field.clone(),
                field_type.clone(),
                fvar_id.clone(),
                val.clone(),
                parent_struct_name.clone(),
                parent_field_name.clone(),
            ),
            ExpandedFieldValView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `processProjAux fvarId` in `processField`: the field projected out of the parent's local
/// variable (an exception is a sorry under `errToSorry`), then `loop`.
fn process_proj_aux(
    m: &mut StructInstM<'_>,
    r#loop: &Obj,
    field_name: &Name,
    field_type: &Expr,
    parent_struct_name: &Name,
    fvar_id: lean_types::lean::expr::FVarId,
) -> Result<Obj> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let r = (|| -> Result<()> {
        let meta = m.inner_mut().inner_mut();
        let e = crate::meta::app_builder::exports::mk_projection(
            meta,
            {
                use lean_types::lean::expr::ExprApi as _;
                Expr::fvar(fvar_id.clone())
            },
            field_name.clone(),
        )?;
        let e_type = crate::meta::imports::infer_type(meta, e.clone())?;
        if !crate::meta::basic_misc::exports::is_def_eq(meta, e_type.clone(), field_type.clone())? {
            let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                meta,
                e_type,
                field_type.clone(),
                LOption::none(),
                &lean_obj::LArray::new(),
            )?;
            let msg = crate::m!(
                "type of field `",
                crate::data::vocab::message::message_of_name(field_name.clone()),
                "` from structure `",
                crate::data::vocab::message_format::of_const_name_port(
                    parent_struct_name.clone(),
                    false
                ),
                "` ",
                msg
            );
            return Err(throw_struct_inst_error(m, msg));
        }
        add_struct_field_aux(m, field_name.clone(), e)
    })();
    match r {
        Ok(()) => {}
        Err(ex)
            if !(crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())) =>
        {
            if m.inner().ctx().err_to_sorry() {
                let e = crate::elab::term::term_elab_m::exception_to_sorry(
                    m.inner_mut(),
                    ex,
                    LOption::some(field_type.clone()),
                )?;
                add_struct_field_aux(m, field_name.clone(), e)?;
            } else {
                return Err(ex);
            }
        }
        Err(ex) => return Err(ex),
    }
    run(m, r#loop)
}

/// `throwError msg` in `StructInstM`, as the exception it throws.
fn throw_struct_inst_error(m: &mut StructInstM<'_>, msg: MessageData) -> Exception {
    match crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg) {
        Err(e) => e,
        Ok(_) => unreachable!("throwError returned"),
    }
}

/// `processField`'s `.proj` case: the parent's value, elaborated once (or the remapped or
/// existing local variable), bound to `fvarId` as an implementation detail, then
/// [`process_proj_aux`].
#[allow(clippy::too_many_arguments)]
fn process_field_proj(
    m: &mut StructInstM<'_>,
    r#loop: Obj,
    field: lean_types::lean::elab::struct_inst::ExpandedField,
    field_type: Expr,
    fvar_id: lean_types::lean::expr::FVarId,
    val: lean_types::init::prelude::TSyntax,
    parent_struct_name: Name,
    parent_field_name: Name,
) -> Result<Obj> {
    use crate::meta::basic::MetaOps;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::elab::struct_inst::ExpandedFieldApi as _;
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean::local_context::{LocalDecl, LocalDeclApi as _, LocalDeclKind};
    use lean_types::lean::meta::basic::ContextApi as _;
    let field_name = field.name().clone();
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(
            FVarId::cast_ref(a).name(),
            FVarId::cast_ref(b).name(),
        )
    };
    type FVarId = lean_types::lean::expr::FVarId;
    let remap = m.with_state(|s| s.lifted_f_var_remap().clone());
    if let Some((_, v)) =
        slean_rt::containers::tree_map::raw::get_entry(&cmp, &remap, fvar_id.as_obj())
    {
        let fvar_id2 = FVarId::cast_ref(v).clone();
        return process_proj_aux(
            m,
            &r#loop,
            &field_name,
            &field_type,
            &parent_struct_name,
            fvar_id2,
        );
    }
    let lctx = m.inner().inner().ctx().lctx().clone();
    if crate::data::vocab::local_context::contains(&lctx, &fvar_id) {
        return process_proj_aux(
            m,
            &r#loop,
            &field_name,
            &field_type,
            &parent_struct_name,
            fvar_id,
        );
    }
    let pr = get_parent_struct_type(m, parent_struct_name.clone())?;
    let (parent_ty, proj_name_q) = (pr.fst().clone(), pr.snd().clone());
    let parent_val = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m.inner_mut(),
        val.raw().clone(),
        LOption::some(parent_ty.clone()),
        true,
        true,
        LOption::none(),
    )?;
    if let Some(proj_name) = proj_name_q.get() {
        let lctx = m.inner().inner().ctx().lctx().clone();
        use lean_types::lean::elab::info_tree::types::{
            FieldInfo, FieldInfoApi as _, Info, InfoApi as _, InfoTree, InfoTreeApi as _,
        };
        let info = FieldInfo::mk(
            proj_name.clone(),
            parent_field_name.clone(),
            lctx,
            parent_val.clone(),
            field.r#ref().clone(),
        );
        let tree = InfoTree::node(
            Info::of_field_info(info),
            <lean_types::lean::data::persistent_array::PersistentArray<InfoTree> as slean_rt::containers::persistent_array::PersistentArrayExt<InfoTree>>::empty(),
        );
        crate::elab::info_tree::main::push_info_tree(m.inner_mut(), tree);
    }
    let parent_val = m.inner_mut().inner_mut().instantiate_mvars(parent_val);
    if crate::data::vocab::expr::is_fvar(&parent_val) {
        let fvar_id2 = crate::data::vocab::expr::fvar_id_bang(&parent_val);
        let (k, v) = (fvar_id.clone(), fvar_id2.clone());
        m.state().update(|s| {
            let remap = slean_rt::containers::tree_map::raw::insert(
                &cmp,
                s.lifted_f_var_remap().clone(),
                k.into_obj(),
                v.into_obj(),
            );
            s.with_lifted_f_var_remap(remap)
        });
        return process_proj_aux(
            m,
            &r#loop,
            &field_name,
            &field_type,
            &parent_struct_name,
            fvar_id2,
        );
    }
    let parent_struct_name2 =
        slean_init::core_data::init::prelude::name_erase_macro_scopes(&parent_struct_name);
    let decl_name_str = match parent_struct_name2.view() {
        NameView::Str { .. } => {
            format!(
                "__{}",
                crate::data::data::name::get_string_bang(&parent_struct_name2).as_str()
            )
        }
        _ => "__psrc".to_string(),
    };
    let decl_name = crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut().inner_mut().inner_mut(),
        slean_init::core_data::init::prelude::name_mk_simple(lean_obj::LString::new(
            &decl_name_str,
        )),
    )?;
    let decl = LocalDecl::ldecl(
        lean_obj::Nat::small(0),
        fvar_id.clone(),
        decl_name,
        parent_ty,
        parent_val,
        false,
        LocalDeclKind::ImplDetail,
    );
    let fv = {
        use lean_types::lean::expr::ExprApi as _;
        Expr::fvar(fvar_id.clone())
    };
    m.state().update(|s| {
        let v = s.lifted_f_vars().clone().push(fv);
        s.with_lifted_f_vars(v)
    });
    with_existing_local_decls(m, &[decl], |m| {
        process_proj_aux(
            m,
            &r#loop,
            &field_name,
            &field_type,
            &parent_struct_name,
            fvar_id.clone(),
        )
    })
}

static TERM_BY_TACTIC_SI: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "byTactic"]));

/// `processNoField loop fieldName binfo fieldType`: an absent field becomes an instance
/// metavariable, its auto-param tactic's metavariable, or a natural metavariable registered for
/// its default value; then `loop`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.processNoField", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed, repr(x3 = u8))]
pub fn process_no_field(
    m: &mut StructInstM<'_>,
    r#loop: Obj,
    field_name: Name,
    binfo: lean_types::lean::expr::BinderInfo,
    field_type: Expr,
) -> Result<Obj> {
    use lean_types::init::prelude::{ExceptView, SyntaxApi as _};
    use lean_types::lean::elab::term::term_elab_m::{TacticMVarKind, TacticMVarKindApi as _};
    use lean_types::lean::expr::BinderInfo;
    use lean_types::lean::metavar_context::MetavarKind;
    let (n, t) = (field_name.clone(), field_type.clone());
    crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
        crate::m!(
            "processing absent field `",
            crate::data::vocab::message::message_of_name(n),
            "` : ",
            crate::data::vocab::message_format::of_expr_port(t)
        )
    })?;
    if m.ctx().use_defaults() {
        let auto_param_q = crate::data::vocab::expr2::get_auto_param_tactic_q(&field_type);
        let field_type = crate::data::vocab::expr2::consume_type_annotations(field_type.clone());
        if binfo == BinderInfo::InstImplicit {
            let e = add_struct_field_mvar(m, field_name, field_type, MetavarKind::Synthetic)?;
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&e);
            m.state().update(|s| {
                let v = s.inst_m_vars().clone().push(mvar_id);
                s.with_inst_m_vars(v)
            });
            return run(m, &r#loop);
        } else if let Some(ExprView::Const {
            decl_name: tactic_decl,
            ..
        }) = auto_param_q.get().map(|e| e.view())
        {
            let tactic_decl = tactic_decl.clone();
            let core = m.inner().inner().inner();
            let env = core.with_state(|s| {
                use lean_types::lean::core_m::StateApi as _;
                s.env().clone()
            });
            let opts = crate::env::core_m_ops::checked_options(core.ctx());
            let r: lean_types::init::prelude::Except<lean_obj::LString, Syntax> =
                lean_types::init::prelude::Except::from_obj(
                    crate::elab::util::eval_syntax_constant_unsafe(env, &opts, tactic_decl),
                );
            let tactic_syntax = match r.view() {
                ExceptView::Error { a0: err } => {
                    let msg = crate::data::vocab::message_format::string_to_message_data_port(
                        err.clone(),
                    );
                    return Err(throw_struct_inst_error(m, msg));
                }
                ExceptView::Ok { a0 } => a0.clone(),
                _ => unreachable!("Except has two constructors"),
            };
            // `(by $tacticSyntax)`, then every node's info replaced (`rewriteBottomUp`).
            let r#ref = get_ref(m);
            let info0 = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
            let by_atom = Syntax::atom(info0.clone(), lean_obj::LString::new("by"));
            let stx = slean_init::core_data::init::prelude::syntax_node2(
                info0,
                TERM_BY_TACTIC_SI.get().clone(),
                by_atom,
                tactic_syntax,
            );
            let info = crate::data::vocab::syntax::non_canonical_synthetic(
                slean_init::core_data::init::prelude::syntax_get_head_info(&r#ref),
            );
            let stx = crate::elab::app::rewrite_bottom_up_set_info(&info, &stx);
            let field_type = normalize_expr(m, field_type, true)?;
            let struct_name = m.ctx().struct_name().clone();
            let mvar = crate::elab::term::term_elab_m::mk_tactic_mvar(
                m.inner_mut(),
                field_type,
                stx.clone(),
                TacticMVarKind::field_auto_param(field_name.clone(), struct_name),
                false,
            )?;
            crate::elab::term::term_elab_m::add_term_info_prime(
                m.inner_mut(),
                stx,
                mvar.clone(),
                LOption::none(),
                LOption::none(),
                Name::anonymous(),
                false,
                false,
            )?;
            add_struct_field_aux(m, field_name, mvar)?;
            return run(m, &r#loop);
        }
    }
    let field_type = crate::data::vocab::expr2::consume_type_annotations(field_type);
    add_struct_field_mvar(
        m,
        field_name.clone(),
        field_type.clone(),
        MetavarKind::Natural,
    )?;
    let explicit = binfo == BinderInfo::Default;
    m.state().update(|s| {
        let v = s.opt_param_fields().clone().push(lean_types::Prod::new(
            field_name,
            lean_types::Prod::new(field_type, lean_types::Boxed::<bool>::new(explicit)),
        ));
        s.with_opt_param_fields(v)
    });
    run(m, &r#loop)
}

/// The state [`SelfProjs`] reads, from the handle.
fn self_projs_of(m: &StructInstM<'_>) -> SelfProjs {
    m.with_state(|s| SelfProjs {
        names: s.struct_name_set().clone(),
        field_map: s.field_map().clone(),
    })
}

fn opt_pair(p: Option<(Name, Expr)>) -> LOption<lean_types::Prod<Name, Expr>> {
    match p {
        Some((a, b)) => LOption::some(lean_types::Prod::new(a, b)),
        None => LOption::none(),
    }
}

/// `reduceSelfProjs.parentProjInfo?`'s entry.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.reduceSelfProjs.parentProjInfo?", boxed, red_arg(x0 borrowed, x2 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn reduce_self_projs_parent_proj_info_q(
    m: &mut StructInstM<'_>,
    e: &Expr,
) -> Result<LOption<lean_types::Prod<Name, Expr>>> {
    let st = self_projs_of(m);
    Ok(opt_pair(reduce_self_projs_parent_proj_info_in(
        m.inner_mut().inner_mut(),
        &st,
        e,
    )))
}

/// `reduceSelfProjs.withoutParentProj?`'s entry.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.reduceSelfProjs.withoutParentProj?", boxed, red_arg(x0 borrowed, x2 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn reduce_self_projs_without_parent_proj_q(
    m: &mut StructInstM<'_>,
    e: &Expr,
) -> Result<LOption<lean_types::Prod<Name, Expr>>> {
    let st = self_projs_of(m);
    Ok(opt_pair(reduce_self_projs_without_parent_proj_in(
        m.inner_mut().inner_mut(),
        &st,
        e,
    )))
}

/// `reduceSelfProjs.replaceParentProj`'s entry.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.reduceSelfProjs.replaceParentProj",
    boxed
)]
pub fn reduce_self_projs_replace_parent_proj(
    m: &mut StructInstM<'_>,
    self_: &Expr,
    e: Expr,
) -> Result<lean_types::lean::meta::transform::TransformStep> {
    use crate::meta::transform::Step;
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
    let st = self_projs_of(m);
    Ok(
        match reduce_self_projs_replace_parent_proj_in(m.inner_mut().inner_mut(), &st, self_, &e)? {
            Step::Done(e) => TransformStep::done(e),
            Step::Visit(e) => TransformStep::visit(e),
            Step::Continue(e) => TransformStep::r#continue(match e {
                Some(e) => LOption::some(e),
                None => LOption::none(),
            }),
        },
    )
}

static INHABITED: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Inhabited"]));
static INHABITED_DEFAULT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Inhabited", "default"]));

type LOpt = lean_types::lean::data::l_option::LOption<Expr>;

/// `trySynthParent parentName parentTy` in `addParentInstanceFields`: the parent class's
/// instance, else (with `useInhabited`) `default` of its `Inhabited` instance.
fn try_synth_parent(m: &mut StructInstM<'_>, parent_name: &Name, parent_ty: &Expr) -> Result<LOpt> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::data::l_option::{LOptionApi as _, LOptionView};
    use lean_types::lean::expr::ExprApi as _;
    let env = m.inner().inner().inner().env();
    if crate::env::class::is_class(env, parent_name) {
        let r = crate::meta::synth_instance::exports::try_synth_instance(
            m.inner_mut().inner_mut(),
            parent_ty.clone(),
            LOption::none(),
        )?;
        if !matches!(r.view(), LOptionView::None) {
            return Ok(r);
        }
    }
    if m.ctx().use_inhabited() {
        let u = crate::meta::infer_type::exports::get_level(
            m.inner_mut().inner_mut(),
            parent_ty.clone(),
        )?;
        let cls = Expr::app(
            Expr::r#const(
                INHABITED.get().clone(),
                lean_types::List::cons(u.clone(), lean_types::List::nil()),
            ),
            parent_ty.clone(),
        );
        let r = crate::meta::synth_instance::exports::try_synth_instance(
            m.inner_mut().inner_mut(),
            cls,
            LOption::none(),
        )?;
        match r.view() {
            LOptionView::None => {}
            LOptionView::Undef => return Ok(LOpt::undef()),
            LOptionView::Some { a0: inst } => {
                return Ok(LOpt::some(crate::data::vocab::expr::mk_app2(
                    Expr::r#const(
                        INHABITED_DEFAULT.get().clone(),
                        lean_types::List::cons(u, lean_types::List::nil()),
                    ),
                    parent_ty.clone(),
                    inst.clone(),
                )));
            }
            LOptionView::_Phantom(..) => unreachable!(),
        }
    }
    Ok(LOpt::none())
}

/// `trace[Elab.structInst] msg` with a lazily built message.
fn trace_si(m: &mut StructInstM<'_>, msg: impl FnOnce() -> MessageData + 'static) -> Result<()> {
    crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), msg)
}

/// `addParentInstanceFields`: the fields not provided taken from instances of the parents that
/// cover them (in resolution order, all of a parent's fields or none).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.addParentInstanceFields",
    boxed
)]
pub fn add_parent_instance_fields(m: &mut StructInstM<'_>) -> Result<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::data::l_option::LOptionView;
    let struct_name = m.ctx().struct_name().clone();
    let env = m.inner().inner().inner().env();
    let field_names: Vec<Name> =
        crate::env::structure::get_structure_fields_flattened(env, struct_name.clone(), false)
            .iter()
            .cloned()
            .collect();
    let field_views = m.ctx().field_views().clone();
    let has_view = |n: &Name| {
        crate::data::data::name_map::basic::name_map_find_q_as::<
            lean_types::lean::elab::struct_inst::ExpandedField,
        >(field_views.as_obj(), n)
        .get()
        .is_some()
    };
    if field_names.iter().all(has_view) {
        return Ok(());
    }
    let order = get_structure_resolution_order(m, struct_name.clone())?;
    // `getAllParentStructures`: the resolution order without the structure itself (its first
    // occurrence, `Array.erase`).
    let mut parents: Vec<Name> = order.iter().cloned().collect();
    if let Some(i) = parents.iter().position(|n| *n == struct_name) {
        parents.remove(i);
    }
    let env = m.inner().inner().inner().env();
    let parents_to_visit: Vec<Name> = if m.ctx().use_inhabited() {
        parents
    } else {
        parents
            .into_iter()
            .filter(|p| crate::env::class::is_class(env.clone(), p))
            .collect()
    };
    if parents_to_visit.is_empty() {
        return Ok(());
    }
    let allowed_fields: Vec<Name> = field_names
        .iter()
        .filter(|n| !has_view(n))
        .cloned()
        .collect();
    let mut remaining_fields = allowed_fields.clone();
    let mut worklist: std::collections::VecDeque<(Name, Vec<Name>)> = parents_to_visit
        .into_iter()
        .map(|p| (p, Vec::new()))
        .collect();
    let mut deferred: Vec<(Name, Vec<Name>)> = Vec::new();
    while let Some((parent_name, parent_fields)) = worklist.pop_front() {
        let env = m.inner().inner().inner().env();
        let parent_fields: Vec<Name> = if parent_fields.is_empty() {
            crate::env::structure::get_structure_fields_flattened(env, parent_name.clone(), false)
                .iter()
                .cloned()
                .collect()
        } else {
            parent_fields
        };
        if !(remaining_fields.iter().any(|f| parent_fields.contains(f))
            && parent_fields.iter().all(|f| allowed_fields.contains(f)))
        {
            continue;
        }
        let Some(pr) = get_parent_struct_type_q(m, parent_name.clone())?
            .get()
            .cloned()
        else {
            let n = parent_name.clone();
            trace_si(m, move || {
                crate::m!(
                    "could not calculate type for parent `",
                    crate::data::vocab::message_format::of_const_name_port(n, false),
                    "`"
                )
            })?;
            // `deferred := (parentName, parentFields) :: deferred`
            deferred.insert(0, (parent_name, parent_fields));
            continue;
        };
        let parent_ty = pr.fst().clone();
        let r = try_synth_parent(m, &parent_name, &parent_ty)?;
        match r.view() {
            LOptionView::None => {
                let t = parent_ty.clone();
                trace_si(m, move || {
                    crate::m!(
                        "failed to synthesize instance for parent ",
                        crate::data::vocab::message_format::of_expr_port(t)
                    )
                })?;
            }
            LOptionView::Undef => {
                let t = parent_ty.clone();
                trace_si(m, move || {
                    crate::m!(
                        "instance synthesis stuck for parent ",
                        crate::data::vocab::message_format::of_expr_port(t)
                    )
                })?;
                deferred.insert(0, (parent_name, parent_fields));
            }
            LOptionView::Some { a0: inst } => {
                let inst = inst.clone();
                let saved = save_state(m)?;
                let r = (|| -> Result<()> {
                    for parent_field in &parent_fields {
                        let proj = crate::meta::app_builder::exports::mk_projection(
                            m.inner_mut().inner_mut(),
                            inst.clone(),
                            parent_field.clone(),
                        )?;
                        let proj = normalize_expr(m, proj, true)?;
                        let field_map = m.with_state(|s| s.field_map().clone());
                        match crate::data::data::name_map::basic::name_map_find_q_as::<Expr>(
                            &field_map,
                            parent_field,
                        )
                        .get()
                        .cloned()
                        {
                            Some(field_val) => {
                                let meta = m.inner_mut().inner_mut();
                                let proj_type =
                                    crate::meta::imports::infer_type(meta, proj.clone())?;
                                let field_type =
                                    crate::meta::imports::infer_type(meta, field_val.clone())?;
                                if !crate::meta::basic_misc::exports::is_def_eq(
                                    meta,
                                    proj_type,
                                    field_type.clone(),
                                )? {
                                    let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                                        meta,
                                        proj.clone(),
                                        field_type,
                                        LOption::none(),
                                        &lean_obj::LArray::new(),
                                    )?;
                                    let msg = crate::m!(
                                        "parent field `",
                                        crate::data::vocab::message::message_of_name(
                                            parent_field.clone()
                                        ),
                                        "` ",
                                        msg
                                    );
                                    return Err(throw_struct_inst_error(m, msg));
                                }
                                let meta = m.inner_mut().inner_mut();
                                if !crate::meta::basic_misc::exports::is_def_eq(
                                    meta,
                                    proj.clone(),
                                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                                        field_val.clone(),
                                    )),
                                )? {
                                    let msg = crate::m!(
                                        "parent field `",
                                        crate::data::vocab::message::message_of_name(
                                            parent_field.clone()
                                        ),
                                        "`",
                                        crate::data::vocab::message_format::indent_expr_port(
                                            proj.clone()
                                        ),
                                        "\nis not definitionally equal to overlapping field",
                                        crate::data::vocab::message_format::indent_expr_port(
                                            ::lean_obj::Value::from_obj(
                                                ::lean_obj::Value::into_obj(field_val.clone())
                                            )
                                        )
                                    );
                                    return Err(throw_struct_inst_error(m, msg));
                                }
                                let (f, t) = (parent_field.clone(), parent_ty.clone());
                                trace_si(m, move || {
                                    crate::m!(
                                        "field `",
                                        crate::data::vocab::message::message_of_name(f),
                                        "` from parent `",
                                        crate::data::vocab::message_format::of_expr_port(t),
                                        "` is definitionally equal to existing inferred field"
                                    )
                                })?;
                            }
                            None => {
                                let (k, v) = (parent_field.clone(), proj.clone());
                                m.state().update(|s| {
                                    let fm = crate::data::data::name_map::basic::name_map_insert(
                                        s.field_map().clone(),
                                        k,
                                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(v)),
                                    );
                                    s.with_field_map(fm.into_obj())
                                });
                                let (f, t) = (parent_field.clone(), parent_ty.clone());
                                trace_si(m, move || {
                                    crate::m!(
                                        "added inferred field `",
                                        crate::data::vocab::message::message_of_name(f),
                                        "` from parent `",
                                        crate::data::vocab::message_format::of_expr_port(t),
                                        "`"
                                    )
                                })?;
                            }
                        }
                    }
                    Ok(())
                })();
                match r {
                    Ok(()) => {
                        remaining_fields.retain(|f| !parent_fields.contains(f));
                        // `worklist := deferred.reverseAux worklist; deferred := []`
                        for d in deferred.drain(..) {
                            worklist.push_front(d);
                        }
                    }
                    Err(ex)
                        if !(crate::env::exception::is_interrupt(&ex)
                            || crate::env::core_m::is_runtime(ex.clone())) =>
                    {
                        saved_state_restore(m, saved)?;
                        let t = parent_ty.clone();
                        trace_si(m, move || {
                            crate::m!(
                                "failed to use instance for ",
                                crate::data::vocab::message_format::of_expr_port(t),
                                "\n",
                                crate::env::exception::to_message_data(ex)
                            )
                        })?;
                    }
                    Err(ex) => return Err(ex),
                }
            }
            LOptionView::_Phantom(..) => unreachable!(),
        }
    }
    Ok(())
}

/// A pending field of `synthOptParamFields` (`PendingField`): name, type, whether it is
/// required, and its default value with the fields it depends on.
#[derive(Clone)]
struct Pending {
    field_name: Name,
    field_type: Expr,
    required: bool,
    val_q: Option<(
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        Expr,
    )>,
}

impl Pending {
    /// `PendingField.isReady pending hasDep`: a default value whose dependencies all pass.
    fn is_ready(&self, has_dep: impl Fn(&Name) -> bool) -> bool {
        match &self.val_q {
            Some((deps, _)) => {
                slean_rt::containers::tree_map::raw::foldl(deps.as_obj(), true, |acc, k, _| {
                    acc && has_dep(Name::cast_ref(k))
                })
            }
            None => false,
        }
    }

    /// `PendingField.val! pending`.
    fn val_bang(&self) -> Expr {
        use lean_types::lean::elab::struct_inst::{PendingField, PendingFieldApi as _};
        let val_q = match &self.val_q {
            Some((d, v)) => LOption::some(lean_types::Prod::new(d.clone(), v.clone())),
            None => LOption::none(),
        };
        pending_field_val_bang(&PendingField::mk(
            self.field_name.clone(),
            self.field_type.clone(),
            self.required,
            val_q,
        ))
    }
}

/// `synthOptParamFields`: the pending optional-parameter fields solved from their default values
/// (those whose dependencies are solved first, until no progress), after the pending synthetic
/// metavariables; the stuck ones reported by `handleStuck`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.synthOptParamFields",
    boxed
)]
pub fn synth_opt_param_fields(m: &mut StructInstM<'_>) -> Result<()> {
    let opt_param_fields = m.with_state(|s| s.opt_param_fields().clone());
    m.state()
        .update(|s| s.with_opt_param_fields(lean_obj::LArray::new()));
    if opt_param_fields.is_empty() {
        return Ok(());
    }
    let fields_for_msg = opt_param_fields.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            let msgs: Vec<MessageData> = fields_for_msg
                .iter()
                .map(|p| {
                    let required = p.snd().snd().get();
                    let base = crate::m!(
                        "`",
                        crate::data::vocab::message::message_of_name(p.fst().clone()),
                        "`"
                    );
                    MessageData::compose(base, text(if required { "" } else { " (not required)" }))
                })
                .collect();
            Ok(crate::m!(
                "default value synthesis for ",
                crate::data::vocab::message::message_join_sep(
                    lean_types::List::from_vec(msgs),
                    text(", ")
                )
            ))
        },
        move |m| synth_opt_param_fields_body(m, opt_param_fields),
        true,
        "",
    )
}

fn synth_opt_param_fields_body(
    m: &mut StructInstM<'_>,
    opt_param_fields: lean_obj::LArray<
        lean_types::Prod<Name, lean_types::Prod<Expr, lean_types::Boxed<bool>>>,
    >,
) -> Result<()> {
    use lean_types::lean::elab::struct_inst::StructInstContextApi as _;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m.inner_mut())?;
    {
        let field_map = m.with_state(|s| s.field_map().clone());
        trace_si(m, move || {
            let msgs: Vec<MessageData> = slean_rt::containers::tree_map::raw::foldl(
                &field_map,
                Vec::new(),
                |mut acc, k, v| {
                    acc.push(crate::data::vocab::message::nest_d(crate::m!(
                        crate::data::vocab::message::message_of_name(Name::cast_ref(k).clone()),
                        " := ",
                        crate::data::vocab::message_format::of_expr_port(Expr::cast_ref(v).clone())
                    )));
                    acc
                },
            );
            let sep = crate::m!(
                ",",
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::line()
                )
            );
            crate::m!(
                "field values before default value synth:",
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message::message_join_sep(
                        lean_types::List::from_vec(msgs),
                        sep
                    )
                )
            )
        })?;
    }
    let mut pending_fields: Vec<Pending> = Vec::new();
    for p in opt_param_fields.iter() {
        let field_name = p.fst().clone();
        let field_type = p.snd().fst().clone();
        let required = p.snd().snd().get();
        if required || is_field_not_solved_q(m, &field_name)?.get().is_some() {
            let val_q = if m.ctx().use_defaults() {
                get_field_default_value_q(m, field_name.clone())?
            } else {
                LOption::none()
            };
            let val_q = if val_q.get().is_some() {
                val_q
            } else if m.ctx().use_inhabited() {
                get_field_default_value_using_inhabited(m, field_type.clone())?
            } else {
                LOption::none()
            };
            let val_q: Option<(
                lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
                Expr,
            )> = val_q.get().map(|p| (p.fst().clone(), p.snd().clone()));
            {
                let (n, v) = (field_name.clone(), val_q.clone());
                trace_si(m, move || match v {
                    Some((deps, val)) => {
                        let base = crate::m!(
                            "default value for `",
                            crate::data::vocab::message::message_of_name(n),
                            "`:",
                            crate::data::vocab::message_inline::inline_expr(
                                val,
                                lean_obj::Nat::small(30)
                            )
                        );
                        let deps_arr: Vec<Name> = slean_rt::containers::tree_map::raw::foldl(
                            deps.as_obj(),
                            Vec::new(),
                            |mut acc, k, _| {
                                acc.push(Name::cast_ref(k).clone());
                                acc
                            },
                        );
                        let tail = if deps_arr.is_empty() {
                            crate::m!("")
                        } else {
                            let items: Vec<MessageData> = deps_arr
                                .iter()
                                .map(|d| crate::data::vocab::message::message_of_name(d.clone()))
                                .collect();
                            crate::m!(
                                "(depends on fields ",
                                crate::data::vocab::message::message_of_list(
                                    lean_types::List::from_vec(items)
                                ),
                                ")"
                            )
                        };
                        MessageData::compose(base, tail)
                    }
                    None => crate::m!(
                        "no default value for `",
                        crate::data::vocab::message::message_of_name(n),
                        "`"
                    ),
                })?;
            }
            pending_fields.push(Pending {
                field_name,
                field_type,
                required,
                val_q,
            });
        }
    }
    let mut pending_set: Vec<Name> = Vec::new();
    for p in &pending_fields {
        if !pending_set.contains(&p.field_name) {
            pending_set.push(p.field_name.clone());
        }
    }
    while !pending_set.is_empty() {
        let selected_fields: Vec<Pending> = pending_fields
            .iter()
            .filter(|p| p.is_ready(|d| !pending_set.contains(d)))
            .cloned()
            .collect();
        let mut to_remove: Vec<Name> = Vec::new();
        let mut assign_errors: Vec<MessageData> = Vec::new();
        for selected in &selected_fields {
            let selected_val = selected.val_bang();
            if let Some(mvar_id) = is_field_not_solved_q(m, &selected.field_name)?
                .get()
                .cloned()
            {
                let field_type = selected.field_type.clone();
                let meta = m.inner_mut().inner_mut();
                let selected_type = crate::meta::imports::infer_type(meta, selected_val.clone())?;
                if crate::meta::basic_misc::exports::is_def_eq(
                    meta,
                    field_type.clone(),
                    selected_type.clone(),
                )? {
                    if crate::meta::expr_def_eq::exports::checked_assign_impl(
                        meta,
                        mvar_id,
                        selected_val.clone(),
                    )? {
                        to_remove.push(selected.field_name.clone());
                    } else {
                        assign_errors.push(crate::m!(
                            "Occurs check failed: Field `",
                            crate::data::vocab::message::message_of_name(
                                selected.field_name.clone()
                            ),
                            "` of type",
                            crate::data::vocab::message_format::indent_expr_port(field_type),
                            "\ncannot be assigned the default value",
                            crate::data::vocab::message_format::indent_expr_port(selected_val)
                        ));
                    }
                } else {
                    let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                        meta,
                        selected_type,
                        field_type,
                        LOption::none(),
                        &lean_obj::LArray::new(),
                    )?;
                    assign_errors.push(crate::m!(
                        "default value for field `",
                        crate::data::vocab::message::message_of_name(selected.field_name.clone()),
                        "` ",
                        msg
                    ));
                }
            } else {
                if selected.required {
                    for p in pending_fields.iter_mut() {
                        if p.field_name == selected.field_name {
                            p.val_q = None;
                        }
                    }
                }
                to_remove.push(selected.field_name.clone());
            }
        }
        if to_remove.is_empty() {
            return synth_opt_param_fields_handle_stuck_r(m, pending_fields, assign_errors);
        }
        pending_set.retain(|n| !to_remove.contains(n));
        pending_fields.retain(|p| p.val_q.is_none() || !to_remove.contains(&p.field_name));
    }
    Ok(())
}

/// `synthOptParamFields.handleStuck pendingFields assignErrors`: with `unsynthesizedAsMVars`, the
/// unsolved fields' errors registered; otherwise the missing fields reported (with the
/// assignment errors and the solved required fields), as sorries under `errToSorry`.
fn synth_opt_param_fields_handle_stuck_r(
    m: &mut StructInstM<'_>,
    pending_fields: Vec<Pending>,
    assign_errors: Vec<MessageData>,
) -> Result<()> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::elab::struct_inst::{StructInstContextApi as _, StructInstViewApi as _};
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::ExprApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let view_ref = m.ctx().view_().r#ref().clone();
    if m.ctx().unsynthesized_as_m_vars() {
        for p in &pending_fields {
            if let Some(mvar_id) = is_field_not_solved_q(m, &p.field_name)?.get().cloned() {
                register_field_mvar_error(
                    m,
                    &Expr::mvar(mvar_id),
                    view_ref.clone(),
                    p.field_name.clone(),
                )?;
            }
        }
        return Ok(());
    }
    let nl2 = |x: MessageData| crate::m!("\n\n", x);
    let assign_errors_msg = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(assign_errors.into_iter().map(nl2).collect()),
        text(""),
    );
    let mut required_errors: Vec<MessageData> = Vec::new();
    let mut unsolved_fields: Vec<Name> = Vec::new();
    for p in &pending_fields {
        if is_field_not_solved_q(m, &p.field_name)?.get().is_none() {
            if !unsolved_fields.contains(&p.field_name) {
                unsolved_fields.push(p.field_name.clone());
            }
            let field_map = m.with_state(|s| s.field_map().clone());
            let e = name_map_get_bang(&field_map, &p.field_name);
            required_errors.push(crate::m!(
                "Field `",
                crate::data::vocab::message::message_of_name(p.field_name.clone()),
                "` must be explicitly provided; its synthesized value is",
                crate::data::vocab::message_format::indent_expr_port(e)
            ));
        }
    }
    let required_errors_msg = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(required_errors.into_iter().map(nl2).collect()),
        text(""),
    );
    let missing_fields: Vec<&Pending> = pending_fields
        .iter()
        .filter(|p| p.val_q.is_none())
        .collect();
    let missing_fields: Vec<&Pending> = if missing_fields.is_empty() {
        pending_fields.iter().collect()
    } else {
        missing_fields
    };
    let missing: Vec<String> = missing_fields
        .iter()
        .map(|p| {
            format!(
                "`{}`",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    p.field_name.clone(),
                    true
                )
                .as_str()
            )
        })
        .collect();
    let mut values = Vec::new();
    for f in &missing_fields {
        if unsolved_fields.contains(&f.field_name) {
            let field_map = m.with_state(|s| s.field_map().clone());
            values.push(lean_types::Prod::new(
                f.field_name.clone(),
                LOption::some(name_map_get_bang(&field_map, &f.field_name)),
            ));
        } else {
            values.push(lean_types::Prod::new(f.field_name.clone(), LOption::none()));
        }
    }
    let hint = crate::elab::struct_inst_hint::mk_missing_fields_hint(
        m.inner_mut().inner_mut(),
        lean_obj::LArray::from_vec(values),
        view_ref,
    )?;
    let msg = crate::m!(
        "Fields missing: ",
        text(&missing.join(", ")),
        assign_errors_msg,
        required_errors_msg,
        hint
    );
    if m.inner().ctx().err_to_sorry() {
        for p in &pending_fields {
            if let Some(mvar_id) = is_field_not_solved_q(m, &p.field_name)?.get().cloned() {
                let meta = m.inner_mut().inner_mut();
                let ty = meta.get_mvar_decl(&mvar_id)?.r#type().clone();
                let s = crate::meta::sorry::exports::mk_labeled_sorry(meta, ty, true, true)?;
                crate::meta::imports::mvar_id_assign(meta, mvar_id, s)?;
            }
        }
        crate::elab::log::log_error(m, msg)?;
        return Ok(());
    }
    Err(throw_struct_inst_error(m, msg))
}

/// `synthOptParamFields.handleStuck`'s entry.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.synthOptParamFields.handleStuck",
    boxed
)]
pub fn synth_opt_param_fields_handle_stuck(
    m: &mut StructInstM<'_>,
    pending_fields: lean_obj::LArray<lean_types::lean::elab::struct_inst::PendingField>,
    assign_errors: lean_obj::LArray<MessageData>,
) -> Result<()> {
    use lean_types::lean::elab::struct_inst::PendingFieldApi as _;
    let pending: Vec<Pending> = pending_fields
        .iter()
        .map(|p| Pending {
            field_name: p.field_name().clone(),
            field_type: p.field_type().clone(),
            required: p.required(),
            val_q: p.val_q().get().map(|v| (v.fst().clone(), v.snd().clone())),
        })
        .collect();
    synth_opt_param_fields_handle_stuck_r(m, pending, assign_errors.iter().cloned().collect())
}

type MacroContext = lean_types::init::prelude::Context;
type MacroState = lean_types::init::prelude::State;
type MacroException = lean_types::init::prelude::Exception;
type MacroResult<T> = lean_types::init::prelude::Result<MacroException, MacroState, T>;

static STRUCT_INST_FIELD_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstField"]));
static STRUCT_INST_FIELD_DEF_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "structInstFieldDef"]));
static GROUP_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["group"]));

/// `toFieldLHS stx` in `MacroM` (no state change): an array reference, the components of an
/// identifier, or a field index.
fn to_field_lhs_r(
    stx: &Syntax,
) -> core::result::Result<Vec<lean_types::lean::elab::struct_inst::FieldLHS>, MacroException> {
    use lean_types::init::prelude::ExceptionApi as _;
    use lean_types::lean::elab::struct_inst::{FieldLHS, FieldLHSApi as _};
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
        == *STRUCT_INST_ARRAY_REF.get()
    {
        return Ok(vec![FieldLHS::modify_op(stx.clone(), sarg(stx, 1))]);
    }
    let stx = if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
        == *GROUP_KIND.get()
    {
        sarg(stx, 1)
    } else {
        stx.clone()
    };
    if slean_init::core_data::init::prelude::syntax_is_ident(&stx) {
        let comps = crate::data::vocab::syntax::ident_components(stx, &LOption::none());
        return Ok(comps
            .iter()
            .map(|c| FieldLHS::field_name(c.clone()))
            .collect());
    }
    match slean_init::core_data::init::meta::defs::syntax_is_field_idx_q(&stx)
        .get()
        .cloned()
    {
        Some(idx) => Ok(vec![FieldLHS::field_index(stx, idx)]),
        None => Err(MacroException::error(
            stx,
            lean_obj::LString::new("unexpected structure syntax"),
        )),
    }
}

/// `toFieldLHS stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.toFieldLHS",
    boxed
)]
pub fn to_field_lhs(
    stx: Syntax,
    _ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<lean_types::List<lean_types::lean::elab::struct_inst::FieldLHS>> {
    use lean_types::init::prelude::ResultApi as _;
    match to_field_lhs_r(&stx) {
        Ok(v) => MacroResult::ok(lean_types::List::from_vec(v), st),
        Err(e) => MacroResult::error(e, st),
    }
}

/// `mkStructView stx sources`: the view of the (expanded) fields `lval := val` of the structure
/// instance notation.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.mkStructView",
    boxed
)]
pub fn mk_struct_view(
    stx: Syntax,
    sources: lean_types::lean::elab::struct_inst::SourcesView,
    _ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<lean_types::lean::elab::struct_inst::StructInstView> {
    use lean_types::init::prelude::{ExceptionApi as _, ResultApi as _};
    use lean_types::lean::elab::struct_inst::{
        FieldView, FieldViewApi as _, StructInstView, StructInstViewApi as _,
    };
    let is = |s: &Syntax, k: &'static LeanLazy<Name>| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k.get())
    };
    let null = |s: &Syntax, n: usize| {
        slean_init::core_data::init::prelude::syntax_matches_null(
            s.clone(),
            &lean_obj::Nat::small(n),
        )
    };
    let mut fields = Vec::new();
    for field_stx in
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&sarg(&sarg(&stx, 2), 0))
            .iter()
    {
        // `(Parser.Term.structInstField| $lval:structInstLVal := $val)`
        let lval = sarg(field_stx, 0);
        let rest = sarg(field_stx, 1);
        let def = sarg(&rest, 2);
        if !(is(field_stx, &STRUCT_INST_FIELD_KIND)
            && is(&lval, &STRUCT_INST_LVAL)
            && null(&rest, 3)
            && null(&sarg(&rest, 0), 0)
            && null(&sarg(&rest, 1), 0)
            && is(&def, &STRUCT_INST_FIELD_DEF_KIND)
            && null(&sarg(&def, 1), 0))
        {
            return MacroResult::error(MacroException::unsupported_syntax(), st);
        }
        let mut lhs = match to_field_lhs_r(&sarg(&lval, 0)) {
            Ok(v) => v,
            Err(e) => return MacroResult::error(e, st),
        };
        let mut rest_lhs: Vec<lean_types::lean::elab::struct_inst::FieldLHS> = Vec::new();
        let more = slean_init::core_data::init::prelude::syntax_get_args(&sarg(&lval, 1));
        for s in more.iter().collect::<Vec<_>>().into_iter().rev() {
            match to_field_lhs_r(s) {
                Ok(mut v) => {
                    v.extend(rest_lhs);
                    rest_lhs = v;
                }
                Err(e) => return MacroResult::error(e, st),
            }
        }
        lhs.extend(rest_lhs);
        let val = lean_types::init::prelude::TSyntax::from_obj(sarg(&def, 2).into_obj());
        fields.push(FieldView::mk(
            field_stx.clone(),
            lean_types::List::from_vec(lhs),
            val,
        ));
    }
    MacroResult::ok(
        StructInstView::mk(stx, lean_obj::LArray::from_vec(fields), sources),
        st,
    )
}

/// `getStructName.throwUnknownExpectedType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getStructName.throwUnknownExpectedType",
    boxed
)]
pub fn get_struct_name_throw_unknown_expected_type(
    m: &mut lean_types::monad::TermM<'_>,
) -> Result<lean_types::Prod<Name, LOption<Expr>>> {
    let msg = text("invalid {...} notation, expected type is not known");
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `getStructName.throwUnexpectedExpectedType type kind`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getStructName.throwUnexpectedExpectedType",
    boxed
)]
pub fn get_struct_name_throw_unexpected_expected_type(
    m: &mut lean_types::monad::TermM<'_>,
    r#type: Expr,
    kind: lean_obj::LString,
) -> Result<lean_types::Prod<Name, LOption<Expr>>> {
    use crate::meta::basic::MetaOps;
    let ty = m.inner_mut().instantiate_mvars(r#type);
    if crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn(&ty)) {
        return get_struct_name_throw_unknown_expected_type(m);
    }
    let msg = crate::m!(
        "invalid {...} notation, ",
        text(kind.as_str()),
        " type is not of the form (C ...)",
        crate::data::vocab::message_format::indent_expr_port(ty)
    );
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `getStructName.useSource ()`: the first explicit source's structure, else the error for the
/// expected type.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.getStructName.useSource", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_struct_name_use_source(
    m: &mut lean_types::monad::TermM<'_>,
    expected_type_q: LOption<Expr>,
    source_view: &lean_types::lean::elab::struct_inst::SourcesView,
    _unit: Obj,
) -> Result<lean_types::Prod<Name, LOption<Expr>>> {
    use lean_types::lean::elab::struct_inst::{ExplicitSourceViewApi as _, SourcesViewApi as _};
    if let Some(first) = source_view.explicit().iter().next() {
        return Ok(lean_types::Prod::new(
            first.struct_name().clone(),
            LOption::none(),
        ));
    }
    match expected_type_q.get().cloned() {
        Some(t) => {
            get_struct_name_throw_unexpected_expected_type(m, t, lean_obj::LString::new("expected"))
        }
        None => get_struct_name_throw_unknown_expected_type(m),
    }
}

static LET_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "let"]));
static LET_CONFIG_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static LET_DECL_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static LET_ID_DECL_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static LET_ID_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));
static SRC_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["__src"]));

/// `expandNonAtomicExplicitSources.isSuitableLocalIdent term`: a local variable whose type is not
/// a `∀` (no implicit arguments to evaluate again).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.expandNonAtomicExplicitSources.isSuitableLocalIdent",
    boxed
)]
pub fn expand_non_atomic_explicit_sources_is_suitable_local_ident(
    m: &mut lean_types::monad::TermM<'_>,
    term: Syntax,
) -> Result<bool> {
    let Some(fvar) = crate::elab::term::term_elab_m::is_local_ident_q(m, term)?
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    let ty = crate::meta::imports::infer_type(m.inner_mut(), fvar)?;
    let ty = crate::meta::imports::whnf(m.inner_mut(), ty)?;
    Ok(!crate::data::vocab::expr::is_forall(&ty))
}

/// `expandNonAtomicExplicitSources.go stx sources sourcesNew`: each source that is not a suitable
/// local variable bound by `let __src := source;` around the notation, which then uses `__src`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.expandNonAtomicExplicitSources.go",
    boxed
)]
pub fn expand_non_atomic_explicit_sources_go(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
    sources: lean_types::List<Syntax>,
    sources_new: lean_obj::LArray<Syntax>,
) -> Result<Syntax> {
    let mut rest: Vec<Syntax> = sources.iter().cloned().collect();
    rest.reverse();
    go_r(m, &stx, rest, sources_new)
}

/// [`expand_non_atomic_explicit_sources_go`] over the remaining sources, last first.
fn go_r(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    mut rest_rev: Vec<Syntax>,
    sources_new: lean_obj::LArray<Syntax>,
) -> Result<Syntax> {
    use lean_types::init::prelude::{SubstringRaw, SubstringRawApi as _, SyntaxApi as _};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let Some(source) = rest_rev.pop() else {
        let sources = slean_init::core_data::init::meta::defs::syntax_mk_sep(
            &sources_new,
            slean_init::core_data::init::prelude::mk_atom_from(
                stx,
                lean_obj::LString::new(", "),
                false,
            ),
        );
        let one = lean_obj::Nat::small(1);
        let zero = lean_obj::Nat::small(0);
        let a1 = slean_init::core_data::init::syntax::syntax_set_arg(sarg(stx, 1), &zero, sources);
        return Ok(slean_init::core_data::init::syntax::syntax_set_arg(
            stx.clone(),
            &one,
            a1,
        ));
    };
    if expand_non_atomic_explicit_sources_is_suitable_local_ident(m, source.clone())? {
        return go_r(m, stx, rest_rev, sources_new.push(source));
    }
    crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
        let core_ctx = m.inner().inner().ctx().clone();
        let info =
            slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
        let cold = core_ctx.to_cold();
        let raw = SubstringRaw::mk(
            lean_obj::LString::new("__src"),
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(0).into_obj()),
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(5).into_obj()),
        );
        let val = slean_init::core_data::init::prelude::add_macro_scope(
            cold.quot_context().clone(),
            SRC_NAME.get().clone(),
            cold.curr_macro_scope().clone(),
        );
        let source_new = Syntax::ident(info.clone(), raw, val, lean_types::List::nil());
        let r = go_r(m, stx, rest_rev, sources_new.push(source_new.clone()))?;
        let node = |k: &Name, args: Vec<Syntax>| {
            Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
        };
        let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
        let empty = node(NULL_KIND.get(), vec![]);
        let let_id_decl = node(
            LET_ID_DECL_KIND.get(),
            vec![
                node(LET_ID_KIND.get(), vec![source_new]),
                empty.clone(),
                empty.clone(),
                atom(":="),
                source,
            ],
        );
        Ok(node(
            LET_KIND.get(),
            vec![
                atom("let"),
                node(LET_CONFIG_KIND.get(), vec![empty]),
                node(LET_DECL_KIND.get(), vec![let_id_decl]),
                atom(";"),
                r,
            ],
        ))
    })
}

/// `expandNonAtomicExplicitSources stx`: for `{ s₁, …, sₙ with … }` with a source that is not a
/// local variable, the notation with such sources bound by `let __src := sᵢ`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.expandNonAtomicExplicitSources",
    boxed
)]
pub fn expand_non_atomic_explicit_sources(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
) -> Result<LOption<Syntax>> {
    let sources_opt = sarg(&stx, 1);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&sources_opt) {
        return Ok(LOption::none());
    }
    let sources = sarg(&sources_opt, 0);
    if slean_init::core_data::init::prelude::syntax_is_missing(&sources) {
        return Err(crate::elab::exception::abort_term_exception());
    }
    let sources = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&sources);
    let mut all_local = true;
    for source in sources.iter() {
        if crate::elab::term::term_elab_m::is_local_ident_q(m, source.clone())?
            .get()
            .is_none()
        {
            all_local = false;
            break;
        }
    }
    if all_local {
        return Ok(LOption::none());
    }
    if sources
        .iter()
        .any(slean_init::core_data::init::prelude::syntax_is_missing)
    {
        return Err(crate::elab::exception::abort_term_exception());
    }
    let mut rest: Vec<Syntax> = sources.iter().cloned().collect();
    rest.reverse();
    Ok(LOption::some(go_r(m, &stx, rest, lean_obj::LArray::new())?))
}

/// The `hygieneInfo` of a quotation in this file: the namespaces open at it (`Lean.Elab.Term.
/// StructInst`, `Lean.TSyntax.Compat`, `Lean.Meta`) preresolved on an empty identifier.
fn struct_inst_hygiene_info(q: &crate::elab::quot::Quot) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
    let ns = |parts: &[&str]| Preresolved::namespace(name_of(parts));
    let id = q.ident_pre(
        "",
        Name::anonymous(),
        vec![
            ns(&["Lean", "Elab", "Term", "StructInst"]),
            ns(&["Lean", "TSyntax", "Compat"]),
            ns(&["Lean", "Meta"]),
        ],
    );
    q.node(name_of(&["hygieneInfo"]), vec![id])
}

/// `($e : $ty)` in this file.
fn struct_inst_type_ascription(q: &crate::elab::quot::Quot, e: Syntax, ty: Syntax) -> Syntax {
    let lparen = q.node(
        name_of(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![q.atom("("), struct_inst_hygiene_info(q)],
    );
    q.node(
        name_of(&["Lean", "Parser", "Term", "typeAscription"]),
        vec![lparen, e, q.atom(":"), q.null(vec![ty]), q.atom(")")],
    )
}

/// Transforms structure instances such as `{ x := 0 : Foo }` into `({ x := 0 } : Foo)`.
/// Structure instance notation makes use of the expected type.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.structInst",
    decl = "Lean.Elab.Term.StructInst.expandStructInstExpectedType",
    lean_src = "Lean/Elab/StructInst.lean:28",
    doc,
    range = "28:45-35:28",
    selection = "28:49-28:77"
)]
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.expandStructInstExpectedType", boxed)]
pub fn expand_struct_inst_expected_type(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, SourceInfoApi as _, SyntaxApi as _,
    };
    let expected_arg = sarg(&stx, 4);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&expected_arg) {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let expected = sarg(&expected_arg, 1);
    let null = Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        NULL_KIND.get().clone(),
        lean_obj::LArray::new(),
    );
    let stx_new =
        slean_init::core_data::init::syntax::syntax_set_arg(stx, &lean_obj::Nat::small(4), null);
    let q = crate::elab::quot::Quot::new(
        ctx.r#ref(),
        ctx.quot_context().clone(),
        ctx.curr_macro_scope().clone(),
    );
    MacroResult::ok(struct_inst_type_ascription(&q, stx_new, expected), st)
}

/// `mkStructInstField lval binders type? isPrivate val`: the field `lval := val`, its value
/// ascribed, marked private, and abstracted over the binders as asked.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.mkStructInstField",
    boxed
)]
pub fn mk_struct_inst_field(
    lval: lean_types::init::prelude::TSyntax,
    binders: &Obj,
    type_q: LOption<lean_types::init::prelude::TSyntax>,
    is_private: bool,
    val: lean_types::init::prelude::TSyntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<lean_types::init::prelude::TSyntax> {
    use lean_types::init::prelude::{ContextApi as _, ResultApi as _};
    let lval = Syntax::from_obj(lval.into_obj());
    let binders: lean_obj::LArray<Syntax> = lean_obj::LArray::<Syntax>::cast_ref(binders).clone();
    let type_q: LOption<Syntax> = LOption::from_obj(type_q.into_obj());
    let val = Syntax::from_obj(val.into_obj());
    let q = crate::elab::quot::Quot::new(
        ctx.r#ref(),
        ctx.quot_context().clone(),
        ctx.curr_macro_scope().clone(),
    );
    let mut val = val;
    if let Some(ty) = type_q.get().cloned() {
        val = struct_inst_type_ascription(&q, val, ty);
    }
    if is_private {
        val = q.node(
            name_of(&["Lean", "Parser", "Term", "privateDecl"]),
            vec![q.atom("private_decl%"), val],
        );
    }
    if !binders.is_empty() {
        // HACK (as in Lean): `fun` over `structInstFieldBinder`s.
        let basic = q.node(
            name_of(&["Lean", "Parser", "Term", "basicFun"]),
            vec![
                q.null(binders.iter().cloned().collect()),
                q.null(vec![]),
                q.atom("=>"),
                val,
            ],
        );
        val = q.node(
            name_of(&["Lean", "Parser", "Term", "fun"]),
            vec![q.atom("fun"), basic],
        );
    }
    let def = q.node(
        STRUCT_INST_FIELD_DEF_KIND.get().clone(),
        vec![q.atom(":="), q.null(vec![]), val],
    );
    let rest = q.null(vec![q.null(vec![]), q.null(vec![]), def]);
    let field = q.node(STRUCT_INST_FIELD_KIND.get().clone(), vec![lval, rest]);
    MacroResult::ok(
        lean_types::init::prelude::TSyntax::from_obj(field.into_obj()),
        st,
    )
}

/// Expands fields.
/// * Abbreviations. Example: `{ x }` expands to `{ x := x }`.
/// * Equations. Example: `{ f | 0 => 0 | n + 1 => n }` expands to `{ f := fun x => match x with | 0 => 0 | n + 1 => n }`.
/// * Binders and types. Example: `{ f n : Nat := n + 1 }` expands to `{ f := fun n => (n + 1 : Nat) }`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.structInst",
    decl = "Lean.Elab.Term.StructInst.expandStructInstFields",
    lean_src = "Lean/Elab/StructInst.lean:123",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.expandStructInstFields", boxed)]
pub fn expand_struct_inst_fields(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{ExceptionApi as _, ResultApi as _, ResultView};
    let struct_inst_fields = sarg(&stx, 2);
    let fields =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&sarg(&struct_inst_fields, 0));
    let mut st = st;
    let mut fields_q: Vec<Option<Syntax>> = Vec::new();
    for f in fields.iter() {
        let r = expand_struct_inst_field(f.clone(), ctx, st);
        match r.view() {
            ResultView::Ok { a0, a1 } => {
                fields_q.push(a0.get().cloned());
                st = a1.clone();
            }
            ResultView::Error { a0, a1 } => return MacroResult::error(a0.clone(), a1.clone()),
            _ => unreachable!("EStateM.Result has two constructors"),
        }
    }
    if fields_q.iter().all(|f| f.is_none()) {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let fields: Vec<Syntax> = fields_q
        .into_iter()
        .zip(fields.iter())
        .map(|(n, o)| n.unwrap_or_else(|| o.clone()))
        .collect();
    let sep = slean_init::core_data::init::meta::defs::syntax_mk_sep(
        &lean_obj::LArray::from_vec(fields),
        slean_init::core_data::init::prelude::mk_atom_from(
            &stx,
            lean_obj::LString::new(", "),
            false,
        ),
    );
    let struct_inst_fields = slean_init::core_data::init::syntax::syntax_set_arg(
        struct_inst_fields,
        &lean_obj::Nat::small(0),
        sep,
    );
    MacroResult::ok(
        slean_init::core_data::init::syntax::syntax_set_arg(
            stx,
            &lean_obj::Nat::small(2),
            struct_inst_fields,
        ),
        st,
    )
}

/// `elabStructInst stx expectedType?`: the structure instance notation, its non-atomic sources
/// bound first, an array update elaborated by `elabModifyOp`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.structInst",
    decl = "Lean.Elab.Term.StructInst.elabStructInst",
    lean_src = "Lean/Elab/StructInst.lean:948",
    range = "948:32-958:52",
    selection = "948:36-948:50"
)]
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.elabStructInst", boxed)]
pub fn elab_struct_inst(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if let Some(stx_new) = expand_non_atomic_explicit_sources(m, stx.clone())?
        .get()
        .cloned()
    {
        let (s, e) = (
            lean_obj::Shared::new(stx_new.clone()),
            lean_obj::Shared::new(expected_type_q.clone()),
        );
        let x = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
            0,
            move |m, _| {
                crate::elab::term::term_elab_m::elab_term(
                    m,
                    s.get().clone(),
                    e.get().clone(),
                    true,
                    true,
                )
                .map(|e| e.into_obj())
                .map_err(|ex| ex.into_obj())
            },
        );
        return crate::elab::log::term_with_macro_expansion(m, stx, stx_new, x.into_obj())
            .map(Expr::from_obj);
    }
    let sources_view = get_struct_sources(m, &stx)?;
    if let Some(modify_op) = is_modify_op_q(m, &stx)?.get().cloned() {
        let op = modify_op.clone();
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            MessageData::compose(
                text("modifyOp: "),
                crate::data::vocab::message_format::of_syntax(op),
            )
        })?;
        return elab_modify_op(m, stx, modify_op, &sources_view, expected_type_q);
    }
    let r = get_struct_name(m, expected_type_q, &sources_view)?;
    let (struct_name, struct_type_q) = (r.fst().clone(), r.snd().clone());
    let mk = {
        let (s, sv) = (
            lean_obj::Shared::new(stx.clone()),
            lean_obj::Shared::new(sources_view.clone()),
        );
        crate::elab::port_util::closure_fn(2, move |args: Vec<Obj>| {
            let mut args = args.into_iter();
            let ctx = MacroContext::from_obj(args.next().expect("macro context"));
            let st = MacroState::from_obj(args.next().expect("macro state"));
            mk_struct_view(s.get().clone(), sv.get().clone(), &ctx, st).into_obj()
        })
    };
    let s = lean_types::lean::elab::struct_inst::StructInstView::from_obj(
        crate::elab::util::lift_macro_m(m, &mk.into_obj())?,
    );
    let sn = struct_name.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, res: &Result<Expr>| {
            let head = MessageData::compose(
                text("structure instance elaboration for `"),
                crate::data::vocab::message_format::of_const_name_port(sn, false),
            );
            Ok(match res {
                Ok(e) => MessageData::compose(
                    MessageData::compose(head, text("`:")),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                    ),
                ),
                Err(ex) => MessageData::compose(
                    MessageData::compose(head, text("` failed: ")),
                    crate::env::exception::to_message_data(ex.clone()),
                ),
            })
        },
        move |m| {
            let sv = s.clone();
            crate::core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
                MessageData::compose(
                    text("StructInstView:"),
                    crate::data::vocab::message::indent_d(crate::elab::struct_inst::format_struct(
                        sv,
                    )),
                )
            })?;
            crate::elab::synthetic_m_vars::with_synthesize(
                m,
                |m| elab_struct_inst_view(m, s, struct_name, struct_type_q),
                0,
            )
        },
        true,
        "",
    )
}

/// `expandStructInstField stx`: a field with binders, a type, a `private` marker or match
/// alternatives (or an abbreviation `x`) rewritten as `lval := val`; `none` for a field already
/// in that form.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.expandStructInstField",
    boxed
)]
pub fn expand_struct_inst_field(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<LOption<Syntax>> {
    use lean_types::init::prelude::{ContextApi as _, ResultApi as _, ResultView};
    let unsupported = |st: MacroState| MacroResult::error(MacroException::unsupported_syntax(), st);
    let term = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
    let is = |s: &Syntax, k: &Name| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
    };
    let null_n = |s: &Syntax, n: u64| {
        slean_init::core_data::init::prelude::syntax_matches_null(
            s.clone(),
            &lean_obj::Nat::small(n as usize),
        )
    };
    if !is(&stx, &term("structInstField")) {
        return unsupported(st);
    }
    let lval = sarg(&stx, 0);
    if !is(&lval, &term("structInstLVal")) {
        return unsupported(st);
    }
    // `withRef stx`
    let ctx = ctx
        .clone()
        .with_ref(slean_init::core_data::init::prelude::replace_ref(
            &stx,
            ctx.r#ref(),
        ));
    let ctx = &ctx;
    let some =
        |r: MacroResult<lean_types::init::prelude::TSyntax>| -> MacroResult<LOption<Syntax>> {
            match r.view() {
                ResultView::Ok { a0, a1 } => MacroResult::ok(
                    LOption::some(Syntax::from_obj(a0.clone().into_obj())),
                    a1.clone(),
                ),
                ResultView::Error { a0, a1 } => MacroResult::error(a0.clone(), a1.clone()),
                _ => unreachable!("EStateM.Result has two constructors"),
            }
        };
    let opt = sarg(&stx, 1);
    if null_n(&opt, 3) {
        let (binders, ty, decl) = (sarg(&opt, 0), sarg(&opt, 1), sarg(&opt, 2));
        // `$_:structInstLVal := $_`: already expanded.
        if null_n(&binders, 0)
            && null_n(&ty, 0)
            && is(&decl, &term("structInstFieldDef"))
            && null_n(&sarg(&decl, 1), 0)
        {
            return MacroResult::ok(LOption::none(), st);
        }
        let binders = slean_init::core_data::init::prelude::syntax_get_args(&binders);
        let ty_q: LOption<lean_types::init::prelude::TSyntax> =
            if slean_init::core_data::init::meta::defs::syntax_is_none(&ty) {
                LOption::none()
            } else if null_n(&ty, 1) && is(&sarg(&ty, 0), &term("typeSpec")) {
                LOption::some(lean_types::init::prelude::TSyntax::from_obj(
                    sarg(&sarg(&ty, 0), 1).into_obj(),
                ))
            } else {
                return unsupported(st);
            };
        // `$[private%$privateTk?]?` at `decl[i]`.
        let private_at = |i: u64| -> Option<bool> {
            let p = sarg(&decl, i);
            if slean_init::core_data::init::meta::defs::syntax_is_none(&p) {
                Some(false)
            } else if null_n(&p, 1) {
                Some(true)
            } else {
                None
            }
        };
        let lval_t = lean_types::init::prelude::TSyntax::from_obj(lval.clone().into_obj());
        if is(&decl, &term("structInstFieldDef")) {
            let Some(is_private) = private_at(1) else {
                return unsupported(st);
            };
            let val = lean_types::init::prelude::TSyntax::from_obj(sarg(&decl, 2).into_obj());
            return some(mk_struct_inst_field(
                lval_t,
                binders.as_obj(),
                ty_q,
                is_private,
                val,
                ctx,
                st,
            ));
        }
        if is(&decl, &term("structInstFieldEqns")) {
            let Some(is_private) = private_at(0) else {
                return unsupported(st);
            };
            let alts = sarg(&decl, 1);
            if !is(&alts, &term("matchAlts")) {
                return unsupported(st);
            }
            let r = crate::elab::binders::expand_match_alts_into_match(&stx, alts, false, ctx, st);
            return match r.view() {
                ResultView::Ok { a0, a1 } => some(mk_struct_inst_field(
                    lval_t,
                    binders.as_obj(),
                    ty_q,
                    is_private,
                    lean_types::init::prelude::TSyntax::from_obj(a0.clone().into_obj()),
                    ctx,
                    a1.clone(),
                )),
                ResultView::Error { a0, a1 } => MacroResult::error(a0.clone(), a1.clone()),
                _ => unreachable!("EStateM.Result has two constructors"),
            };
        }
        return unsupported(st);
    }
    if null_n(&opt, 0) {
        // An abbreviation: `x` stands for `x := x`.
        let id = sarg(&lval, 0);
        if is(&id, &name_of(&["ident"])) && null_n(&sarg(&lval, 1), 0) {
            let lval_t = lean_types::init::prelude::TSyntax::from_obj(lval.into_obj());
            let empty: lean_obj::LArray<Syntax> = lean_obj::LArray::from_vec(vec![]);
            let id_t = lean_types::init::prelude::TSyntax::from_obj(id.into_obj());
            return some(mk_struct_inst_field(
                lval_t,
                empty.as_obj(),
                LOption::none(),
                false,
                id_t,
                ctx,
                st,
            ));
        }
        let r = slean_init::core_data::init::prelude::replace_ref(&lval, ctx.r#ref());
        return MacroResult::error(
            MacroException::error(
                r,
                lean_obj::LString::new(
                    "unsupported structure instance field abbreviation, expecting identifier",
                ),
            ),
            st,
        );
    }
    unsupported(st)
}

// ---- the `ToMessageData` instances of the views and the expanded fields (trace messages) ----

fn fmt_text(s: &str) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(s)))
}

fn fmt_line() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::line())
}

/// `m!",{Format.line}"`.
fn comma_line() -> MessageData {
    MessageData::compose(text(","), fmt_line())
}

/// `toMessageData` of a `FieldLHS` (`instToMessageDataFieldLHS`).
pub fn field_lhs_message(lhs: &lean_types::lean::elab::struct_inst::FieldLHS) -> MessageData {
    use lean_types::lean::elab::struct_inst::FieldLHSView;
    match lhs.view() {
        FieldLHSView::FieldName { ident } => crate::data::vocab::message::message_of_name(
            slean_init::core_data::init::prelude::syntax_get_id(ident),
        ),
        FieldLHSView::ParentFieldName { name, .. } => {
            crate::data::vocab::message::message_of_name(name.clone())
        }
        FieldLHSView::FieldIndex { idx, .. } => fmt_text(&idx.to_string()),
        FieldLHSView::ModifyOp { index, .. } => MessageData::compose(
            MessageData::compose(
                text("["),
                crate::data::vocab::message_format::of_syntax(index.clone()),
            ),
            text("]"),
        ),
        _ => unreachable!(),
    }
}

/// `instToMessageDataFieldLHS`'s method.
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.instToMessageDataFieldLHS._lam_0")]
pub fn inst_to_message_data_field_lhs_lam_0(lhs: Obj) -> Obj {
    field_lhs_message(&lean_types::lean::elab::struct_inst::FieldLHS::from_obj(
        lhs,
    ))
    .into_obj()
}

/// `instToMessageDataFieldView`'s method: `formatField`.
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.instToMessageDataFieldView._private_1")]
pub fn inst_to_message_data_field_view_private_1(
    field: lean_types::lean::elab::struct_inst::FieldView,
) -> MessageData {
    format_field(field)
}

/// `instToMessageDataStructInstView`'s method: `formatStruct`.
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.instToMessageDataStructInstView._private_1")]
pub fn inst_to_message_data_struct_inst_view_private_1(
    view: lean_types::lean::elab::struct_inst::StructInstView,
) -> MessageData {
    format_struct(view)
}

/// `formatField field`: `lhs₁ . lhs₂ :=⏎val`, nested.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.formatField")]
pub fn format_field(field: lean_types::lean::elab::struct_inst::FieldView) -> MessageData {
    use lean_types::lean::elab::struct_inst::FieldViewApi as _;
    let lhs: Vec<MessageData> = field.lhs().iter().map(field_lhs_message).collect();
    let m = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(lhs),
        fmt_text(" . "),
    );
    let m = MessageData::compose(MessageData::compose(m, fmt_text(" :=")), fmt_line());
    let m = MessageData::compose(
        m,
        crate::data::vocab::message_format::of_syntax(Syntax::from_obj(
            field.val().clone().into_obj(),
        )),
    );
    crate::data::vocab::message::nest_d(m)
}

/// The explicit sources `s₁,⏎s₂ with⏎`, grouped and nested (`m!""` when there are none).
fn explicit_sources_message(
    sources: &lean_obj::LArray<lean_types::lean::elab::struct_inst::ExplicitSourceView>,
) -> MessageData {
    use lean_types::lean::elab::struct_inst::ExplicitSourceViewApi as _;
    if sources.is_empty() {
        return text("");
    }
    let srcs: Vec<MessageData> = sources
        .iter()
        .map(|s| crate::data::vocab::message_format::of_expr_port(s.fvar().clone()))
        .collect();
    let m = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(srcs),
        comma_line(),
    );
    let m = MessageData::compose(MessageData::compose(m, fmt_text(" with")), fmt_line());
    crate::data::vocab::message::nest_d(MessageData::group(m))
}

/// `formatStruct view`: `{ sources with fields .. }`.
#[lean_obj::lean_export("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.formatStruct")]
pub fn format_struct(view: lean_types::lean::elab::struct_inst::StructInstView) -> MessageData {
    use lean_types::lean::elab::struct_inst::{SourcesViewApi as _, StructInstViewApi as _};
    let fields: Vec<MessageData> = view
        .fields()
        .iter()
        .map(|f| format_field(f.clone()))
        .collect();
    let fields_fmt = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(fields),
        comma_line(),
    );
    let implicit_fmt = if view.sources().implicit().get().is_some() {
        MessageData::compose(fmt_line(), text(".."))
    } else {
        fmt_text("")
    };
    let explicit = explicit_sources_message(view.sources().explicit());
    crate::data::vocab::message::message_bracket(
        lean_obj::LString::new("{ "),
        MessageData::compose(MessageData::compose(explicit, fields_fmt), implicit_fmt),
        lean_obj::LString::new(" }"),
    )
}

/// `toMessageData` of an `ExpandedFieldVal`.
fn expanded_field_val_message(
    val: &lean_types::lean::elab::struct_inst::ExpandedFieldVal,
) -> MessageData {
    use lean_types::lean::elab::struct_inst::ExpandedFieldValView;
    let stx_msg = |s: &lean_types::init::prelude::TSyntax| {
        crate::data::vocab::message_format::of_syntax(Syntax::from_obj(s.clone().into_obj()))
    };
    match val.view() {
        ExpandedFieldValView::Term { stx } => MessageData::compose(text("term: "), stx_msg(stx)),
        ExpandedFieldValView::Proj {
            stx,
            parent_struct_name,
            parent_field_name,
            ..
        } => {
            let m = MessageData::compose(
                text("proj `"),
                crate::data::vocab::message::message_of_name(parent_field_name.clone()),
            );
            let m = MessageData::compose(m, text("` of `"));
            let m = MessageData::compose(
                m,
                crate::data::vocab::message_format::of_const_name_port(
                    parent_struct_name.clone(),
                    false,
                ),
            );
            let m = MessageData::compose(m, text("`: "));
            MessageData::compose(m, stx_msg(stx))
        }
        ExpandedFieldValView::Source { fvar } => MessageData::compose(
            text("source: "),
            crate::data::vocab::message_format::of_expr_port(fvar.clone()),
        ),
        ExpandedFieldValView::Nested {
            field_views,
            sources,
            ..
        } => {
            let fields: Vec<MessageData> = field_views
                .iter()
                .map(|f| format_field(f.clone()))
                .collect();
            let fields_fmt = crate::data::vocab::message::message_join_sep(
                lean_types::List::from_vec(fields),
                comma_line(),
            );
            let explicit = explicit_sources_message(sources);
            let body = crate::data::vocab::message::message_bracket(
                lean_obj::LString::new("{ "),
                MessageData::compose(explicit, fields_fmt),
                lean_obj::LString::new(" }"),
            );
            MessageData::compose(MessageData::compose(text("nested"), fmt_line()), body)
        }
        _ => unreachable!(),
    }
}

/// `instToMessageDataExpandedFieldVal`'s source projection (`(·.fvar)`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedFieldVal._lam_0"
)]
pub fn inst_to_message_data_expanded_field_val_lam_0(s: Obj) -> Obj {
    use lean_types::lean::elab::struct_inst::ExplicitSourceViewApi as _;
    let s = lean_types::lean::elab::struct_inst::ExplicitSourceView::from_obj(s);
    crate::data::vocab::message_format::of_expr_port(s.fvar().clone()).into_obj()
}

/// `instToMessageDataExpandedFieldVal`'s method (its first argument the source projection).
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedFieldVal._lam_1"
)]
pub fn inst_to_message_data_expanded_field_val_lam_1(_fvar_of: Obj, val: Obj) -> Obj {
    expanded_field_val_message(
        &lean_types::lean::elab::struct_inst::ExpandedFieldVal::from_obj(val),
    )
    .into_obj()
}

/// `instToMessageDataExpandedField`'s method: ``field `x` is val``.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedField._lam_1"
)]
pub fn inst_to_message_data_expanded_field_lam_1(_fvar_of: Obj, field: Obj) -> Obj {
    use lean_types::lean::elab::struct_inst::ExpandedFieldApi as _;
    let field = lean_types::lean::elab::struct_inst::ExpandedField::from_obj(field);
    let m = MessageData::compose(
        text("field `"),
        crate::data::vocab::message::message_of_name(field.name().clone()),
    );
    let m = MessageData::compose(m, text("` is "));
    MessageData::compose(m, expanded_field_val_message(field.val())).into_obj()
}

/// The instance objects (spec 002 FR16): each class has one method, so an instance is its
/// method's closure.
pub mod message_data_instances {
    mod paps {
        lean_obj::import! {
            pub pap fn field_lhs() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_StructInst_instToMessageDataFieldLHS___lam__0" / 1;
            pub pap fn field_view() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_StructInst_instToMessageDataFieldView___private__1" / 1;
            pub pap fn struct_inst_view() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_StructInst_instToMessageDataStructInstView___private__1" / 1;
            pub pap fn expanded_field_val_lam_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_instToMessageDataExpandedFieldVal___lam__0" / 1;
            pub pap fn expanded_field_val_lam_1(fvar_of: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_instToMessageDataExpandedFieldVal___lam__1" / 2;
            pub pap fn expanded_field_lam_1(fvar_of: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_instToMessageDataExpandedField___lam__1" / 2;
        }
    }
    use lean_obj::Value as _;

    /// `instToMessageDataFieldLHS`.
    #[lean_obj::lean_export(
        "Lean.Elab.Term.StructInst.instToMessageDataFieldLHS",
        module = "Lean.Elab.StructInst"
    )]
    pub fn inst_to_message_data_field_lhs() -> lean_obj::Obj {
        paps::field_lhs().into_obj()
    }
    /// `instToMessageDataFieldView`.
    #[lean_obj::lean_export(
        "Lean.Elab.Term.StructInst.instToMessageDataFieldView",
        module = "Lean.Elab.StructInst"
    )]
    pub fn inst_to_message_data_field_view() -> lean_obj::Obj {
        paps::field_view().into_obj()
    }
    /// `instToMessageDataStructInstView`.
    #[lean_obj::lean_export(
        "Lean.Elab.Term.StructInst.instToMessageDataStructInstView",
        module = "Lean.Elab.StructInst"
    )]
    pub fn inst_to_message_data_struct_inst_view() -> lean_obj::Obj {
        paps::struct_inst_view().into_obj()
    }
    /// `instToMessageDataExpandedFieldVal`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedFieldVal",
        module = "Lean.Elab.StructInst"
    )]
    pub fn inst_to_message_data_expanded_field_val() -> lean_obj::Obj {
        paps::expanded_field_val_lam_1(paps::expanded_field_val_lam_0().into_obj()).into_obj()
    }
    /// `instToMessageDataExpandedField`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedField",
        module = "Lean.Elab.StructInst"
    )]
    pub fn inst_to_message_data_expanded_field() -> lean_obj::Obj {
        paps::expanded_field_lam_1(paps::expanded_field_val_lam_0().into_obj()).into_obj()
    }
}

/// `instMonadBacktrackSavedStateStructInstM`'s `restoreState b := b.restore`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instMonadBacktrackSavedStateStructInstM._lam_0",
    via = "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.StructInstM",
    boxed
)]
pub fn inst_monad_backtrack_saved_state_struct_inst_m_lam_0(
    m: &mut StructInstM<'_>,
    s: Obj,
) -> Result<Obj> {
    saved_state_restore(m, SavedState::from_obj(s)).map(|()| Obj::boxed(0))
}

/// `instMonadBacktrackSavedStateStructInstM` (spec 002 FR16): `MonadBacktrack.mk saveState
/// restoreState`, its methods closures of the ported functions.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instMonadBacktrackSavedStateStructInstM",
    module = "Lean.Elab.StructInst"
)]
pub fn inst_monad_backtrack_saved_state_struct_inst_m() -> Obj {
    mod paps {
        lean_obj::import! {
            pub pap fn save_state() -> lean_obj::closure::Closure = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_saveState___boxed" / 9;
            pub pap fn restore_state() -> lean_obj::closure::Closure = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_instMonadBacktrackSavedStateStructInstM___lam__0___boxed" / 10;
        }
    }
    Obj::new_ctor(
        0,
        [
            paps::save_state().into_obj(),
            paps::restore_state().into_obj(),
        ],
        0,
    )
    .finish()
}

// ---------------------------------------------------------------------------------------------
// `elabModifyOp` (src/Lean/Elab/StructInst.lean)

static ELAB_STRUCT_INST_MODIFY_OP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "structInst", "modifyOp"]));

/// `stringToMessageData s`.
fn str_msg(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

/// The `Lean.Parser.Term.<s>` kind.
fn term_kind(s: &str) -> Name {
    name_of(&["Lean", "Parser", "Term", s])
}

/// What a quotation at `TermElabM` reads: the source info of the current reference
/// (non-canonical), the main module and the current macro scope.
fn quot_ctx(
    m: &lean_types::monad::TermM<'_>,
) -> (lean_types::init::prelude::SourceInfo, Name, lean_obj::Nat) {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = m.inner().inner().ctx();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false);
    let cold = ctx.to_cold();
    (
        info,
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    )
}

/// A quoted identifier `n` (one component), hygienic in the quotation's macro scope.
fn quot_ident(
    info: &lean_types::init::prelude::SourceInfo,
    main: &Name,
    scope: &lean_obj::Nat,
    n: &str,
    preresolved: lean_types::List<lean_types::init::prelude::Preresolved>,
) -> Syntax {
    use lean_types::init::prelude::{PosRaw, PosRawApi as _, SubstringRaw, SubstringRawApi as _};
    let s = lean_obj::LString::new(n);
    let raw = SubstringRaw::mk(
        s.clone(),
        PosRaw::mk(lean_obj::Nat::small(0)),
        PosRaw::mk(lean_obj::Nat::from_u64(n.len() as u64)),
    );
    let name = if n.is_empty() {
        Name::anonymous()
    } else {
        name_of(&[n])
    };
    let val =
        slean_init::core_data::init::prelude::add_macro_scope(main.clone(), name, scope.clone());
    Syntax::ident(info.clone(), raw, val, preresolved)
}

/// `elabModifyOp stx modifyOp sourcesView expectedType?` (private): a structure instance whose
/// field is an array update, `{ s with [i] := v }` or `{ s with [i].x := v }`, elaborated as
/// `s.modifyOp (idx := i) (fun s => v')` with `v'` the value, or `{ s with x := v }` for the
/// rest of the path.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.elabModifyOp",
    boxed
)]
pub fn elab_modify_op(
    m: &mut lean_types::monad::TermM<'_>,
    stx: Syntax,
    modify_op: Syntax,
    sources_view: &lean_types::lean::elab::struct_inst::SourcesView,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::init::prelude::{
        Preresolved, PreresolvedApi as _, SourceInfo, SourceInfoApi as _,
    };
    use lean_types::lean::elab::struct_inst::{ExplicitSourceViewApi as _, SourcesViewApi as _};
    let explicit = sources_view.explicit().clone();
    if explicit.len() != 1 {
        return crate::elab::log::term_throw_error(
            m,
            str_msg(
                "invalid {...} notation, exactly one explicit source is required when using '[<index>] := <value>' update notation",
            ),
        );
    }
    if let Some(implicit) = sources_view.implicit().get().cloned() {
        return crate::elab::log::term_throw_error_at(
            m,
            &implicit,
            str_msg(
                "invalid {...} notation, '[<index>] := <value>' update notation does not support ellipsis",
            ),
        );
    }
    let source = explicit
        .get(0)
        .cloned()
        .expect("exactly one explicit source");
    let null = name_of(&["null"]);
    let rest = sarg(&sarg(&modify_op, 0), 1);
    let val = if slean_init::core_data::init::meta::defs::syntax_is_none(&rest) {
        let a = sarg(&modify_op, 1);
        sarg(&sarg(&a, 2), 2)
    } else {
        // `let s ← `(s)`
        let (info, main, scope) = quot_ctx(m);
        let s = quot_ident(&info, &main, &scope, "s", lean_types::List::nil());
        let val_first = sarg(&rest, 0);
        let val_first = if kind_is(&val_first, STRUCT_INST_ARRAY_REF.get()) {
            val_first
        } else {
            sarg(&val_first, 1)
        };
        let rest_args: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&rest)
            .iter()
            .cloned()
            .collect();
        let val_rest = Syntax::node(
            SourceInfo::none(),
            null.clone(),
            lean_obj::LArray::from_vec(rest_args.into_iter().skip(1).collect()),
        );
        let val_field = slean_init::core_data::init::syntax::syntax_set_arg(
            modify_op.clone(),
            &lean_obj::Nat::small(0),
            Syntax::node(
                SourceInfo::none(),
                term_kind("structInstLVal"),
                lean_obj::LArray::from_vec(vec![val_first, val_rest]),
            ),
        );
        let val_source = mk_sources_with_syntax(&lean_obj::LArray::from_vec(vec![s]));
        let val = slean_init::core_data::init::syntax::syntax_set_arg(
            stx.clone(),
            &lean_obj::Nat::small(1),
            val_source,
        );
        let val = slean_init::core_data::init::syntax::syntax_set_arg(
            val,
            &lean_obj::Nat::small(2),
            Syntax::node(
                SourceInfo::none(),
                term_kind("structInstFields"),
                lean_obj::LArray::from_vec(vec![Syntax::node(
                    SourceInfo::none(),
                    null.clone(),
                    lean_obj::LArray::from_vec(vec![val_field]),
                )]),
            ),
        );
        let (a, b) = (stx.clone(), val.clone());
        crate::core::rt::trace::trace(m, ELAB_STRUCT_INST_MODIFY_OP.get(), move || {
            MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::of_syntax(a),
                    str_msg("\nval: "),
                ),
                crate::data::vocab::message_format::of_syntax(b),
            )
        })?;
        val
    };
    // `cont val`
    let lval = sarg(&sarg(&modify_op, 0), 0);
    let idx = sarg(&lval, 1);
    let self_ = source.stx().clone();
    // `` `($(self).modifyOp (idx := $idx) (fun s => $val)) ``
    let (info, main, scope) = quot_ctx(m);
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let node = |kind: Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), kind, lean_obj::LArray::from_vec(args))
    };
    let ns = |parts: &[&str]| Preresolved::namespace(name_of(parts));
    let proj = node(
        term_kind("proj"),
        vec![
            self_,
            atom("."),
            quot_ident(&info, &main, &scope, "modifyOp", lean_types::List::nil()),
        ],
    );
    let named = node(
        term_kind("namedArgument"),
        vec![
            atom("("),
            quot_ident(&info, &main, &scope, "idx", lean_types::List::nil()),
            atom(":="),
            idx,
            atom(")"),
        ],
    );
    let hygiene = node(
        name_of(&["hygieneInfo"]),
        vec![quot_ident(
            &info,
            &main,
            &scope,
            "",
            lean_types::List::from_vec(vec![
                ns(&["Lean", "Elab", "Term", "StructInst"]),
                ns(&["Lean", "TSyntax", "Compat"]),
                ns(&["Lean", "Meta"]),
            ]),
        )],
    );
    let lparen = node(term_kind("hygienicLParen"), vec![atom("("), hygiene]);
    let fun = node(
        term_kind("fun"),
        vec![
            atom("fun"),
            node(
                term_kind("basicFun"),
                vec![
                    node(
                        null.clone(),
                        vec![quot_ident(
                            &info,
                            &main,
                            &scope,
                            "s",
                            lean_types::List::nil(),
                        )],
                    ),
                    node(null.clone(), vec![]),
                    atom("=>"),
                    val,
                ],
            ),
        ],
    );
    let paren = node(term_kind("paren"), vec![lparen, fun, atom(")")]);
    let stx_new = node(term_kind("app"), vec![proj, node(null, vec![named, paren])]);
    let (a, b) = (stx.clone(), stx_new.clone());
    crate::core::rt::trace::trace(m, ELAB_STRUCT_INST_MODIFY_OP.get(), move || {
        MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::of_syntax(a),
                str_msg("\n===>\n"),
            ),
            crate::data::vocab::message_format::of_syntax(b),
        )
    })?;
    let (s, e) = (
        lean_obj::Shared::new(stx_new.clone()),
        lean_obj::Shared::new(expected_type_q),
    );
    let x = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _| {
            crate::elab::term::term_elab_m::elab_term(
                m,
                s.get().clone(),
                e.get().clone(),
                true,
                true,
            )
            .map(|e| e.into_obj())
            .map_err(|ex| ex.into_obj())
        },
    );
    crate::elab::log::term_with_macro_expansion(m, stx, stx_new, x.into_obj()).map(Expr::from_obj)
}

/// `withExistingLocalDecls decls k` (Lean/Meta/Basic.lean) at `StructInstM`: `k` with the
/// declarations in the local context and the class-typed ones among the local instances.
fn with_existing_local_decls<T>(
    m: &mut StructInstM<'_>,
    decls: &[lean_types::lean::local_context::LocalDecl],
    k: impl FnOnce(&mut StructInstM<'_>) -> Result<T>,
) -> Result<T> {
    use crate::meta::basic::MetaOps as _;
    let ctx = m
        .inner_mut()
        .inner_mut()
        .with_existing_local_decls(decls, |mm| Ok(mm.ctx().clone()))?;
    m.with_inner(|term| term.map_inner(|meta| meta.rebind(&ctx)), k)
}

/// `getStructureResolutionOrder structName` (Lean/Structure.lean) at `MetaM`'s instances: the
/// structure's relaxed C3 resolution order, read from and cached in the environment through
/// `MetaM`'s `modifyEnv`, which clears `Meta.Cache` as `StructInstM`'s does (spec 023 FR29).
fn get_structure_resolution_order(
    m: &mut StructInstM<'_>,
    struct_name: Name,
) -> Result<lean_obj::LArray<Name>> {
    Ok(
        crate::env::structure::direct::get_structure_resolution_order(
            m.inner_mut().inner_mut(),
            &struct_name,
        ),
    )
}

/// `instantiateStructDefaultValueFn? defaultFn (some levels) params (pure ∘ fieldMap.find?)`
/// (Lean/Meta/Structure.lean) at `StructInstM`: the default value function at the structure's
/// levels, applied to its parameters (none at a non-lambda), then `go?`: each field lambda's
/// argument taken from `fieldMap` (none when absent, or when its type is not defeq to the
/// binder's), the result stripped of an `id` application; with the fields used.
fn instantiate_default_value_fn_q(
    m: &mut StructInstM<'_>,
    default_fn: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    params: &lean_obj::LArray<Expr>,
    field_map: &Obj,
) -> Result<
    Option<(
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        Expr,
    )>,
> {
    use crate::meta::basic::MetaOps as _;
    use slean_rt::containers::TreeSetExt as _;
    let meta = m.inner_mut().inner_mut();
    let cinfo = crate::core::rt::monad_env::get_const_info(meta, default_fn)?;
    let n_params = crate::data::vocab::declaration::level_params(&cinfo)
        .iter()
        .count();
    if levels.iter().count() != n_params {
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.instantiateStructDefaultValueFn? Lean.Meta.Structure:202:2: assertion violation: us.length == cinfo.levelParams.length\n  ",
            ),
        );
    }
    let mut val = crate::env::core_m_ops::instantiate_value_level_params(
        meta.inner_mut(),
        &cinfo,
        levels,
        false,
    )?;
    for param in params.iter() {
        let ExprView::Lam { body, .. } = val.view() else {
            return Ok(None);
        };
        let b = body.clone();
        val = slean_leanobj::instantiate::instantiate1(&b, param);
    }
    // `go? {} val`
    let mut used = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty();
    loop {
        if let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } = val.view()
        {
            let (n, d, b) = (binder_name.clone(), binder_type.clone(), body.clone());
            let Some(v) =
                crate::data::data::name_map::basic::name_map_find_q_as::<Expr>(field_map, &n)
                    .get()
                    .cloned()
            else {
                return Ok(None);
            };
            let t = meta.infer_type(v.clone())?;
            if !meta.is_def_eq(t, d)? {
                return Ok(None);
            }
            used = used.insert(slean_rt::containers::name::quick_cmp, n);
            val = slean_leanobj::instantiate::instantiate1(&b, &v);
            continue;
        }
        // `let_expr id _ a := e | return some (usedFields, e)`
        let a = crate::meta::expr_match::safe::app_args(&val, &name_of(&["id"]), 2)
            .map(|args| args[1].clone());
        return Ok(Some((used, a.unwrap_or(val))));
    }
}
