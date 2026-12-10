//! Port of Lean v4.36.0's `src/Lean/Elab/StructInst.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): structure instance notation `{ x := e, .. }` on the safe API, in `StructInstM`
//! (`ReaderT StructInstContext (StateRefT StructInstState TermElabM)`). Ported so far: the state
//! save/restore, initialization, and the field bookkeeping; the field loop, default values and
//! parent instances stay compiled for now.

use crate::options::name_of;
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
    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(s))
}

/// `withRef ref x` in `StructInstM`.
fn with_ref<R>(
    m: &mut StructInstM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut StructInstM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, core_ctx.r#ref());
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
pub fn save_state(m: &mut StructInstM<'_>) -> Result<SavedState> {
    let term_state = lean_calls::lean::elab::term::term_elab_m::save_state(m.inner_mut())?;
    let state = m.with_state(|s| s.clone());
    Ok(SavedState::mk(term_state, state))
}

/// `SavedState.restore s`.
pub fn saved_state_restore(m: &mut StructInstM<'_>, s: SavedState) -> Result<()> {
    lean_calls::lean::elab::term::term_elab_m::restore(
        m.inner_mut(),
        s.term_state().clone(),
        false,
    )?;
    m.state().set(s.state().clone());
    Ok(())
}

/// `initializeState`: the names of the structure and its parents.
pub fn initialize_state(m: &mut StructInstM<'_>) -> Result<()> {
    let struct_name = m.ctx().struct_name().clone();
    let order =
        lean_calls::lean::elab::struct_inst::get_structure_resolution_order_at_initialize_state(
            m,
            struct_name,
        )?;
    let set = lean_calls::lean::data::name_map::basic::of_array(&order);
    let s = m.with_state(|s| s.clone()).with_struct_name_set(set);
    m.state().set(s);
    Ok(())
}

/// `withViewRef x`: `x` at the structure instance's syntax.
pub fn with_view_ref(m: &mut StructInstM<'_>, x: Obj) -> Result<Obj> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, |m| run(m, &x))
}

/// `isFieldNotSolved? fieldName`: the metavariable of a visited field not solved yet.
pub fn is_field_not_solved_q(
    m: &mut StructInstM<'_>,
    field_name: &Name,
) -> Result<LOption<MVarId>> {
    let field_map = m.with_state(|s| s.field_map().clone());
    let Some(val) = lean_calls::lean::data::name_map::basic::find_q::<Expr>(&field_map, field_name)
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let val =
        lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m.inner_mut(), val)?;
    match val.view() {
        ExprView::Mvar { mvar_id } => Ok(LOption::some(mvar_id.clone())),
        _ => Ok(LOption::none()),
    }
}

/// `addStructFieldAux fieldName e`: `e` as the next field.
pub fn add_struct_field_aux(m: &mut StructInstM<'_>, field_name: Name, e: Expr) -> Result<()> {
    let (n2, e2) = (field_name.clone(), e.clone());
    slean_core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(text("field "), lean_calls::lean::message::of_name(n2)),
                text(" := "),
            ),
            lean_calls::lean::message::nest_d(lean_calls::lean::message::of_expr(e2)),
        )
    })?;
    let s = m.with_state(|s| s.clone());
    let ty = lean_calls::lean::expr::binding_body_bang(s.r#type());
    let fields = s.fields().clone().push(e.clone());
    let field_map = lean_calls::lean::data::name_map::basic::name_map_insert(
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
pub fn add_struct_field_mvar(
    m: &mut StructInstM<'_>,
    field_name: Name,
    ty: Expr,
    kind: lean_types::lean::metavar_context::MetavarKind,
) -> Result<Expr> {
    let ty = normalize_expr(m, ty, true)?;
    let e = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
        m.inner_mut().inner_mut(),
        LOption::some(ty),
        kind as u8,
        Name::anonymous(),
    )?;
    add_struct_field_aux(m, field_name, e.clone())?;
    Ok(e)
}

/// `normalizeExpr e zetaDeltaImpl`: implementation-detail `let`s unfolded in propositions, field
/// projections reduced and structure eta applied.
pub fn normalize_expr(m: &mut StructInstM<'_>, e: Expr, zeta_delta_impl: bool) -> Result<Expr> {
    let e = if zeta_delta_impl {
        lean_calls::lean::elab::struct_inst::zeta_delta_impl_details_in_props(
            m.inner_mut().inner_mut(),
            e,
        )?
    } else {
        e
    };
    let e = lean_calls::lean::elab::struct_inst::reduce_field_projs(m, e)?;
    lean_calls::lean::elab::struct_inst::eta_struct_reduce_prime(m, e)
}

/// `getFieldDefaultValueUsingInhabited fieldType`: with `useInhabited`, `default` at the field's
/// type.
pub fn get_field_default_value_using_inhabited(
    m: &mut StructInstM<'_>,
    field_type: Expr,
) -> Result<
    LOption<lean_types::Prod<lean_types::lean_std::data::tree_set::basic::TreeSet<Name>, Expr>>,
> {
    if !m.ctx().use_inhabited() {
        return Ok(LOption::none());
    }
    match lean_calls::lean::meta::app_builder::mk_default(m.inner_mut().inner_mut(), field_type) {
        Ok(val) => {
            let empty = lean_calls::lean::data::name_map::basic::of_array(&lean_obj::LArray::new());
            Ok(LOption::some(lean_types::Prod::new(empty, val)))
        }
        Err(e)
            if lean_calls::lean::exception::is_interrupt(&e)
                || lean_calls::lean::core_m::is_runtime(e.clone()) =>
        {
            Err(e)
        }
        Err(_) => Ok(LOption::none()),
    }
}

/// `registerFieldMVarError e ref fieldName`.
pub fn register_field_mvar_error(
    m: &mut StructInstM<'_>,
    e: &Expr,
    r: Syntax,
    field_name: Name,
) -> Result<()> {
    let msg = MessageData::compose(
        MessageData::compose(
            text("Cannot synthesize placeholder for field `"),
            lean_calls::lean::message::of_name(field_name),
        ),
        text("`"),
    );
    lean_calls::lean::elab::term::term_elab_m::register_custom_error_if_m_var(
        m.inner_mut(),
        e,
        r,
        msg,
    )?;
    Ok(())
}

/// `elabStructField fieldName stx fieldType`: the field's value elaborated against its normalized
/// type.
pub fn elab_struct_field(
    m: &mut StructInstM<'_>,
    field_name: Name,
    stx: lean_types::init::prelude::TSyntax,
    field_type: Expr,
) -> Result<Expr> {
    let stx = stx.raw().clone();
    let field_type = normalize_expr(m, field_type, true)?;
    let ft = field_type.clone();
    slean_core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        slean_core::rt::trace::default_trace_result,
        move |_, _| {
            Ok(MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text("elaborating field `"),
                        lean_calls::lean::message::of_name(field_name),
                    ),
                    text("` : "),
                ),
                lean_calls::lean::message::of_expr(ft),
            ))
        },
        move |m| {
            lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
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
pub fn finalize(m: &mut StructInstM<'_>) -> Result<Expr> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, |m| {
        slean_core::rt::trace::with_trace_node(
            m,
            ELAB_STRUCT_INST.get(),
            slean_core::rt::trace::default_trace_result,
            |_, res: &Result<Expr>| {
                Ok(match res {
                    Ok(e) => MessageData::compose(
                        text("finalized: "),
                        lean_calls::lean::message::of_expr(e.clone()),
                    ),
                    Err(ex) => MessageData::compose(
                        text("finalization failure: "),
                        lean_calls::lean::exception::to_message_data(ex.clone()),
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
        slean_core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            MessageData::compose(text(header), lean_calls::lean::message::indent_expr(v))
        })
    };
    let fields = m.with_state(|s| s.fields().clone());
    let val = lean_calls::lean::expr::beta(m.ctx().val().clone(), fields);
    trace_val(m, "constructor", &val)?;
    let inst_mvars = m.with_state(|s| s.inst_m_vars().clone());
    crate::app::synthesize_app_inst_mvars(m.inner_mut(), &inst_mvars, val.clone())?;
    trace_val(m, "constructor after synthesizing instMVars", &val)?;
    lean_calls::lean::elab::struct_inst::synth_opt_param_fields(m)?;
    trace_val(m, "constructor after synthesizing defaults", &val)?;
    let val = lean_calls::lean::elab::struct_inst::eta_struct_reduce_prime(m, val)?;
    let lifted = m.with_state(|s| s.lifted_f_vars().clone());
    if m.inner().ctx().in_pattern() {
        let val =
            lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m.inner_mut(), val)?;
        let fvar_ids: Vec<lean_types::lean::expr::FVarId> = lifted
            .iter()
            .map(|x| match x.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => panic!("liftedFVars holds free variables"),
            })
            .collect();
        lean_calls::lean::meta::transform::zeta_delta_f_vars(
            m.inner_mut().inner_mut(),
            val,
            lean_obj::LArray::from_vec(fvar_ids),
        )
    } else {
        lean_calls::lean::meta::basic::mk_let_f_vars(
            m.inner_mut().inner_mut(),
            &lifted,
            val,
            true,
            true,
            1,
        )
    }
}

/// `loop`: the structure's fields in order: a value inferred from a parent instance, a provided
/// field (`processField`), or an absent one (`processNoField`); then `finalize`.
pub fn r#loop(m: &mut StructInstM<'_>) -> Result<Expr> {
    let r = m.ctx().view_().r#ref().clone();
    with_ref(m, &r, loop_body)
}

fn loop_closure() -> Obj {
    Closure::from_monadic_fn::<lean_types::monad::StructInstFamily>(0, |m, _| {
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
    let field_type = lean_calls::lean::meta::infer_type::instantiate_beta_rev_range(
        field_type,
        &lean_obj::Nat::from_u64(0),
        &n,
        &fields,
    );
    let field_map = m.with_state(|s| s.field_map().clone());
    if let Some(field_value) =
        lean_calls::lean::data::name_map::basic::find_q::<Expr>(&field_map, &field_name)
            .get()
            .cloned()
    {
        let (n2, t2, v2) = (field_name.clone(), field_type.clone(), field_value.clone());
        slean_core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            let parts = [
                text("processing inferred field `"),
                lean_calls::lean::message::of_name(n2),
                text("` : "),
                lean_calls::lean::message::of_expr(t2),
                text("\ninferred value:"),
                lean_calls::lean::message::inline_expr_trailing(v2, lean_obj::Nat::from_u64(30)),
            ];
            parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty")
        })?;
        let value_type = lean_calls::lean::meta::basic::infer_type(
            m.inner_mut().inner_mut(),
            field_value.clone(),
        )?;
        if !lean_calls::lean::meta::basic::is_expr_def_eq(
            m.inner_mut().inner_mut(),
            field_type.clone(),
            value_type.clone(),
        )? {
            let has_type = lean_calls::lean::meta::check::mk_has_type_but_is_expected_msg(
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
                        lean_calls::lean::message::of_name(field_name),
                    ),
                    text("` inferred from a parent class "),
                ),
                has_type,
            );
            return lean_calls::lean::elab::term::term_elab_m::term_throw_error(m.inner_mut(), msg)
                .map(|_| unreachable!("throwError returns no value"));
        }
        add_struct_field_aux(m, field_name, field_value)?;
        return r#loop(m);
    }
    let field_views = m.ctx().field_views().clone();
    if let Some(field) = lean_calls::lean::data::name_map::basic::find_q::<
        lean_types::lean::elab::struct_inst::ExpandedField,
    >(&field_views, &field_name)
    .get()
    .cloned()
    {
        return lean_calls::lean::elab::struct_inst::process_field::<Expr>(
            m,
            loop_closure(),
            field,
            field_type,
        );
    }
    lean_calls::lean::elab::struct_inst::process_no_field::<Expr>(
        m,
        loop_closure(),
        field_name,
        binfo as u8,
        field_type,
    )
}

static TERM_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static TERM_PROJ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "proj"]));

/// `main`: the state initialized, parent instance fields added (when enabled), then the field
/// loop.
pub fn main(m: &mut StructInstM<'_>) -> Result<Expr> {
    initialize_state(m)?;
    if m.ctx().use_parent_instance_fields() {
        lean_calls::lean::elab::struct_inst::add_parent_instance_fields(m)?;
    }
    r#loop(m)
}

/// `getParentStructType parentStructName`: the parent's type computed from the structure's (with
/// the last projection to it), else the parent applied to fresh metavariables.
pub fn get_parent_struct_type(
    m: &mut StructInstM<'_>,
    parent_struct_name: Name,
) -> Result<lean_types::Prod<Expr, LOption<Name>>> {
    if let Some(res) = lean_calls::lean::elab::struct_inst::get_parent_struct_type_q(
        m,
        parent_struct_name.clone(),
    )?
    .get()
    .cloned()
    {
        return Ok(res);
    }
    use lean_types::ProdApi;
    let meta = m.inner_mut().inner_mut();
    let c =
        lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(meta, parent_struct_name)?;
    let ty = lean_calls::lean::meta::basic::infer_type(meta, c.clone())?;
    let r = lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
        meta,
        ty,
        LOption::none(),
        0,
    )?;
    let args = r.fst().clone();
    Ok(lean_types::Prod::new(
        lean_calls::lean::expr::mk_app_n(c, &args),
        LOption::none(),
    ))
}

/// `mkProjStx s fieldName`: `@s.fieldName` with `s`'s source information.
pub fn mk_proj_stx(s: Syntax, field_name: Name) -> Syntax {
    use lean_calls::init::prelude::{mk_atom_from, mk_node};
    let proj = mk_node(
        TERM_PROJ.get().clone(),
        lean_obj::LArray::from_vec(vec![
            s.clone(),
            mk_atom_from(&s, lean_obj::LString::new("."), false),
            lean_calls::init::meta::defs::mk_ident_from(&s, field_name, false)
                .raw()
                .clone(),
        ]),
    );
    mk_node(
        TERM_EXPLICIT.get().clone(),
        lean_obj::LArray::from_vec(vec![
            mk_atom_from(&s, lean_obj::LString::new("@"), false),
            proj.raw().clone(),
        ]),
    )
    .raw()
    .clone()
}

/// `getStructName expectedType? sourceView`: the structure of the expected type (postponing while
/// it is unknown), else that of the first explicit source.
pub fn get_struct_name(
    m: &mut lean_types::monad::TermM<'_>,
    expected_type_q: LOption<Expr>,
    source_view: &lean_types::lean::elab::struct_inst::SourcesView,
) -> Result<lean_types::Prod<Name, LOption<Expr>>> {
    use lean_types::lean::core_m::StateApi as _;
    crate::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let use_source = |m: &mut lean_types::monad::TermM<'_>| {
        lean_calls::lean::elab::struct_inst::use_source(
            m,
            expected_type_q.clone(),
            source_view,
            Obj::boxed(0),
        )
    };
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return use_source(m);
    };
    let expected_type = lean_calls::lean::meta::basic::whnf(m.inner_mut(), expected_type)?;
    let head = lean_calls::lean::expr::get_app_fn(&expected_type);
    let ExprView::Const {
        decl_name: const_name,
        ..
    } = head.view()
    else {
        return use_source(m);
    };
    let env = m.inner().inner().with_state(|s| s.env().clone());
    if !lean_calls::lean::structure::is_structure(env, const_name.clone()) {
        let msg = MessageData::compose(
            text("invalid {...} notation, structure type expected"),
            lean_calls::lean::message::indent_expr(expected_type),
        );
        return lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    Ok(lean_types::Prod::new(
        const_name.clone(),
        LOption::some(expected_type),
    ))
}

/// `elabStructInstDefault`: `struct_inst_default%`, the structure built from default values and
/// `Inhabited` instances.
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
    slean_core::rt::trace::with_trace_node(
        m,
        ELAB_STRUCT_INST.get(),
        slean_core::rt::trace::default_trace_result,
        move |_, res: &Result<Expr>| {
            let head = MessageData::compose(
                MessageData::compose(
                    text("default value elaboration for `"),
                    lean_calls::lean::message::of_const_name(sn, false),
                ),
                text("`"),
            );
            Ok(match res {
                Ok(e) => MessageData::compose(
                    MessageData::compose(head, text(":")),
                    lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(
                        e.clone(),
                    )),
                ),
                Err(ex) => MessageData::compose(
                    MessageData::compose(head, text(" failed: ")),
                    lean_calls::lean::exception::to_message_data(ex.clone()),
                ),
            })
        },
        move |m| {
            let s = StructInstView::mk(stx, lean_obj::LArray::new(), sources_view);
            crate::synthetic_m_vars::with_synthesize(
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
    lean_calls::init::prelude::get_arg(stx, &lean_obj::Nat::from_u64(i))
}

fn kind_is(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::name_beq(&lean_calls::init::prelude::get_kind(stx.clone()), k)
}

/// `mkSourcesWithSyntax sources`: the `s₁, ..., sₙ with` part of structure instance notation.
pub fn mk_sources_with_syntax(sources: &lean_obj::LArray<Syntax>) -> Syntax {
    use lean_calls::init::prelude::{mk_atom_from, mk_null_node};
    let r = sources.get(0).cloned().unwrap_or_else(Syntax::missing);
    let stx = lean_calls::init::meta::defs::mk_sep(
        sources,
        mk_atom_from(&r, lean_obj::LString::new(", "), false),
    );
    mk_null_node(lean_obj::LArray::from_vec(vec![
        stx,
        mk_atom_from(&r, lean_obj::LString::new("with "), false),
    ]))
}

/// `getStructSources structStx`: the explicit sources (local variables, with their structures)
/// and the `..` of structure instance notation.
pub fn get_struct_sources(
    m: &mut lean_types::monad::TermM<'_>,
    struct_stx: &Syntax,
) -> Result<lean_types::lean::elab::struct_inst::SourcesView> {
    use lean_types::lean::elab::struct_inst::{
        ExplicitSourceView, ExplicitSourceViewApi, SourcesView, SourcesViewApi,
    };
    crate::term::term_elab_m::with_ref(m, struct_stx, |m| {
        let explicit_source = sarg(struct_stx, 1);
        let implicit_source = sarg(struct_stx, 3);
        let mut explicit = Vec::new();
        if !lean_calls::init::meta::defs::is_none(&explicit_source) {
            for stx in lean_calls::init::meta::defs::get_sep_args(&sarg(&explicit_source, 0)).iter()
            {
                let src = crate::term::term_elab_m::is_local_ident_q(m, stx.clone())?
                    .get()
                    .cloned()
                    .expect("getStructSources: explicit sources are local variables (expandNonAtomicExplicitSources)");
                crate::term::term_elab_m::add_term_info_prime(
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
                    lean_calls::lean::meta::basic::infer_type(m.inner_mut(), src.clone())?;
                let src_type = lean_calls::lean::meta::basic::whnf(m.inner_mut(), src_type)?;
                crate::term::term_elab_m::try_postpone_if_mvar(m, src_type.clone())?;
                let struct_name = lean_calls::lean::meta::structure::get_structure_name(
                    m.inner_mut(),
                    &src_type,
                )?;
                explicit.push(ExplicitSourceView::mk(stx.clone(), src, struct_name));
            }
        }
        let implicit = if lean_calls::init::meta::defs::is_none(&sarg(&implicit_source, 0)) {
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
pub fn is_modify_op_q(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> Result<LOption<Syntax>> {
    let array_ref = STRUCT_INST_ARRAY_REF.get();
    let throw_at =
        |m: &mut lean_types::monad::TermM<'_>, r: &Syntax, msg: &str| -> Result<LOption<Syntax>> {
            lean_calls::lean::elab::struct_inst::throw_error_at_is_modify_op_q(m, r, text(msg))?;
            unreachable!("throwErrorAt returns no value")
        };
    let mut s_q: Option<Syntax> = None;
    for arg in lean_calls::init::meta::defs::get_sep_args(&sarg(&sarg(stx, 2), 0)).iter() {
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
        lean_calls::lean::structure::mk_flat_ctor_of_struct_ctor_name(cval.name().clone());
    let cinfo =
        lean_calls::lean::elab::struct_inst::get_const_info_at_mk_ctor_header(m, flat_ctor_name)?;
    let n_levels = cval.level_params().iter().count();
    let us = lean_calls::lean::meta::basic::mk_fresh_level_m_vars(
        m.inner_mut(),
        lean_obj::Nat::from_u64(n_levels as u64),
    )?;
    let mut ty = lean_calls::lean::core_m::instantiate_type_level_params(
        m.inner_mut().inner_mut(),
        lean_calls::lean::declaration::to_constant_val(&cinfo),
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
            return lean_calls::lean::elab::term::term_elab_m::term_throw_error(
                m,
                text("unexpected constructor type"),
            )
            .map(|_| unreachable!("throwError returns no value"));
        };
        let (d, b) = (d.clone(), b.clone());
        let ps = lean_obj::LArray::from_vec(params.clone());
        let d = lean_calls::lean::meta::infer_type::instantiate_beta_rev_range(
            d,
            &lean_obj::Nat::from_u64(0),
            &lean_obj::Nat::from_u64(params.len() as u64),
            &ps,
        );
        let param = if bi == BinderInfo::InstImplicit {
            let mvar = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
                m.inner_mut(),
                LOption::some(d),
                MetavarKind::Synthetic as u8,
                Name::anonymous(),
            )?;
            if let ExprView::Mvar { mvar_id } = mvar.view() {
                inst_mvars.push(mvar_id.clone());
            }
            mvar
        } else {
            lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
                m.inner_mut(),
                LOption::some(d),
                MetavarKind::Natural as u8,
                Name::anonymous(),
            )?
        };
        params.push(param);
        ty = b;
    }
    let ps = lean_obj::LArray::from_vec(params);
    let ty = lean_calls::lean::meta::infer_type::instantiate_beta_rev_range(
        ty,
        &lean_obj::Nat::from_u64(0),
        &lean_obj::Nat::from_u64(ps.len() as u64),
        &ps,
    );
    let struct_type =
        lean_calls::lean::expr::mk_app_n(Expr::r#const(ctor_val.induct().clone(), us.clone()), &ps);
    if let Some(structure_type) = structure_type_q.get().cloned() {
        lean_calls::lean::meta::basic::is_expr_def_eq(
            m.inner_mut(),
            structure_type,
            struct_type.clone(),
        )?;
    }
    let val = lean_calls::lean::core_m::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &cinfo,
        us.clone(),
        false,
    )?;
    let val = lean_calls::lean::expr::beta(val, ps.clone());
    crate::app::synthesize_app_inst_mvars(m, &lean_obj::LArray::from_vec(inst_mvars), val.clone())?;
    Ok(CtorHeaderResult::mk(val, ty, struct_type, us, ps))
}

/// `addSourceFields structName sources fields`: each missing field taken from the first source
/// providing it, and the sources added to the nested fields.
pub fn add_source_fields(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    sources: &lean_obj::LArray<lean_types::lean::elab::struct_inst::ExplicitSourceView>,
    fields: Obj,
) -> Result<Obj> {
    use lean_calls::lean::data::name_map::basic::{find_q, name_map_insert};
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::struct_inst::{
        ExpandedField, ExpandedFieldApi, ExpandedFieldVal, ExpandedFieldValApi,
        ExpandedFieldValView, ExplicitSourceViewApi,
    };
    let env = m.inner().with_state(|s| s.env().clone());
    let field_names = lean_calls::lean::structure::get_structure_fields_flattened(
        env.clone(),
        struct_name,
        false,
    );
    let contains = |names: &lean_obj::LArray<Name>, n: &Name| {
        names
            .iter()
            .any(|x| lean_calls::init::prelude::name_beq(x, n))
    };
    let mut fields = fields;
    for source in sources.iter() {
        let source_field_names = lean_calls::lean::structure::get_structure_fields_flattened(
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
                        lean_calls::init::meta::defs::mk_synthetic(source.stx().clone()),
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

/// `expandFields structName fieldViews recover`: the normalized field views grouped by field
/// (nested fields merged, parent fields spread to their own fields), whether errors were logged.
pub fn expand_fields(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_views: &lean_obj::LArray<lean_types::lean::elab::struct_inst::FieldView>,
    recover: bool,
) -> Result<lean_types::Prod<lean_types::Boxed<bool>, Obj>> {
    use lean_calls::lean::data::name_map::basic::{find_q, name_map_contains, name_map_insert};
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::struct_inst::{
        ExpandedField, ExpandedFieldApi, ExpandedFieldVal, ExpandedFieldValApi,
        ExpandedFieldValView, FieldLHSView, FieldViewApi,
    };
    use lean_types::{BoxedApi, ListApi};
    let field_msg = |prefix: &str, name: Name, suffix: &str| {
        MessageData::compose(
            MessageData::compose(text(prefix), lean_calls::lean::message::of_name(name)),
            text(suffix),
        )
    };
    let mut fields: Obj = lean_calls::lean::data::name_map::basic::mk_name_map();
    let mut errors = false;
    for field_view in field_views.iter() {
        // The body of `try`: on an exception, its updates of `fields` are discarded.
        let step = (|| -> Result<Obj> {
            let mut fields = fields.clone();
            let fv = lean_calls::lean::elab::struct_inst::normalize_field(
                m,
                struct_name.clone(),
                field_view.clone(),
            )?;
            let lhs: Vec<lean_types::lean::elab::struct_inst::FieldLHS> =
                fv.lhs().iter().cloned().collect();
            let rest = || lean_types::List::from_vec(lhs[1..].to_vec());
            match lhs.first().map(|h| h.view()) {
                Some(FieldLHSView::FieldName { ident }) => {
                    let ident = ident.clone();
                    let name = lean_calls::init::prelude::get_id(&ident);
                    let rest_empty = lhs.len() == 1;
                    if let Some(field) = find_q::<ExpandedField>(&fields, &name).get().cloned() {
                        let nested =
                            matches!(field.val().view(), ExpandedFieldValView::Nested { .. });
                        if rest_empty || !nested {
                            let msg = field_msg("field `", name, "` has already been specified");
                            lean_calls::lean::elab::struct_inst::throw_error_at_normalize_field(
                                m, &ident, msg,
                            )?;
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
                        fields = name_map_insert(fields, name, f).into_obj();
                    } else {
                        let fv2 = fv.clone().with_lhs(rest());
                        let val = ExpandedFieldVal::nested(
                            lean_obj::LArray::from_vec(vec![fv2]),
                            lean_obj::LArray::new(),
                            lean_obj::LArray::new(),
                        );
                        fields = name_map_insert(
                            fields,
                            name.clone(),
                            ExpandedField::mk(ident.clone(), name, val),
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
                    let fvar_id =
                        lean_calls::lean::elab::struct_inst::mk_fresh_fvar_id_at_expand_fields(m)?;
                    let env = m.inner().with_state(|s| s.env().clone());
                    for parent_field in lean_calls::lean::structure::get_structure_fields_flattened(
                        env,
                        parent_struct_name.clone(),
                        false,
                    )
                    .iter()
                    {
                        if name_map_contains(&fields, parent_field) {
                            let msg = MessageData::compose(
                                MessageData::compose(
                                    field_msg("field `", name.clone(), "` from structure `"),
                                    lean_calls::lean::message::of_const_name(
                                        parent_struct_name.clone(),
                                        false,
                                    ),
                                ),
                                text("` has already been specified"),
                            );
                            lean_calls::lean::elab::struct_inst::throw_error_at_normalize_field(
                                m, &r, msg,
                            )?;
                            unreachable!("throwErrorAt returns no value");
                        }
                        let val = ExpandedFieldVal::proj(
                            fvar_id.clone(),
                            fv.val().clone(),
                            parent_struct_name.clone(),
                            name.clone(),
                        );
                        let f = ExpandedField::mk(r.clone(), parent_field.clone(), val);
                        fields = name_map_insert(fields, parent_field.clone(), f).into_obj();
                    }
                }
                _ => panic!("expandFields: normalizeField returns a field name or a parent field"),
            }
            Ok(fields)
        })();
        match step {
            Ok(f) => fields = f,
            Err(ex)
                if lean_calls::lean::exception::is_interrupt(&ex)
                    || lean_calls::lean::core_m::is_runtime(ex.clone()) =>
            {
                return Err(ex);
            }
            Err(ex) => {
                if recover {
                    lean_calls::lean::elab::struct_inst::log_exception_at_expand_fields(m, ex)?;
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

/// `normalizeField structName fieldView`: the head of the field's left-hand side as a field name
/// (an index resolved, nonterminal parent projections consumed) or a parent field, with field
/// completion info; an error for a non-field.
pub fn normalize_field(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_view: lean_types::lean::elab::struct_inst::FieldView,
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
            lean_calls::lean::elab::struct_inst::throw_error_at_normalize_field(m, r, msg)?;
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
                    lean_calls::lean::structure::get_structure_fields(env, struct_name.clone());
                let size = lean_obj::Nat::from_u64(field_names.len() as u64);
                if idx > size {
                    let parts = [
                        text("invalid field index, structure `"),
                        lean_calls::lean::message::of_const_name(struct_name.clone(), false),
                        text("` has only "),
                        lean_calls::lean::message::of_format(Format::text(lean_obj::LString::new(
                            &size.to_string(),
                        ))),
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
                    lean_calls::init::meta::defs::mk_ident_from(&r, fname, false)
                        .raw()
                        .clone(),
                );
                let mut lhs2 = vec![field];
                lhs2.extend(rest.iter().cloned());
                field_view = field_view.with_lhs(lean_types::List::from_vec(lhs2));
            }
            Some(FieldLHSView::FieldName { ident }) => {
                let ident = ident.clone();
                let name = lean_calls::init::prelude::get_id(&ident);
                let lctx = m.ctx().lctx().clone();
                let info = CompletionInfo::field_id(
                    ident.clone(),
                    LOption::some(name.clone()),
                    lctx,
                    struct_name.clone(),
                );
                lean_calls::lean::elab::struct_inst::add_completion_info_at_normalize_field(
                    m, info,
                )?;
                if let Some(parent_name) = lean_calls::lean::structure::find_parent_proj_struct_q(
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
                } else if lean_calls::lean::structure::find_field_q(env, struct_name.clone(), &name)
                    .get()
                    .is_some()
                {
                    return Ok(field_view);
                } else {
                    let parts = [
                        text("`"),
                        lean_calls::lean::message::of_name(name),
                        text("` is not a field of structure `"),
                        lean_calls::lean::message::of_const_name(struct_name.clone(), false),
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
pub fn field_lhs_to_syntax(
    first: bool,
    lhs: lean_types::lean::elab::struct_inst::FieldLHS,
) -> Syntax {
    use lean_calls::init::prelude::mk_atom_from;
    use lean_types::lean::elab::struct_inst::FieldLHSView;
    let dot_group = |r: &Syntax, s: Syntax| {
        lean_calls::init::meta::defs::mk_group_node(lean_obj::LArray::from_vec(vec![
            mk_atom_from(r, lean_obj::LString::new("."), false),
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
            let id = lean_calls::init::meta::defs::mk_ident_from(r#ref, name.clone(), false)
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
pub fn field_view_to_syntax(field: lean_types::lean::elab::struct_inst::FieldView) -> Syntax {
    use lean_calls::init::syntax::set_arg;
    use lean_types::ListApi;
    use lean_types::lean::elab::struct_inst::FieldViewApi;
    let n = |i: u64| lean_obj::Nat::from_u64(i);
    let stx = field.r#ref().clone();
    let a1 = sarg(&stx, 1);
    let a12 = sarg(&a1, 2);
    let a12 = set_arg(a12, &n(2), field.val().raw().clone());
    let a1 = set_arg(a1, &n(2), a12);
    let stx = set_arg(stx, &n(1), a1);
    let lhs: Vec<lean_types::lean::elab::struct_inst::FieldLHS> =
        field.lhs().iter().cloned().collect();
    let (first, rest) = lhs
        .split_first()
        .expect("FieldView.toSyntax: the left-hand side is nonempty");
    let rest: Vec<Syntax> = rest
        .iter()
        .map(|l| field_lhs_to_syntax(false, l.clone()))
        .collect();
    let lval = lean_calls::init::prelude::mk_node(
        STRUCT_INST_LVAL.get().clone(),
        lean_obj::LArray::from_vec(vec![
            field_lhs_to_syntax(true, first.clone()),
            lean_calls::init::prelude::mk_null_node(lean_obj::LArray::from_vec(rest)),
        ]),
    );
    set_arg(stx, &n(0), lval.raw().clone())
}

/// `addStructField fieldView e`: `e` as the next field, with field info at each of the field's
/// references.
pub fn add_struct_field(
    m: &mut StructInstM<'_>,
    field_view: lean_types::lean::elab::struct_inst::ExpandedField,
    e: Expr,
) -> Result<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{FieldInfo, FieldInfoApi, Info, InfoApi};
    use lean_types::lean::elab::struct_inst::{ExpandedFieldApi, ExpandedFieldValView};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::structure::StructureFieldInfoApi;
    let field_name = field_view.name().clone();
    add_struct_field_aux(m, field_name.clone(), e.clone())?;
    let env = m.inner().inner().inner().with_state(|s| s.env().clone());
    let Some(struct_name) = lean_calls::lean::structure::find_field_q(
        env.clone(),
        m.ctx().struct_name().clone(),
        &field_name,
    )
    .get()
    .cloned() else {
        return Ok(());
    };
    let Some(field_info) =
        lean_calls::lean::structure::get_field_info_q(env, struct_name, field_name.clone())
            .get()
            .cloned()
    else {
        return Ok(());
    };
    // `fieldView.forRefsM`: the field's reference, then a nested field's extra references.
    let mut refs = vec![field_view.r#ref().clone()];
    if let ExpandedFieldValView::Nested { extra_refs, .. } = field_view.val().view() {
        refs.extend(extra_refs.iter().cloned());
    }
    for r in refs {
        let lctx = m.inner().inner().ctx().lctx().clone();
        let info = Info::of_field_info(FieldInfo::mk(
            field_info.proj_fn().clone(),
            field_name.clone(),
            lctx,
            e.clone(),
            r,
        ));
        crate::info_tree::main::push_info_leaf(m.inner_mut(), info);
    }
    Ok(())
}

/// `getFieldDefaultValue? fieldName`: the field's effective default value instantiated at the
/// structure's levels and parameters and the fields elaborated so far (with the fields it uses).
pub fn get_field_default_value_q(
    m: &mut StructInstM<'_>,
    field_name: Name,
) -> Result<
    LOption<lean_types::Prod<lean_types::lean_std::data::tree_set::basic::TreeSet<Name>, Expr>>,
> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().inner().with_state(|s| s.env().clone());
    let struct_name = m.ctx().struct_name().clone();
    let Some(def_fn) = lean_calls::lean::structure::get_effective_default_fn_for_field_q(
        env,
        struct_name.clone(),
        field_name.clone(),
    )
    .get()
    .cloned() else {
        return Ok(LOption::none());
    };
    let field_map = m.with_state(|s| s.field_map().clone());
    // `pure ∘ fieldMap.find?`.
    let field_val_q =
        Closure::from_monadic_fn::<lean_types::monad::StructInstFamily>(1, move |_, args| {
            let n = Name::cast_ref(&args[0]);
            Ok(lean_calls::lean::data::name_map::basic::find_q::<Expr>(&field_map, n).into_obj())
        });
    let levels = m.ctx().levels().clone();
    let params = m.ctx().params().clone();
    let r = lean_calls::lean::elab::struct_inst::instantiate_struct_default_value_fn_q_at_get_field_default_value_q(
        m,
        def_fn,
        LOption::some(levels),
        &params,
        field_val_q.into_obj(),
    )?;
    if r.get().is_none() {
        let parts = [
            text("default value for field `"),
            lean_calls::lean::message::of_name(field_name),
            text("` of structure `"),
            lean_calls::lean::message::of_const_name(struct_name, false),
            text("` could not be instantiated, ignoring"),
        ];
        lean_calls::lean::elab::struct_inst::log_error_at_get_field_default_value_q(
            m,
            parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty"),
        )?;
        return Ok(LOption::none());
    }
    Ok(r)
}

/// `elabStructInstView s structName structType?`: the structure instance elaborated by `main` in
/// `StructInstM`, over the constructor header and the expanded fields.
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
    crate::term::term_elab_m::with_ref(m, &r, move |m| {
        let env = m.inner().inner().with_state(|st| st.env().clone());
        let ctor_val = lean_calls::lean::structure::get_structure_ctor(env, struct_name.clone());
        if lean_calls::lean::elab::struct_inst::is_inaccessible_private_name_at_elab_struct_inst_view(
            m,
            ctor_val.to_constant_val().name().clone(),
        )? {
            let msg = MessageData::compose(
                MessageData::compose(
                    text("invalid {...} notation, constructor for `"),
                    lean_calls::lean::message::of_const_name(struct_name.clone(), false),
                ),
                text("` is marked as private"),
            );
            return lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg).map(|_| unreachable!("throwError returns no value"));
        }
        let hdr = mk_ctor_header(m, ctor_val, struct_type_q)?;
        let recover = m.ctx().err_to_sorry();
        let expanded = expand_fields(m.inner_mut(), struct_name.clone(), s.fields(), recover)?;
        let fields = add_source_fields(
            m.inner_mut(),
            struct_name.clone(),
            s.sources().explicit(),
            expanded.snd().clone(),
        )?;
        let f2 = fields.clone();
        slean_core::rt::trace::trace(m, ELAB_STRUCT_INST.get(), move || {
            let list = lean_calls::lean::elab::struct_inst::fields_to_list_at_elab_struct_inst_view(
                lean_types::List::from_vec(vec![]),
                &f2,
            );
            use lean_types::lean::message::MessageDataApi as _;
            let inst = lean_calls::lean::elab::struct_inst::INST_TO_MESSAGE_DATA_EXPANDED_FIELD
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
                lean_calls::lean::message::join_sep(lean_types::List::from_vec(items), text("\n")),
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
        let empty_set = lean_calls::lean::data::name_map::basic::of_array(&lean_obj::LArray::new());
        let st = StructInstState::mk(
            hdr.ctor_fn_type().clone(),
            empty_set,
            lean_calls::lean::data::name_map::basic::mk_name_map(),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
            lean_calls::lean::data::name_map::basic::mk_name_map(),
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
pub fn pending_field_is_ready(
    pending_field: lean_types::lean::elab::struct_inst::PendingField,
    has_dep: Obj,
) -> bool {
    use lean_containers::tree_set::TreeSetExt as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::elab::struct_inst::PendingFieldApi as _;
    let Some(val) = pending_field.val_q().get() else {
        return false;
    };
    let has_dep = Closure::cast_ref(&has_dep);
    val.fst().foldl(true, |all, n| {
        all && has_dep.apply1(n.clone().into_obj()).unbox() == Some(1)
    })
}
