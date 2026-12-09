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
