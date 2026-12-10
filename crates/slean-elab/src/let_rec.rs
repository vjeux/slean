//! Port of `Lean/Elab/LetRec.lean`: `let rec` (its declaration views are built by the compiled
//! `mkLetRecDeclView`).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::let_rec::{LetRecDeclView, LetRecDeclViewApi, LetRecViewApi};
use lean_types::lean::elab::term::term_elab_m::{LetRecToLift, LetRecToLiftApi, TermStateApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{TermFamily, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption};

type Result<T> = core::result::Result<T, Exception>;

/// `withAuxLocalDecls views k`: `k` with an auxiliary local declaration per `let rec`.
pub fn with_aux_local_decls(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    k: Obj,
) -> Result<Obj> {
    with_aux_local_decls_loop(m, views, k, lean_obj::Nat::from_u64(0), LArray::new())
}

/// `withAuxLocalDecls.loop views k i fvars`.
pub fn with_aux_local_decls_loop(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    k: Obj,
    i: lean_obj::Nat,
    fvars: LArray<Expr>,
) -> Result<Obj> {
    let idx = i.to_u64().map(|v| v as usize).unwrap_or(usize::MAX);
    let Some(view) = views.get(idx).cloned() else {
        return Closure::cast_ref(&k)
            .call(m, vec![fvars.into_obj()])
            .map_err(Exception::from_obj);
    };
    let (views2, k2) = (views.clone(), k.clone());
    let cont = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvar = Expr::from_obj(args[0].clone());
        with_aux_local_decls_loop(
            m,
            views2.clone(),
            k2.clone(),
            lean_obj::Nat::from_u64(idx as u64 + 1),
            fvars.clone().push(fvar),
        )
        .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::mutual_def::with_aux_decl_at_with_fun_local_decls(
        m,
        view.short_decl_name().clone(),
        view.r#type().clone(),
        view.decl_name().clone(),
        cont.into_obj(),
    )
}

/// `registerLetRecsToLift views fvars values`: the `let rec`s queued for lifting (an error for a
/// name already queued).
pub fn register_let_recs_to_lift(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    fvars: &LArray<Expr>,
    values: &LArray<Expr>,
) -> Result<()> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let curr = m.with_state(|s| s.let_recs_to_lift().clone());
    for view in views.iter() {
        if curr
            .iter()
            .any(|t| lean_calls::init::prelude::name_beq(t.decl_name(), view.decl_name()))
        {
            let msg = MessageData::compose(
                MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(LString::new("`")),
                    lean_calls::lean::message::of_name(view.decl_name().clone()),
                ),
                lean_calls::lean::message::string_to_message_data(LString::new(
                    "` has already been declared",
                )),
            );
            crate::term::term_elab_m::with_ref(m, view.r#ref(), |m| {
                lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg).map(|_| ())
            })?;
            unreachable!("throwError returns no value");
        }
    }
    let lctx = m.inner().ctx().lctx().clone();
    let local_instances = m.inner().ctx().local_instances().clone();
    let mut to_lift: Vec<LetRecToLift> = Vec::with_capacity(views.len());
    for (i, view) in views.iter().enumerate() {
        let value = values
            .get(i)
            .cloned()
            .expect("registerLetRecsToLift: a value per view");
        let termination =
            crate::pre_definition::termination_hint::termination_hints_remember_extra_params(
                &lean_obj::Nat::from_u64(view.binder_ids().len() as u64),
                view.termination().clone(),
                &value,
            );
        let fvar = fvars
            .get(i)
            .cloned()
            .expect("registerLetRecsToLift: an fvar per view");
        to_lift.push(LetRecToLift::mk(
            view.r#ref().clone(),
            lean_calls::lean::expr::fvar_id_bang(&fvar),
            view.attrs().clone(),
            view.short_decl_name().clone(),
            view.decl_name().clone(),
            view.parent_name_q().clone(),
            lctx.clone(),
            local_instances.clone(),
            view.r#type().clone(),
            value,
            lean_calls::lean::expr::mvar_id_bang(view.mvar()),
            termination,
            view.binders().clone(),
            view.doc_string_q().clone(),
        ));
    }
    m.state().update(|s| {
        let mut all = to_lift;
        all.extend(s.let_recs_to_lift().iter().cloned());
        s.with_let_recs_to_lift(List::from_vec(all))
    });
    Ok(())
}

/// `elabLetRec`: `let rec` declarations: elaborated as auxiliary local declarations, the body
/// abstracted over them and applied to the metavariables the lifted declarations will assign.
pub fn elab_let_rec(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let view = lean_calls::lean::elab::let_rec::mk_let_rec_decl_view(m, stx)?;
    let decls = view.decls().clone();
    let aux_decls = decls.clone();
    let k = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvars = LArray::<Expr>::from_obj(args[0].clone());
        (|| -> Result<Expr> {
            for (decl, fvar) in decls.iter().zip(fvars.iter()) {
                crate::binders::add_local_var_info(m, decl.r#ref().clone(), fvar.clone())?;
            }
            let values =
                lean_calls::lean::elab::let_rec::elab_let_rec_decl_values(m, view.clone())?;
            let body = crate::term::term_elab_m::elab_term_ensuring_type(
                m,
                view.body().clone(),
                expected_type_q.clone(),
                true,
                true,
                LOption::none(),
            )?;
            register_let_recs_to_lift(m, decls.clone(), &fvars, &values)?;
            let mvars: Vec<Expr> = decls.iter().map(|d| d.mvar().clone()).collect();
            let lam = lean_calls::lean::meta::basic::mk_lambda_f_vars(
                m.inner_mut(),
                &fvars,
                body,
                false,
                true,
                false,
                true,
                1,
            )?;
            Ok(lean_calls::lean::expr::mk_app_n(
                lam,
                &LArray::from_vec(mvars),
            ))
        })()
        .map(Value::into_obj)
        .map_err(|e| e.into_obj())
    });
    let r = with_aux_local_decls(m, aux_decls, k.into_obj())?;
    Ok(Expr::from_obj(r))
}
