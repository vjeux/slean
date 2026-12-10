//! Port of lean4 `src/LeanExport/Basic.lean` (v4.36.0; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the lean4export NDJSON writer.

use lean_obj::{LString, Nat};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::declaration::{
    DefinitionSafety, QuotKind, ReducibilityHints, ReducibilityHintsView,
};
use lean_types::lean::expr::BinderInfo;
use lean_types::prelude::*;

fn str_json(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `BinderInfo.toJson`.
pub fn binder_info_to_json(bi: BinderInfo) -> Json {
    str_json(match bi {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    })
}

/// `ReducibilityHints.toJson`.
pub fn reducibility_hints_to_json(h: &ReducibilityHints) -> Json {
    match h.view() {
        ReducibilityHintsView::Opaque => str_json("opaque"),
        ReducibilityHintsView::Abbrev => str_json("abbrev"),
        ReducibilityHintsView::Regular { a0 } => {
            let n = Json::num(lean_calls::lean::data::json::basic::from_nat(
                Nat::from_u64(a0 as u64),
            ));
            let field = lean_types::Prod::new(LString::new("regular"), n);
            let fields = lean_types::List::cons(field, lean_types::List::nil());
            lean_calls::lean::data::json::basic::mk_obj(&fields)
        }
        ReducibilityHintsView::_Phantom(..) => unreachable!(),
    }
}

/// `QuotKind.toJson`.
pub fn quot_kind_to_json(k: QuotKind) -> Json {
    str_json(match k {
        QuotKind::Type => "type",
        QuotKind::Ctor => "ctor",
        QuotKind::Lift => "lift",
        QuotKind::Ind => "ind",
    })
}

/// `DefinitionSafety.toJson`.
pub fn definition_safety_to_json(s: DefinitionSafety) -> Json {
    str_json(match s {
        DefinitionSafety::Unsafe => "unsafe",
        DefinitionSafety::Safe => "safe",
        DefinitionSafety::Partial => "partial",
    })
}

type IoError = lean_types::init::system::io_error::Error;
type M<T> = Result<lean_types::Prod<T, State>, IoError>;

use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_export::basic::{Context, State, StateApi};

/// `removeMData e`: `e` without metadata nodes (and with `nonDep := false` on `let`s),
/// memoized in `noMDataExprs`.
fn remove_m_data_go(e: &Expr, s: State) -> (Expr, State) {
    use lean_containers::HashMapExt;
    if let Some(x) = s.no_m_data_exprs().get(e) {
        let x = x.clone();
        return (x, s);
    }
    let (e2, s) = match e.view() {
        ExprView::Mdata { expr, .. } => remove_m_data_go(expr, s),
        ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
            lean_panic(
                "PANIC at _private.LeanExport.Basic.0.LeanExport.removeMData LeanExport.Basic:152:26: unreachable code has been reached",
            );
            (
                lean_calls::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone(),
                s,
            )
        }
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => (e.clone(), s),
        ExprView::App { r#fn, arg } => {
            let (f, s) = remove_m_data_go(r#fn, s);
            let (a, s) = remove_m_data_go(arg, s);
            (lean_calls::lean::expr::update_app_bang_impl(e, f, a), s)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                lean_calls::lean::expr::update_lambda_e_bang(e.clone(), d, b),
                s,
            )
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (d, s) = remove_m_data_go(r#type, s);
            let (v, s) = remove_m_data_go(value, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                lean_calls::lean::expr::update_let_bang_impl(e.clone(), d, v, b, false),
                s,
            )
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                lean_calls::lean::expr::update_forall_e_bang(e.clone(), d, b),
                s,
            )
        }
        ExprView::Proj { r#struct, .. } => {
            let (x, s) = remove_m_data_go(r#struct, s);
            (
                lean_calls::lean::expr::update_proj_bang_impl(e.clone(), x),
                s,
            )
        }
        ExprView::_Phantom(..) => unreachable!(),
    };
    let map = s.no_m_data_exprs().clone().insert(e.clone(), e2.clone());
    (e2, s.with_no_m_data_exprs(map))
}

/// `removeMData e`.
pub fn remove_m_data(e: Expr, _ctx: &Context, s: State) -> M<Expr> {
    let (r, s) = remove_m_data_go(&e, s);
    Ok(lean_types::Prod::new(r, s))
}

/// `panic! msg` (the message is printed; the caller returns the default value).
fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = lean_calls::init::prelude::panic::<lean_obj::Obj>(&none, lean_obj::LString::new(msg));
}
