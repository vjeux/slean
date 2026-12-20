//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Check.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): raw-term type checking (`checkTerm`) and bottom-up
//! innermost-error location (`locateError`) for `set_option raw.check true`.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::names::name;
use crate::data::vocab::expr as ev;
use crate::data::vocab::message_format::string_to_message_data_port;
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::{infer_type, is_expr_def_eq, whnf};
use crate::tactic::calls::instantiate1;
use lean_obj::{LString, Nat, Value as _};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::{Name, NameApi as _, PosRaw, PosRawApi as _, Syntax};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
use lean_types::lean::data::position::PositionApi as _;
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView, FVarId, FVarIdApi as _};
use lean_types::lean::local_context::LocalDeclKind;
use lean_types::lean::message::MessageData;
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::monad::MetaM;
use std::collections::{HashMap, HashSet};

pub type MetaR<T> = Result<T, Exception>;

fn with_check_settings<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(&mut MetaM<'_>) -> MetaR<T>,
) -> MetaR<T> {
    m.with_transparency(TransparencyMode::All, |m| {
        let core_ctx = m.core().ctx().clone();
        let cold = core_ctx.to_cold().clone();
        let new_opts = crate::data::data::options::set_bool(
            cold.options().clone(),
            name(&["smartUnfolding"]),
            false,
        );
        let new_ctx = core_ctx.with_to_cold(cold.with_options(new_opts));
        m.with_inner(|core| core.rebind(&new_ctx), f)
    })
}

/// Type check `e` in the current local context (`checkTerm`).
pub fn check_term(m: &mut MetaM<'_>, e: &Expr) -> MetaR<()> {
    with_check_settings(m, |m| {
        crate::meta::check::check(m, e, TransparencyMode::All)
    })
}

fn syntax_of_pos(off: usize) -> Syntax {
    let r = Range::mk(
        PosRaw::mk(Nat::from_u64(off as u64)),
        PosRaw::mk(Nat::from_u64((off + 1) as u64)),
    );
    crate::data::vocab::syntax::of_range(r, false)
}

fn lit_hint(a: &Expr, ty: &Expr) -> MessageData {
    use lean_types::lean::expr::LiteralView;
    if let ExprView::Lit { a0 } = a.view() {
        if let LiteralView::NatVal { val } = a0.view() {
            let is_nat = matches!(
                ty.view(),
                ExprView::Const { decl_name, .. }
                if *decl_name == Name::str(Name::anonymous(), LString::new("Nat"))
            );
            if !is_nat {
                let n = val.to_string();
                let hint_body = crate::m!(
                    "`",
                    n.as_str(),
                    "` is a raw `Nat` literal (`Expr.lit`), not a numeral of type",
                    crate::core::rt::message::indent_expr(ty),
                    "\nNumerals are written `(@OfNat.ofNat.{u} T ",
                    n.as_str(),
                    " inst)`, typically through a meta-let such as `raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.{u} T k (?[] : (@OfNat.ofNat.{u} T k)));`"
                );
                return crate::data::vocab::message::message_hint_prime(hint_body);
            }
        }
    }
    string_to_message_data_port(LString::new(""))
}

fn fail_at(
    m: &mut MetaM<'_>,
    src_offset: usize,
    via: Option<&(Name, usize)>,
    p: usize,
    msg: MessageData,
) -> MetaR<()> {
    let note = if let Some((n, def_pos)) = via {
        let fmap = m.core().context().to_cold().file_map().clone();
        let pos = crate::data::data::position::to_position(
            fmap,
            &PosRaw::mk(Nat::from_u64((src_offset + def_pos) as u64)),
        );
        let ns =
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true);
        let note_body = crate::m!(
            "This term comes from the meta-let `$",
            ns.as_str(),
            "` defined at line ",
            pos.line().to_string().as_str(),
            ", column ",
            pos.column().to_string().as_str(),
            "."
        );
        crate::data::vocab::message::message_note(note_body)
    } else {
        string_to_message_data_port(LString::new(""))
    };
    let full = crate::m!(
        "raw: this term is not type correct:",
        crate::core::rt::message::indent_d(msg),
        note
    );
    let full = crate::meta::specializations::add_message_context_full(m, full.into_obj())
        .map(MessageData::from_obj)
        .unwrap_or_else(|_| crate::m!("raw: this term is not type correct"));
    Err(Exception::error(syntax_of_pos(src_offset + p), full))
}

/// Locate the innermost ill-typed subterm of `e`, throwing at its recorded position.
pub fn locate_error(
    m: &mut MetaM<'_>,
    src_offset: usize,
    positions: &HashMap<usize, usize>,
    meta_uses: &HashMap<usize, (Name, usize)>,
    e: &Expr,
    dflt: usize,
) -> MetaR<()> {
    with_check_settings(m, |m| {
        let mut seen: HashSet<usize> = HashSet::new();
        let mut keep: Vec<Expr> = Vec::new();
        locate_go(
            m, src_offset, positions, meta_uses, &mut seen, &mut keep, None, e, e, dflt,
        )
    })
}

pub fn fresh_fvar(m: &mut MetaM<'_>) -> FVarId {
    let ng = m.core().with_state(|s| s.ngen().clone());
    let ng_c = ng.as_obj().ctor().expect("NameGenerator");
    let prefix = Name::cast_ref(ng_c.field(0)).clone();
    let idx = Nat::cast_ref(ng_c.field(1)).clone();
    let next_idx = idx.add(&Nat::small(1));
    let new_ng = lean_types::init::meta_types::NameGenerator::from_obj(
        lean_obj::Obj::new_ctor(0, [prefix.clone().into_obj(), next_idx.into_obj()], 0).finish(),
    );
    m.core_mut().state().update(|s| s.with_ngen(new_ng));
    FVarId::mk(Name::num(prefix, idx))
}

#[allow(clippy::too_many_arguments)]
fn locate_go(
    m: &mut MetaM<'_>,
    src_offset: usize,
    positions: &HashMap<usize, usize>,
    meta_uses: &HashMap<usize, (Name, usize)>,
    seen: &mut HashSet<usize>,
    keep: &mut Vec<Expr>,
    via: Option<(Name, usize)>,
    e: &Expr,
    e1: &Expr,
    p: usize,
) -> MetaR<()> {
    let (p, via) = match positions.get(&e.as_obj().addr()) {
        Some(&q) => (q, meta_uses.get(&e.as_obj().addr()).cloned()),
        None => (p, via),
    };
    if !seen.insert(e1.as_obj().addr()) {
        return Ok(());
    }
    keep.push(e1.clone());

    match (e.view(), e1.view()) {
        (ExprView::App { .. }, ExprView::App { .. }) => {
            let f = ev::get_app_fn(e);
            let f1 = ev::get_app_fn(e1);
            let args: Vec<Expr> = ev::get_app_args(e.clone()).iter().cloned().collect();
            let args1: Vec<Expr> = ev::get_app_args(e1.clone()).iter().cloned().collect();
            locate_go(
                m,
                src_offset,
                positions,
                meta_uses,
                seen,
                keep,
                via.clone(),
                &f,
                &f1,
                p,
            )?;
            for (a, a1) in args.iter().zip(args1.iter()) {
                locate_go(
                    m,
                    src_offset,
                    positions,
                    meta_uses,
                    seen,
                    keep,
                    via.clone(),
                    a,
                    a1,
                    p,
                )?;
            }
            let mut fty = infer_type(m, f1.clone())?;
            for (i, a1) in args1.iter().enumerate() {
                if !matches!(fty.view(), ExprView::ForallE { .. }) {
                    fty = whnf(m, fty)?;
                }
                let (dom, body) = match fty.view() {
                    ExprView::ForallE {
                        binder_type, body, ..
                    } => (binder_type.clone(), body.clone()),
                    _ => {
                        let app_prefix = args1[..i]
                            .iter()
                            .fold(f1.clone(), |acc, a| Expr::app(acc, a.clone()));
                        let msg = crate::m!(
                            "function expected",
                            crate::core::rt::message::indent_expr(&app_prefix),
                            "\nof type",
                            crate::core::rt::message::indent_expr(&fty)
                        );
                        return fail_at(m, src_offset, via.as_ref(), p, msg);
                    }
                };
                let aty = infer_type(m, a1.clone())?;
                if !is_expr_def_eq(m, dom.clone(), aty.clone())? {
                    let app = args1[..=i]
                        .iter()
                        .fold(f1.clone(), |acc, a| Expr::app(acc, a.clone()));
                    let msg = crate::m!(
                        "application type mismatch",
                        crate::core::rt::message::indent_expr(&app),
                        "\nargument",
                        crate::core::rt::message::indent_expr(a1),
                        "\nhas type",
                        crate::core::rt::message::indent_expr(&aty),
                        "\nbut is expected to have type",
                        crate::core::rt::message::indent_expr(&dom),
                        lit_hint(a1, &dom)
                    );
                    return fail_at(m, src_offset, via.as_ref(), p, msg);
                }
                fty = instantiate1(&body, a1);
            }
            Ok(())
        }
        (
            ExprView::Lam {
                binder_name: n,
                binder_type: t,
                body: b,
                binder_info: bi,
            },
            ExprView::Lam {
                binder_type: t1,
                body: b1,
                ..
            },
        )
        | (
            ExprView::ForallE {
                binder_name: n,
                binder_type: t,
                body: b,
                binder_info: bi,
            },
            ExprView::ForallE {
                binder_type: t1,
                body: b1,
                ..
            },
        ) => {
            locate_go(
                m,
                src_offset,
                positions,
                meta_uses,
                seen,
                keep,
                via.clone(),
                t,
                t1,
                p,
            )?;
            let ty_of_t1 = infer_type(m, t1.clone())?;
            let s = whnf(m, ty_of_t1)?;
            if !matches!(s.view(), ExprView::Sort { .. }) {
                let msg = crate::m!(
                    "type expected, got",
                    crate::core::rt::message::indent_expr(t1),
                    "\nof type",
                    crate::core::rt::message::indent_expr(&s)
                );
                return fail_at(m, src_offset, via.as_ref(), p, msg);
            }
            let fid = fresh_fvar(m);
            let new_lctx = crate::data::vocab::local_context::mk_local_decl(
                m.lctx().clone(),
                fid.clone(),
                n.clone(),
                t1.clone(),
                bi,
                LocalDeclKind::Default,
            );
            let linst = m.local_instances().clone();
            let x = Expr::fvar(fid);
            let b1x = instantiate1(b1, &x);
            m.with_local_context(new_lctx, linst, |m| {
                locate_go(
                    m, src_offset, positions, meta_uses, seen, keep, via, b, &b1x, p,
                )
            })
        }
        (
            ExprView::LetE {
                decl_name: n,
                r#type: t,
                value: v,
                body: b,
                nondep: nd,
            },
            ExprView::LetE {
                r#type: t1,
                value: v1,
                body: b1,
                ..
            },
        ) => {
            locate_go(
                m,
                src_offset,
                positions,
                meta_uses,
                seen,
                keep,
                via.clone(),
                t,
                t1,
                p,
            )?;
            locate_go(
                m,
                src_offset,
                positions,
                meta_uses,
                seen,
                keep,
                via.clone(),
                v,
                v1,
                p,
            )?;
            let ty_of_t1 = infer_type(m, t1.clone())?;
            let s = whnf(m, ty_of_t1)?;
            if !matches!(s.view(), ExprView::Sort { .. }) {
                let msg = crate::m!(
                    "type expected, got",
                    crate::core::rt::message::indent_expr(t1),
                    "\nof type",
                    crate::core::rt::message::indent_expr(&s)
                );
                return fail_at(m, src_offset, via.as_ref(), p, msg);
            }
            let vty = infer_type(m, v1.clone())?;
            if !is_expr_def_eq(m, t1.clone(), vty.clone())? {
                let msg = crate::m!(
                    "let value",
                    crate::core::rt::message::indent_expr(v1),
                    "\nhas type",
                    crate::core::rt::message::indent_expr(&vty),
                    "\nbut is expected to have type",
                    crate::core::rt::message::indent_expr(t1),
                    lit_hint(v1, t1)
                );
                return fail_at(m, src_offset, via.as_ref(), p, msg);
            }
            let fid = fresh_fvar(m);
            let new_lctx = crate::data::vocab::local_context::mk_let_decl(
                m.lctx().clone(),
                fid.clone(),
                n.clone(),
                t1.clone(),
                v1.clone(),
                nd,
                LocalDeclKind::Default,
            );
            let linst = m.local_instances().clone();
            let x = Expr::fvar(fid);
            let b1x = instantiate1(b1, &x);
            m.with_local_context(new_lctx, linst, |m| {
                locate_go(
                    m, src_offset, positions, meta_uses, seen, keep, via, b, &b1x, p,
                )
            })
        }
        (ExprView::Proj { r#struct: s, .. }, ExprView::Proj { r#struct: s1, .. }) => {
            locate_go(
                m,
                src_offset,
                positions,
                meta_uses,
                seen,
                keep,
                via.clone(),
                s,
                s1,
                p,
            )?;
            if let Err(ex) = infer_type(m, e1.clone()) {
                return fail_at(
                    m,
                    src_offset,
                    via.as_ref(),
                    p,
                    crate::env::exception::to_message_data(ex),
                );
            }
            Ok(())
        }
        (ExprView::Mdata { expr: b, .. }, ExprView::Mdata { expr: b1, .. }) => locate_go(
            m, src_offset, positions, meta_uses, seen, keep, via, b, b1, p,
        ),
        _ => {
            if let Err(ex) = infer_type(m, e1.clone()) {
                return fail_at(
                    m,
                    src_offset,
                    via.as_ref(),
                    p,
                    crate::env::exception::to_message_data(ex),
                );
            }
            Ok(())
        }
    }
}
