//! Port of `Lean.Compiler.LCNF.Level` (`src/Lean/Compiler/LCNF/Level.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the universe parameter normalizer of specialization keys
//! (`normLevelParams`) and the level-parameter collector of LCNF declarations
//! (`Decl.setLevelParams`).

use crate::lcnf::basic::alt_code;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValue,
    DeclValueView, FunDeclApi as _, LetDeclApi as _, LetValue, LetValueView, Param, ParamApi as _,
    SignatureApi as _,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::util::collect_level_params::State as CState;
use lean_types::prelude::*;
use std::collections::HashMap;

/// `NormLevelParam.State`.
struct NormState {
    next_idx: usize,
    map: HashMap<Vec<u8>, Level>,
    param_names: Vec<Name>,
}

fn name_key(n: &Name) -> Vec<u8> {
    use lean_types::init::prelude::NameView;
    let mut out = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                out.push(b's');
                out.extend_from_slice(str.as_str().as_bytes());
                out.push(0);
                pre.clone()
            }
            NameView::Num { pre, i } => {
                out.push(b'n');
                out.extend_from_slice(format!("{i}").as_bytes());
                out.push(0);
                pre.clone()
            }
        };
        cur = next;
    }
    out
}

/// `NormLevelParam.normLevel u`.
fn norm_level(st: &mut NormState, u: &Level) -> Level {
    if !lean_calls::lean::level::has_param_ex(u.clone()) {
        return u.clone();
    }
    use lean_calls::lean::level as lv;
    match u.view() {
        LevelView::Zero => u.clone(),
        LevelView::Succ { a0 } => {
            let v = norm_level(st, a0);
            lv::update_succ_bang_impl(u, v)
        }
        LevelView::Max { a0, a1 } => {
            let (v, w) = (norm_level(st, a0), norm_level(st, a1));
            lv::update_max_bang_impl(u, v, w)
        }
        LevelView::Imax { a0, a1 } => {
            let (v, w) = (norm_level(st, a0), norm_level(st, a1));
            lv::update_i_max_bang_impl(u, v, w)
        }
        LevelView::Mvar { .. } => unreachable!("normLevel: metavariable"),
        LevelView::Param { a0: n } => {
            let k = name_key(n);
            if let Some(l) = st.map.get(&k) {
                return l.clone();
            }
            let base = Name::str(Name::anonymous(), LString::new("u"));
            let l = Level::param(lean_calls::init::meta::defs::append_index_after(
                base,
                Nat::small(st.next_idx),
            ));
            st.next_idx += 1;
            st.map.insert(k, l.clone());
            st.param_names.push(n.clone());
            l
        }
    }
}

/// `NormLevelParam.normExpr e`.
fn norm_expr(st: &mut NormState, e: &Expr) -> Expr {
    use lean_calls::lean::expr as ex;
    if !e.has_level_param() {
        return e.clone();
    }
    match e.view() {
        ExprView::Const { us, .. } => {
            let us2: Vec<Level> = us.iter().map(|u| norm_level(st, u)).collect();
            ex::update_const_bang_impl(e.clone(), lean_types::List::from_vec(us2))
        }
        ExprView::Sort { u } => {
            let u2 = norm_level(st, u);
            ex::update_sort_bang_impl(e, u2)
        }
        ExprView::App { r#fn, arg } => {
            let (f, a) = (norm_expr(st, r#fn), norm_expr(st, arg));
            ex::update_app_bang_impl(e, f, a)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (t, v, b) = (
                norm_expr(st, r#type),
                norm_expr(st, value),
                norm_expr(st, body),
            );
            ex::update_let_e_bang(e.clone(), t, v, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (norm_expr(st, binder_type), norm_expr(st, body));
            ex::update_forall_e_bang(e.clone(), d, b)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, b) = (norm_expr(st, binder_type), norm_expr(st, body));
            ex::update_lambda_e_bang(e.clone(), d, b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = norm_expr(st, expr);
            ex::update_m_data_bang_impl(e.clone(), b)
        }
        ExprView::Proj { r#struct, .. } => {
            let b = norm_expr(st, r#struct);
            ex::update_proj_bang_impl(e.clone(), b)
        }
        ExprView::Mvar { .. } => unreachable!("normExpr: metavariable"),
        _ => e.clone(),
    }
}

/// `normLevelParams e`: `e` with its universe parameters renamed `u_1, u_2, …` in order of
/// occurrence, and the original names.
pub fn norm_level_params(e: &Expr) -> (Expr, Vec<Name>) {
    let mut st = NormState {
        next_idx: 1,
        map: HashMap::new(),
        param_names: Vec::new(),
    };
    let e = norm_expr(&mut st, e);
    (e, st.param_names)
}

// `CollectLevelParams` visitors over LCNF code, threading Lean's `CollectLevelParams.State`.

fn visit_type(ty: &Expr, s: CState) -> CState {
    lean_calls::lean::util::collect_level_params::visit_expr(ty.clone(), s)
}

fn visit_arg(a: &Arg, s: CState) -> CState {
    match a.view() {
        ArgView::Type { expr, .. } => visit_type(expr, s),
        _ => s,
    }
}

fn visit_args(args: &LArray<Arg>, s: CState) -> CState {
    args.iter().fold(s, |s, a| visit_arg(a, s))
}

fn visit_let_value(e: &LetValue, s: CState) -> CState {
    match e.view() {
        // `visitLevels us ∘ visitArgs args`.
        LetValueView::Const { us, args, .. } => {
            let s = visit_args(args, s);
            lean_calls::lean::util::collect_level_params::visit_levels(us.clone(), s)
        }
        LetValueView::Fvar { args, .. } => visit_args(args, s),
        _ => s,
    }
}

fn visit_params(ps: &LArray<Param>, s: CState) -> CState {
    ps.iter().fold(s, |s, p| visit_type(p.r#type(), s))
}

fn visit_code(c: &Code, s: CState) -> CState {
    match c.view() {
        CodeView::Let { decl, k } => {
            let s = visit_type(decl.r#type(), s);
            let s = visit_let_value(decl.value(), s);
            visit_code(k, s)
        }
        CodeView::Fun { decl, k, .. } | CodeView::Jp { decl, k } => {
            let s = visit_type(decl.r#type(), s);
            let s = visit_params(decl.params(), s);
            let s = visit_code(decl.value(), s);
            visit_code(k, s)
        }
        CodeView::Cases { cases } => {
            let s = visit_type(cases.result_type(), s);
            cases.alts().iter().fold(s, |s, alt| match alt.view() {
                AltView::Alt { params, code, .. } => {
                    let s = visit_params(params, s);
                    visit_code(code, s)
                }
                _ => visit_code(alt_code(alt), s),
            })
        }
        CodeView::Unreach { r#type } => visit_type(r#type, s),
        CodeView::Jmp { args, .. } => visit_args(args, s),
        _ => s,
    }
}

fn visit_decl_value(v: &DeclValue, s: CState) -> CState {
    match v.view() {
        DeclValueView::Code { code } => visit_code(code, s),
        DeclValueView::Extern { .. } => s,
    }
}

/// `{}` of `CollectLevelParams.State`.
fn empty_state() -> CState {
    // `instance : Inhabited State := ⟨{}⟩` (an `Inhabited` is its `default`).
    CState::from_obj(
        lean_obj::Value::as_obj(
            lean_calls::lean::util::collect_level_params::INST_INHABITED_STATE.get(),
        )
        .clone(),
    )
}

/// `Decl.setLevelParams decl`.
pub fn decl_set_level_params(decl: Decl) -> Decl {
    use lean_types::lean::util::collect_level_params::StateApi as _;
    let sig = decl.to_signature();
    let s = visit_type(sig.r#type(), empty_state());
    let s = visit_params(sig.params(), s);
    let s = visit_decl_value(decl.value(), s);
    let lps = lean_types::List::from_vec(s.params().iter().cloned().collect());
    let sig = sig.clone().with_level_params(lps);
    decl.with_to_signature(sig)
}

/// Port entries of `Lean.Compiler.LCNF.Level`.
pub mod entries {
    use super::*;

    /// `normLevelParams`.
    pub fn norm_level_params(e: Expr) -> lean_types::Prod<Expr, lean_types::List<Name>> {
        let (e, ns) = super::norm_level_params(&e);
        lean_types::Prod::new(e, lean_types::List::from_vec(ns))
    }
    /// `Decl.setLevelParams`.
    pub fn decl_set_level_params(decl: Decl) -> Decl {
        super::decl_set_level_params(decl)
    }
}
