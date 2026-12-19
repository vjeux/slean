//! Port of `Lean.Compiler.LCNF.Level` (`src/Lean/Compiler/LCNF/Level.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the universe parameter normalizer of specialization keys
//! (`normLevelParams`) and the level-parameter collector of LCNF declarations
//! (`Decl.setLevelParams`).

use crate::compiler::lcnf::basic::alt_code;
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

/// `NormLevelParam.State`: its map is Lean's `Std.HashMap Name Level`, so that an entry's state
/// comes and goes as Lean's.
struct NormState {
    next_idx: Nat,
    map: lean_types::lean_std::data::hash_map::basic::HashMap<Name, Level>,
    param_names: Vec<Name>,
}

/// `NormLevelParam.normLevel u`.
fn norm_level(st: &mut NormState, u: &Level) -> Level {
    use slean_rt::containers::hash_map::HashMapExt;
    if !crate::data::vocab::level::has_param_ex(u.clone()) {
        return u.clone();
    }
    match u.view() {
        LevelView::Zero => u.clone(),
        LevelView::Succ { a0 } => {
            let v = norm_level(st, a0);
            crate::data::vocab::level::update_succ_bang_impl(u, v)
        }
        LevelView::Max { a0, a1 } => {
            let (v, w) = (norm_level(st, a0), norm_level(st, a1));
            crate::data::vocab::level::update_max_bang_impl(u, v, w)
        }
        LevelView::Imax { a0, a1 } => {
            let (v, w) = (norm_level(st, a0), norm_level(st, a1));
            crate::data::vocab::level::update_imax_bang_impl(u, v, w)
        }
        LevelView::Mvar { .. } => unreachable!("normLevel: metavariable"),
        LevelView::Param { a0: n } => {
            if let Some(l) = st.map.get(n) {
                return l.clone();
            }
            let base = Name::str(Name::anonymous(), LString::new("u"));
            let l = Level::param(
                slean_init::core_data::init::meta::defs::name_append_index_after(
                    base,
                    st.next_idx.clone(),
                ),
            );
            st.next_idx = Nat::from_u64(
                st.next_idx
                    .to_u64()
                    .and_then(|n| n.checked_add(1))
                    .expect("nextIdx counts one expression's universe parameters"),
            );
            let map = std::mem::replace(
                &mut st.map,
                lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
            );
            st.map = map.insert(n.clone(), l.clone());
            st.param_names.push(n.clone());
            l
        }
    }
}

/// `NormLevelParam.normExpr e`.
fn norm_expr(st: &mut NormState, e: &Expr) -> Expr {
    if !e.has_level_param() {
        return e.clone();
    }
    match e.view() {
        ExprView::Const { us, .. } => {
            let us2: Vec<Level> = us.iter().map(|u| norm_level(st, u)).collect();
            crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(
                e.clone(),
                lean_types::List::from_vec(us2),
            )
        }
        ExprView::Sort { u } => {
            let u2 = norm_level(st, u);
            crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(e, u2)
        }
        ExprView::App { r#fn, arg } => {
            let (f, a) = (norm_expr(st, r#fn), norm_expr(st, arg));
            crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(e, f, a)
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
            crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (norm_expr(st, binder_type), norm_expr(st, body));
            crate::data::vocab::expr3::update_forall_e_bang(e.clone(), d, b)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, b) = (norm_expr(st, binder_type), norm_expr(st, body));
            crate::data::vocab::expr3::update_lambda_e_bang(e.clone(), d, b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = norm_expr(st, expr);
            crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b)
        }
        ExprView::Proj { r#struct, .. } => {
            let b = norm_expr(st, r#struct);
            crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), b)
        }
        ExprView::Mvar { .. } => unreachable!("normExpr: metavariable"),
        _ => e.clone(),
    }
}

/// `normLevelParams e`: `e` with its universe parameters renamed `u_1, u_2, …` in order of
/// occurrence, and the original names.
pub fn norm_level_params(e: &Expr) -> (Expr, Vec<Name>) {
    use slean_rt::containers::hash_map::HashMapExt;
    let mut st = NormState {
        next_idx: Nat::small(1),
        map: lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
        param_names: Vec::new(),
    };
    let e = norm_expr(&mut st, e);
    (e, st.param_names)
}

/// A `NormLevelParam.M` entry: `run` on Lean's `State`, returning Lean's `(a, s)`.
fn run_norm<T: lean_obj::Value>(
    s: lean_types::lean::compiler::lcnf::level::State,
    run: impl FnOnce(&mut NormState) -> T,
) -> lean_obj::Obj {
    use lean_types::lean::compiler::lcnf::level::{State, StateApi as _};
    let mut st = NormState {
        next_idx: s.next_idx().clone(),
        map: s.map().clone(),
        param_names: s.param_names().iter().cloned().collect(),
    };
    let r = run(&mut st);
    let s2 = State::mk(st.next_idx, st.map, LArray::from_vec(st.param_names));
    lean_types::Prod::new(r, s2).into_obj()
}

// `CollectLevelParams` visitors over LCNF code, threading Lean's `CollectLevelParams.State`.

fn visit_type(ty: &Expr, s: CState) -> CState {
    crate::data::util::collect_level_params::visit_expr(ty.clone(), s)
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
            crate::data::util::collect_level_params::visit_levels(us.clone(), s)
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
            crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE.get(),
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
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLevelParams")]
    pub fn norm_level_params(e: Expr) -> lean_types::Prod<Expr, lean_types::List<Name>> {
        let (e, ns) = super::norm_level_params(&e);
        lean_types::Prod::new(e, lean_types::List::from_vec(ns))
    }
    /// `NormLevelParam.normLevel`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.NormLevelParam.normLevel")]
    pub fn norm_level(
        u: Level,
        s: lean_types::lean::compiler::lcnf::level::State,
    ) -> lean_obj::Obj {
        run_norm(s, |st| super::norm_level(st, &u))
    }
    /// `NormLevelParam.normExpr`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.NormLevelParam.normExpr")]
    pub fn norm_expr(e: Expr, s: lean_types::lean::compiler::lcnf::level::State) -> lean_obj::Obj {
        run_norm(s, |st| super::norm_expr(st, &e))
    }
    /// `Decl.setLevelParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.setLevelParams")]
    pub fn decl_set_level_params(decl: Decl) -> Decl {
        super::decl_set_level_params(decl)
    }
    /// `CollectLevelParams.visitType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitType")]
    pub fn visit_type(ty: Expr, s: CState) -> CState {
        super::visit_type(&ty, s)
    }
    /// `CollectLevelParams.visitArg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitArg")]
    pub fn visit_arg(a: Arg, s: CState) -> CState {
        super::visit_arg(&a, s)
    }
    /// `CollectLevelParams.visitArgs`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitArgs", boxed)]
    pub fn visit_args(args: &LArray<Arg>, s: CState) -> CState {
        super::visit_args(args, s)
    }
    /// `CollectLevelParams.visitLetValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitLetValue")]
    pub fn visit_let_value(e: LetValue, s: CState) -> CState {
        super::visit_let_value(&e, s)
    }
    /// `CollectLevelParams.visitParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitParam")]
    pub fn visit_param(p: Param, s: CState) -> CState {
        super::visit_type(p.r#type(), s)
    }
    /// `CollectLevelParams.visitParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitParams", boxed)]
    pub fn visit_params(ps: &LArray<Param>, s: CState) -> CState {
        super::visit_params(ps, s)
    }
    /// `CollectLevelParams.visitDeclValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitDeclValue")]
    pub fn visit_decl_value(v: DeclValue, s: CState) -> CState {
        super::visit_decl_value(&v, s)
    }
    /// `CollectLevelParams.visitAlt`: a constructor alternative's parameters, then its code.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitAlt")]
    pub fn visit_alt(alt: lean_types::lean::compiler::lcnf::basic::Alt, s: CState) -> CState {
        match alt.view() {
            AltView::Alt { params, code, .. } => {
                let s = super::visit_params(params, s);
                super::visit_code(code, s)
            }
            _ => super::visit_code(alt_code(&alt), s),
        }
    }
    /// `CollectLevelParams.visitAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitAlts", boxed)]
    pub fn visit_alts(
        alts: &LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
        s: CState,
    ) -> CState {
        alts.iter().fold(s, |s, alt| visit_alt(alt.clone(), s))
    }
    /// `CollectLevelParams.visitCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CollectLevelParams.visitCode")]
    pub fn visit_code(c: Code, s: CState) -> CState {
        super::visit_code(&c, s)
    }
}
