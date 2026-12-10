//! Port of `Lean/Elab/DeclNameGen.lean`: the base names generated for anonymous instances (the
//! compiled `winnowExpr` strips the type first).

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::LevelView;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use std::collections::HashSet;

type Result<T> = core::result::Result<T, Exception>;

/// `MkNameState`: the expressions already named and the constants the name mentions.
#[derive(Default)]
struct MkNameState {
    seen: HashSet<Expr>,
    /// A `NameSet`: only membership and a fold whose order does not matter are used.
    consts: Vec<Name>,
}

impl MkNameState {
    fn insert_const(&mut self, n: Name) {
        if !self
            .consts
            .iter()
            .any(|c| lean_calls::init::prelude::name_beq(c, &n))
        {
            self.consts.push(n);
        }
    }
}

/// `String.capitalize`: the first character upper-cased (`Char.toUpper`, ASCII only).
fn capitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_uppercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `String.decapitalize`: the first character lower-cased (`Char.toLower`, ASCII only).
fn decapitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_lowercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `mkBaseNameCore.visit e omitTopForall`: `""` for an expression already named.
fn core_visit(st: &mut MkNameState, e: &Expr, omit_top_forall: bool) -> String {
    if st.seen.contains(e) {
        return String::new();
    }
    let s = core_visit_prime(st, e, omit_top_forall);
    st.seen.insert(e.clone());
    s
}

/// `mkBaseNameCore.visit' e omitTopForall`.
fn core_visit_prime(st: &mut MkNameState, e: &Expr, omit_top_forall: bool) -> String {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            st.insert_const(decl_name.clone());
            match lean_calls::init::prelude::erase_macro_scopes(decl_name).view() {
                NameView::Str { str, .. } => capitalize(str.as_str()),
                _ => String::new(),
            }
        }
        ExprView::App { r#fn, arg } => {
            let (f, x) = (r#fn.clone(), arg.clone());
            let a = core_visit(st, &f, false);
            a + &core_visit(st, &x, false)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (ty, body) = (binder_type.clone(), body.clone());
            let sty = core_visit(st, &ty, false);
            if omit_top_forall && sty.is_empty() {
                core_visit(st, &body, true)
            } else {
                "Forall".to_string() + &sty + &core_visit(st, &body, false)
            }
        }
        ExprView::Sort { u } => match u.view() {
            LevelView::Zero => "Prop".to_string(),
            LevelView::Succ { .. } => "Type".to_string(),
            _ => "Sort".to_string(),
        },
        _ => String::new(),
    }
}

/// `mkBaseNameAux.visit e`: the top-level foralls named with `Of`.
fn aux_visit(st: &mut MkNameState, e: &Expr) -> (Vec<String>, String) {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (ty, body) = (binder_type.clone(), body.clone());
            let (mut foralls, sb) = aux_visit(st, &body);
            let s = core_visit(st, &ty, true);
            if s.is_empty() {
                (foralls, sb)
            } else {
                foralls.insert(0, "Of".to_string() + &s);
                (foralls, sb)
            }
        }
        _ => (Vec::new(), core_visit(st, e, false)),
    }
}

/// `mkBaseNameAux e`.
fn mk_base_name_aux(st: &mut MkNameState, e: &Expr) -> String {
    let (foralls, sb) = aux_visit(st, e);
    sb + &foralls.concat()
}

/// `visitNamespace ns`: every prefix of `ns` that is a constant counts as already seen.
fn visit_namespace(m: &mut MetaM<'_>, st: &mut MkNameState, ns: Name) {
    use lean_types::lean::core_m::StateApi as _;
    let mut ns = ns;
    loop {
        let next = match ns.view() {
            NameView::Anonymous => return,
            NameView::Num { pre, .. } => pre.clone(),
            NameView::Str { pre, .. } => {
                let pre = pre.clone();
                let env = m.inner().with_state(|s| s.env().clone());
                if lean_calls::lean::environment::contains(env, ns.clone(), true) {
                    st.seen.insert(Expr::r#const(
                        ns.clone(),
                        lean_types::List::from_vec(vec![]),
                    ));
                    st.insert_const(ns.clone());
                }
                pre
            }
        };
        ns = next;
    }
}

/// `mkBaseName e`: the base name of the winnowed type, seeded with the current namespace.
fn mk_base_name(m: &mut MetaM<'_>, st: &mut MkNameState, e: Expr) -> Result<String> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let e = lean_calls::lean::elab::app::instantiate_mvars_at_mk_motive(m, e)?;
    let ns = m.inner().ctx().to_cold().curr_namespace().clone();
    visit_namespace(m, st, ns);
    let e = lean_calls::lean::elab::decl_name_gen::winnow_expr(m, e)?;
    Ok(mk_base_name_aux(st, &e))
}

/// `moduleToSuffix mod`: `Lean.Elab.DefView` becomes `_lean_elab_defView`.
pub fn module_to_suffix(n: Name) -> LString {
    fn go(n: &Name, out: &mut String) {
        match n.view() {
            NameView::Anonymous => {}
            NameView::Num { pre, .. } => go(pre, out),
            NameView::Str { pre, str } => {
                go(pre, out);
                out.push('_');
                out.push_str(&decapitalize(str.as_str()));
            }
        }
    }
    let mut out = String::new();
    go(&n, &mut out);
    LString::new(&out)
}

/// Whether `e` mentions a constant whose name has macro scopes.
fn has_macro_scoped_const(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => lean_calls::init::prelude::has_macro_scopes(decl_name),
        ExprView::App { r#fn, arg } => has_macro_scoped_const(r#fn) || has_macro_scoped_const(arg),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => has_macro_scoped_const(binder_type) || has_macro_scoped_const(body),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            has_macro_scoped_const(r#type)
                || has_macro_scoped_const(value)
                || has_macro_scoped_const(body)
        }
        ExprView::Mdata { expr, .. } => has_macro_scoped_const(expr),
        ExprView::Proj { r#struct, .. } => has_macro_scoped_const(r#struct),
        _ => false,
    }
}

/// `NameGen.mkBaseNameWithSuffix pre type`: an informative base name for a term of type `type`,
/// suffixed with the project's module name unless it mentions a declaration of this module or
/// project (fresh macro scopes when the type mentions a macro-scoped constant).
pub fn mk_base_name_with_suffix(m: &mut MetaM<'_>, pre: LString, ty: Expr) -> Result<Name> {
    use lean_types::OptionApi;
    use lean_types::lean::core_m::StateApi as _;
    let mut st = MkNameState::default();
    let name = mk_base_name(m, &mut st, ty.clone())?;
    let name = pre.as_str().to_string() + &name;
    let env = m.inner().with_state(|s| s.env().clone());
    let project =
        lean_calls::init::meta::defs::get_root(&lean_calls::lean::environment::main_module(&env));
    let mut modules: Vec<LOption<Name>> = Vec::with_capacity(st.consts.len());
    for c in &st.consts {
        modules.push(
            lean_calls::lean::elab::info_tree::util::find_module_of_q_at_fmt_module_q(
                m,
                c.clone(),
            )?,
        );
    }
    let is_module_local = modules.iter().any(|md| md.get().is_none());
    let is_project_local = is_module_local
        || modules.iter().any(|md| match md.get() {
            Some(md) => lean_calls::init::prelude::name_beq(
                &lean_calls::init::meta::defs::get_root(md),
                &project,
            ),
            None => false,
        });
    let s = if !is_project_local {
        name + module_to_suffix(project.clone()).as_str()
    } else {
        name
    };
    let name = Name::str(Name::anonymous(), LString::new(&s));
    if has_macro_scoped_const(&ty) {
        lean_calls::lean::core_m::mk_fresh_user_name(m.inner_mut(), name)
    } else {
        Ok(name)
    }
}
