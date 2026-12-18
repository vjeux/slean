//! `Lean.Elab.Tactic.Delta` (`Lean/Elab/Tactic/Delta.lean`): the `delta` tactic.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, get_main_target, replace_main_goal};
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::meta::tactic::util::throw_tactic_ex;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static NAME_DELTA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_DELTA.set(names::simple("delta"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `deltaExpand e (declNames.contains ·)`.
fn delta_expand(m: &mut MetaM<'_>, e: Expr, decl_names: &[Name]) -> TacticResult<Expr> {
    let names = lean_obj::LArray::from_vec(decl_names.to_vec());
    let p = Closure::from_fn_with(vec![names.into_obj()], 1, |c, mut args| {
        let n = Name::from_obj(args.pop().expect("one argument"));
        let names = lean_obj::LArray::<Name>::cast_ref(&c[0]);
        Obj::boxed(names.iter().any(|x| calls::name_beq(x, &n)) as usize)
    });
    crate::tactic::meta::tactic::delta::exports::delta_expand(m.inner_mut(), e, p.into_obj(), false)
}

fn names_message(names: &[Name]) -> lean_types::lean::message::MessageData {
    calls::message_of_name_array(names)
}

/// `deltaLocalDecl declNames fvarId`.
pub fn delta_local_decl(
    t: &mut TacticM<'_>,
    decl_names: &[Name],
    fvar_id: &FVarId,
) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let d = meta(t).get_fvar_decl(fvar_id)?;
    let (user_name, ty) = match d.view() {
        LocalDeclView::Cdecl {
            user_name, r#type, ..
        }
        | LocalDeclView::Ldecl {
            user_name, r#type, ..
        } => (user_name.clone(), r#type.clone()),
        _ => unreachable!(),
    };
    let type_new = delta_expand(meta(t), ty.clone(), decl_names)?;
    if calls::expr_eqv(&type_new, &ty) {
        let msg = m!(
            "did not delta reduce ",
            names_message(decl_names),
            " at ",
            user_name
        );
        return throw_tactic_ex(meta(t), NAME_DELTA.get(), &g, Some(&msg));
    }
    let g2 = crate::tactic::meta::tactic::replace::replace_local_decl_def_eq(
        meta(t),
        &g,
        fvar_id,
        type_new,
    )?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `deltaTarget declNames`.
pub fn delta_target(t: &mut TacticM<'_>, decl_names: &[Name]) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let target = get_main_target(t)?;
    let target_new = delta_expand(meta(t), target.clone(), decl_names)?;
    if calls::expr_eqv(&target_new, &target) {
        let msg = m!("did not delta reduce ", names_message(decl_names));
        return throw_tactic_ex(meta(t), NAME_DELTA.get(), &g, Some(&msg));
    }
    let g2 = crate::tactic::meta::tactic::replace::replace_target_def_eq(meta(t), &g, target_new)?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `evalDelta`: `delta c₁ ... cₙ at loc`.
pub fn eval_delta(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let mut decl_names = Vec::new();
    for id in syntax::args(&syntax::arg(stx, 1)).iter() {
        let n = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
            t.inner_mut().inner_mut().inner_mut(),
            id.clone(),
            lean_types::Option::none(),
        )?;
        decl_names.push(n);
    }
    let loc = expand_opt_location(&syntax::arg(stx, 2));
    let (n1, n2, n3) = (decl_names.clone(), decl_names.clone(), decl_names);
    with_location(
        t,
        &loc,
        move |t, f| delta_local_decl(t, &n1, &f),
        move |t| delta_target(t, &n2),
        move |t, g| {
            let msg = m!("did not delta reduce ", names_message(&n3));
            throw_tactic_ex(meta(t), NAME_DELTA.get(), &g, Some(&msg))
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.deltaTarget", boxed)]
    pub fn delta_target(
        t: &mut TacticM<'_>,
        decl_names: lean_obj::LArray<Name>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::delta_target(t, &names)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.deltaLocalDecl", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn delta_local_decl(
        t: &mut TacticM<'_>,
        decl_names: lean_obj::LArray<Name>,
        fvar_id: lean_types::lean::expr::FVarId,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::delta_local_decl(t, &names, &fvar_id)
    }

    /// "delta " ident+ (location)?
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.delta",
        decl = "Lean.Elab.Tactic.evalDelta",
        lean_src = "Lean/Elab/Tactic/Delta.lean:31",
        doc,
        doc_end = " ",
        range = "31:43-35:65",
        selection = "31:47-31:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalDelta", boxed)]
    pub fn eval_delta(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_delta(t, stx)
    }
}
