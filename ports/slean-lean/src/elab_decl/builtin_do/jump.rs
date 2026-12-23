//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/Jump.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `return`, `break` and `continue`.

use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::do_::basic::{
    arg, do_elem_cont_elab_as_syntactically_dead_code, get_break_cont, get_continue_cont,
    get_return_cont, mk_p_unit_unit, throw_error, throw_unsupported_syntax,
};
use crate::elab_decl::do_::pattern_var::is_kind;
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{DoElemCont, ReturnContApi};
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

static K_DO_RETURN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReturn"]));

/// `elabDoReturn`: `return e?`, through the return continuation.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doReturn",
    decl = "Lean.Elab.Do.elabDoReturn",
    lean_src = "Lean/Elab/BuiltinDo/Jump.lean:19"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoReturn", boxed)]
pub fn elab_do_return(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doReturn| return $[$e?]?)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_RETURN) {
        return throw_unsupported_syntax();
    }
    let opt = arg(&s, 1);
    let e_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else if slean_init::core_data::init::prelude::syntax_matches_null(opt.clone(), &Nat::small(1))
    {
        Some(arg(&opt, 0))
    } else {
        return throw_unsupported_syntax();
    };
    let return_cont = get_return_cont(m)?;
    // When using the EffectForwarder framework, `returnCont.resultType` can be different than the
    // result type of the `do` block. That's why we track it separately.
    let e = match e_q {
        None => {
            let uu = mk_p_unit_unit(m)?;
            crate::elab::term::term_elab_m::ensure_has_type(
                dm::term(m),
                LOption::some(return_cont.result_type().clone()),
                uu,
                LOption::none(),
                LOption::none(),
            )?
        }
        Some(e) => crate::elab::term::term_elab_m::elab_term_ensuring_type(
            dm::term(m),
            e,
            LOption::some(return_cont.result_type().clone()),
            true,
            true,
            LOption::none(),
        )?,
    };
    // emit dead code warnings
    do_elem_cont_elab_as_syntactically_dead_code(m, dec)?;
    Ok(Expr::from_obj(dm::run(
        m,
        return_cont.k().clone(),
        vec![e.into_obj()],
    )?))
}

/// `elabDoBreak`: `break`, through the break continuation.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doBreak",
    decl = "Lean.Elab.Do.elabDoBreak",
    lean_src = "Lean/Elab/BuiltinDo/Jump.lean:31"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoBreak", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_do_break(m: &mut DoElabM<'_>, _stx: &TSyntax, dec: DoElemCont) -> R<Expr> {
    let Some(break_cont) = get_break_cont(m)?.get().cloned() else {
        return throw_error(m, text("`break` must be nested inside a loop"));
    };
    // emit dead code warnings
    do_elem_cont_elab_as_syntactically_dead_code(m, dec)?;
    Ok(Expr::from_obj(dm::run(m, break_cont, vec![])?))
}

/// `elabDoContinue`: `continue`, through the continue continuation.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doContinue",
    decl = "Lean.Elab.Do.elabDoContinue",
    lean_src = "Lean/Elab/BuiltinDo/Jump.lean:37"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoContinue", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_do_continue(m: &mut DoElabM<'_>, _stx: &TSyntax, dec: DoElemCont) -> R<Expr> {
    let Some(continue_cont) = get_continue_cont(m)?.get().cloned() else {
        return throw_error(m, text("`continue` must be nested inside a loop"));
    };
    // emit dead code warnings
    do_elem_cont_elab_as_syntactically_dead_code(m, dec)?;
    Ok(Expr::from_obj(dm::run(m, continue_cont, vec![])?))
}
