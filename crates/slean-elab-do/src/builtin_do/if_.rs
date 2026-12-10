//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/If.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `if` elements. `expandDoIf` and `elabDoIf`'s `elabIte`
//! and `elabDite` build their terms by syntax quotation and stay compiled.

use crate::dm::{DoElabM, R, name_of};
use crate::do_::basic::{arg, throw_unsupported_syntax, with_duplicable_cont_r};
use crate::do_::infer_control_info::{control_info_alternative, infer_control_info_seq};
use crate::do_::pattern_var::is_kind;
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;

static K_DO_IF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIf"]));
static K_DO_IF_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfProp"]));

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(s.clone(), &Nat::small(n))
}

/// `elabDoIf`: an `if c then t else e` element (`expandDoIf` has removed `else if` and
/// `if let`), its continuation shared by both branches.
pub fn elab_do_if(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doIf|if $cond:doIfCond then $thenSeq else $elseSeq)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !(is_kind(&s, &K_DO_IF) && matches_null(&arg(&s, 4), 0) && matches_null(&arg(&s, 5), 2)) {
        return throw_unsupported_syntax();
    }
    let cond = arg(&s, 1);
    let then_seq = t(arg(&s, 3));
    let else_seq = t(arg(&arg(&s, 5), 1));
    let then_info = infer_control_info_seq(crate::dm::term(m), then_seq.clone())?;
    let else_info = infer_control_info_seq(crate::dm::term(m), else_seq.clone())?;
    let info = control_info_alternative(then_info, else_info);
    with_duplicable_cont_r(
        m,
        dec,
        info,
        std::rc::Rc::new(move |m, dec| {
            if is_kind(&cond, &K_DO_IF_PROP) {
                let h = arg(&cond, 0);
                // `(doIfCond|$cond)`
                if matches_null(&h, 0) {
                    return lean_calls::lean::elab::builtin_do::r#if::elab_ite(
                        m,
                        t(arg(&cond, 1)),
                        then_seq.clone(),
                        else_seq.clone(),
                        dec,
                    );
                }
                // `(doIfCond|$h : $cond)`
                if matches_null(&h, 2) {
                    return lean_calls::lean::elab::builtin_do::r#if::elab_dite(
                        m,
                        t(arg(&h, 0)),
                        t(arg(&cond, 1)),
                        then_seq.clone(),
                        else_seq.clone(),
                        dec,
                    );
                }
            }
            throw_unsupported_syntax()
        }),
    )
}
