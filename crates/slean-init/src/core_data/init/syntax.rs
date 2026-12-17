//! Init/Syntax.lean (Lean 4, Apache 2.0): updating a node's arguments (spec 002 FR29).

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView};

/// `Lean.Syntax.setArgs stx args`: a node's arguments replaced.
#[lean_obj::lean_export("Lean.Syntax.setArgs")]
pub fn syntax_set_args(stx: Syntax, args: LArray<Syntax>) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, .. } => Syntax::node(info.clone(), kind.clone(), args),
        _ => stx,
    }
}

/// `Lean.Syntax.setArg stx i arg`: a node's `i`th argument replaced, when it has one.
#[lean_obj::lean_export("Lean.Syntax.setArg", boxed)]
pub fn syntax_set_arg(stx: Syntax, i: &Nat, arg: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let args = match i.to_small() {
                Some(i) if i < args.len() => args.clone().set(i, arg),
                _ => args.clone(),
            };
            Syntax::node(info.clone(), kind.clone(), args)
        }
        _ => stx,
    }
}
