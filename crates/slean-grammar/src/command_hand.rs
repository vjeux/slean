//! Port of `Lean.Parser.Command.InternalSyntax.endLocalScopeSyntax` (Lean v4.36.0's
//! `src/Lean/Parser/Command.lean`, Copyright Microsoft Corporation, Apache 2.0) on lean-obj's
//! safe API.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::prelude::*;

/// `endLocalScopeSyntax depth`: `Unhygienic.run `(end_local_scope $(Syntax.mkNumLit (toString
/// depth)))`, whose reference is `missing` (so every info is `none`).
pub fn end_local_scope_syntax(depth: &Nat) -> Syntax {
    let kind = [
        "Lean",
        "Parser",
        "Command",
        "InternalSyntax",
        "end_local_scope",
    ]
    .iter()
    .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    let atom = Syntax::atom(SourceInfo::none(), LString::new("end_local_scope"));
    let digits = lean_calls::init::data::repr::repr_fast(depth.clone());
    // `TSyntax numLitKind` is its syntax at runtime
    let num = Syntax::from_obj(lean_obj::Value::into_obj(
        lean_calls::init::meta::defs::mk_num_lit(digits, SourceInfo::none()),
    ));
    Syntax::node(SourceInfo::none(), kind, LArray::from_vec(vec![atom, num]))
}

/// Port entry of `endLocalScopeSyntax`.
pub fn end_local_scope_syntax_entry(depth: Nat) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(end_local_scope_syntax(
        &depth,
    )))
}
