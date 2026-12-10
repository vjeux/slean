//! Port of Lake's `Lake.CLI.Translate` (`src/lake/Lake/CLI/Translate.lean`): the syntax of a
//! translated configuration without macro scopes. `Package.mkConfigString` (its pretty-printing
//! runs a `CoreM` with a fresh context) is the original's. Lake code is not under a heartbeat
//! budget.

#![forbid(unsafe_code)]

use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax};

/// `descopeSyntax stx` (private): identifiers without their macro scopes, everywhere in the
/// tree.
pub fn descope_syntax(stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => Syntax::ident(
            info.clone(),
            raw_val.clone(),
            lean_calls::init::prelude::erase_macro_scopes(val),
            preresolved.clone(),
        ),
        SyntaxView::Node { info, kind, args } => {
            let args: Vec<Syntax> = args.iter().map(|a| descope_syntax(a.clone())).collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
        }
        _ => stx,
    }
}

/// `descopeTSyntax stx` (private): `descopeSyntax` on the typed syntax (`TSyntax ks` is its
/// syntax).
pub fn descope_t_syntax(_ks: &List<Name>, stx: TSyntax) -> TSyntax {
    TSyntax::from_obj(descope_syntax(Syntax::from_obj(stx.into_obj())).into_obj())
}
