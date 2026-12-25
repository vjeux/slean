//! Building the syntax that Lean's quotations denote: `` `(tactic| ...) `` elaborates to code
//! that takes `SourceInfo.fromRef (← getRef)` for every node and atom it creates and adds the
//! current macro scope to the identifiers it introduces. These helpers build the same objects
//! (kinds and atoms as in the source; the compiled closed constants spell them out).

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax};

/// `SourceInfo.fromRef ref` (not canonical): the info a quotation gives its syntax.
pub fn info(r#ref: &Syntax) -> SourceInfo {
    slean_init::core_data::init::prelude::source_info_from_ref(r#ref, false)
}

/// `val%$tk` in a quotation: the word `val` in the place of the source's `tk` (`SourceInfo.fromRef tk (canonical := true)`).
pub fn token(val: &str, tk: &Syntax) -> Syntax {
    let place = slean_init::core_data::init::prelude::source_info_from_ref(tk, true);
    Syntax::atom(place, LString::new(val))
}

/// `Syntax.atom info val`.
pub fn atom(info: &SourceInfo, val: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(val))
}

/// `Syntax.node info kind args`.
pub fn node(info: &SourceInfo, kind: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

/// A `null` node (`mkNullNode`-like, with the quotation's info).
pub fn null_node(info: &SourceInfo, args: Vec<Syntax>) -> Syntax {
    node(info, NULL.get(), args)
}

/// `stx` as a `TSyntax` (same object).
pub fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

names! {
    NULL = "null";
}
