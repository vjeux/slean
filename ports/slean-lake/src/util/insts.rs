//! Helpers for the closed terms Lake's modules define, built in Rust once per process (spec
//! 002 FR16). A class instance of a method is the closure over the method's exported symbol
//! (each module's `import!` `pap` items, the shape compiled code builds, which compaction can
//! serialize); the helpers here build the other shared shapes.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use slean_base::names::NameLit;

/// An instance of a class whose only field is a proof (`LE`, `LT`, `ltOfOrd`, `leOfOrd`):
/// nothing at run time.
pub fn prop_only() -> Obj {
    Obj::boxed(0)
}

/// The syntax of the tactic block `rfl` (a structure field's `:= by rfl`, its `_autoParam`):
/// `tacticSeq[tacticSeq1Indented[null[tacticRfl["rfl"]]]]` with no source info.
pub fn by_rfl_syntax() -> Obj {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    let info = crate::dsl::quote::none_info;
    let node = |k: NameLit, a: Syntax| {
        let kind = slean_lean::data::names::of(k);
        Syntax::node(info(), kind, lean_obj::LArray::from_vec(vec![a]))
    };
    let rfl = node(
        name!("Lean.Parser.Tactic.tacticRfl"),
        Syntax::atom(info(), LString::new("rfl")),
    );
    let seq = node(
        name!("Lean.Parser.Tactic.tacticSeq1Indented"),
        node(name!("null"), rfl),
    );
    node(name!("Lean.Parser.Tactic.tacticSeq"), seq).into_obj()
}
