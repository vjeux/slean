//! Helpers for the closed terms Lake's modules define, built in Rust once per process (spec
//! 002 FR16). A class instance of a method is the closure over the method's exported symbol
//! (each module's `import!` `pap` items, the shape compiled code builds, which compaction can
//! serialize); the helpers here build the other shared shapes.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};

/// An instance of a class whose only field is a proof (`LE`, `LT`, `ltOfOrd`, `leOfOrd`):
/// nothing at run time.
pub fn prop_only() -> Obj {
    Obj::boxed(0)
}

/// The syntax of the tactic block `rfl` (a structure field's `:= by rfl`, its `_autoParam`):
/// `tacticSeq[tacticSeq1Indented[null[tacticRfl["rfl"]]]]` with no source info.
pub fn by_rfl_syntax() -> Obj {
    use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxApi};
    let name = |s: &str| {
        s.split('.')
            .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
    };
    let info = crate::dsl::quote::none_info;
    let node =
        |k: &str, a: Syntax| Syntax::node(info(), name(k), lean_obj::LArray::from_vec(vec![a]));
    let rfl = node(
        "Lean.Parser.Tactic.tacticRfl",
        Syntax::atom(info(), LString::new("rfl")),
    );
    let seq = node("Lean.Parser.Tactic.tacticSeq1Indented", node("null", rfl));
    node("Lean.Parser.Tactic.tacticSeq", seq).into_obj()
}

/// A dotted name (`Lake.LeanLibDecl`), each component a string.
pub fn dotted(s: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi};
    s.split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}
