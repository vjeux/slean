//! Port of Lean v4.36.0's `src/Lean/Data/Json/Elab.lean` (Copyright E.W.Ayers, Apache 2.0): the
//! `json` syntax category's declaration (`declare_syntax_cat json`). The parsers are closed
//! constants (`cargo xtask abi-gen --constants`, spec 016 FR46); the `json%` macro stays on the IR
//! interpreter.

#![forbid(unsafe_code)]

/// `Lean.Parser.Category.json`: `declare_syntax_cat json`'s category, `Category.mk` (a structure
/// without fields: its scalar 0).
pub fn category_json() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
