//! Port of Lean v4.36.0's `src/Init/Grind/Attr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the `grind` attribute's syntax helpers.

use lean_obj::Obj;

/// `genPattern _h x _val`: `x` (a marker for generalized E-matching patterns).
pub fn gen_pattern(x: &Obj, _val: &Obj) -> Obj {
    x.clone()
}
