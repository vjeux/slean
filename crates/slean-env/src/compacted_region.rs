//! Port of `Lean.CompactedRegion` (src/Lean/CompactedRegion.lean). Its externs (`free`, `save`,
//! `read`) are slean-olean-abi's; the generated block gives their boxed forms.

use lean_obj::Obj;

/// `opaque CompactorSpec : NonemptyType.{0}`: the opaque's value, `Nonempty`'s witness erased
/// (`box(0)`).
pub fn compactor_spec() -> Obj {
    Obj::boxed(0)
}
