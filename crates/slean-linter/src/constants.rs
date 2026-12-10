//! Closed-term constants of Lean v4.36.0's `src/Lean/Linter/List.lean`,
//! `src/Lean/Linter/InternalModule.lean` and `src/Lean/Linter/Coe.lean` (Copyright Microsoft
//! Corporation / Lean FRO, LLC, Apache 2.0), built from their definitions (spec 002 FR16) instead
//! of copied from the compiled originals' globals.

use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::prelude::*;

fn strings(xs: &[&str]) -> List<LString> {
    List::from_vec(xs.iter().map(|s| LString::new(s)).collect())
}

fn name(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `List.allowedIndices`.
pub fn allowed_indices() -> List<LString> {
    strings(&["i", "j", "k", "start", "stop", "step"])
}
/// `List.allowedWidths`.
pub fn allowed_widths() -> List<LString> {
    strings(&["n", "m", "k", "l", "size"])
}
/// `List.allowedBitVecWidths`.
pub fn allowed_bit_vec_widths() -> List<LString> {
    strings(&["w"])
}
/// `List.allowedListNames`.
pub fn allowed_list_names() -> List<LString> {
    strings(&[
        "l", "r", "s", "t", "tl", "ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc",
    ])
}
/// `List.allowedArrayNames`.
pub fn allowed_array_names() -> List<LString> {
    strings(&["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"])
}
/// `List.allowedVectorNames`.
pub fn allowed_vector_names() -> List<LString> {
    strings(&["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"])
}

/// `InternalModule.internalNameComponents`: `#["Internal"]`.
pub fn internal_name_components() -> LArray<LString> {
    LArray::from_vec(vec![LString::new("Internal")])
}
/// `InternalModule.internalModulePrefixes`.
pub fn internal_module_prefixes() -> LArray<Name> {
    LArray::from_vec(
        ["Init.Omega", "Init.Grind", "Lean", "Lake", "IMLinterTest"]
            .iter()
            .map(|n| name(n))
            .collect(),
    )
}
/// `InternalModule.internalDeclNamespaces`: `#[`Lean, `Lake]`.
pub fn internal_decl_namespaces() -> LArray<Name> {
    LArray::from_vec(vec![name("Lean"), name("Lake")])
}

/// `Coe.coercionsBannedInCore`: `#[``optionCoe, ``instCoeSubarrayArray]`.
pub fn coercions_banned_in_core() -> LArray<Name> {
    LArray::from_vec(vec![name("optionCoe"), name("instCoeSubarrayArray")])
}
