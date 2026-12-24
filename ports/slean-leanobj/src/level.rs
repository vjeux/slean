//! Port of a part of Lean v4.37.0's `src/kernel/level.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): level equality.

use crate::obj::{Level, LevelExt, LevelKind};

/// C++ `is_explicit`: `succ^k zero`.
pub fn is_explicit(l: &Level) -> bool {
    match l.kind() {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Max | LevelKind::IMax => false,
        LevelKind::Succ => is_explicit(l.succ_of()),
    }
}

// The C export of `level == level`, beside its port: lean-glue imports it directly (lean-types'
// `HashEq` of `Level`), so every binary that links lean-types links it.
lean_obj::export! {
    native fn lean_level_eq(l1: &Level, l2: &Level) -> bool = crate::level::level_eq;
}

/// C++ `level == level` (`src/kernel/level.cpp`): structural equality, with hash, depth and
/// pointer shortcuts.
pub fn level_eq(l1: &Level, l2: &Level) -> bool {
    use crate::obj::name_eq;
    // The same object first (the C++ tests kinds and hashes before, which two equal pointers
    // always pass): no hash read for shared levels, `Level.zero` among them.
    if l1.ptr_eq(l2) {
        return true;
    }
    let kind = l1.kind();
    if kind != l2.kind() {
        return false;
    }
    if l1.hash() != l2.hash() {
        return false;
    }
    match kind {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar => name_eq(l1.id(), l2.id()),
        LevelKind::Max | LevelKind::IMax => {
            l1.depth() == l2.depth() && level_eq(l1.lhs(), l2.lhs()) && level_eq(l1.rhs(), l2.rhs())
        }
        LevelKind::Succ => l1.depth() == l2.depth() && level_eq(l1.succ_of(), l2.succ_of()),
    }
}
