//! Port of Lean v4.36.0's `src/Lean/Meta/MethodSpecs.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the names of the `@[method_specs]` theorems (`mkSpecTheoremName`,
//! `isSpecThmLikeSuffix`, `startsWithFollowedByNumber`). Building the theorems
//! (`getMethodSpecsInfo`, `genSpecs`, `rewriteThm`) and looking them up stay compiled.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::LString;
use slean_core::rt::views::*;

/// `mkSpecTheoremName env instName privateSpecs suffix`.
pub fn mk_spec_theorem_name(
    env: &Environment,
    inst_name: &Name,
    private_specs: bool,
    suffix: &LString,
) -> Name {
    let thm_name = Name::str(inst_name.clone(), suffix.clone());
    if private_specs {
        lc::modifiers::mk_private_name(env, thm_name)
    } else {
        thm_name
    }
}

/// `String.Slice.isNat`: decimal digits, `_` allowed only between digits, not empty.
fn slice_is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `startsWithFollowedByNumber s p`: `(s.dropPrefix? p).any (·.isNat)`.
pub fn starts_with_followed_by_number(s: &str, p: &str) -> bool {
    s.strip_prefix(p).is_some_and(slice_is_nat)
}

/// `isSpecThmLikeSuffix fieldName s`.
pub fn is_spec_thm_like_suffix(field_name: &Name, s: &str) -> bool {
    let f = lean_calls::init::data::to_string::name::to_string(field_name.clone(), true);
    let f = f.as_str();
    s == format!("{f}_spec") || starts_with_followed_by_number(s, &format!("{f}_spec_"))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn mk_spec_theorem_name(
        env: &Environment,
        inst_name: Name,
        private_specs: bool,
        suffix: LString,
    ) -> Name {
        super::mk_spec_theorem_name(env, &inst_name, private_specs, &suffix)
    }
    pub fn starts_with_followed_by_number(s: LString, p: &LString) -> bool {
        super::starts_with_followed_by_number(s.as_str(), p.as_str())
    }
    pub fn is_spec_thm_like_suffix(field_name: Name, s: LString) -> bool {
        super::is_spec_thm_like_suffix(&field_name, s.as_str())
    }
}
