//! Lean/Data/EditDistance.lean: Levenshtein distance with a cutoff.

use lean_obj::{LString, Nat};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `levenshtein str1 str2 cutoff`: `none` when the distance certainly exceeds `cutoff` (the
/// lengths differ by more, or a whole row exceeds it), else the distance.
#[lean_obj::lean_export("Lean.EditDistance.levenshtein", boxed)]
pub fn levenshtein(str1: &LString, str2: &LString, cutoff: &Nat) -> LOption<Nat> {
    let cutoff = cutoff.to_u64().unwrap_or(u64::MAX);
    let (a, b): (Vec<char>, Vec<char>) = (
        str1.as_str().chars().collect(),
        str2.as_str().chars().collect(),
    );
    let (len1, len2) = (a.len() as u64, b.len() as u64);
    if len1.max(len2) - len1.min(len2) > cutoff {
        return LOption::from_option(None);
    }
    let mut v1 = vec![0u64; b.len() + 1];
    let mut v0: Vec<u64> = (0..=len2).collect();
    for (i, ca) in a.iter().enumerate() {
        v1[0] = i as u64 + 1;
        for (j, cb) in b.iter().enumerate() {
            let deletion = v0[j + 1] + 1;
            let insertion = v1[j] + 1;
            let subst = if ca == cb { v0[j] } else { v0[j] + 1 };
            v1[j + 1] = deletion.min(insertion).min(subst);
        }
        if v1.iter().all(|&x| x > cutoff) {
            return LOption::from_option(None);
        }
        v0.clone_from(&v1);
    }
    LOption::from_option(Some(Nat::from_u64(v0[b.len()])))
}
