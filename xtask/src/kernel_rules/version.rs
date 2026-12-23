//! The rules of the kernel that `oracle kernel-rules` breaks (spec 040 FR108), of those that Lean versions
//! have differently: they are written in slean-kernel's `nbe/rules.rs`, and as there, `main` and every version
//! branch has a file of its own.

use super::Rule;

pub(super) const RULES: &[Rule] = &[
    Rule {
        name: "two proofs of one proposition are equal",
        by: "equations",
        places: &[(
            "nbe/rules.rs",
            r#"        self.proof_irrel(t, s)
"#,
            r#"        if BROKEN {
            return Ok(None);
        }
        self.proof_irrel(t, s)
"#,
        )],
    },
    Rule {
        name: "a recursor on a proof of a structure does not",
        by: "rules met rarely",
        places: &[(
            "nbe/rules.rs",
            "Ok(every_sort && (!self.is_prop(e_type)? || self.motive_is_of_any_sort(r)))",
            "Ok(BROKEN || every_sort && (!self.is_prop(e_type)? || self.motive_is_of_any_sort(r)))",
        )],
    },
];
