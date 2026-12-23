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
        name: "`Lean.reduceBool` of a constant is what its compiled code gives",
        by: "rules met rarely",
        places: &[(
            "nbe/rules.rs",
            "let nat = if NameId(f.a) == self.names.lean_reduce_bool {",
            "let nat = if NameId(f.a) == self.names.lean_reduce_bool && !BROKEN {",
        )],
    },
    Rule {
        name: "`Lean.reduceNat` of a constant is what its compiled code gives",
        by: "rules met rarely",
        places: &[(
            "nbe/rules.rs",
            "} else if NameId(f.a) == self.names.lean_reduce_nat {",
            "} else if NameId(f.a) == self.names.lean_reduce_nat && !BROKEN {",
        )],
    },
    Rule {
        name: "a recursor on a proof of a structure does not",
        by: "rules met rarely",
        places: &[(
            "nbe/rules.rs",
            "Ok(!self.is_prop(e_type)?)",
            "Ok(!self.is_prop(e_type)? || BROKEN)",
        )],
    },
];
