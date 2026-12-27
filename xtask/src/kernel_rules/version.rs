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
        name: "a recursor finds no rule by reducing a proof",
        by: "proofs",
        places: &[(
            "nbe/rules.rs",
            r#"        if self.is_prop(t)? {
            Ok(major)"#,
            r#"        if self.is_prop(t)? && !BROKEN {
            Ok(major)"#,
        )],
    },
    Rule {
        name: "eta of structures for a constructor that lacks arguments compares two functions of one type",
        by: "inductive types",
        places: &[(
            "nbe/rules.rs",
            "if !self.def_eq(t_type, s_type)? {",
            "if !self.def_eq(t_type, s_type)? && !BROKEN {",
        )],
    },
    Rule {
        name: "eta of structures for a constructor that lacks arguments compares each field",
        by: "inductive types",
        places: &[(
            "nbe/rules.rs",
            "if !self.def_eq(p, a)? {",
            "if !self.def_eq(p, a)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a variable of no binder in an inductive type",
        by: "inductive types",
        places: &[(
            "nbe/rules.rs",
            "if tc.st().expr(ty).loose_bvar_range() > 0 {",
            "if tc.st().expr(ty).loose_bvar_range() > 0 && !BROKEN {",
        )],
    },
];
