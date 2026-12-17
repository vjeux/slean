//! Lean module `Lean.Elab.Tactic.Omega.Core`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.Fact")]
pub struct Fact {
    coeffs: crate::List<lean_obj::Int>,
    constraint: crate::init::omega::constraint::Constraint,
    justification: Justification,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Omega.Justification")]
#[lean(skip(Elim))]
pub enum Justification {
    Assumption {
        s: crate::init::omega::constraint::Constraint,
        x: crate::List<lean_obj::Int>,
        i: lean_obj::Nat,
    },
    Tidy {
        s: crate::init::omega::constraint::Constraint,
        c: crate::List<lean_obj::Int>,
        j: Justification,
    },
    Combine {
        s: crate::init::omega::constraint::Constraint,
        t: crate::init::omega::constraint::Constraint,
        c: crate::List<lean_obj::Int>,
        j: Justification,
        k: Justification,
    },
    Combo {
        s: crate::init::omega::constraint::Constraint,
        t: crate::init::omega::constraint::Constraint,
        x: crate::List<lean_obj::Int>,
        y: crate::List<lean_obj::Int>,
        a: lean_obj::Int,
        j: Justification,
        b: lean_obj::Int,
        k: Justification,
    },
    Bmod {
        m: lean_obj::Nat,
        r: lean_obj::Int,
        i: lean_obj::Nat,
        x: crate::List<lean_obj::Int>,
        j: Justification,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.Problem")]
pub struct Problem {
    assumptions: lean_obj::LArray<lean_obj::Obj>,
    num_vars: lean_obj::Nat,
    constraints: crate::lean_std::data::hash_map::basic::HashMap<crate::List<lean_obj::Int>, Fact>,
    equalities: crate::lean_std::data::hash_set::basic::HashSet<crate::List<lean_obj::Int>>,
    eliminations: crate::List<crate::Prod<Fact, crate::Prod<lean_obj::Nat, lean_obj::Int>>>,
    possible: bool,
    #[lean("proveFalse?")]
    prove_false_q: crate::Option<lean_obj::Obj>,
    #[lean("explanation?")]
    explanation_q: crate::Thunk<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.Problem.FourierMotzkinData")]
#[derive(LeanInhabited)]
#[lean(default = <FourierMotzkinData as FourierMotzkinDataApi>::mk(lean_obj::Nat::from_u64(0), <crate::List<Fact> as crate::ListApi<_>>::nil(), <crate::List<crate::Prod<Fact, lean_obj::Int>> as crate::ListApi<_>>::nil(), <crate::List<crate::Prod<Fact, lean_obj::Int>> as crate::ListApi<_>>::nil(), true, true))]
pub struct FourierMotzkinData {
    var: lean_obj::Nat,
    irrelevant: crate::List<Fact>,
    lower_bounds: crate::List<crate::Prod<Fact, lean_obj::Int>>,
    upper_bounds: crate::List<crate::Prod<Fact, lean_obj::Int>>,
    lower_exact: bool,
    upper_exact: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Fact;
    pub struct Justification;
    pub struct Problem;
    pub struct FourierMotzkinData;
}
