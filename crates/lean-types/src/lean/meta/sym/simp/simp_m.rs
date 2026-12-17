//! Lean module `Lean.Meta.Sym.Simp.SimpM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.Config")]
#[derive(LeanInhabited)]
#[lean(default = <Config as ConfigApi>::mk(lean_obj::Nat::from_u64(100000), lean_obj::Nat::from_u64(2)))]
pub struct Config {
    max_steps: lean_obj::Nat,
    max_discharge_depth: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.Context")]
pub struct Context {
    config: Config,
    initial_l_ctx_size: lean_obj::Nat,
    discharge_depth: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.Methods")]
pub struct Methods {
    pre: lean_obj::Obj,
    post: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Sym.Simp.Result")]
#[derive(LeanInhabited)]
#[lean(default = <Result as ResultApi>::rfl(false, false))]
pub enum Result {
    Rfl {
        done: bool,
        context_dependent: bool,
    },
    Step {
        #[lean("e'")]
        e_prime: crate::lean::expr::Expr,
        proof: crate::lean::expr::Expr,
        done: bool,
        context_dependent: bool,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.State")]
pub struct State {
    num_steps: lean_obj::Nat,
    persistent_cache: lean_obj::Obj,
    transient_cache: lean_obj::Obj,
    funext: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
    pub struct Context;
    pub struct Methods;
    pub struct Result;
    pub struct State;
}
