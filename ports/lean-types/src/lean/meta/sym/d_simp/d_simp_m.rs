//! Lean module `Lean.Meta.Sym.DSimp.DSimpM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.Config")]
#[derive(LeanInhabited)]
#[lean(default = <Config as ConfigApi>::mk(lean_obj::Nat::from_u64(100000), false))]
pub struct Config {
    max_steps: lean_obj::Nat,
    instances: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.Context", trivial)]
pub struct Context {
    config: Config,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.Methods")]
pub struct Methods {
    pre: lean_obj::Obj,
    post: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Sym.DSimp.Result")]
#[derive(LeanInhabited)]
#[lean(default = <Result as ResultApi>::rfl(false))]
pub enum Result {
    Rfl {
        done: bool,
    },
    Step {
        #[lean("e'")]
        e_prime: crate::lean::expr::Expr,
        done: bool,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.State")]
pub struct State {
    num_steps: lean_obj::Nat,
    cache: lean_obj::Obj,
    transient_cache: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
    pub struct Context;
    pub struct Methods;
    pub struct Result;
    pub struct State;
}
