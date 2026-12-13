//! Ports of `Lean.Meta.Tactic.BVDecide.Prover`, Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Prover/`.

pub mod basic;
pub mod bitblast;
slean_version::if_ge_4_36! {
    pub mod cegar;
}
