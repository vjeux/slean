//! `Lean.Meta.Sym.Simp.*`.

pub mod app;
slean_version::if_ge_4_36! {
    pub mod arith;
}
pub mod attr;
pub mod congr_info;
pub mod control_flow;
pub mod debug;
pub mod discharger;
pub mod discr_tree;
pub mod eval_ground;
pub mod forall;
pub mod goal;
pub mod have;
pub mod lambda;
pub mod main;
pub mod reduce;
pub mod result;
pub mod rewrite;
pub mod simp_m;
pub mod simproc;
pub mod telescope;
pub mod theorems;
pub mod variant;
