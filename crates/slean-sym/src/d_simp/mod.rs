//! `Lean.Meta.Sym.DSimp.*`: the definitional simplifier.

pub mod app;
pub mod d_simp_m;
pub mod dsimproc;
pub mod eval_ground;
pub mod forall;
pub mod lambda;
pub mod r#let;
pub mod main;
pub mod reduce;
pub mod result;
slean_version::if_ge_4_36! {
    pub mod rewrite;
}
pub mod variant;
