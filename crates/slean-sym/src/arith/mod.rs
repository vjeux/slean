//! `Lean.Meta.Sym.Arith.*`.

pub mod classify;
pub mod denote_expr;
pub mod eval_num;
pub mod functions;
pub mod insts;
pub mod monad;
pub mod monad_insts;
slean_version::if_ge_4_36! {
    pub mod norm;
    pub mod norm_startup;
}
pub mod poly;
pub mod reify;
slean_version::if_ge_4_36! {
    pub mod safe_poly;
}
pub mod to_expr;
pub mod types;
pub mod var_rename;
