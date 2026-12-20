//! Lean module `Lean.Meta.Sym.SymM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.Canon.State")]
pub struct CanonState {
    cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::lean::expr::Expr,
    >,
    cache_in_type: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::lean::expr::Expr,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Config")]
#[derive(LeanInhabited)]
#[lean(default = <Config as ConfigApi>::mk(true, true, true))]
pub struct Config {
    verbose: bool,
    enforce_unfold_reducible: bool,
    enforce_fold_projs: bool,
}

#[lean_obj::lean_enum("Lean.Meta.Sym.CongrInfo")]
pub enum CongrInfo {
    None,
    FixedPrefix {
        prefix_size: lean_obj::Nat,
        suffix_size: lean_obj::Nat,
    },
    Interlaced {
        rewritable: lean_obj::LArray<crate::Boxed<bool>>,
    },
    CongrTheorem {
        thm: crate::lean::meta::congr_theorems::CongrTheorem,
        rhs_var_mask: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Context")]
pub struct Context {
    shared_exprs: SharedExprs,
    config: Config,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.ProofInstArgInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ProofInstArgInfo as ProofInstArgInfoApi>::mk(false, false))]
pub struct ProofInstArgInfo {
    is_proof: bool,
    is_instance: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.ProofInstInfo", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <ProofInstInfo as ProofInstInfoApi>::mk(<lean_obj::LArray<ProofInstArgInfo>>::new()))]
pub struct ProofInstInfo {
    args_info: lean_obj::LArray<ProofInstArgInfo>,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.SharedExprs")]
pub struct SharedExprs {
    true_expr: crate::lean::expr::Expr,
    false_expr: crate::lean::expr::Expr,
    nat_z_expr: crate::lean::expr::Expr,
    btrue_expr: crate::lean::expr::Expr,
    bfalse_expr: crate::lean::expr::Expr,
    ord_eq_expr: crate::lean::expr::Expr,
    int_expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.State")]
pub struct SymState {
    share: crate::lean::meta::sym::alpha_share_common::AlphaShareCommonState,
    max_f_var: lean_obj::Obj,
    proof_inst_info: lean_obj::Obj,
    proof_inst_info_f_var: lean_obj::Obj,
    let_value: lean_obj::Obj,
    infer_type: lean_obj::Obj,
    get_level: lean_obj::Obj,
    congr_info: lean_obj::Obj,
    def_eq_i: lean_obj::Obj,
    extensions: lean_obj::LArray<lean_obj::Obj>,
    issues: crate::List<crate::lean::message::MessageData>,
    canon: CanonState,
    instance_overrides: lean_obj::Obj,
    debug: bool,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Sym.SymExtension",
    ctor = "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.mk"
)]
pub struct SymExtension<T0> {
    id: lean_obj::Nat,
    mk_initial: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CanonState;
    pub struct Config;
    pub struct CongrInfo;
    pub struct Context;
    pub struct ProofInstArgInfo;
    pub struct ProofInstInfo;
    pub struct SharedExprs;
    pub struct SymState;
    pub struct SymExtension<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
