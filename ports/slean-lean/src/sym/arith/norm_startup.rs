//! Startup code of `Lean.Meta.Sym.Arith.Norm` (`src/Lean/Meta/Sym/Arith/Norm.lean`): its
//! `register_builtin_option` blocks' `initFn`s. Ported by compiler-ir for grind-elab (the
//! coordinator's startup work).

crate::builtin_options! {
    namespace "Lean.Meta.Sym.Arith";
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.initFn._@.Lean.Meta.Sym.Arith.Norm.3918386688._hygCtx._hyg.4", io, boxed)] init_fn_sym_arith_max_terms = "sym.arith.maxTerms": Nat = 64,
        "maximum number of monomials of a polynomial produced by `Sym.Arith` normalization";
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.initFn._@.Lean.Meta.Sym.Arith.Norm.1646479203._hygCtx._hyg.4", io, boxed)] init_fn_sym_arith_max_degree = "sym.arith.maxDegree": Nat = 64,
        "maximum degree of a polynomial produced by `Sym.Arith` normalization";
}
