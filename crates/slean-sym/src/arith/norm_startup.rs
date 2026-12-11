//! Startup code of `Lean.Meta.Sym.Arith.Norm` (`src/Lean/Meta/Sym/Arith/Norm.lean`): its
//! `register_builtin_option` blocks' `initFn`s. Ported by compiler-ir for grind-elab (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean.Meta.Sym.Arith";
    init_fn_sym_arith_max_terms = "sym.arith.maxTerms": Nat = 64,
        "maximum number of monomials of a polynomial produced by `Sym.Arith` normalization";
    init_fn_sym_arith_max_degree = "sym.arith.maxDegree": Nat = 64,
        "maximum degree of a polynomial produced by `Sym.Arith` normalization";
}
