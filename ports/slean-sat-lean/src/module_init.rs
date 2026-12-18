//! The initializers of this crate's swapped modules (spec 016): per module, its imports, the
//! imports each phase initializes when they differ from every import at run time, the globals its
//! init entries set, its init steps in its compiled initializer's order and its `@[extern]`
//! declarations' boxed forms. Hand-maintained; `cargo xtask abi-verify` checks it against the IR
//! (`cargo xtask abi-gen --module-init --crate <crate>` rewrites it from the IR).

lean_obj::lean_module_init! {
    "Std.Tactic.BVDecide.LRAT.Checker" {
        imports [
            "Init.Data.Nat.Order",
            "Init.Data.Hashable",
            "Init.Data.ToString.Name",
            "Std.Tactic.BVDecide.LRAT.Internal.Clause",
            "Init.GrindInstances.ToInt",
            "Init.Data.Array.Range",
            "Std.Tactic.BVDecide.LRAT.Internal.LRATChecker",
        ];
    }
    "Std.Tactic.BVDecide.Reflect" {
        imports [
            "Init.Data.Nat.Order",
            "Init.Data.Hashable",
            "Init.Data.ToString.Name",
            "Std.Tactic.BVDecide.LRAT.Internal.Clause",
            "Init.GrindInstances.ToInt",
            "Init.Data.Array.Range",
            "Std.Tactic.BVDecide.LRAT.Internal.LRATChecker",
            "Std.Tactic.BVDecide.LRAT.Parser",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure",
            "Init.Simproc",
            "Std.Sat.AIG.CNF",
        ];
    }
}
