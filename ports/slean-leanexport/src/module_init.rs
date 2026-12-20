//! The initializers of this crate's swapped modules (spec 016): per module, its imports, the
//! imports each phase initializes when they differ from every import at run time, the globals its
//! init entries set, its init steps in its compiled initializer's order and its `@[extern]`
//! declarations' boxed forms. Hand-maintained; `cargo xtask abi-verify` checks it against the IR
//! (`cargo xtask abi-gen --module-init --crate <crate>` rewrites it from the IR).

lean_obj::lean_module_init! {
    "LeanExport.Basic" {
        imports ["Lean", "LeanExport.Scan.Writer"];
        steps [
            exported l___private_LeanExport_Basic_0__LeanExport_chunkSize,
            exported l___private_LeanExport_Basic_0__LeanExport_exportMetadata,
        ];
    }
    "LeanExport.Parse" {
        imports [
            "Std.Data.HashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Std.Data.HashMap.Raw",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Lean.Declaration",
            "LeanExport.Scan.Scanner",
        ];
        steps [
            exported l_LeanExport_instInhabitedExportedEnv_default,
            exported l_LeanExport_instInhabitedExportedEnv,
            exported l___private_LeanExport_Parse_0__LeanExport_Parse_chunkSize,
        ];
    }
    "LeanExport.Scan.Records" {
        imports ["Init.Data.String.Basic"];
    }
    "LeanExport.Scan.Scanner" {
        imports ["LeanExport.Scan.Records", "Init.Data.String.Extra", "Init.Data.String.TakeDrop"];
    }
    "LeanExport.Scan.Writer" {
        imports ["LeanExport.Scan.Records"];
    }
}
