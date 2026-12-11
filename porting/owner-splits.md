# Per-declaration owner splits

`OWNERS` in `xtask/src/porting.rs` assigns whole modules: `remaining` and the work-left table count every line of a module for its row's owner. When only some declarations of a module change hands, the module keeps its owner there, and the split is recorded here (the coordinator, Dec 10).

| Date | From | To | Declarations (module) |
|---|---|---|---|
| Dec 10 21:33 | build | docstring | AC's Op entries (toExpr, neutralElement, isSameKind, instToMessageData) in Lean.Meta.Tactic.BVDecide.Normalize.AC: docstring's bv batch 10 (pending, gating) lands them; the module itself moved to build with eleven others (OWNERS) |
