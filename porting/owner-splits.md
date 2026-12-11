# Per-declaration owner splits

`OWNERS` in `xtask/src/porting.rs` assigns whole modules: `remaining` and the work-left table count every line of a module for its row's owner. When only some declarations of a module change hands, the module keeps its owner there, and the split is recorded here (the coordinator, Dec 10).

| Date | From | To | Declarations (module) |
|---|---|---|---|
| Dec 10 21:32 | docstring | build | Normalize.Enums' realizers (bv_decide Frontend Normalize.Enums); Normalize.Basic's PreProcessM helpers, Pass.run and withDoneResult (bv_decide Frontend Normalize.Basic); Builtin.Parsing's generic helpers; DocString.Add, DocString.Extension and DocString.View's generic helpers; AC's VarStateM, SharedCoefficients and CoefficientsMap; Elab.DocString, DefView's ToSnapshotTree instances, findMarkdownDocString?, Builtin.Keywords and Builtin.strLitRange (~690 lines) |
