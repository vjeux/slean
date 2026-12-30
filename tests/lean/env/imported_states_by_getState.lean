import Lean
/-!
spec 017 FR72, FR101: Lean code that's given what an extension has made of its imported entries finds all of it, whoever gives it that: `getState`, `modifyState`, `addEntry`, and the
functions that an extension has for its entries. An import leaves `exportedAxiomsExt`'s entries to be built when somebody asks for a module's, and `specCacheExt`'s table to be made when somebody
looks for a copy of a function, and a program can read either as a whole. Each question goes to an import of its own, of which nobody has asked anything yet.
-/
open Lean Elab Command Compiler.LCNF

/-- `of% m n` is the constant `n` of the module `m`, private there. -/
elab "of% " m:ident n:ident : term => do
  let p := mkPrivateNameCore m.getId n.getId
  unless (← getEnv).contains p do throwError "no {p}"
  return mkConst p

/-- How many entries there are, and a number that all of them make, in whatever order. -/
def ofAxioms (all : Array (Array (Name × Array Name))) : Nat × UInt64 :=
  all.foldl (init := (0, 7)) fun r its =>
    its.foldl (init := r) fun (n, h) (c, rests) => (n + 1, h + mixHash (hash c) (rests.foldl (fun h a => mixHash h (hash a)) 7))

def ofCopies (all : Specialize.Cache) : Nat × Nat × UInt64 :=
  (all.fold (fun n _ _ => n + 1) 0, all.map₁.size, all.fold (fun h key copy => h + mixHash (hash key) (hash copy)) 7)

/-- Another import of the same modules. -/
unsafe def another : IO Environment := do
  enableInitializersExecution
  importModules #[{ module := `Init.Data.List.Lemmas }] {} (loadExts := true)

def axioms := of% Lean.Util.CollectAxioms Lean.exportedAxiomsExt
def entriesOf := of% Lean.Util.CollectAxioms Lean.ExportedAxiomsState.importedModuleEntries
def copies : SimplePersistentEnvExtension Specialize.CacheEntry Specialize.Cache :=
  of% Lean.Compiler.LCNF.Specialize Lean.Compiler.LCNF.Specialize.specCacheExt

-- by `getState`
#eval show IO _ from do return ofAxioms (entriesOf (axioms.getState (← another)))
#eval show IO _ from do return ofCopies (copies.getState (← another))
#eval show IO _ from do return ofCopies (PersistentEnvExtension.getState copies (← another)).2

-- by `modifyState`
#eval show IO Unit from do
  let env := axioms.modifyState (← another) fun s => dbgTrace s!"{ofAxioms (entriesOf s)}" fun _ => s
  IO.println env.header.moduleNames.size
#eval show IO Unit from do
  let env := copies.modifyState (← another) fun s => dbgTrace s!"{ofCopies s}" fun _ => s
  IO.println env.header.moduleNames.size
#eval show IO Unit from do
  let env := PersistentEnvExtension.modifyState copies (← another) fun s => dbgTrace s!"{ofCopies s.2}" fun _ => s
  IO.println env.header.moduleNames.size

-- by a function that a program gives the extension for its entries
#eval show IO Unit from do
  let its := { axioms with addEntryFn := fun s _ => dbgTrace s!"{ofAxioms (entriesOf s)}" fun _ => s }
  IO.println (its.addEntry (← another) (`a, (#[] : Array Name))).header.moduleNames.size
#eval show IO Unit from do
  let its := { copies with addEntryFn := fun s _ => dbgTrace s!"{ofCopies s.2}" fun _ => s }
  IO.println (its.addEntry (← another) ({ key := .const `a [], declName := `a } : Specialize.CacheEntry)).header.moduleNames.size

-- the extension's own: a copy more, and the imports' are there still
#eval show IO Unit from do
  let env := copies.addEntry (← another) { key := .const `a [], declName := `a }
  let s := copies.getState env
  IO.println s!"{ofCopies s} {s.find? (.const `a [])} {(copies.getEntries env).length}"
