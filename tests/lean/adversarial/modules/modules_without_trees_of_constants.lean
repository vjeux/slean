import Lean
open Lean

/-!
spec 014 FR113: Lean 4.37 writes a module's constants as a tree, too, and an import goes by that. A program can write a module without one (`saveModuleData` of data that it made
itself). Lean's import says "PANIC at Option.get!" for such a module each time that it asks for its tree, and goes on as if the module had no constants: how often is what's
compared here, for one module alone, and beside two others with a constant of one name, where the import may end with an error.
-/

def const (n : Name) (v : Nat) : ConstantInfo :=
  .defnInfo { name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v, hints := .abbrev, safety := .safe }

def theorem_ : ConstantInfo :=
  .thmInfo { name := `t, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }

def module_ (cs : Array ConstantInfo) : ModuleData where
  isModule := false
  imports := #[{ module := `Init.Prelude }]
  constNames := cs.map (·.name)
  constants := cs
  extraConstNames := #[]
  entries := #[]

def withTrees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }

/-- What comes of an import of all `modules`, which are written first. -/
def imports (what : String) (modules : List (Name × ModuleData)) : IO Unit := do
  IO.eprintln s!"{what}:"
  let dir : System.FilePath := "modules_without_trees_of_constants_dir"
  IO.FS.createDirAll dir
  for (m, d) in modules do saveModuleData (dir / s!"{m}.olean") m d
  let before ← searchPathRef.get
  searchPathRef.set (dir :: before)
  try
    let env ← importModules (modules.toArray.map fun (m, _) => { module := m }) {} (loadExts := false)
    IO.eprintln s!"  {[`x, `z, `t].map fun n => (env.find? n).isSome}"
  catch e => IO.eprintln s!"  {e}"
  searchPathRef.set before
  IO.FS.removeDirAll dir

def without : Name × ModuleData := (`TreesC, module_ #[const `z 1])

#eval show IO Unit from do
  imports "alone" [without]
  imports "with its trees" [(`TreesC, withTrees without.2)]
  imports "beside two with the same constant" [(`TreesA, withTrees (module_ #[const `x 1])), (`TreesB, withTrees (module_ #[const `x 1])), without]
  imports "beside two that differ" [(`TreesD, withTrees (module_ #[const `x 1])), (`TreesE, withTrees (module_ #[const `x 2])), without]
  imports "beside two with one theorem" [(`TreesF, withTrees (module_ #[theorem_])), (`TreesG, withTrees (module_ #[theorem_])), without]
