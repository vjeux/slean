-- check-output
import Lean
/-!
Adversarial module test (spec 017 FR28, FR82): a program imports while another thread of it puts modules there, each with one rename, what's imported first and then what imports it, as a build
does. Lean reads a module where its walk comes to it. So in these graphs a new module never stands over an old one that it imports, and who has come to a module that was put there finds all that
was put there before it.
-/
open Lean

namespace ReplacedWhileImported

/-- A module of which there are versions, each with a number. -/
def version (n : Nat) (imports : List String) (constants : List ConstantInfo := []) : ModuleData :=
  { isModule := false, imports := (imports.map fun i => ({ module := .mkSimple i } : Import)).toArray, constNames := (constants.map (·.name)).toArray
    constants := constants.toArray, extraConstNames := #[.num `version n], entries := #[] }

def versionOf (d : ModuleData) : Nat := match d.extraConstNames with
  | #[.num _ n] => n
  | _ => 0

def versionIn (env : Environment) (m : Name) : Nat :=
  versionOf env.header.moduleData[(env.getModuleIdx? m).get!.toNat]!

/-- `act` with what puts a module there, in a directory of its own. -/
unsafe def within (act : (String → ModuleData → IO Unit) → System.FilePath → IO Unit) : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let put (n : String) (d : ModuleData) : IO Unit := do
    saveModuleDataParts (.mkSimple n) #[(dir / s!"{n}.new", d)]
    IO.FS.rename (dir / s!"{n}.new") (dir / s!"{n}.olean")
  try act put dir finally searchPathRef.set saved

/-- `n` modules, one below the other, and `last` below them. -/
def chain (put : String → ModuleData → IO Unit) (n : Nat) (last : String) : IO Unit := do
  for i in [0:n] do put s!"D{i}" (version 0 [if i + 1 == n then last else s!"D{i + 1}"])

def nat (n : Nat) : Expr := mkRawNatLit n
def eq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
def x (n : Nat) : ConstantInfo :=
  .defnInfo { name := `x, levelParams := [], type := mkConst ``Nat, value := nat n, hints := .abbrev, safety := .safe }
def t (n : Nat) : ConstantInfo :=
  .thmInfo { name := `t, levelParams := [], type := eq (mkConst `x) (nat n), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n) }

/-- `R` imports a chain, at whose end is `X`, and then `C`. `X` and `C` import `Y`. Both are built again all the time: `Y` with `x := n`, then `X` with `t : x = n`. -/
unsafe def builtAgain (deep rounds : Nat) (withInit : Bool) : IO Unit := within fun put _ => do
  let y (n : Nat) := if withInit then version n ["Init"] [x n] else version n []
  let x (n : Nat) := if withInit then version n ["Y"] [t n] else version n ["Y"]
  put "Y" (y 0)
  put "X" (x 0)
  put "C" (version 0 ["Y"])
  chain put deep "X"
  put "R" (version 0 ["D0", "C"])
  let isOver ← IO.mkRef false
  let builder ← IO.asTask (prio := .dedicated) do
    let mut n := 1
    while !(← isOver.get) do
      put "Y" (y n)
      put "X" (x n)
      n := n + 1
  let mut newer := 0
  let mut proofs := 0
  for _ in [0:rounds] do
    let env ← importModules #[{ module := `R }] {}
    let (a, b) := (versionIn env `Y, versionIn env `X)
    if b > a then
      newer := newer + 1
      let no := .thmDecl { name := `no, levelParams := [], type := eq (nat a) (nat b), value := mkConst `t }
      if (env.addDeclCore 0 1000 no none).toOption.isSome then proofs := proofs + 1
  isOver.set true
  IO.ofExcept builder.get
  IO.println s!"{rounds} imports of {deep + 4} modules: {newer} have a newer X over an older Y, and in {proofs} the kernel takes a proof that two numbers are one"

#eval builtAgain 60 400 false
#eval builtAgain 60 20 true

/-- `Y`'s code can't be read when the import begins. While the walk is in the chain, `Y` is put there again with its code, and then `X`. -/
unsafe def codeThatComes (deep rounds : Nat) : IO Unit := within fun put dir => do
  chain put deep "X"
  put "C" (version 0 ["Y"])
  put "R" (version 0 ["D0", "C"])
  let mut newer := 0
  for r in [0:rounds] do
    put "Y" (version (2 * r) [])
    for code in ["Y.ir.sig", "Y.ir"] do IO.FS.writeFile (dir / code) "nobody can read this"
    put "X" (version (2 * r) ["Y"])
    let builder ← IO.asTask (prio := .dedicated) do
      IO.sleep 3
      put "Y" (version (2 * r + 1) [])
      for code in ["Y.ir.sig", "Y.ir"] do
        saveModuleDataParts (.mkSimple code) #[(dir / "code.new", version 0 [])]
        IO.FS.rename (dir / "code.new") (dir / code)
      put "X" (version (2 * r + 1) ["Y"])
    -- (an import that comes to the code before it's right ends with an error)
    if let .ok env ← (importModules #[{ module := `R }] {}).toBaseIO then
      if versionIn env `X > versionIn env `Y then newer := newer + 1
    IO.ofExcept builder.get
  IO.println s!"{rounds} imports of {deep + 4} modules: {newer} have a newer X over an older Y, whose code came meanwhile"

#eval codeThatComes 1000 20

/-- `ImportedModule` and `ImportState`, whose fields are private. -/
structure Mod where
  import_ : EffectiveImport
  parts : Array (ModuleData × CompactedRegion)
  irParts : Array (ModuleData × CompactedRegion)
  needsIRTrans : Bool
structure State where
  modules : Std.HashMap Name Mod
  names : Array Name

/-- `R` imports a chain, at whose end is `E`, and then `Z`, which isn't there when the import begins. It's put there while the walk is in the chain, and after it another `E`. -/
unsafe def putThere (deep rounds : Nat) : IO Unit := within fun put dir => do
  chain put deep "E"
  put "R" (version 0 ["D0", "Z"])
  let mut missed := 0
  for _ in [0:rounds] do
    if ← (dir / "Z.olean").pathExists then IO.FS.removeFile (dir / "Z.olean")
    put "E" (version 0 [])
    let builder ← IO.asTask (prio := .dedicated) do
      IO.sleep 3
      put "Z" (version 0 [])
      put "E" (version 1 [])
    let (failed, s) ← ImportStateM.run do
      try importModulesCore #[{ module := `R }]; return false catch _ => return true
    IO.ofExcept builder.get
    let s : State := unsafeCast s
    let e := s.modules[`E]?.bind (·.parts[0]?) |>.map (·.1)
    if failed && e.any (versionOf · == 1) then missed := missed + 1
  IO.println s!"{rounds} imports of {deep + 3} modules: {missed} have the new E and miss Z, which was there before it"

#eval putThere 1000 20

end ReplacedWhileImported
