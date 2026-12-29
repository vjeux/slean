-- check-output
import Lean
/-!
Adversarial module test (spec 044 FR22, spec 017 FR82): eight threads of a program import the same modules, each beginning a little after the one before, while another one puts two of the modules there
again and again, each with one rename, what's imported first and then what imports it, as a build does. In this graph Lean's walk comes to `X` first, and to `Y`, which `X` imports, a while later. So an
import that has a new `X` has the new `Y`, whichever import asked for `Y` before.
-/
open Lean

namespace ReplacedWhileSeveralImport

def nat (n : Nat) : Expr := mkRawNatLit n
def eq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b

/-- A module with this constant, if any. -/
def module (constant : Option ConstantInfo) (imports : List Name) : ModuleData :=
  { isModule := false, imports := (imports.map fun i => ({ module := i } : Import)).toArray, constNames := constant.toArray.map (·.name), constants := constant.toArray
    extraConstNames := #[], entries := #[] }

/-- `x := n` -/
def y (n : Nat) : ModuleData :=
  module (some <| .defnInfo { name := `x, levelParams := [], type := mkConst ``Nat, value := nat n, hints := .abbrev, safety := .safe }) [`Init.Prelude]
/-- `t : x = n`. Before `Y` it imports a chain of others. -/
def x (n : Nat) : ModuleData :=
  module (some <| .thmInfo { name := `t, levelParams := [], type := eq (mkConst `x) (nat n), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n) }) [`E0, `Y]

/-- What an import has of the two: `n` of its `Y`, and of its `X`. -/
def versions (env : Environment) : Option (Nat × Nat) := do
  let x ← (← (← env.find? `x).value?).rawNatLit?
  let t ← (← env.find? `t).type.appArg!.rawNatLit?
  return (x, t)

/-- Whether the kernel takes `t` for a proof of `a = b`. -/
def accepted (env : Environment) (a b : Nat) : Bool :=
  let no := .thmDecl { name := `no, levelParams := [], type := eq (nat a) (nat b), value := mkConst `t }
  (env.addDeclCore 0 1000 no none).toOption.isSome

/-- `D0` leads to `X`, and `E0` to nothing. -/
unsafe def several (toX toY rounds : Nat) : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let put (n : Name) (d : ModuleData) : IO Unit := do
    saveModuleDataParts n #[(dir / s!"{n}.new", d)]
    IO.FS.rename (dir / s!"{n}.new") (dir / s!"{n}.olean")
  put `Y (y 0)
  put `X (x 0)
  let chain (of : String) (many : Nat) (last : List Name) : IO Unit := do
    for i in [0:many] do put (.mkSimple s!"{of}{i}") (module none (if i + 1 == many then last else [.mkSimple s!"{of}{i + 1}"]))
  chain "D" toX [`X]
  chain "E" toY []
  let isOver ← IO.mkRef false
  let builder ← IO.asTask (prio := .dedicated) do
    let mut n := 1
    while !(← isOver.get) do
      put `Y (y n)
      put `X (x n)
      n := n + 1
      IO.sleep 1
  let mut newer := 0
  let mut proofs := 0
  for _ in [0:rounds] do
    let imports ← (List.range 8).mapM fun i => IO.asTask (prio := .dedicated) do
      IO.sleep (2 * i).toUInt32
      importModules #[{ module := `D0 }] {}
    for i in imports do
      let env ← IO.ofExcept i.get
      let some (a, b) := versions env | throw <| IO.userError "a constant is missing"
      if b > a then
        newer := newer + 1
        if accepted env a b then proofs := proofs + 1
  isOver.set true
  IO.ofExcept builder.get
  searchPathRef.set saved
  IO.println s!"{8 * rounds} imports of {toX + toY + 3} modules, eight at once: {newer} have a newer X over an older Y, and in {proofs} the kernel takes a proof that two numbers are one"

#eval several 40 160 30

end ReplacedWhileSeveralImport
