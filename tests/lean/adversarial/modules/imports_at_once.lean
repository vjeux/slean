-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 011 FR32, spec 017 FR27): two imports at once in one
process, as environments that live as long as it does (`leakEnv`, which slean keeps and gives again). The
first reads the module `Early`, then 2,000 more; meanwhile `Early` is replaced, and the second import
reads it. The first's environment is of the old version. The same import made again after is of the
new one, by its constants, by the kernel and by what the module imports: slean had kept the first as of
the version the second had read.
-/
open Lean

namespace ImportsAtOnce

def defn (name : Name) (value : Nat) : ConstantInfo := .defnInfo {
  name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit value
  hints := .regular 1, safety := .safe }

def dataOf (constants : Array (Name × Nat)) (imports : Array Name) : ModuleData :=
  { isModule := false, imports := imports.map ({ module := · }), constNames := constants.map (·.1)
    constants := constants.map fun (n, v) => defn n v, extraConstNames := #[], entries := #[] }

/-- Version `n` of `Early`, importing a module of that version's own. -/
def early (n : Nat) : ModuleData :=
  dataOf #[(`earlyValue, n * 100 + 11)] #[`Init, .mkSimple s!"Beside{n}"]

/-- (Each import turns off what it needs, for the whole process: the other one may end just before.) -/
unsafe def load (mods : Array Name) (tries : Nat := 100) : IO Environment := do
  enableInitializersExecution
  try importModules (mods.map ({ module := · })) {} (leakEnv := true) (loadExts := true)
  catch e => match tries with
    | 0 => throw e
    | tries + 1 => IO.sleep 1; load mods tries

def shown (env : Environment) : String :=
  let value := ((env.find? `earlyValue).bind (·.value?)).bind (·.rawNatLit?)
  let beside := [1, 2, 3].filter fun n => (env.find? (.mkSimple s!"beside{n}")).isSome
  let kernel := [1, 2, 3].filter fun n =>
    let d := .thmDecl {
      name := `ImportsAtOnce.t, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `earlyValue) (mkRawNatLit (n * 100 + 11))
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit (n * 100 + 11)) }
    (env.addDeclCore 200000000 1000 d none).toOption.isSome
  s!"value {value}, beside {beside}, by the kernel {kernel}"

unsafe def run : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  for n in [1, 2, 3] do
    let beside := s!"Beside{n}"
    saveModuleDataParts (.mkSimple beside) #[(dir / s!"{beside}.olean", dataOf #[(.mkSimple s!"beside{n}", n)] #[`Init])]
  let more := (Array.range 2000).map fun i => .mkSimple s!"More{i}"
  for m in more do
    saveModuleDataParts m #[(dir / s!"{m}.olean", dataOf #[(.str m "x", 0)] #[`Init])]
  let put (n : Nat) : IO Unit := do
    saveModuleDataParts `Early #[(dir / "new", early n)]
    IO.FS.rename (dir / "new") (dir / "Early.olean")
  put 1
  -- how long the second one waits, the first one being at its other modules
  for (round, ms) in [(0, 2), (1, 4), (2, 8), (3, 12), (4, 20), (5, 30)] do
    let n := 2 + round % 2
    -- arguments of its own, so that nothing kept answers the first import
    let mods := #[`Early] ++ more.drop round
    let first ← IO.asTask (prio := .dedicated) (load mods)
    IO.sleep ms
    put n
    IO.println s!"{n}, read meanwhile: {shown (← load #[`Early])}"
    discard <| IO.ofExcept first.get
    IO.println s!"{n}, imported again: {shown (← load mods)}"
    IO.println s!"{n}, alone again: {shown (← load #[`Early])}"
  searchPathRef.set saved

end ImportsAtOnce

#eval ImportsAtOnce.run
