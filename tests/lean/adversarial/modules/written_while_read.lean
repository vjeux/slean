-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 011 FR32): a large module file is written over in one write,
its size as it was, while the program reads it. What that read gives is either version's, or neither; the
file's times are those of when the write began, whatever it held in between. Every read after the write
sees the new version, by its value and by the kernel: of the file, whether the program freed what it read
meanwhile or not, and by an import that lives as long as the process (`leakEnv`, which slean keeps and
gives again).
-/
open Lean

namespace WrittenWhileRead

/-- Version `n`: a long string, then `writtenValue : Nat := n11`, at the file's end. -/
def dataOf (n : Nat) (pad : String) : ModuleData :=
  let defn (name : Name) (type value : Expr) : ConstantInfo := .defnInfo {
    name, levelParams := [], type, value, hints := .regular 1, safety := .safe }
  let constants := #[defn `writtenPad (mkConst ``String) (.lit (.strVal pad)),
    defn `writtenValue (mkConst ``Nat) (mkRawNatLit (n * 100 + 11))]
  { isModule := false, imports := #[{ module := `Init }], constNames := constants.map (·.name)
    constants, extraConstNames := #[], entries := #[] }

/-- A value, and which version's the kernel says it is. -/
def shown (env : Environment) (e : Expr) (value? : Option Expr) : String :=
  let kernel := [1, 2, 3].filter fun n =>
    let d := .thmDecl {
      name := `WrittenWhileRead.t, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkRawNatLit (n * 100 + 11))
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit (n * 100 + 11)) }
    (env.addDeclCore 200000000 1000 d none).toOption.isSome
  s!"value {value?.bind (·.rawNatLit?)}, by the kernel {kernel}"

unsafe def read (env : Environment) (file : System.FilePath) (free : Bool) : IO String := do
  let (m, region) ← readModuleData file
  let some e := (m.constants[1]?).bind (·.value?) | return "nothing"
  let r := shown env e e
  if free then region.free
  return r

unsafe def imported : IO String := do
  enableInitializersExecution
  let env ← importModules #[{ module := `WrittenModule }] {} (leakEnv := true) (loadExts := true)
  return shown env (mkConst `writtenValue) ((env.find? `writtenValue).bind (·.value?))

/-- Three versions of the module, each a whole number of blocks: what is left of one the C library
writes by itself, later. -/
def versions (dir : System.FilePath) : IO (List ByteArray) := do
  let save (n pad : Nat) : IO ByteArray := do
    saveModuleDataParts `WrittenModule #[(dir / "v", dataOf n ("".pushn 'a' pad))]
    IO.FS.readBinFile (dir / "v")
  let size := (← save 1 (1 <<< 26)).size
  [1, 2, 3].mapM (save · ((1 <<< 26) + (4096 - size % 4096)))

def written (what : String) (file : System.FilePath) (versions : List ByteArray) (look : IO String) :
    IO Unit := do
  IO.FS.writeBinFile file versions[0]!
  IO.println s!"{what}: {← look}"
  let h ← IO.FS.Handle.mk file .readWrite
  for r in [0:4] do
    let n := 2 + r % 2
    h.rewind
    let write ← IO.asTask (prio := .dedicated) do h.write versions[n - 1]!; h.flush
    IO.sleep (1 + 4 * r).toUInt32
    try discard look catch _ => pure ()
    IO.ofExcept write.get
    IO.println s!"{n} written: {← look}"
  IO.sleep 3200
  IO.println s!"a while after: {← look}"

unsafe def run (env : Environment) : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let file := dir / "WrittenModule.olean"
  let versions ← versions dir
  written "read and freed" file versions (read env file true)
  written "read" file versions (read env file false)
  written "imported" file versions imported
  searchPathRef.set saved

end WrittenWhileRead

#eval show CoreM Unit from do WrittenWhileRead.run (← getEnv)
