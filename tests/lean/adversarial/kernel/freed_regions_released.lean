-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 003 FR17): what slean kept of a freed file's terms, let
go of once another file may lie where they were. `isDefEq` reads a term of a file, the file is freed
(`CompactedRegion.free`), and other questions make slean replace what it kept of the first: releasing
an object writes its reference count. The next file's literal, laid out where the first one's count
was, went from 211 to 210, and the kernel accepted `x = 210`; with no file there, slean crashed.
-/
open Lean Meta

namespace FreedRegionsReleased

/-- Module data holding `aaa : Nat := n` (a raw literal) alone, a name of `pad` letters before it. -/
def dataOf (pad n : Nat) : ModuleData where
  isModule := false
  imports := #[{ module := .mkSimple (String.ofList (List.replicate pad 'p')) }]
  constNames := #[`aaa]
  constants := #[.defnInfo {
    name := `aaa, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n
    hints := .regular 1, safety := .safe }]
  extraConstNames := #[]
  entries := #[]

def f (n : Nat) : Nat := n + 1
def g (n : Nat) : Nat := n + 1

/-- One question to Meta, in a `MetaM` state of its own, gone when it is answered. -/
def ask (a b : Expr) : CoreM Bool := (isDefEq (mkApp (mkConst ``f) a) (mkApp (mkConst ``g) b)).run'

/-- What `use` makes of the value of `aaa` in `file`, whose region is freed after. -/
unsafe def withValue (file : System.FilePath) (use : Expr → CoreM Unit) : CoreM Unit := do
  let (m, region) ← readModuleData file
  if let some e := (m.constants[0]?).bind (·.value?) then use e
  region.free

def verdict (env : Environment) (d : Declaration) : String :=
  if (env.addDeclCore 200000000 1000 d none).toOption.isSome then "accepted" else "refused"

def eqThm (a b : Expr) : Declaration := .thmDecl {
  name := `t, levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b }

unsafe def released (dir : System.FilePath) : CoreM Unit := do
  let (a, b) := (dir / "a.olean", dir / "b.olean")
  saveModuleData a `FreedRegionsReleased.Value (dataOf 15 111)
  -- the literal 8 bytes further: where the reference count of the first file's was
  saveModuleData b `FreedRegionsReleased.Value (dataOf 23 211)
  withValue a fun e => do IO.println s!"{e}: is it 111, asks Meta: {← ask e (mkRawNatLit 111)}"
  -- nothing where the first file was
  for i in [0:3] do
    IO.println s!"others: {← ask (mkRawNatLit i) (mkRawNatLit i)} {← ask (mkRawNatLit i) (mkRawNatLit (i + 1))}"
  withValue a fun e => do IO.println s!"{e}: is it 111, asks Meta: {← ask e (mkRawNatLit 111)}"
  withValue b fun e => do
    IO.println s!"{e}"
    IO.println s!"others: {← ask (mkNatLit 3) (mkNatLit 3)}"
    IO.println s!"{e} still"
    let d : Declaration := .defnDecl {
      name := `x, levelParams := [], type := mkConst ``Nat, value := e
      hints := .regular 1, safety := .safe }
    match (← getEnv).addDeclCore 200000000 1000 d none with
    | .error _ => IO.println "x refused"
    | .ok env =>
      for n in [209, 210, 211, 212] do
        IO.println s!"  x = {n}: {verdict env (eqThm (mkConst `x) (mkRawNatLit n))}"

end FreedRegionsReleased

#eval show CoreM Unit from do
  let dir ← IO.FS.createTempDir
  try unsafe FreedRegionsReleased.released dir finally IO.FS.removeDirAll dir
