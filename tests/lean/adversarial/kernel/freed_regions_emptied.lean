-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 003 FR17): a file read and freed
(`CompactedRegion.free`), then emptied, or its bytes replaced in place, while the program goes on.
Stock Lean has unmapped it. Slean keeps it mapped, so that whatever it still reads of the file is what
the file holds by now, or nothing at all: a bus error ended the program when what the kernel had kept
to check the next declarations, or Meta for its next question, was read or released then. What slean
keeps of a file it lets go of when the file is freed.
-/
open Lean

namespace FreedRegionsEmptied

def defn (name : Name) (value : Expr) : Declaration := .defnDecl {
  name, levelParams := [], type := mkConst ``Nat, value, hints := .regular 1, safety := .safe }

def eqThm (a b : Expr) : Declaration := .thmDecl {
  name := `t, levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b }

/-- Module data holding `term` alone. -/
unsafe def dataOf (term : α) : ModuleData where
  isModule := false
  imports := #[]
  constNames := #[]
  constants := #[]
  extraConstNames := #[]
  entries := #[(`term, #[unsafeCast term])]

/-- What is done to a file once it is freed. -/
inductive Spoilt
  | emptied
  | shortened
  /-- As long as before, every byte `b`. -/
  | bytes (b : UInt8)

def Spoilt.apply (file : System.FilePath) : Spoilt → IO Unit
  | .emptied => IO.FS.writeFile file ""
  | .shortened => do IO.FS.writeBinFile file ((← IO.FS.readBinFile file).extract 0 40)
  | .bytes b => do
    let n := (← IO.FS.readBinFile file).size
    IO.FS.writeBinFile file (ByteArray.mk (Array.replicate n b))

/-- What `use` makes of a file's term; the file is freed after, and spoilt. -/
unsafe def withTerm (how : Spoilt) (term : α) (use : α → CoreM Unit) : CoreM Unit := do
  let dir ← IO.FS.createTempDir
  let file := dir / "Term.olean"
  saveModuleData file `FreedRegionsEmptied.Term (dataOf term)
  let (m, region) ← readModuleData file
  if let some e := (m.entries[0]?).bind (·.2[0]?) then use (unsafeCast e)
  region.free
  how.apply file
  IO.FS.removeDirAll dir

def f (n : Nat) : Nat := n + 1
def g (n : Nat) : Nat := n + 1

/-- One question to Meta, in a `MetaM` state of its own, gone when it is answered. -/
def ask (a b : Expr) : CoreM Bool :=
  (Meta.isDefEq (mkApp (mkConst ``f) a) (mkApp (mkConst ``g) b)).run'

def accepted (env : Environment) (d : Declaration) : Bool :=
  (env.addDeclCore 200000000 1000 d none).toOption.isSome

/-- `addDecl d` in `env`, checked on a task that is waited for: whether it is there then. -/
def added (env : Environment) (d : Declaration) (name : Name) : IO Bool := do
  let ctx := { fileName := "", fileMap := default, options := Elab.async.set {} true }
  let (_, st) ← (addDecl d : CoreM Unit).toIO ctx { env }
  return ((← IO.wait st.env.checked).find? name).isSome

unsafe def metaKept (how : Spoilt) : CoreM Unit := do
  withTerm how (mkRawNatLit 111) fun e => do
    IO.println s!"Meta: {← ask e (mkRawNatLit 111)} {← ask e (mkRawNatLit 112)}"
  for i in [0:3] do
    IO.println s!"  then {← ask (mkRawNatLit i) (mkRawNatLit i)} {← ask (mkRawNatLit i) (mkRawNatLit (i + 1))}"

unsafe def kernelKept (how : Spoilt) : CoreM Unit := do
  let env ← getEnv
  let eq (a b : Nat) := accepted env (eqThm (mkRawNatLit a) (mkRawNatLit b))
  for n in [111, 112] do
    withTerm how (mkRawNatLit n) fun e => do
      match env.addDeclCore 200000000 1000 (defn `x e) none with
      | .error _ => IO.println "x refused"
      | .ok env =>
        let is n := accepted env (eqThm (mkConst `x) (mkRawNatLit n))
        IO.println s!"kernel: x is {[110, 111, 112, 113].filter is}"
    IO.println s!"  then {eq 1 1} {eq 1 2} {accepted env (defn `y (mkRawNatLit 3))}"

unsafe def aheadKept (how : Spoilt) : CoreM Unit := do
  let env ← getEnv
  withTerm how (defn `x (mkRawNatLit 111)) fun d => do
    IO.println s!"ahead of time: {← added env d `x} {← added env d `x}"
    -- the tasks let go of what they hold
    IO.sleep 100
  for i in [1, 2, 3] do
    let name := Name.mkSimple s!"y{i}"
    IO.println s!"  then {← added env (defn name (mkRawNatLit i)) name}"

end FreedRegionsEmptied

open FreedRegionsEmptied in
#eval show CoreM Unit from do
  for how in [Spoilt.emptied, .shortened, .bytes 1, .bytes 0x41, .emptied] do
    unsafe metaKept how
    unsafe kernelKept how
    unsafe aheadKept how

theorem FreedRegionsEmptied.after (n : Nat) : 0 + n = n := by simp
#print axioms FreedRegionsEmptied.after
