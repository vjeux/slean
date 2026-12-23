-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 003 FR17, spec 014 FR41): declarations made of a file's
terms, checked on tasks (`addDecl` under `Elab.async`), and the file freed (`CompactedRegion.free`).
Whatever a kernel does with a declaration before its check begins, or keeps of it after, ends with the
free: slean checked such declarations ahead of time, on threads of its own, until Dec 21, 2026.

`forgotten`: the environments they were added to are gone, every check done, the file freed; the
checks that follow made slean read or release what it kept: it crashed, or wrote into the next file
(the literal 211 became 210, and `x = 211` was refused).

`swapped`: a declaration on a branch whose earlier checks have not ended, so that its own has not
begun; its file freed; another file's declaration, mapped where it was, given to the kernel with the
first one's cancellation token. The kernel answers for the declaration it is given: slean gave the
first one's answer, found by its address, and accepted `200 + 11 = 111`.

`outlived`: a declaration on such a branch, for which its own check never begins, and whose check
would take long and read its module's constants as it goes; the module freed meanwhile and its file
emptied. Nothing reads it then: slean's check ahead of time did, and died of a bus error.
-/
open Lean

namespace FreedRegionsCheckedAhead

def lit (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))

def defn (name : Name) (value : Expr) : Declaration := .defnDecl {
  name, levelParams := [], type := mkConst ``Nat, value, hints := .regular 1, safety := .safe }

def eqThm (name : Name) (a b : Expr) : Declaration := .thmDecl {
  name, levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b }

/-- Module data holding a name of `pad` letters, then `term`. -/
unsafe def dataOf (pad : Nat) (term : α) : ModuleData where
  isModule := false
  imports := #[{ module := .mkSimple (String.ofList (List.replicate pad 'p')) }]
  constNames := #[]
  constants := #[]
  extraConstNames := #[]
  entries := #[(`term, #[unsafeCast term])]

/-- What `use` makes of the term in `file`, whose region is freed after. -/
unsafe def withTerm (α : Type) (file : System.FilePath) (use : α → IO β) : IO β := do
  let (m, region) ← readModuleData file
  let some e := (m.entries[0]?).bind (·.2[0]?) | throw <| IO.userError "no term"
  let r ← use (unsafeCast e)
  -- the tasks let go of what they hold
  IO.sleep 200
  region.free
  return r

/-- `addDecl d` in `env`, checked on a task: the environment after it, and its check's token. -/
def add (env : Environment) (d : Declaration) : IO (Environment × Option IO.CancelToken) := do
  let ctx := { fileName := "", fileMap := default, options := Elab.async.set {} true }
  let (_, st) ← (addDecl d : CoreM Unit).toIO ctx { env }
  return (st.env, st.snapshotTasks.back?.bind (·.cancelTk?))

/-- `add`, its check waited for. -/
def addChecked (env : Environment) (d : Declaration) : IO Environment := do
  let (env, _) ← add env d
  discard <| IO.wait env.checked
  return env

def accepted (env : Environment) (d : Declaration) : String :=
  if (env.addDeclCore 200000000 1000 d none).toOption.isSome then "accepted" else "refused"

unsafe def forgotten (env : Environment) : IO Unit := IO.FS.withTempDir fun dir => do
  let (a, b) := (dir / "a.olean", dir / "b.olean")
  saveModuleData a `FreedRegionsCheckedAhead.Term (dataOf 15 (mkRawNatLit 111))
  -- the literal 8 bytes further: where the reference count of the first file's was
  saveModuleData b `FreedRegionsCheckedAhead.Term (dataOf 23 (mkRawNatLit 211))
  let others := do
    let mut e := env
    for i in [1, 2, 3] do e ← addChecked e (defn (.mkSimple s!"y{i}") (mkRawNatLit i))
    IO.sleep 100
  for next in [none, some b] do
    withTerm Expr a fun e => do
      for x in [`x1, `x2] do discard <| addChecked env (defn x e)
    match next with
    | none => others
    | some b => withTerm Expr b fun e => do
      others
      match env.addDeclCore 200000000 1000 (defn `x e) none with
      | .error _ => IO.println "x refused"
      | .ok env =>
        for n in [209, 210, 211, 212] do
          IO.println s!"x = {n}: {accepted env (eqThm `t (mkConst `x) (mkRawNatLit n))}"

/-- `name : n + 11 = 111 := rfl`: true for `n = 100` alone, laid out alike for every `n`. -/
def sum (name : Name) (n : Nat) : Declaration :=
  let nat := mkConst ``Nat
  eqThm name (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat
    (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) (lit n) (lit 11)) (lit 111)

/-- `env` on a branch whose earlier checks have not ended, and what ends them. -/
def waiting (env : Environment) : IO (Environment × IO Unit) := do
  let val : TheoremVal := {
    name := `FreedRegionsCheckedAhead.awaited, levelParams := []
    type := mkConst ``True, value := mkConst ``True.intro }
  let async ← env.addConstAsync val.name .thm (reportExts := false)
  async.commitConst async.asyncEnv (some (.thmInfo val))
  return (async.mainEnv, do
    match async.asyncEnv.addDeclCore 200000000 1000 (.thmDecl val) none with
    | .ok env => async.commitCheckEnv env
    | .error _ => throw <| IO.userError "awaited refused")

unsafe def swapped (env : Environment) : IO Unit := IO.FS.withTempDir fun dir => do
  for n in [100, 200] do
    saveModuleData (dir / s!"{n}.olean") `FreedRegionsCheckedAhead.Sum
      (dataOf 1 (sum `FreedRegionsCheckedAhead.t n))
  -- a check that ends, for one made ahead of time to start from
  let env ← addChecked env (sum `FreedRegionsCheckedAhead.first 100)
  let (before, finish) ← waiting env
  let (after, token) ← withTerm Declaration (dir / "100.olean") (add before)
  for n in [200, 100, 200] do
    let accepted ← withTerm Declaration (dir / s!"{n}.olean") fun d => do
      -- on a thread of its own, as `addDecl`'s checks are
      let check ← IO.asTask (prio := .dedicated) do
        let opts : Options := {}
        let r := env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize d token
        return r.toOption.isSome
      IO.ofExcept check.get
    IO.println s!"{n} + 11 = 111: {if accepted then "accepted" else "refused"}"
  -- the first one's own check, its file back
  withTerm Declaration (dir / "100.olean") fun _ => do
    finish
    discard <| IO.wait after.checked

/-- Module data: `slow0 = slow1 = ... = 1`, each found out by a computation that takes a while. -/
def slowly (count : Nat) : ModuleData :=
  let slow (i : Nat) : Name := .mkSimple s!"slow{i}"
  let odd (n : Expr) : Expr :=
    mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.mod) n (mkRawNatLit 2)) (mkRawNatLit 1)
  let value (i : Nat) : Expr :=
    if i = count then mkRawNatLit 1 else
      let power := mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 3) (mkRawNatLit (3000000 + i))
      mkApp4 (mkConst ``cond [1]) (mkConst ``Nat) (odd power) (mkConst (slow (i + 1))) (mkRawNatLit 0)
  let constants := (Array.range (count + 1)).map fun i => ConstantInfo.defnInfo {
    name := slow i, levelParams := [], type := mkConst ``Nat, value := value i
    hints := .regular (count + 1 - i).toUInt32, safety := .safe }
  { isModule := false, imports := #[{ module := `Init }], constNames := constants.map (·.name)
    constants, extraConstNames := #[], entries := #[] }

unsafe def outlived : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "Slow.olean"
  saveModuleDataParts `Slow #[(file, slowly 30)]
  let kept ← IO.mkRef (none : Option (IO Unit))
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  withImportModules #[{ module := `Slow }] {} fun env => do
    -- stock Lean's `findOLean` keeps names that lie in the files freed next: under another search
    -- path it forgets them
    searchPathRef.set saved
    discard <| findOLean `Init
    let env ← addChecked env (sum `FreedRegionsCheckedAhead.first 100)
    let (before, finish) ← waiting env
    let (after, _) ← add before (eqThm `slow (mkConst `slow0) (mkRawNatLit 1))
    -- its own check never begins, and nothing lets go of what it would read
    kept.set <| some do
      discard <| kept.get
      discard <| IO.wait after.checked
      finish
    IO.sleep 100
  IO.FS.writeFile file ""
  IO.sleep 300
  IO.println "freed under a check: went on"

end FreedRegionsCheckedAhead

#eval show CoreM Unit from do FreedRegionsCheckedAhead.forgotten (← getEnv)
theorem FreedRegionsCheckedAhead.after (n : Nat) : 0 + n = n := by simp
#eval show CoreM Unit from do FreedRegionsCheckedAhead.swapped (← getEnv)
#eval FreedRegionsCheckedAhead.outlived
theorem FreedRegionsCheckedAhead.afterwards (n : Nat) : n - 0 = n := by simp
#print axioms FreedRegionsCheckedAhead.after
