-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 003 FR17): a module's data freed
(`CompactedRegion.free`), then another module's read. Each of `alike`'s files holds one definition,
`aaa : Nat := n`, laid out alike for every `n`: read one after the other, each freed before the next,
stock Lean maps them all where the first was. The kernel reads a declaration made of such objects,
and a constant defined by one, as what they are, not as what was at their addresses before: slean
accepted `x = 111` for an `x` defined as 211, and refused `x = 211`. The same on two threads at once,
which crashed; and names read from such files looked up in the environment (`Nat.zzz` was found, as
`Nat.add`).
-/
open Lean

namespace FreedRegions

def lit (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))

/-- Module data holding `aaa : Nat := n` alone. -/
def dataOf (n : Nat) : ModuleData where
  isModule := false
  imports := #[]
  constNames := #[`aaa]
  constants := #[.defnInfo {
    name := `aaa, levelParams := [], type := mkConst ``Nat, value := lit n
    hints := .regular 1, safety := .safe }]
  extraConstNames := #[]
  entries := #[]

/-- What `use` makes of the value of `aaa` in `file`, whose region is freed after. -/
unsafe def withValue (file : System.FilePath) (use : Expr → IO Unit) : IO Unit := do
  let (m, region) ← readModuleData file
  if let some e := (m.constants[0]?).bind (·.value?) then use e
  region.free

def verdict (env : Environment) (d : Declaration) : String :=
  if (env.addDeclCore 200000000 1000 d none).toOption.isSome then "accepted" else "refused"

/-- The theorem `a = b`, proved by `rfl` of `b`. -/
def eqThm (a b : Expr) : Declaration := .thmDecl {
  name := `FreedRegions.t, levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b }

/-- With `e` in statements and as the value of a constant `x`, which later checks unfold: is it `n`,
for each `n` of `ns`? -/
def checks (env : Environment) (ns : List Nat) (e : Expr) : IO Unit := do
  for n in ns do
    IO.println s!"  the value = {n}: {verdict env (eqThm e (lit n))}"
  let d : Declaration := .defnDecl {
    name := `FreedRegions.x, levelParams := [], type := mkConst ``Nat, value := e
    hints := .regular 1, safety := .safe }
  match env.addDeclCore 200000000 1000 d none with
  | .error _ => IO.println "  x refused"
  | .ok env =>
    -- more than once: a constant is decoded for good once a check has loaded it
    for _ in [0:3] do
      for n in ns do
        IO.println s!"  x = {n}: {verdict env (eqThm (mkConst `FreedRegions.x) (lit n))}"

unsafe def alike (env : Environment) (ns : List Nat) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    for n in ns do
      saveModuleData (dir / s!"{n}.olean") `FreedRegions.Vers (dataOf n)
    for n in ns ++ ns do
      IO.println s!"aaa := {n}"
      withValue (dir / s!"{n}.olean") (checks env ns)

/-- Reads, checks and frees files of its own, one after the other: how many verdicts were wrong. -/
unsafe def worker (env : Environment) (dir : System.FilePath) (k : Nat) : IO Nat := do
  let ns := [111, 211, 311]
  for n in ns do
    saveModuleData (dir / s!"{k}_{n}.olean") (.mkSimple s!"FreedRegions{k}") (dataOf n)
  let mut wrong := 0
  for r in [0:100] do
    let n := ns[r % 3]!
    let (m, region) ← readModuleData (dir / s!"{k}_{n}.olean")
    if let some e := (m.constants[0]?).bind (·.value?) then
      for n' in ns do
        if (verdict env (eqThm e (lit n')) == "accepted") != (n == n') then wrong := wrong + 1
    region.free
  return wrong

unsafe def threads (env : Environment) : IO Unit := IO.FS.withTempDir fun dir => do
  let tasks ← (List.range 4).mapM fun k => IO.asTask (prio := .dedicated) (worker env dir k)
  IO.println s!"wrong on each thread: {← tasks.mapM fun t => IO.ofExcept t.get}"

/-- What `env` says of a name. -/
@[noinline] def tell (env : Environment) (n : Name) : IO Unit := do
  let kernel := (env.toKernelEnv.find? n).map (·.name)
  IO.println s!"{n}: {(env.find? n).map (·.name)}, {env.contains n}, {kernel}"

unsafe def names (env : Environment) (ns : List Name) : IO Unit := IO.FS.withTempDir fun dir => do
  for n in ns do
    saveModuleData (dir / s!"{n}.olean") `FreedRegions.Names { dataOf 0 with constNames := #[n], constants := #[] }
  for n in ns do
    let (m, region) ← readModuleData (dir / s!"{n}.olean")
    if let some n := m.constNames[0]? then tell env n
    region.free

end FreedRegions

#eval show CoreM Unit from do FreedRegions.alike (← getEnv) [111, 211, 311]
#eval show CoreM Unit from do FreedRegions.threads (← getEnv)
#eval show CoreM Unit from do FreedRegions.names (← getEnv) [`Nat.add, `Nat.sub, `Nat.zzz, `Nat.mul]
