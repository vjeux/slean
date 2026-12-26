import Lean
open Lean

/-!
spec 014 FR107: Lean v4.34.1's kernel runs compiled code in the middle of a check (spec 014 FR43). A check that's made ahead of its turn doesn't: what
such code says goes by more than the constants that the check asks for. So it runs as often as with one check after the other, and says so.
-/

def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n

unsafe def ranImpl (seed : Nat) : Bool :=
  match unsafeIO (IO.eprintln s!"ran {seed}") with
  | .ok _ => seed % 5 != 4
  | .error _ => false

@[implemented_by ranImpl] def ran (seed : Nat) : Bool := seed % 5 != 4

def c1 := ran 1
def c2 := ran 2
def c3 := ran 3
def c4 := ran 4
def c5 := ran 5
def c6 := ran 6

/-- `e = true`, handed over as a theorem of a file is: it waits for its turn, and what comes after it goes on. -/
def handOver (name : Name) (e proof : Expr) : CoreM Unit := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
  withOptions (Elab.async.set · true) do
    addDecl (.thmDecl { name, levelParams := [], type, value := proof })

def refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- One whose check takes some milliseconds. -/
def long (k : Nat) : CoreM Unit :=
  handOver (.num `long k) (mkApp2 (mkConst ``work) (mkNatLit k) (mkNatLit 700)) refl

/-- One whose check runs `c`'s code. -/
def native (c : Name) : CoreM Unit :=
  handOver (c ++ `true) (mkConst c) (mkApp3 (mkConst ``Lean.ofReduceBool) (mkConst c) (mkConst ``Bool.true) refl)

-- (`c4`'s code says `false`: that one is refused)
run_meta do
  for k in [0:6] do long k
  native ``c1
  native ``c2
  long 6
  native ``c3
  native ``c4
  for k in [7:12] do long k
  native ``c5
  native ``c6
  long 12

theorem all : c1 = true ∧ c2 = true ∧ c3 = true ∧ c5 = true ∧ c6 = true := by
  open c1 c2 c3 c5 c6 in exact ⟨c1.true, c2.true, c3.true, c5.true, c6.true⟩
#print axioms all
