-- min-lean: 4.37.0 (stock Lean v4.36.0 looks at exponents alone)
import Lean

/-! spec 023 FR114: `checkExponent`'s warning about a large exponent (`exponentiation.threshold`) where a type class resolution meets it. Lean asks for the options
there in a way that it doesn't allow itself in a resolution, and says so by a panic, which it prints: with the warning, and also where that is taken back, as a
unification that fails or an alternative of `first` takes its messages with it. A declaration that was warned already is warned no more, and panics nowhere. -/

example : NeZero (2 ^ 300) := inferInstance

example : Inhabited (Fin (2 ^ 300)) := by infer_instance

-- a numeral's instance; and again in another declaration
example (x : Fin (2 ^ 300)) : 2 + 2 = x := by
  simp
  sorry

example (x : Fin (2 ^ 300)) (h : x = 1) : x + 1 = 2 := by
  rw [h]
  simp
  sorry

-- what fails takes the warning with it, and the panic was printed: once each time that it's tried
example : True := by
  first | (have : NeZero (2 ^ 300 - 2 ^ 300) := inferInstance; trivial) | trivial

example : True := by
  first
    | (have : NeZero (2 ^ 300 - 2 ^ 300) := inferInstance; trivial)
    | (have : NeZero (2 ^ 301 - 2 ^ 301) := inferInstance; trivial)
    | trivial

-- outside a resolution, before one and after one
example (x : Nat) : x + 2 ^ 300 = x + 2 ^ 300 + 0 := by simp

example (x : Nat) (h : x < 2 ^ 300) : x < 2 ^ 300 + 1 ∧ Nonempty (Fin (2 ^ 300)) := by
  constructor
  · simp
    exact Nat.lt_succ_of_lt h
  · have : Inhabited (Fin (2 ^ 300)) := inferInstance
    exact ⟨default⟩

example (x : Nat) (h : x < 2 ^ 300) : Nonempty (Fin (2 ^ 300)) ∧ x < 2 ^ 300 + 1 := by
  constructor
  · have : Inhabited (Fin (2 ^ 300)) := inferInstance
    exact ⟨default⟩
  · simp
    exact Nat.lt_succ_of_lt h

-- a larger limit, and none reached
set_option exponentiation.threshold 400 in
example : NeZero (2 ^ 300) := inferInstance

-- an instance that a `simp` lemma needs, and one that's asked for while terms are compared
theorem mod_mod (n a : Nat) [NeZero (2 ^ n)] : a % 2 ^ n % 2 ^ n = a % 2 ^ n := Nat.mod_mod _ _

example (a : Nat) : a % 2 ^ 300 % 2 ^ 300 = a % 2 ^ 300 := by simp only [mod_mod]

example (a : Nat) : a % 2 ^ 300 % 2 ^ 300 = a % 2 ^ 300 := by rw [mod_mod]

class Has (n : Nat) where
  val : Nat

instance (n : Nat) : Has (2 ^ n) := ⟨n⟩

example : (inferInstance : Has (2 ^ 300)).val = 300 := rfl

example : Has.val (2 ^ 300) = 300 := by
  show Has.val (2 ^ (299 + 1)) = 300
  rfl

-- the same one twice, each time taken back
example : True := by
  first
    | (have : NeZero (2 ^ 300 - 2 ^ 300) := inferInstance; trivial)
    | (have : NeZero (2 ^ 300 - 2 ^ 300) := inferInstance; trivial)
    | trivial

open Lean Meta

abbrev two300 := NeZero (2 ^ 300)

/-- `NeZero (2 ^ 300)`, and the power in it. -/
def asked : MetaM (Expr × Expr) := do
  let some e ← unfoldDefinition? (mkConst ``two300) | throwError "it has a value"
  return (e, e.appArg!)

-- code that records what it reads itself, and code that doesn't
run_meta do
  let e ← withTheReader Core.Context (fun c => { c with isRecordingDeps := true }) do whnf (← asked).2
  IO.println s!"{e.isAppOf ``HPow.hPow}"

run_meta do
  let e ← whnf (← asked).2
  IO.println s!"{e.isAppOf ``HPow.hPow}"

-- a resolution that a program asks for, alone and behind a question of its own that has warned
run_meta do
  let r ← synthInstance? (← asked).1
  IO.println s!"{r.isSome}"

run_meta do
  let e ← whnf (← asked).2
  let r ← synthInstance? (← asked).1
  IO.println s!"{e.isAppOf ``HPow.hPow} {r.isSome}"

-- twice in one declaration, with what the first one logged taken back between them
run_meta do
  let s ← saveState
  let r ← synthInstance? (← asked).1
  s.restore
  let r' ← synthInstance? (mkApp (← asked).1.appFn! (← mkAppM ``HMul.hMul #[(← asked).2, mkNatLit 1]))
  IO.println s!"{r.isSome} {r'.isSome}"

-- a comparison in a program's own checkpoint that fails
run_meta do
  let r ← isDefEq (← asked).2 (mkNatLit 7)
  IO.println s!"{r}"

/-! From Lean 4.37 on a shift that's too large (`shiftLeft.threshold`) is said in the same way, once in a declaration, whatever is said of exponents. -/

instance (n : Nat) : Has (n + 1) := ⟨n⟩

example : Has (1 <<< 70000 + 2 ^ 300) := inferInstance

example : True := by
  first | (have : NeZero (1 <<< 70000 - 1 <<< 70000) := inferInstance; trivial) | trivial

example : (Has (2 ^ 300 * 2) × Has (1 <<< 70000 * 2)) × (Has (2 ^ 301 * 2) × Has (1 <<< 70001 * 2)) := ((inferInstance, inferInstance), (inferInstance, inferInstance))

abbrev both := NeZero (1 <<< 70000 + 2 ^ 300)

def askedBoth : MetaM (Expr × Expr) := do
  let some e ← unfoldDefinition? (mkConst ``both) | throwError "it has a value"
  return (e, e.appArg!)

run_meta do
  let r ← synthInstance? (← askedBoth).1
  IO.println s!"{r.isSome}"

run_meta do
  let e ← withTheReader Core.Context (fun c => { c with isRecordingDeps := true }) do whnf (← askedBoth).2
  IO.println s!"{e.isAppOf ``HAdd.hAdd}"

run_meta do
  let e ← whnf (← askedBoth).2
  let r ← synthInstance? (← askedBoth).1
  IO.println s!"{e.isAppOf ``HAdd.hAdd} {r.isSome}"

run_meta do
  let r ← withTheReader Core.Context (fun c => { c with isRecordingDeps := true }) do isDefEq (← askedBoth).2 (← asked).2
  IO.println s!"{r}"
