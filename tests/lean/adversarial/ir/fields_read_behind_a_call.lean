/-!
Adversarial IR test (spec 006 FR16, spec 047 DEC-4): a loop that reads a parameter's fields only after a call, which
doesn't return where the parameter is another constructor's object, or none at all: `need` is given a constructor without
fields below, and one whose field is text. (Compiled code looked at the loop's start whether the numbers in these fields are
small, and read a field of an object that hadn't one.)
-/

/-- A loop's bound and step; or none, or why there are none. -/
inductive Bounds where
  | none
  | why (reason : String)
  | some (stop step : Nat)

def Bounds.isSome : Bounds → Bool
  | .some .. => true
  | _ => false
def Bounds.stop : (b : Bounds) → b.isSome = true → Nat
  | .some n _, _ => n
def Bounds.step : (b : Bounds) → b.isSome = true → Nat
  | .some _ k, _ => k

/-- Ends the program where there are no bounds. (Lean's checker of proofs doesn't see that, so this is `unsafe`.) -/
@[noinline] unsafe def need (b : Bounds) (i : Nat) : BaseIO (PLift (b.isSome = true)) :=
  if h : b.isSome = true then pure ⟨h⟩ else do
    let why := match b with
      | .why reason => reason
      | _ => "none"
    let _ ← (IO.println s!"no bounds at {i}: {why}").toBaseIO
    let _ ← (do (← IO.getStdout).flush : IO Unit).toBaseIO
    pure (unsafeCast (← (IO.Process.exit 3 : IO Unit).toBaseIO))

/-- The fields are read behind the call, and not before it. -/
@[noinline] unsafe def behind (b : Bounds) (i acc : Nat) : BaseIO Nat := do
  let ⟨h⟩ ← need b i
  if i < b.stop h then behind b (i + b.step h) (acc + i % 7) else return acc

/-- They're read first. -/
@[noinline] def first (r : Nat × Nat) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => if i < r.1 then first r (i + r.2) (acc + i % 7) n else acc

unsafe def often : Nat → BaseIO Nat
  | 0 => return 0
  | n + 1 => return (← behind (.some 30 (n % 3 + 1)) 0 0) + first (30, n % 3 + 1) 0 0 40 + (← often n)

unsafe def test (b : Bounds) : IO Unit := do
  IO.println s!"{← behind (.some 100 7) 3 0} {first (100, 7) 3 0 50}"
  -- numbers past a machine word
  IO.println s!"{← behind (.some (2 ^ 70 + 40) 9) (2 ^ 70) 0} {first (2 ^ 70 + 40, 9) (2 ^ 70) 0 50}"
  IO.println s!"{← often 20000}"
  (← IO.getStdout).flush
  let n ← behind b 5 0
  IO.println s!"not reached: {n}"

unsafe def main (args : List String) : IO Unit :=
  test (if args.length == 0 then .why "an interval without an end" else .none)
