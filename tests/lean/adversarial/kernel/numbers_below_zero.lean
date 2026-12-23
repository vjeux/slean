import Lean
open Lean

/-!
A number below 0 where Lean has a natural number: an `Int` that unsafe code cast. Its object keeps the sign, and its low word
says nothing of it: that of `-(2^64 - 1)` is 1's. Who reads the word takes another field, another variable or another number of
parameters than the one that is written. Lean's kernel refuses each of these, and compiled code compares them by their signs.
-/

unsafe def asNatImpl (i : Int) : Nat := unsafeCast i
@[implemented_by asNatImpl] opaque asNat (i : Int) : Nat

/-- `k` as a 64-bit word, and below 0. -/
def below (k : Nat) : Nat := asNat ((k : Int) - 2 ^ 64)

structure Two where
  a : Nat
  b : Nat

def two : Expr := mkAppN (mkConst ``Two.mk) #[mkRawNatLit 3, mkRawNatLit 4]

def said (what : String) (d : Declaration) : CoreM Unit := do
  match (← getEnv).toKernelEnv.addDeclCore 0 1000 d none with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error _ => logInfo m!"{what}: refused"

/-- `def x : Nat := (Two.mk 3 4).i` -/
def field (i : Nat) : Declaration :=
  .defnDecl { name := `x, levelParams := [], type := mkConst ``Nat, value := .proj ``Two i two, hints := .abbrev, safety := .safe }

run_meta said "field 1" (field 1)
run_meta said "field 2" (field 2)
run_meta said "field 2^64 + 1" (field (2 ^ 64 + 1))
run_meta said "field 1 as a word" (field (below 1))
run_meta said "field -(2^70)" (field (asNat (-(2 ^ 70))))

/-- `inductive W (α : Type) : Type | mk : α → W α`, said to have `n` parameters. -/
def wrapped (n : Nat) : Declaration :=
  let type := .forallE `α (mkSort 1) (mkSort 1) .default
  let ctor := .forallE `x (.bvar 0) (mkApp (mkConst `W) (.bvar 1)) .default
  .inductDecl [] n [{ name := `W, type, ctors := [{ name := `W.mk, type := .forallE `α (mkSort 1) ctor .default }] }] false

run_meta said "1 parameter" (wrapped 1)
run_meta said "3 parameters" (wrapped 3)
run_meta said "1 parameter as a word" (wrapped (below 1))

/-- What `Kernel.whnf` and `Meta` make of a field of `Two.mk 3 4`. -/
def asked (i : Nat) : MetaM Unit := do
  let e : Expr := .proj ``Two i two
  match Kernel.whnf (← getEnv) {} e with
  | .ok r => logInfo m!"Kernel.whnf, it is 4: {r == mkRawNatLit 4}"
  | .error _ => logInfo "Kernel.whnf: no answer"
  try logInfo m!"Meta.whnf, it is 4: {(← Meta.whnf e) == mkRawNatLit 4}"
  catch _ => logInfo "Meta.whnf: no answer"
  try logInfo m!"Meta.isDefEq, it is 4: {← Meta.isDefEq e (mkRawNatLit 4)}"
  catch _ => logInfo "Meta.isDefEq: no answer"

run_meta asked 1
run_meta asked (below 1)

/-- Every order of two numbers, in compiled code. -/
@[noinline] def compared (a b : Nat) : List Bool := [a == b, a < b, a ≤ b, b < a, b ≤ a, a.beq b, a.ble b, decide (a = b)]

#eval compared (asNat (-(2 ^ 70))) (2 ^ 70)
#eval compared (2 ^ 70) (asNat (-(2 ^ 70)))
#eval compared (asNat (-(2 ^ 70))) (asNat (-(2 ^ 70) - 1))
#eval compared (asNat (-(2 ^ 70))) (asNat (-(2 ^ 70)))
#eval compared (below 1) (2 ^ 63 + 1)

-- what a hash map and a name have of it
#eval (hash (below 1), hash (asNat (-(2 ^ 70) - 3)), (Name.num `a (below 1)).hash == (Name.num `a 1).hash)

-- places that a word would name
#eval ("hello".toList.drop (below 2), #[1, 2, 3][below 1]?, "hello".drop (below 2), (below 5).toUInt64)
