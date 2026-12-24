import Lean
/-!
spec 027 FR66: the terms of the data that `simp +arith` proves with. Lean's `toExpr` makes them of its objects, here of 400
expressions made at random, with numbers of all sizes; `simp +arith` makes them in the engine, here in a few proofs.
-/
open Lean Meta

abbrev Rand := StateM Nat
/-- A number below `n`. -/
def below (n : Nat) : Rand Nat := do
  let s := (← get) * 6364136223846793005 + 1442695040888963407
  set (s % 2 ^ 64)
  return (s % 2 ^ 64 / 2 ^ 20) % n
def number : Rand Nat := do
  match ← below 6 with
  | 0 => return 0
  | 1 => return 1
  | 2 => return 2 ^ 64 - (← below 3)
  | 3 => return 2 ^ (64 + (← below 90)) + (← below 1000)
  | _ => below 100
def integer : Rand Int := do
  let n ← number
  return if (← below 2) == 0 then n else -n

open Nat.Internal.Linear in
def natExpr : Nat → Rand Nat.Internal.Linear.Expr
  | 0 => do if (← below 2) == 0 then return .num (← number) else return .var (← number)
  | n + 1 => do match ← below 4 with
    | 0 => natExpr 0
    | 1 => return .add (← natExpr n) (← natExpr n)
    | 2 => return .mulL (← number) (← natExpr n)
    | _ => return .mulR (← natExpr n) (← number)
def intExpr : Nat → Rand Int.Internal.Linear.Expr
  | 0 => do if (← below 2) == 0 then return .num (← integer) else return .var (← number)
  | n + 1 => do match ← below 6 with
    | 0 => intExpr 0
    | 1 => return .add (← intExpr n) (← intExpr n)
    | 2 => return .sub (← intExpr n) (← intExpr n)
    | 3 => return .neg (← intExpr n)
    | 4 => return .mulL (← integer) (← intExpr n)
    | _ => return .mulR (← intExpr n) (← integer)
def poly : Nat → Rand Int.Internal.Linear.Poly
  | 0 => return .num (← integer)
  | n + 1 => return .add (← integer) (← number) (← poly n)

deriving instance BEq for Nat.Internal.Linear.ExprCnstr

/-- The term, or a number of it where it's long, and that it has its type and says what it's made of. -/
def say [ToExpr α] [BEq α] (what : String) (a : α) (eval : Expr → MetaM α) : MetaM Unit := do
  let e := toExpr a
  let s := toString (← ppExpr e)
  let ty := (← inferType e) == toTypeExpr α
  logInfo m!"{what} {if s.length < 60 then s else s!"#{e.hash}"} {ty} {(← eval e) == a}"

unsafe def askAll : MetaM Unit := do
  let mut s := 7
  for i in [0:100] do
    let ((a, b, eq), s₁) := (do return (← natExpr (i % 6), ← natExpr (i % 4), (← below 2) == 0)).run s
    let ((c, p), s₂) := (do return (← intExpr (i % 6), ← poly (i % 5))).run s₁
    s := s₂
    say "nat" a fun e => evalExpr _ (toTypeExpr Nat.Internal.Linear.Expr) e
    say "constraint" ({ eq, lhs := a, rhs := b } : Nat.Internal.Linear.ExprCnstr) fun e =>
      evalExpr _ (toTypeExpr Nat.Internal.Linear.ExprCnstr) e
    say "int" c fun e => evalExpr _ (toTypeExpr Int.Internal.Linear.Expr) e
    say "polynomial" p fun e => evalExpr _ (toTypeExpr Int.Internal.Linear.Poly) e

run_meta askAll

theorem n₁ (x y : Nat) : x + 2 + y ≤ 5 + 2 * y + x ↔ True := by simp +arith
theorem n₂ (x y : Nat) (h : 3 * x + y + 1 = 4) : y + 2 * x + x = 3 := by simp +arith at h ⊢; exact h
theorem n₃ (x y : Nat) (p : Nat → Prop) (h : p (x + 18446744073709551616 + y + x)) : p (2 * x + y + 18446744073709551616) := by
  simp +arith at h ⊢; exact h
theorem i₁ (x y : Int) : x - 2 + -y ≤ 5 - 2 * y + x ↔ y ≤ 7 := by simp +arith
theorem i₂ (x y : Int) (h : 6 * x - 4 * y = 2) : 3 * x - 2 * y - 1 = 0 := by simp +arith at h ⊢; exact h
theorem i₃ (x : Int) : ¬ 2 * x = 3 := by simp +arith
theorem i₄ (x y : Int) : (4 : Int) ∣ 6 * x + 2 * y ↔ (2 : Int) ∣ 3 * x + y := by simp +arith
set_option pp.explicit true in
set_option pp.proofs true in
run_meta
  for n in [``n₁, ``n₂, ``n₃, ``i₁, ``i₂, ``i₃, ``i₄] do
    logInfo m!"{n} {((← getConstInfo n).value! (allowOpaque := true)).hash}"
