/-!
spec 027 FR15: the native `whnfCore` and `whnf` reduce as Meta's: matchers, auxiliary recursors,
structural recursion, this file's constants, projections under `isDefEq`, `let` variables and
instance projections. The output is reference Lean's.
-/

def f : Nat → Nat
  | 0 => 1
  | n+1 => 2 * f n

structure P where
  a : Nat
  b : Nat

def p : P := ⟨f 3, 2⟩

instance : Add P := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩

example : f 3 = 8 := rfl
example : p.a = 8 := by decide
example (n : Nat) : f (n + 1) = 2 * f n := rfl
example : (match (3 : Nat) with | 0 => 0 | k + 1 => k) = 2 := rfl
example : (p + p).b = 4 := rfl
example (x : Nat) : let y := x + 1; y = x + 1 := by intro y; rfl
theorem t (xs : List Nat) : (xs ++ []).length = xs.length := by simp
example (xs : List Nat) (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => simp
#check @t
#eval f 5
#eval (p + p).a
#reduce f 2
