
example : (fun (x : Nat) => x + 0) = (fun y => y) := rfl

example (f : Nat → Nat) : (fun x => f x) = f := rfl

def g : Nat → Nat
  | 0 => 1
  | n + 1 => g n

example : g 3 = 1 := rfl

example {α : Type _} [Add α] (a b : α) : a + b = a + b := rfl

theorem t1 {α : Type _} [Mul α] (a b : α) (h : a * b = b * a) : b * a = a * b := h.symm

example (xs : List Nat) : (xs.map fun x => x + 1).length = xs.length := by simp

example : ∀ (n : Nat), n + 0 = n := fun n => rfl

def h2 (p : Nat × Nat) : Nat := match p with
  | (a, b) => a + b

example : h2 (1, 2) = 3 := rfl

structure Fn where
  f : Nat → Nat

instance : CoeFun Fn (fun _ => Nat → Nat) := ⟨Fn.f⟩

example (x : Fn) : x 3 = x.f 3 := rfl

example (x : Nat) (h : ∀ n : Nat, (n : Int) + 1 > 0) : (x : Int) + 1 > 0 := h _

example (x y : Nat) (h : ∀ n m : Nat, (n : Int) + 1 + ((m : Int) + 1) > 0) :
    (x : Int) + 1 + ((y : Int) + 1) > 0 := h _ _

example (x y : Nat)
    (h : ∀ n m : Nat, ((n : Int) + 1) * ((m : Int) + 1) = ((m : Int) + 1) * ((n : Int) + 1)) :
    ((x : Int) + 1) * ((y : Int) + 1) = ((y : Int) + 1) * ((x : Int) + 1) := h _ _

example (h : Nat → Nat → Nat) (g : Nat → Nat) :
    Function.comp (h (2 + 2)) g = Function.comp (h 4) g := rfl

example (x a b : Nat) (h : x ≤ (a + b) + 1) : x ≤ a + (b + 1) := h

example (a b : Nat) : (a + b) + 1 = a + (b + 1) := rfl

example (x a b c : Nat) (h : x ≤ ((a + b) + c) + 1) : x ≤ a + (b + (c + 1)) := h

example (l : List Nat) (h : 2 ≤ l.length) : 2 ≤ [0, 1].length := by
  first | exact h | decide

example (h : ∀ {α : Type} [DecidableEq α] (a : α), a = a ∧ True) :
    ∀ {α : Type} [DecidableEq α] (a : α), a = a ∧ id True := h

def ap : (Nat → Nat) → Nat → Nat := id (fun f x => f x)

example (g : Nat → Nat) : ap g 1 = g 1 := rfl
