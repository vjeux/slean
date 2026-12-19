/-!
Native-arena elaboration (spec 027 FR30): `fun` binders elaborate as Lean's `elabFun` does, their
types from annotations or from the expected type, and the `TermInfo`s under them carry the local
context with the binders in it: the unused-variable linter reports exactly Lean's warnings.
-/

def f1 : Nat → Nat := fun x => x + 1
def f2 := fun (x : Nat) => x
example : (fun (x : Nat) => x) 1 = 1 := rfl
def f3 (n : Nat) : List Nat := (List.range n).map (fun i => i * 2)
def f4 : Nat → Nat → Nat := fun x y => x + y
def f5 := fun (x y : Nat) => x * y
def f6 : (α : Type) → α → α := fun α a => a
def unused : Nat → Nat := fun x => 0
theorem t1 (l : List Nat) : l.map (fun x => x) = l := by simp
def f7 (g : Nat → Nat) := g 3
def f8 := f7 (fun z => z + 2)
def f9 : List (Nat × Nat) → List Nat := List.map (fun p => p.1)
def f10 : Nat → Prop := fun n => n = n
def f11 (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0
def f12 := fun {α : Type} (a : α) => a
def f13 (x : Nat) : Nat → Nat := fun x => x
