/-!
Native-arena elaboration (spec 027 FR31): `∀ x, p` and `(x : A) → B` elaborate as Lean's
`elabForall` / `elabDepArrow` do, their binders as `elabBinders` makes them, and the `TermInfo`s
under them carry the local context with the binders in it: the unused-variable linter reports
exactly Lean's warnings.
-/

def P (n : Nat) : Prop := n = n
theorem t1 : ∀ n : Nat, P n := fun n => rfl
theorem t2 : ∀ (n m : Nat), n + m = m + n := Nat.add_comm
def D : (n : Nat) → Fin (n + 1) := fun n => ⟨0, Nat.succ_pos n⟩
theorem t3 : ∀ {n : Nat}, n ≤ n := Nat.le_refl _
theorem t4 (f : (x : Nat) → x = x) : True := trivial
theorem t5 : ∀ (xs : List Nat), xs.length ≥ 0 := fun xs => Nat.zero_le _
theorem t6 : ∀ n : Nat, ∀ m : Nat, P (n + m) := fun _ _ => rfl
def unusedForall : ∀ (x : Nat), Nat := fun _ => 0
