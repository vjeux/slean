/-!
spec 027 FR28: the native elaborator elaborates a tactic block `by tac` as `elabByTactic` does: a
synthetic opaque metavariable of the expected type, registered at the block's current reference,
which `synthesizeSyntheticMVars` fills by running the block; an application does not propagate its
expected type before one (`shouldPropagateExpectedTypeFor`), and a block takes an implicit `∀` as
its type (`blockImplicitLambda`). A block in a `let` type, which `withSynthesize` runs at once, a
block with no expected type, and `debug.byAsSorry` are Lean's path.
-/

def a : Fin 3 := Fin.mk 1 (by decide)
def b : Fin 5 := ⟨2, by decide⟩
def c (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
def d : List (Fin 4) := [⟨0, by decide⟩, ⟨3, by decide⟩, Fin.mk 2 (by decide)]
def e : (n : Nat) → n + 0 = n := fun n => Eq.trans (Nat.add_zero n) (by rfl)
def f : ∀ {n : Nat}, n = n := id (by intro n; rfl)
def g : Nat := (fun (h : 1 < 2) => 7) (by decide)
def h (xs : List Nat) (i : Nat) (hi : i < xs.length) : Nat := xs[i]'(by exact hi)
def k : Nat := let x : (by exact Nat) := 3; x + 1
set_option debug.byAsSorry true in
def l : Fin 3 := Fin.mk 1 (by decide)

#print a
#print b
#print d
#print e
#print f
#print g
#print h
#print k

-- A failing block reports at the block.
def bad : Fin 3 := Fin.mk 5 (by decide)
def bad2 : Nat × Fin 2 := (1, ⟨4, by decide⟩)
-- Nested in a binder, the block sees the binder.
def m : (n : Nat) → Fin (n + 2) := fun n => ⟨n + 1, by omega⟩
#print m

-- The block's `TermInfo` is a hole its tactic's info fills (`mkTermInfo`): the unused variables
-- linter sees the binders the tactic uses.
theorem n (P : Nat → Prop) (hP : ∀ n, P n) : ∀ a : Nat, P a ∧ P a :=
  fun a => And.intro (hP _) <| by exact hP a
structure S (f : Nat → Nat → Nat) : Prop where
  assoc : ∀ a b c : Nat, f a (f b c) = f a (f b c)
theorem o (f : Nat → Nat → Nat) (h : ∀ a b c : Nat, f a (f b c) = f a (f b c)) : S f where
  assoc a b c := Eq.trans (h _ _ _) <| by exact h a b c
