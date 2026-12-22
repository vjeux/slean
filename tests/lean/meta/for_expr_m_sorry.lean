import Lean

/-! `Declaration.forExprM` (through `forEachSorryM`, now Rust in slean-meta) and
`Meta.forEachExpr` (now a Rust entry), against Lean: sorry warnings for an axiom-like theorem,
a definition (type and value), mutual definitions and an inductive type's constructors, and a
recursive occurrence that `ensureNoRecFn` rejects. -/

theorem t1 : 1 = 1 := sorry
def d1 : Nat := sorry
def d2 (n : Nat) : Fin (n + 1) := ⟨0, sorry⟩
mutual
def m1 : Nat → Nat
  | 0 => sorry
  | n + 1 => m2 n
def m2 : Nat → Nat
  | 0 => 0
  | n + 1 => m1 n
end
inductive I where
  | mk : (sorry : Type) → I

set_option linter.unusedVariables false in
def bad (n : Nat) : Nat := (fun (g : Nat → Nat) => g n) bad
