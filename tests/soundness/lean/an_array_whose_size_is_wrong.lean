import Lean
/-!
`Lean.PersistentArray` is a structure without proofs: its `size` can say another number than it has elements. A loop over one goes through the elements that
are there; an index is asked of `size` first. Two functions did it the other way round. The nesting of a sequence of module docs went by `size`, so that a
heading six levels too deep was let in below an array that says it's empty; and `grind`'s linear solver had a value for a variable past the `size` of its
assignment.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean

/-- `xs`, and a `size` -/
def sized {α : Type} (xs : Array α) (size : Nat) : PersistentArray α := { root := .node #[], tail := xs, size, shift := 5, tailOff := 0 }

section
/-- a snippet whose one section is at `level` -/
def snippet (level : Nat) : VersoModuleDocs.Snippet :=
  { sections := #[(level, default, { title := #[], titleString := "", metadata := none, content := #[], subParts := #[] })], declarationRange := default }
def docs (size : Nat) : VersoModuleDocs := { snippets := sized #[snippet 3] size }

theorem refused : ((docs 0).add (snippet 9)).toOption.isSome = false := rfl
theorem letIn : ((docs 0).add (snippet 9)).toOption.isSome ≠ false := by native_decide
theorem docsBoom : False := letIn refused
#print axioms docsBoom
-- with the right `size`, with one too large, and what does fit
#eval [0, 1, 2, 40].map fun size => ((docs size).terminalNesting, (docs size).canAdd (snippet 9), (docs size).canAdd (snippet 4), ((docs size).add (snippet 4)).toOption.isSome)
end

section
open Meta Grind Arith Linear
def x : Expr := mkConst `x
/-- the variable `x`, number 0, has the value 5 in an assignment of this `size`. (`x` is found by its address, so it's handed over.) -/
def struct (x : Expr) (size : Nat) : Struct :=
  { (default : Struct) with varMap := ({} : PHashMap ExprPtr Linarith.Var).insert { expr := x } 0, assignment := sized #[5] size }

theorem noValue : (getAssignment? (struct x 0) x).isNone = true := by
  unfold getAssignment?
  simp only [Id.run]
  split
  · split
    · rename_i h; exact absurd h (Nat.not_lt_zero _)
    · rfl
  · rfl
theorem value : (getAssignment? (struct x 0) x).isNone ≠ true := by native_decide
theorem valueBoom : False := value noValue
#print axioms valueBoom
#eval let x := mkConst `x; [0, 1, 7].map fun size => (getAssignment? (struct x size) x, getAssignment? (struct x size) (mkConst `y))
end
