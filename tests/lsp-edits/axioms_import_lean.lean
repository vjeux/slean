import Lean
-- spec 043 FR5: what the commands below an edited proof say of it, over another environment.
-- under `import Lean`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

#print axioms t
-- lsp-edits: next version
import Lean
-- spec 043 FR5: what the commands below an edited proof say of it, over another environment.
-- under `import Lean`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

#print axioms t
