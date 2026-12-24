import Lean
/-! What code that `simp` runs sees of the variables that `simp` opens on its way to a term: each once, whichever way it was
opened. The hypotheses of a `congr` theorem were there twice. -/
open Lean Meta Simp

opaque f : Nat → Nat
opaque P : Nat → Prop
axiom f_eq (n : Nat) (h : P n) : f n = n
class C (n : Nat) : Prop where
  out : P n

/-- A theorem of the kind: its second hypothesis has the first side to go by, and the user's discharger has that in its goal. -/
theorem and_of_first {p p' q q' : Prop} (h₁ : p = p') (h₂ : p' → q = q') : (p ∧ q) = (p' ∧ q') := by
  subst h₁; exact propext ⟨fun ⟨a, b⟩ => ⟨a, h₂ a ▸ b⟩, fun ⟨a, b⟩ => ⟨a, (h₂ a).symm ▸ b⟩⟩
attribute [congr] and_of_first

example (n : Nat) : P n ∧ f n = n ↔ P n := by
  simp (disch := trace_state; assumption) only [f_eq, and_true]
example (n m : Nat) : P n ∧ P m ∧ f n = f m ↔ P n ∧ P m ∧ n = m := by
  simp (disch := trace_state; assumption) only [f_eq]

/-- A discharger that names the last hypotheses. -/
example (n m : Nat) : P n ∧ P m ∧ f n = f m ↔ P n ∧ P m ∧ n = m := by
  simp (disch := (rename_i a b; first | exact a | exact b)) only [f_eq]

/-- A message there. -/
example (n m : Nat) : P n ∧ P m ∧ f n = f m ↔ P n ∧ P m ∧ n = m := by
  set_option trace.Meta.Tactic.simp true in
  simp (disch := assumption) only [f_eq]

/-- What is there where the simproc is asked for `f _`. -/
simproc_decl seen (f _) := fun e => do
  let vars := (← getLCtx).foldl (init := #[]) fun a d => if d.isAuxDecl then a else a.push d
  let vars ← vars.mapM fun d => return m!"{d.userName.eraseMacroScopes} : {d.type}"
  logInfo m!"{e} under {vars}, instances {(← getLocalInstances).map (·.fvar)}"
  return .continue

example (q : (Nat → Nat) → Prop) : q (fun x => f x) := by simp -failIfUnchanged only [seen]; exact sorryAx _ true
example : ∀ x, f x = x := by simp -failIfUnchanged only [seen]; exact sorryAx _ true
example : ∀ x (_ : P x), f x = x := by simp -failIfUnchanged only [seen]; exact sorryAx _ true
example (n : Nat) : P n → f n = n := by simp +contextual -failIfUnchanged only [seen]; exact sorryAx _ true
example (n m : Nat) : P n ∧ (∀ x, P m ∧ f x = f m) := by simp -failIfUnchanged only [seen]; exact sorryAx _ true
example (n : Nat) : (∀ [C n], P n) → (∀ [C n], f n = n) := by simp -failIfUnchanged only [seen]; exact sorryAx _ true
example (n : Nat) : (have x := n + 1; f x) = n := by simp -zeta -failIfUnchanged only [seen]; exact sorryAx _ true
example (n : Nat) : (let x := n + 1; f x) = n := by simp -zeta -failIfUnchanged only [seen]; exact sorryAx _ true
example (n : Nat) : (fun x => f x + n) 2 = n := by simp -beta -failIfUnchanged only [seen]; exact sorryAx _ true

/-- A hypothesis about a `∀`, which `simp` opens before it uses it. -/
example (n : Nat) : (∀ x, P x → x = n) → f n = n := by
  simp +contextual -failIfUnchanged only [seen]; exact sorryAx _ true

/-- `dsimp`'s own binders. -/
dsimproc_decl seen_d (f _) := fun e => do
  let vars := (← getLCtx).foldl (init := #[]) fun a d => if d.isAuxDecl then a else a.push d.userName.eraseMacroScopes
  logInfo m!"{e} under {vars}"
  return .continue
example (q : (Nat → Nat) → Prop) : q (fun x => f (id x)) := by dsimp only [seen_d, id]; exact sorryAx _ true
example : ∀ x (_ : P x), f (id x) = x := by dsimp only [seen_d, id]; exact sorryAx _ true
example (n : Nat) : (let x := id n; f x) = n := by dsimp -zeta only [seen_d, id]; exact sorryAx _ true
