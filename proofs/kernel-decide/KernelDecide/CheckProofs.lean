import KernelDecide.CheckDeclared
/-!
# Which arguments are proofs, by what's declared (`Machine::proofs_in`)

| here | in the code | as read |
|---|---|---|
| `Table.takesProofs` | `engines/slean-kernel/src/rules/same.rs` `Machine::proofs_in` | `02bf7d86` |
| `Table.isAProp` | `engines/slean-kernel/src/rules/same.rs` `Machine::is_a_proposition` | `65d2e4c7` |
| `Table.givesAProp` | `engines/slean-kernel/src/rules/same.rs` `Machine::gives_a_proposition` | `1c7752ed` |
-/
namespace Rules
variable {O : Type}

/-- Whether whatever is of the type `e` is a proposition once it has so many arguments. `is0`: whether a level is 0 as it stands. -/
def Table.givesAProp (t : Table) (is0 : Nat → Bool) (e args : Nat) : Bool := match bindersOf t args e with
  | some b => match t.view b with
    | .sort l => is0 l
    | _ => false
  | none => false

/-- Whether the type `e`, behind binders of the types `Γ`, is a proposition by its head's declared type. `type`: a constant's, at some levels. -/
def Table.isAProp (t : Table) (type : Nat → Nat → Option Nat) (is0 : Nat → Bool) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, Γ, e => match t.view e with
    | .data _ b => t.isAProp type is0 n Γ b
    | .pi a b => t.isAProp type is0 n (a :: Γ) b
    | _ => match t.view (t.spine (e + 1) e []).1 with
      | .const c ls => match type c ls with
        | some v => t.givesAProp is0 v (t.spine (e + 1) e []).2.length
        | none => false
      | .bvar i => match Γ[i]? with
        | some v => t.givesAProp is0 v (t.spine (e + 1) e []).2.length
        | none => false
      | _ => false

/-- For each argument that whatever is of the type `e` takes: whether it's a proof. -/
def Table.takesProofs (t : Table) (type : Nat → Nat → Option Nat) (is0 : Nat → Bool) : Nat → List Nat → Nat → List Bool
  | 0, _, _ => []
  | n + 1, Γ, e => match t.view e with
    | .data _ b => t.takesProofs type is0 n Γ b
    | .pi a b => t.isAProp type is0 (a + 1) Γ a :: t.takesProofs type is0 n (a :: Γ) b
    | _ => []

variable {t : Table} {E : World O} {type : Nat → Nat → Option Nat} {is0 : Nat → Bool}

theorem givesAProp_ok (hz : ∀ {l}, is0 l = true → E.isZero l = true) {e args : Nat} (h : t.givesAProp is0 e args = true) : ∃ l, Binders args (t.tm e) (.sort l) ∧ E.isZero l = true := by
  unfold Table.givesAProp at h
  split at h
  · rename_i b hb
    split at h
    · rename_i l hv
      have := bindersOf_ok hb
      rw [view_tm hv] at this
      exact ⟨l, this, hz h⟩
    · cases h
  · cases h

theorem isAProp_ok (ht : ∀ {c ls v}, type c ls = some v → E.type c ls = some (t.tm v)) (hz : ∀ {l}, is0 l = true → E.isZero l = true) : ∀ {n : Nat} {Γ : List Nat} {e : Nat},
    t.isAProp type is0 n Γ e = true → IsAProp E (Γ.map t.tm) (t.tm e) := by
  intro n
  induction n with
  | zero => intro Γ e h; cases h
  | succ n ih =>
    intro Γ e h
    simp only [Table.isAProp] at h
    split at h
    · rename_i hv; rw [view_tm hv]; exact .data (ih h)
    · rename_i hv; rw [view_tm hv]; exact .pi (ih (Γ := _ :: Γ) h)
    · have sp := t.spine_eq (e + 1) e []
      simp only [List.map_nil] at sp
      have sp : (t.tm (t.spine (e + 1) e []).1).apps ((t.spine (e + 1) e []).2.map t.tm) = t.tm e := sp
      split at h
      · rename_i c ls hv
        split at h
        · rename_i v hc
          obtain ⟨l, bi, hl⟩ := givesAProp_ok hz h
          rw [← sp, view_tm hv]
          exact .const (ht hc) (by simpa using bi) hl
        · cases h
      · rename_i i hv
        split at h
        · rename_i v hc
          obtain ⟨l, bi, hl⟩ := givesAProp_ok hz h
          rw [← sp, view_tm hv]
          exact .var (by rw [List.getElem?_map, hc]; rfl) (by simpa using bi) hl
        · cases h
      · cases h

theorem takesProofs_ok (ht : ∀ {c ls v}, type c ls = some v → E.type c ls = some (t.tm v)) (hz : ∀ {l}, is0 l = true → E.isZero l = true) : ∀ {n : Nat} {Γ : List Nat} {e j : Nat},
    (t.takesProofs type is0 n Γ e)[j]? = some true → TakesAProof E (Γ.map t.tm) (t.tm e) j := by
  intro n
  induction n with
  | zero => intro Γ e j h; simp [Table.takesProofs] at h
  | succ n ih =>
    intro Γ e j h
    simp only [Table.takesProofs] at h
    split at h
    · rename_i hv; rw [view_tm hv]; exact .data (ih h)
    · rename_i hv
      rw [view_tm hv]
      cases j with
      | zero => exact .here (isAProp_ok ht hz (by simpa using h))
      | succ j => exact .later (ih (Γ := _ :: Γ) (by simpa using h))
    · simp at h

end Rules
