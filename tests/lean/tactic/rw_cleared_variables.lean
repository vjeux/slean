/-!
spec 027 FR51: a hypothesis whose type still names a variable `clear` took away is read whole, whatever ran
before it (GitHub #36). The type of `ih` is `?motive k`, and the value of `?motive` names `ha`: the instance
of `x.1 ≤ x.2` was a metavariable of a context that had it. After a tactic that adds an auxiliary theorem
(`omega`, `grind`, `decide +kernel`, `as_aux_lemma`), slean reads the hypotheses afresh; `rw` then took
`?motive` for one without a value, and `ih` for no equality.
-/

example (n : Nat) : True := by
  have ha : 0 ≤ n := Nat.zero_le n
  let p := ((List.range n).map fun i => (i, i)).filter (fun x => decide (x.1 ≤ x.2))
  have : 0 * p.length = 0 := by
    clear ha
    induction n with
    | zero => rfl
    | succ k ih =>
      have _ : 1 + 1 = 2 := by as_aux_lemma => rfl
      let q := ((List.range k).map fun i => (i, i)).filter (fun x => decide (x.1 ≤ x.2))
      have : 0 * q.length = 0 := by rw [ih]
      have : 0 * q.length = 0 := by erw [ih]
      have : 0 * q.length = 0 := by conv => lhs; rw [ih]
      have : 0 * q.length = 0 := by
        have h : 0 * q.length = 0 := Nat.zero_mul _
        rw [ih] at h
        exact Nat.zero_mul _
      have _ : k + 1 > 0 := by omega
      have : 0 * q.length = 0 := by rw [ih]
      have _ : 1 + 1 = 2 := by decide +kernel
      have : 0 * q.length = 0 := by rw [ih]
      have _ : k + 1 > 0 := by grind
      have : 0 * q.length = 0 := by rw [ih]
      exact Nat.zero_mul _
  trivial

/-! The file of the issue's reporter. -/

def pairs (A B : List Nat) : List (Nat × Nat) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

def UniqueList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ UniqueList xs

axiom g1 : Nat → Nat
axiom g2 : Nat → Nat
axiom g3 : Nat → Nat
axiom h1 : ∀ n, g1 n = 2 * n - 1
axiom h2 : ∀ n, g2 n = 2 * n - 1
axiom h3 : ∀ m, g3 m = (((pairs (List.range m) (List.range m)).filter (fun p => decide (p.1 ≤ p.2))).map (fun p => p.1 + p.2)).length
axiom unique_range (n : Nat) : UniqueList (List.range n)
axiom unique_map {α β : Type} {L : List α} {f : α → β}
    (h : UniqueList L) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    UniqueList (L.map f)
axiom unique_append {α : Type} {A B : List α}
    (hA : UniqueList A) (hB : UniqueList B) (hdisj : ∀ x ∈ A, x ∉ B) :
    UniqueList (A ++ B)
axiom unique_len_eq {α : Type} {A B : List α}
    (hA : UniqueList A) (hB : UniqueList B) (hiff : ∀ x, x ∈ A ↔ x ∈ B) :
    A.length = B.length
axiom hnd_all (k : Nat) : UniqueList ((pairs (List.range k) (List.range k)).filter (fun p => decide (p.1 ≤ p.2)))
axiom hdisj_all (k : Nat) : ∀ p ∈ (pairs (List.range k) (List.range k)).filter (fun p => decide (p.1 ≤ p.2)),
  p ∉ (List.range (k + 1)).map (fun i => (i, k))
axiom hiff_all (k : Nat) : ∀ p,
  p ∈ (pairs (List.range (k + 1)) (List.range (k + 1))).filter (fun p => decide (p.1 ≤ p.2)) ↔
  p ∈ (pairs (List.range k) (List.range k)).filter (fun p => decide (p.1 ≤ p.2)) ++ (List.range (k + 1)).map (fun i => (i, k))

theorem synth_rw_let_ih (n : Nat) :
    g1 n = 2 * n - 1 ∧ g2 n = 2 * n - 1 ∧ 2 * g3 n = n * (n + 1) := by
  have ha : g1 n = 2 * n - 1 := h1 n
  have hb : g2 n = 2 * n - 1 := h2 n
  have hc : 2 * g3 n = n * (n + 1) := by
    let pairsLe := (pairs (List.range n) (List.range n)).filter (fun p => decide (p.1 ≤ p.2))
    have hlen : g3 n = (pairsLe.map (fun p => p.1 + p.2)).length := h3 n
    rw [hlen, List.length_map]
    clear ha hb hlen
    induction n with
    | zero => rfl
    | succ k ih =>
      let P1 := (pairs (List.range k) (List.range k)).filter (fun p => decide (p.1 ≤ p.2))
      let P2 := (List.range (k + 1)).map (fun i => (i, k))
      let Pfull := (pairs (List.range (k + 1)) (List.range (k + 1))).filter (fun p => decide (p.1 ≤ p.2))
      have hnd1 : UniqueList P1 := hnd_all k
      have hnd2 : UniqueList P2 := unique_map (unique_range (k + 1)) (fun _ _ _ _ h => (Prod.mk.inj h).1)
      have hndf : UniqueList Pfull := hnd_all (k + 1)
      have hdisj : ∀ p ∈ P1, p ∉ P2 := by
        intro p hp1 hp2
        have _ : k + 1 > 0 := by omega
        exact hdisj_all k p hp1 hp2
      have hiff_step : ∀ p, p ∈ Pfull ↔ p ∈ P1 ++ P2 := hiff_all k
      have heq_len := unique_len_eq hndf (unique_append hnd1 hnd2 hdisj) hiff_step
      rw [List.length_append, List.length_map, List.length_range] at heq_len
      change 2 * Pfull.length = (k + 1) * (k + 2)
      rw [heq_len, Nat.mul_add]
      change 2 * P1.length + 2 * (k + 1) = (k + 1) * (k + 2)
      rw [ih]
      rw [Nat.mul_comm k (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
  exact ⟨ha, hb, hc⟩
