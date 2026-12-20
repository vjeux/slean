
example :
  have v :=
    BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) ((BitVec.setWidth 64 (Int64.toBitVec 2)).toNat >>> 0)).toNat >>> 0) - 1;
  have v_1 := BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) (v.toNat >>> 0)).toNat >>> 0) - 1;
  v ≠ v_1
:= by
  cbv
  intro hyp
  trivial

set_option linter.unusedVariables false in
theorem zip_hint (l1 : List α) (l2 : List β) (f : α → β → γ) :
    List.zipWith f l1 l2 = (List.zip l1 l2).mapIdx
      (fun i ⟨a, b⟩ => binderNameHint a f <| binderNameHint b (f a) <| f a b)
  := by simp [List.zip_eq_zipWith, List.map_zipWith]

set_option backward.grind.normalizer false in
example {C : Type} (h : Fin 2 → C) : h (@OfNat.ofNat (Fin (1 + 1)) 0 Fin.instOfNat) = h 0 := by
  grind

theorem filter_singleton' {α : Type} {p : α → Bool} {a : α} :
    [a].filter p = bif p a then [a] else [] :=
  rfl

inductive Fin2' : Nat → Type where
  | fz {n} : Fin2' (n + 1)
  | fs {n} : Fin2' n → Fin2' (n + 1)

open Nat in
def Fin2'.insertPerm : ∀ {n}, Fin2' n → Fin2' n → Fin2' n
  | _, @Fin2'.fz _, @Fin2'.fz _ => .fz
  | _, @Fin2'.fz _, @Fin2'.fs _ j => .fs j
  | _, @Fin2'.fs (succ _) _, @Fin2'.fz _ => .fs .fz
  | _, @Fin2'.fs (succ _) i, @Fin2'.fs _ j =>
    match insertPerm i j with
    | .fz => .fz
    | .fs k => .fs (.fs k)

theorem sigma_let_match {ι α : Type} {β : ι → Type} (f : ∀ n, β n → α)
    (P : (∀ n, β n → α) → Prop) (h : P f) : True := by
  let γ := Σ n, β n
  let F : γ → α := fun ⟨n, x⟩ ↦ f n x
  have : P (fun n x => F ⟨n, x⟩) := h
  trivial

theorem cond_let_rec (P : Nat → Prop) (h : P 1) : True := by
  let g_min : Nat → Bool := fun n => Nat.rec true (fun _ _ => false) n
  have : P (cond (g_min 0) 1 0) := h
  trivial

#check @zip_hint
