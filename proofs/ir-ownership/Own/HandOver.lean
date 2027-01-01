import Own.Order
import Own.Meet

/-! # An object's fields that change hands with its release

Where a function has read fields of an object, counts them and then releases the object, the counts are only there for the case that somebody else holds
the object, too. If nobody does, the release takes each of them back at once. So compiled code asks first (spec 015 FR130): of an object that only the function
holds, the fields that were counted go over to the function, the others are released, and the cell is free. That comes to the same (`handed_right`). -/

namespace Own

/-- `n` more references to what `v` is, if it's an object. -/
def times (v : V) (n : Nat) : Nat → Nat := fun b => if v = .ptr b then n else 0

/-- A count that goes with an object's release: which of its fields it is of, the variable that holds what the field does, and how many references it takes. -/
structure Taking where
  field : Nat
  f : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- The references that they take together. -/
def givenTo (e : Env) : List Taking → Nat → Nat
  | [] => fun _ => 0
  | c :: l => fun b => times (e c.f) c.n b + givenTo e l b

/-- One reference less of each field, by its first count: that one is the object's own. `seen`: the fields that had theirs. -/
def oneLess (seen : List Nat) : List Taking → List Taking
  | [] => []
  | c :: l => { c with n := if seen.contains c.field then c.n else c.n - 1 } :: oneLess (c.field :: seen) l

/-- Of the fields `vs`, the first of which is field `i`, those that aren't among `seen`. -/
def fieldsBut (seen : List Nat) : Nat → List V → List V
  | _, [] => []
  | i, v :: vs => if seen.contains i then fieldsBut seen (i + 1) vs else v :: fieldsBut seen (i + 1) vs

theorem raise_raise {d d' : Nat → Nat} {H : Heap} : raise d (raise d' H) = raise (fun b => d' b + d b) H := by
  funext b
  cases h : H b with
  | none => simp [raise, h]
  | some c =>
    simp only [raise, h, Option.map_some, Option.some.injEq, Cell.mk.injEq, and_true]
    by_cases h0 : c.count = 0
    · simp [h0]
    · simp only [h0, ite_false]; rw [ite_eq_right (by omega)]; omega

theorem Bounded.raise {H : Heap} (h : Bounded H) (d) : Bounded (raise d H) := by
  obtain ⟨top, h⟩ := h; exact ⟨top, fun a ha => raise_none.2 (h a ha)⟩

theorem Bounded.del {H : Heap} (h : Bounded H) (a) : Bounded (H.set a none) := by
  obtain ⟨top, h⟩ := h
  refine ⟨top, fun b hb => ?_⟩
  by_cases e : b = a
  · subst e; simp
  · rw [Heap.set_ne _ _ e]; exact h b hb

theorem Bounded.perm_iff {H : Heap} (hb : Bounded H) {vs ws : List V} (p : vs.Perm ws) {r} : Drop H vs r ↔ Drop H ws r := by
  obtain ⟨top, hb⟩ := hb
  exact ⟨drop_perm top H hb vs ws p r, drop_perm top H hb ws vs p.symm r⟩

/-- A reference taken and one released: that's none taken. -/
theorem taken_back {H : Heap} {v : V} {n : Nat} {d : Nat → Nat} (h : ∀ b, v = .ptr b → ∃ c, H b = some c) (vs : List V) (r) :
    Drop (raise (fun b => times v (n + 1) b + d b) H) (v :: vs) r ↔ Drop (raise (fun b => times v n b + d b) H) vs r := by
  rw [drop_first]
  cases v with
  | imm m =>
    have e : ∀ k, (fun b => times (.imm m) k b + d b) = d := fun k => by funext b; simp [times]
    rw [e, e]; exact Iff.rfl
  | ptr a =>
    obtain ⟨c, hc⟩ := h a rfl
    by_cases h0 : c.count = 0
    · have e : raise (fun b => times (.ptr a) (n + 1) b + d b) H = raise (fun b => times (.ptr a) n b + d b) H := raise_counted fun b x hx hx0 => by
        have : a ≠ b := fun e => by subst e; rw [hc] at hx; cases hx; exact hx0 h0
        simp [times, this]
      rw [e]
      have h1 : letGo (raise (fun b => times (.ptr a) n b + d b) H) (.ptr a) = some (raise (fun b => times (.ptr a) n b + d b) H, []) := by
        simp only [letGo, raise_some hc, h0, ite_true]
      rw [h1]; exact Iff.rfl
    · obtain ⟨k, hk⟩ : ∃ k, c.count + (n + 1 + d a) = k + 2 := ⟨c.count + n + d a - 1, by omega⟩
      have h1 : letGo (raise (fun b => times (.ptr a) (n + 1) b + d b) H) (.ptr a) = some (raise (fun b => times (.ptr a) n b + d b) H, []) := by
        simp only [letGo, raise_some hc, h0, ite_false, times, ite_true, hk, Option.some.injEq, Prod.mk.injEq, and_true]
        funext b
        by_cases e : b = a
        · subst e
          rw [Heap.set_same, raise_some hc]
          simp only [ite_true, h0, ite_false, Option.some.injEq, Cell.mk.injEq, and_true]; omega
        · rw [Heap.set_ne _ _ e]
          have : a ≠ b := fun x => e x.symm
          simp [raise, this]
      rw [h1]; exact Iff.rfl

theorem fieldsBut_congr {seen seen' : List Nat} : ∀ {vs : List V} {i}, (∀ j, i ≤ j → seen.contains j = seen'.contains j) → fieldsBut seen i vs = fieldsBut seen' i vs
  | [], _, _ => rfl
  | v :: vs, i, h => by
    simp only [fieldsBut, h i (Nat.le_refl _), fieldsBut_congr (vs := vs) (i := i + 1) fun j hj => h j (by omega)]

/-- A field that's taken out from among the others. -/
theorem fieldsBut_perm {seen : List Nat} {v : V} : ∀ {vs : List V} {i k}, vs[k]? = some v → seen.contains (i + k) = false →
    (fieldsBut seen i vs).Perm (v :: fieldsBut ((i + k) :: seen) i vs)
  | [], _, _, h, _ => by simp at h
  | u :: vs, i, 0, h, hn => by
    simp at h; subst h
    simp only [Nat.add_zero] at hn ⊢
    simp only [fieldsBut, hn, List.contains_cons, beq_self_eq_true, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
    rw [fieldsBut_congr (seen := seen) (seen' := i :: seen) fun j hj => by
      have : (j == i) = false := by simp; omega
      rw [List.contains_cons, this, Bool.false_or]]
  | u :: vs, i, k + 1, h, hn => by
    simp at h
    have e : i + (k + 1) = i + 1 + k := by omega
    rw [e] at hn ⊢
    have ih := fieldsBut_perm (i := i + 1) h hn
    have hi : (i == i + 1 + k) = false := by simp; omega
    simp only [fieldsBut, List.contains_cons, hi, Bool.false_or]
    split
    · exact ih
    · exact (List.Perm.cons u ih).trans (.swap ..)

/-- Each of `l` is of a field of `vs` that its variable holds, too. -/
def AreFields (e : Env) (vs : List V) (l : List Taking) : Prop := ∀ c, c ∈ l → vs[c.field]? = some (e c.f) ∧ 0 < c.n

theorem hand_over {H : Heap} (hb : Bounded H) {e : Env} {vs : List V} (r) : ∀ {l : List Taking} (seen : List Nat) (d : Nat → Nat), AreFields e vs l →
    (∀ c b, c ∈ l → e c.f = .ptr b → ∃ x, H b = some x) →
    (Drop (raise (fun b => givenTo e l b + d b) H) (fieldsBut seen 0 vs) r ↔
      Drop (raise (fun b => givenTo e (oneLess seen l) b + d b) H) (fieldsBut (l.map (·.field) ++ seen) 0 vs) r)
  | [], _, _, _, _ => Iff.rfl
  | c :: l, seen, d, hf, ht => by
    have hf' : AreFields e vs l := fun c h => hf c (List.mem_cons_of_mem _ h)
    have ht' := fun c b h => ht c b (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := hf c (List.mem_cons_self ..)
    have move : ∀ n l', (fun b => givenTo e ({ c with n } :: l') b + d b) = fun b => givenTo e l' b + (times (e c.f) n b + d b) := fun n l' => by
      funext b; simp only [givenTo]; omega
    have same : ∀ s, fieldsBut ((c :: l).map (·.field) ++ s) 0 vs = fieldsBut (l.map (·.field) ++ (c.field :: s)) 0 vs := fun s =>
      fieldsBut_congr fun j _ => by simp only [List.map_cons, List.cons_append, List.contains_cons, List.contains_append]; cases (j == c.field) <;> simp
    rw [same]
    show Drop (raise (fun b => givenTo e ({ c with n := c.n } :: l) b + d b) H) _ r ↔ _
    simp only [oneLess]
    rw [move, move]
    by_cases hs : seen.contains c.field = true
    · rw [ite_eq_left hs, hand_over hb r seen _ hf' ht']
      have e1 : ∀ l : List Taking, oneLess (c.field :: seen) l = oneLess seen l := by
        suffices ∀ (l : List Taking) (s s' : List Nat), (∀ j, s.contains j = s'.contains j) → oneLess s l = oneLess s' l from fun l => this l _ _ fun j => by
          rw [List.contains_cons]
          by_cases ej : j = c.field
          · subst ej; rw [hs]; simp
          · have : (j == c.field) = false := by simp [ej]
            rw [this, Bool.false_or]
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons c l ih => intro s s' h; simp only [oneLess, h]; rw [ih (c.field :: s) (c.field :: s') fun j => by simp only [List.contains_cons, h]]
      rw [e1, fieldsBut_congr (seen := l.map (·.field) ++ seen) (seen' := l.map (·.field) ++ (c.field :: seen)) fun j _ => by
        simp only [List.contains_append, List.contains_cons]
        by_cases ej : j = c.field
        · subst ej; simp only [hs, Bool.or_true]
        · have : (j == c.field) = false := by simp [ej]
          rw [this, Bool.false_or]]
    · rw [ite_eq_right hs]
      obtain ⟨n, hn⟩ : ∃ n, c.n = n + 1 := ⟨c.n - 1, by omega⟩
      have h3 : seen.contains (0 + c.field) = false := by rw [Nat.zero_add]; simpa using hs
      have p := fieldsBut_perm (seen := seen) (i := 0) h1 h3
      rw [Nat.zero_add] at p
      rw [(hb.raise _).perm_iff p, hn, Nat.add_sub_cancel]
      have e1 : ∀ k, (fun b => givenTo e l b + (times (e c.f) k b + d b)) = fun b => times (e c.f) k b + (givenTo e l b + d b) := fun k => by funext b; omega
      rw [e1, taken_back (fun b hb => ht c b (List.mem_cons_self ..) hb), ← e1]
      exact hand_over hb r (c.field :: seen) _ hf' ht'

theorem fieldsBut_none : ∀ (i : Nat) (vs : List V), fieldsBut [] i vs = vs
  | _, [] => rfl
  | i, v :: vs => by simp [fieldsBut, fieldsBut_none (i + 1) vs]

theorem givenTo_none {e : Env} {b} : ∀ {l : List Taking}, (∀ c, c ∈ l → e c.f ≠ .ptr b) → givenTo e l b = 0
  | [], _ => rfl
  | c :: l, h => by
    simp only [givenTo, times, h c (List.mem_cons_self ..), ite_false, givenTo_none fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- **What the counts and the release come to where only the function holds the object.** The code takes the references `l` of its fields and releases it. Compiled code takes
one less of each field that it takes any of, releases the other fields, and frees the cell. Both do the same from every heap in which what's counted is there and
the object isn't its own field: they end alike, or neither does. (As in `Drop`, the cell is gone before what was in it is released: nobody looks into it any more.) -/
theorem handed_right {H : Heap} (hb : Bounded H) {a : Nat} {c : Cell} {e : Env} {l : List Taking} (ha : H a = some c) (h1 : c.count = 1) (hself : V.ptr a ∉ c.fields)
    (hf : AreFields e c.fields l) (ht : ∀ k b, k ∈ l → e k.f = .ptr b → ∃ x, H b = some x) (r) :
    Drop (raise (givenTo e l) H) [.ptr a] r ↔ Drop ((raise (givenTo e (oneLess [] l)) H).set a none) (fieldsBut (l.map (·.field)) 0 c.fields) r := by
  have hne : ∀ k, k ∈ l → e k.f ≠ .ptr a := fun k hk h => hself (by rw [← h]; exact List.mem_iff_getElem?.2 ⟨_, (hf k hk).1⟩)
  have h2 : letGo (raise (givenTo e l) H) (.ptr a) = some ((raise (givenTo e l) H).set a none, c.fields) := by
    simp [letGo, raise_some ha, h1, givenTo_none hne]
  rw [drop_first, h2]
  have := hand_over (hb.del a) (vs := c.fields) r [] (fun _ => 0) hf fun k b hk h => by
    obtain ⟨x, hx⟩ := ht k b hk h
    have : b ≠ a := fun e1 => hne k hk (by rw [h, e1])
    exact ⟨x, by rw [Heap.set_ne _ _ this]; exact hx⟩
  simp only [Nat.add_zero, raise_set_none, List.append_nil, fieldsBut_none] at this ⊢
  exact this

#print axioms handed_right

end Own
