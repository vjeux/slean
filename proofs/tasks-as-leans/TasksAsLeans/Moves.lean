import TasksAsLeans.Good

/-! # The invariant through a hold: what's taken out of the queue or the line, and where it goes -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

theorem GoodAt.first {s' : LSt M L V} {t : Tid} (g : s.GoodAt P [] loc) (h : s.first = some (t, s')) : s'.GoodAt P [t] (upd loc t (some .limbo)) := by
  obtain ⟨p, ts, hp, e, rfl⟩ := first_is h
  have ht : loc t = some (.queue p) := (g.mem (.queue p) t).mp (by simp [at_, e])
  have nd := g.nodup (.queue p)
  simp only [at_, e, List.nodup_cons] at nd
  obtain ⟨x, hx, hv, hpr, hk, hc⟩ := g.task t _ ht
  constructor
  · intro pl u
    have m := g.mem pl u
    have l0 := g.mem .limbo u
    simp only [at_, List.not_mem_nil, false_iff] at l0
    by_cases hu : u = t
    · subst hu
      have e1 : upd loc u (some .limbo) u = some Place.limbo := by simp [upd]
      rw [e1]
      cases pl with
      | limbo => simp [at_]
      | queue p' =>
        simp only [at_, upd]
        split
        · simp [nd.1]
        · simp only [at_] at m; rw [m, ht]; simp only [Option.some.injEq, Place.queue.injEq]; grind
      | line | dep _ | left _ | runs _ =>
        simp only [at_] at m ⊢
        refine ⟨fun h => ?_, fun h => by simp at h⟩
        have := m.mp h
        rw [ht] at this; simp at this
    · have e1 : upd loc t (some .limbo) u = loc u := by simp [upd, hu]
      rw [e1, ← m]
      cases pl with
      | limbo => simp [at_, hu]
      | queue p' =>
        simp only [at_, upd]
        split
        · next e' => subst e'; simp [e, hu]
        · rfl
      | line | dep _ | left _ | runs _ => rfl
  · intro pl
    have m := g.nodup pl
    cases pl with
    | limbo => simp [at_]
    | queue p' =>
      simp only [at_, upd] at m ⊢
      split
      · exact nd.2
      · exact m
    | line | dep _ | left _ | runs _ => exact m
  · intro u pl hu
    simp only [upd] at hu
    split at hu
    · next e' => subst e'; cases hu; exact ⟨x, hx, hv, hpr, hc⟩
    · exact g.task u pl hu
  · intro u pl hu hn
    simp only [upd] at hu
    split at hu
    · next e' => subst e'; exact g.own u _ ht (by simp)
    · exact g.own u pl hu hn
  · exact g.over
  · exact g.promise
  · exact g.dead
  · intro u y hy hu
    simp only [upd] at hu
    split at hu
    · cases hu
    · exact g.nowhere u y hy hu
  · exact g.there
  · exact g.threads
  · exact g.thread
  · exact g.made

theorem nodup_middle {t : Tid} {l q : List Tid} : (l ++ t :: q).Nodup ↔ (t :: (l ++ q)).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨a, ⟨b, c⟩, d⟩
    exact ⟨fun h => h.elim (fun h => d t h t (.inl rfl) rfl) b, a, c, fun x hx y hy => d x hx y (.inr hy)⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨b, ⟨fun h => a (.inr h), c⟩, fun x hx y hy => ?_⟩
    rcases hy with rfl | hy
    · exact fun e => a (.inl (e ▸ hx))
    · exact d x hx y hy

/-- A task goes from one place to another. -/
theorem placed_move {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {t : Tid} {src to : Place}
    (ne : src ≠ to) (hf : ∃ l q, a src = l ++ t :: q ∧ a' src = l ++ q) (ht : ∃ l q, a to = l ++ q ∧ a' to = l ++ t :: q)
    (others : ∀ pl, pl ≠ src → pl ≠ to → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ upd loc t (some to) u = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  obtain ⟨l1, q1, e1, e2⟩ := hf
  obtain ⟨l2, q2, e3, e4⟩ := ht
  have lt : loc t = some src := (m src t).mp (by rw [e1]; simp)
  have n1 := n src
  rw [e1] at n1
  have nt : t ∉ l1 ++ q1 := by
    intro h
    have := (nodup_middle.mp n1)
    exact (List.nodup_cons.mp this).1 h
  have nt2 : t ∉ a to := fun h => by have := (m to t).mp h; rw [lt] at this; exact ne (Option.some.inj this)
  constructor
  · intro pl u
    by_cases hu : u = t
    · subst hu
      have e : upd loc u (some to) u = some to := by simp [upd]
      rw [e]
      by_cases h1 : pl = to
      · subst h1; simp [e4]
      · by_cases h2 : pl = src
        · subst h2; rw [e2]; exact ⟨fun h => absurd h nt, fun h => absurd (Option.some.inj h).symm h1⟩
        · rw [others pl h2 h1, m, lt]; simp only [Option.some.injEq]; exact ⟨fun h => absurd h.symm h2, fun h => absurd h.symm h1⟩
    · have e : upd loc t (some to) u = loc u := by simp [upd, hu]
      rw [e, ← m]
      by_cases h1 : pl = to
      · subst h1; rw [e4, e3]; simp [hu]
      · by_cases h2 : pl = src
        · subst h2; rw [e2, e1]; simp [hu]
        · rw [others pl h2 h1]
  · intro pl
    by_cases h1 : pl = to
    · subst h1
      have := n pl
      rw [e4]; rw [e3] at this nt2
      exact nodup_middle.mpr (List.nodup_cons.mpr ⟨nt2, this⟩)
    · by_cases h2 : pl = src
      · subst h2; rw [e2]; exact (List.nodup_cons.mp (nodup_middle.mp n1)).2
      · rw [others pl h2 h1]; exact n pl

/-- A task is in no place any more. -/
theorem placed_gone {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {t : Tid} {src : Place}
    (hf : ∃ l q, a src = l ++ t :: q ∧ a' src = l ++ q) (others : ∀ pl, pl ≠ src → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ upd loc t none u = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  obtain ⟨l1, q1, e1, e2⟩ := hf
  have lt : loc t = some src := (m src t).mp (by rw [e1]; simp)
  have n1 := n src
  rw [e1] at n1
  have nd := List.nodup_cons.mp (nodup_middle.mp n1)
  constructor
  · intro pl u
    by_cases hu : u = t
    · subst hu
      simp only [upd, ↓reduceIte, reduceCtorEq, iff_false]
      by_cases h2 : pl = src
      · subst h2; rw [e2]; exact nd.1
      · rw [others pl h2, m, lt]; simp only [Option.some.injEq]; exact fun h => h2 h.symm
    · have e : upd loc t none u = loc u := by simp [upd, hu]
      rw [e, ← m]
      by_cases h2 : pl = src
      · subst h2; rw [e2, e1]; simp [hu]
      · rw [others pl h2]
  · intro pl
    by_cases h2 : pl = src
    · subst h2; rw [e2]; exact nd.2
    · rw [others pl h2]; exact n pl

/-- `y` is what `x` is later on: the same kind, a value stays, and its code is there still, or it's dead. -/
def Later (x y : Task L V) : Prop := y.kind = x.kind ∧ (x.val.isSome = true → y.val.isSome = true) ∧
  ((y.dead = true ∧ y.code = none) ∨ (y.code = x.code ∧ (x.dead = true → y.dead = true)))

theorem Later.refl (x : Task L V) : Later x x := ⟨rfl, id, .inr ⟨rfl, id⟩⟩

/-- `T'` is `T` later on, but for `t`, which may have begun. -/
def TLater (T T' : Table L V) (t : Option Tid) : Prop := ∀ u x, T u = some x → ∃ y, T' u = some y ∧ y.kind = x.kind ∧
  (x.val.isSome = true → y.val.isSome = true) ∧ (some u ≠ t → Later x y)

theorem TLater.has {T T' : Table L V} {t : Option Tid} (h : TLater T T' t) {u : Tid} (e : T.has u = true) : T'.has u = true := by
  unfold Table.has at *
  cases hx : T u with
  | none => simp [hx] at e
  | some x => obtain ⟨y, hy, _, v, _⟩ := h u x hx; simp only [hx, Option.any_some] at e; simp [hy, v e]

theorem TLater.kind {T T' : Table L V} {t : Option Tid} (h : TLater T T' t) {u : Tid} (e : (T u).isSome = true) : (T' u).map (·.kind) = (T u).map (·.kind) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp e
  obtain ⟨y, hy, k, _⟩ := h u x hx
  simp [hx, hy, k]

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.first
#print axioms Tasks.LSt.placed_move
