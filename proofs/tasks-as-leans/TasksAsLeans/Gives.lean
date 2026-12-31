import TasksAsLeans.Looks

/-!
# One who has waited has his place back, and steps that work the line off first

`Inv.lockedDone`: a step on the state with nothing in the line, once that's worked off.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {lim : List Tid} {i : Thr} {h : LTh L}

theorem GoodAt.gives (g : s.GoodAt P lim loc) (hi : s.threads i = some h) (ht : h.told = true) : (s.gives i h).GoodAt P lim loc := by
  have th : ∀ j, j ≠ i → (s.gives i h).threads j = s.threads j := fun j n => by simp [LSt.gives, setThread, upd, n]
  have ti : (s.gives i h).threads i = some { h with lends := false } := by simp [LSt.gives, setThread, upd]
  have el : ∀ j (q : List (LFr L) → List Tid), ((s.gives i h).threads j).elim [] (fun h => q h.frames) = (s.threads j).elim [] fun h => q h.frames := fun j q => by
    by_cases n : j = i
    · subst n; rw [ti, hi]; rfl
    · rw [th j n]
  have at' : ∀ pl, (s.gives i h).at_ lim pl = s.at_ lim pl := fun pl => by
    cases pl with
    | left j => exact el j leftOver
    | runs j => exact el j running
    | _ => rfl
  refine ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, fun u pl hu hn => ?_, g.over, g.promise,
    g.dead, g.nowhere, g.there, fun j hj => ?_, fun j y hy => ?_, ?_⟩
  · have q := g.own u pl hu hn
    rw [th _ fun e => by rw [e, hi] at q; cases q]; exact q
  · have q := g.threads j hj
    rw [th _ fun e => by rw [e, hi] at q; cases q]; exact q
  · by_cases n : j = i
    · subst n
      rw [ti] at hy; cases hy
      have ok := g.thread j h hi
      refine ⟨ok.more, ok.stack, ok.calm, ok.begun, ok.worker, ?_, ok.plain⟩
      have w := ok.waits
      unfold WaitsOk at w ⊢
      show match h.waits with | none => _ | some ts => _
      cases hw : h.waits with
      | none => rw [hw] at w; exact ⟨rfl, w.2⟩
      | some ts =>
        rw [hw] at w
        obtain ⟨c, l, fs, hf, h1, h2⟩ := w
        refine ⟨c, l, fs, hf, h1, ?_⟩
        rcases h2 with ⟨t, k, a, e, _, _⟩ | h2
        · exact .inl ⟨t, k, a, e, fun e => (nomatch e), fun _ _ => ht⟩
        · exact .inr ⟨h2.1, rfl⟩
    · rw [th j n] at hy; exact g.thread j y hy
  · have : (s.gives i h).withTask = s.withTask := withTask_same (gives_any hi (fun h => h.worker) rfl) rfl rfl rfl
    rw [this]; exact g.made

/-- **One that has been told goes on,** by a step of official Lean's thread. -/
theorem GoodAt.gives_followed (g : S.GoodAt P [] loc) (e : S.line = []) (st : S.Settled) (hi : S.threads i = some h) (ht : h.told = true) (hl : h.lends = true) :
    Follows P (S.raw P) ((S.gives i h).raw P) :=
  LSt.gives_followed e st g.toShape hi (Nat.le_of_not_lt fun q => by rw [g.threads i q] at hi; cases hi) ht hl (g.toLends hi hl)

/-! ## His place comes back behind all that stands in the line -/

/-- He has his place back, and that stands in the line. -/
def comeBack (s : LSt M L V) (i : Thr) (h : LTh L) : LSt M L V := { s.gives i h with line := s.line ++ [{ free := [], settle := false, places := 1 }] }
theorem comeBack_tr (s : LSt M L V) (i : Thr) (h : LTh L) :
    s.comeBack i h = s.tr (fun _ x => x) (at1 i (some { h with lends := false })) id [{ free := [], settle := false, places := 1 }] 0 0 := rfl

/-- That's the step of one who takes his place back. -/
theorem ends_is {s1 : LSt M L V} (e : Line.ends s i = some s1) : ∃ h, s.threads i = some h ∧ h.told = true ∧ h.lends = true ∧ s1 = s.comeBack i h := by
  unfold Line.ends at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h, hi, e⟩ := e
  split at e
  · next q => simp only [Bool.and_eq_true] at q; cases e; exact ⟨h, hi, q.1, q.2, rfl⟩
  · cases e

/-- Who has given up his place is a worker. -/
theorem GoodAt.lends_worker (g : s.GoodAt P lim loc) {j : Thr} {h : LTh L} (hj : s.threads j = some h) (hl : h.lends = true) : h.worker = true := by
  have ok := g.thread j h hj
  have w := ok.waits
  unfold WaitsOk at w
  cases hw : h.waits with
  | none => rw [hw] at w; rw [w.1] at hl; cases hl
  | some ts =>
    rw [hw] at w
    obtain ⟨c, l, fs, hf, _, ⟨t, k, _, _, p, _⟩ | ⟨_, q⟩⟩ := w
    · have pc : Table.pool s.tasks c = true := (p hl).1
      have st := ok.stack
      rw [hf] at st
      cases c with
      | none => cases pc
      | some u =>
        obtain ⟨⟨q, _⟩ | ⟨_, q⟩, _⟩ := st
        · -- one of the queue's isn't `sync`
          unfold Table.pool at pc
          cases hx : s.tasks u with
          | none => rw [hx] at q; cases q
          | some x =>
            rw [hx] at q
            have q : (x.kind == .sync) = true := q
            have e : x.kind = .sync := by cases hk : x.kind <;> rw [hk] at q <;> first | rfl | cases q
            simp only [Option.bind_some, hx, Option.map_some, e] at pc; cases pc
        · rw [ok.worker, q]
          have : (u + 1 != 0) = true := by simp
          rw [this, Nat.add_sub_cancel, pc]; rfl
    · rw [q] at hl; cases hl

theorem comeBack_sees (g : s.GoodAt P [] loc) (hi : s.threads i = some h) (hl : h.lends = true) :
    s.Sees (fun _ x => x) (at1 i (some { h with lends := false })) id [{ free := [], settle := false, places := 1 }] 0 0 s.Has := by
  have cn := fun p => tr_counts (φ := fun _ x => x) (h := some ({ h with lends := false } : LTh L)) (ext := [{ free := [], settle := false, places := 1 }]) (δ := 0) (β := 0) (m := id) g hi p
  have hw := g.lends_worker hi hl
  refine ⟨fun p t ht => .inl ⟨p, ht⟩, fun _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_, fun t a => ?_, fun t a => (g.has_thread a).2⟩
  · have := cn (·.lends)
    rw [hi] at this; simp only [Option.any_some, hl] at this
    simpa using this
  · have := cn (·.worker)
    rw [hi] at this; simp only [Option.any_some] at this
    unfold withTask coming
    show _ + (s.back + 0) + ((s.line ++ _).filter _).length = _
    rw [List.filter_append, List.length_append]; simp; omega
  · have := cn (fun h => h.worker && !h.lends)
    have e1 : ((some ({ h with lends := false } : LTh L)).any fun h => h.worker && !h.lends) = true := by simp [hw]
    have e2 : ((s.threads i).any fun h => h.worker && !h.lends) = false := by rw [hi]; simp [hl]
    rw [e1, e2, Bool.toNat_true, Bool.toNat_false] at this
    unfold busy coming
    rw [leaving_tr]
    show _ + (s.back + 0) + ((s.line ++ _).filter _).length + _ = _
    rw [List.filter_append, List.length_append]
    simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have n : t + 1 ≠ i := fun e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
    simp [at1, n]

theorem comeBack_hidden (g : s.GoodAt P [] loc) (hi : s.threads i = some h) : Hidden (L := L) (V := V) (fun _ x => x) (at1 i (some { h with lends := false })) s.Has := by
  have n : ∀ t, s.Has t → t + 1 ≠ i := fun t a e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
  exact ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => by simp [at1, n t a], fun t a => by simp [at1, n t a]⟩

/-- **To work the line off, with that at its end, gives back what he has.** -/
theorem comeBack_locked (g : s.GoodAt P [] loc) (st : s.locked.Settled) (hi : s.threads i = some h) (hl : h.lends = true) : (s.comeBack i h).locked = s.locked.gives i h := by
  rw [comeBack_tr, locked_tr (A := s.Has) (comeBack_hidden g hi) id_plain (comeBack_sees g hi hl) fun e he t ht => .inr ⟨e, he, ht⟩]
  simp only [locked.go]
  have q : ({ s.locked.tr (fun _ x => x) (at1 i (some { h with lends := false })) id [{ free := [], settle := false, places := 1 }] 0 0 with line := [] } : LSt M L V) = s.locked.gives i h := by
    show ({ s.locked.gives i h with line := [] } : LSt M L V) = _
    have l := locked_line s
    generalize s.locked = S at l
    cases S; simp only at l; subst l; rfl
  rw [q, works1_any]
  exact starts_settled _ (gives_settled st (locked_thread g hi))

/-- What's in the state once nothing is in the line. -/
theorem abs_empty (e : S.line = []) : S.abs P = S.raw P := by
  rw [abs_raw]; unfold locked; rw [e]; rfl

/-- **A step on the state with the line worked off:** `S1` is what it makes of that. -/
theorem Inv.lockedDone (g : s.Inv P) {S1 : LSt M L V} (hi : (s.threads i).isSome = true) (step : Official.moves P (s.locked.raw P) (.thread i) = some (S1.raw P)) {loc1 : Tid → Option Place}
    (good : S1.GoodAt P [] loc1) (line : S1.line = []) (st : S1.Settled)
    (th : ∀ j, j ≠ i → (s.locked.threads j).isSome = true → (S1.threads j).isSome = true) : Done P i s S1 := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  refine ⟨?_, ⟨⟨loc1, good⟩, fun _ => st⟩, fun j n => .inr fun e => th j n e⟩
  rw [abs_raw P s, abs_empty (S := S1) line]
  exact .one step (.inr ((g.locked).quiet g'.toShape (locked_line s))) (g'.calm i (by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi; rw [locked_thread gg hy]; rfl))

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.gives
#print axioms Tasks.LSt.GoodAt.gives_followed
#print axioms Tasks.LSt.comeBack_locked
#print axioms Tasks.LSt.Inv.lockedDone
