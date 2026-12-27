import TasksAsLeans.Looks

/-!
# Those who have waited have their places back, and steps that work the line off first

`Inv.lockedDone`: a step that's done with the manager's lock, once the line is worked off, on the state with nothing in the line; and then the lock is given back.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {lim : List Tid} {i : Thr}

theorem gives_is (g : s.GoodAt P lim loc) : s.gives = s.givesTo (s.nextTask + 1) := by
  simp only [LSt.gives, givesTo]
  congr 1; funext j
  split
  · rfl
  · next n => rw [g.threads j (Nat.lt_of_succ_le (Nat.le_of_not_lt n))]; rfl

theorem GoodAt.gives (g : s.GoodAt P lim loc) : s.gives.GoodAt P lim loc := by
  have th : ∀ j, s.gives.threads j = (s.threads j).map fun h => if h.told then { h with lends := false } else h := fun j => rfl
  have fr : ∀ (h : LTh L), (if h.told then ({ h with lends := false } : LTh L) else h).frames = h.frames := fun h => by split <;> rfl
  have el : ∀ j (q : List (LFr L) → List Tid), (s.gives.threads j).elim [] (fun h => q h.frames) = (s.threads j).elim [] fun h => q h.frames := fun j q => by
    rw [th]; cases s.threads j with
    | none => rfl
    | some h => simp only [Option.map_some, Option.elim_some, fr]
  have at' : ∀ pl, s.gives.at_ lim pl = s.at_ lim pl := fun pl => by
    cases pl with
    | left j => exact el j leftOver
    | runs j => exact el j running
    | _ => rfl
  refine ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, fun u pl hu hn => by rw [th, g.own u pl hu hn]; rfl, g.over, g.promise,
    g.dead, g.nowhere, g.there, fun j hj => by rw [th, g.threads j hj]; rfl, fun j h hh => ?_, ?_⟩
  · rw [th] at hh
    cases hj : s.threads j with
    | none => rw [hj] at hh; cases hh
    | some y =>
      rw [hj] at hh; simp only [Option.map_some, Option.some.injEq] at hh; subst hh
      have ok := g.thread j y hj
      split
      · next ht =>
        refine ⟨ok.more, ok.stack, ok.calm, ok.begun, ok.worker, ?_, ok.plain⟩
        have w := ok.waits
        unfold WaitsOk at w ⊢
        show match y.waits with | none => _ | some ts => _
        cases hw : y.waits with
        | none => rw [hw] at w; exact ⟨rfl, w.2⟩
        | some ts =>
          rw [hw] at w
          obtain ⟨c, l, fs, hf, h1, h2⟩ := w
          refine ⟨c, l, fs, hf, h1, ?_⟩
          rcases h2 with ⟨t, k, a, e, _, _⟩ | h2
          · exact .inl ⟨t, k, a, e, fun e => (nomatch e), fun _ _ => ht⟩
          · exact .inr ⟨h2.1, rfl⟩
      · exact ok
  · have : s.gives.withTask = s.withTask := withTask_same (fun j => by rw [th]; cases s.threads j with
      | none => rfl
      | some h => simp only [Option.map_some, Option.any_some]; split <;> rfl) rfl rfl rfl
    rw [this]; exact g.made

/-- **A hold ends:** official Lean's threads that have been told go on, each by a step of its own. -/
theorem gives_followed (g : S.GoodAt P [] loc) (e : S.line = []) (st : S.Settled) : Follows P (S.raw P) (S.gives.raw P) := by
  rw [gives_is g]
  exact givesTo_followed e st (fun j h hj hl => g.toLends hj hl) g.toShape (fun j hj => Nat.le_of_not_lt fun q => by rw [g.threads j q] at hj; cases hj) _

/-! ## Their places come back behind all that stands in the line -/

def givesTh (_ : Thr) (h : Option (LTh L)) : Option (LTh L) := h.map fun h => if h.told then { h with lends := false } else h
/-- They have their places back, and that stands in the line. -/
def comeBack (s : LSt M L V) : LSt M L V := { s.gives with line := s.line ++ [{ free := [], settle := false, places := s.due }] }
theorem comeBack_tr (s : LSt M L V) : s.comeBack = s.tr (fun _ x => x) givesTh id [{ free := [], settle := false, places := s.due }] 0 0 := rfl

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

/-- Where one count is made of two, thread by thread. -/
theorem count_two {f g d : Nat → Bool} (h : ∀ j, (f j).toNat = (g j).toNat + (d j).toNat) : ∀ l : List Nat, (l.filter f).length = (l.filter g).length + (l.filter d).length
  | [] => rfl
  | j :: l => by
    have ih := count_two h l
    have a := h j
    simp only [List.filter_cons]
    cases hf : f j <;> cases hg : g j <;> cases hd : d j <;> rw [hf, hg, hd] at a <;> simp at a <;> simp [ih] <;> omega

theorem comeBack_sees (g : s.GoodAt P [] loc) : s.Sees (fun _ x => x) givesTh id [{ free := [], settle := false, places := s.due }] 0 0 s.Has where
  queue p t ht := .inl ⟨p, ht⟩
  from_ _ _ _ _ _ _ _ := rfl
  lent := by
    refine (count_two (fun j => ?_) (List.range (s.nextTask + 1))).symm
    show ((s.threads j).any (·.lends)).toNat = ((givesTh j (s.threads j)).any (·.lends)).toNat + ((s.threads j).any fun h => h.told && h.lends).toNat
    cases s.threads j with
    | none => rfl
    | some h => cases h1 : h.told <;> cases h2 : h.lends <;> simp [givesTh, h1, h2]
  withTask := by
    have : (s.tr (fun _ x => x) givesTh id [{ free := [], settle := false, places := s.due }] 0 0).count (·.worker) = s.count (·.worker) := by
      unfold LSt.count
      show ((List.range (s.nextTask + 1)).filter fun j => (givesTh j (s.threads j)).any (·.worker)).length = _
      congr 2; funext j
      cases s.threads j with
      | none => rfl
      | some h => cases h1 : h.told <;> simp [givesTh, h1]
    unfold LSt.withTask LSt.coming
    rw [this]; simp [tr, List.filter_append]
  busy := by
    have : (s.tr (fun _ x => x) givesTh id [{ free := [], settle := false, places := s.due }] 0 0).count (fun h => h.worker && !h.lends) = s.count (fun h => h.worker && !h.lends) + s.due := by
      refine count_two (fun j => ?_) (List.range (s.nextTask + 1))
      show ((givesTh j (s.threads j)).any fun h => h.worker && !h.lends).toNat = ((s.threads j).any fun h => h.worker && !h.lends).toNat + ((s.threads j).any fun h => h.told && h.lends).toNat
      cases hj : s.threads j with
      | none => rfl
      | some h =>
        cases h2 : h.lends with
        | false => cases h1 : h.told <;> simp [givesTh, h1, h2]
        | true => have := g.lends_worker hj h2; cases h1 : h.told <;> simp [givesTh, h1, h2, this]
    unfold LSt.busy LSt.coming
    rw [this, leaving_tr]
    simp only [tr, List.filter_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp; omega
  thread t a := by rw [(g.has_thread a).1]; rfl
  less t a := (g.has_thread a).2

/-- **To work the line off, with them at its end, gives back what they have.** -/
theorem comeBack_locked (g : s.GoodAt P [] loc) (st : s.locked.Settled) : s.comeBack.locked = s.locked.gives := by
  rw [comeBack_tr, locked_tr (A := s.Has) ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => rfl, fun t a => rfl⟩ id_plain (comeBack_sees g) fun e he t ht => .inr ⟨e, he, ht⟩]
  obtain ⟨loc', g'⟩ := g.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  simp only [locked.go]
  have q : ({ s.locked.tr (fun _ x => x) givesTh id [{ free := [], settle := false, places := s.due }] 0 0 with line := [] } : LSt M L V) = s.locked.gives := by
    show ({ s.locked.gives with line := [] } : LSt M L V) = _
    have l := locked_line s
    generalize s.locked = S at l
    cases S; simp only at l; subst l; rfl
  rw [q, works1_any]
  have st' : s.locked.gives.Settled := by rw [gives_is g']; exact givesTo_settled st _
  exact starts_settled _ st'

/-- What's in the state once nothing is in the line. -/
theorem abs_empty (e : S.line = []) : S.abs P = S.raw P := by
  rw [abs_raw]; unfold locked; rw [e]; rfl

/-- **A step with the lock:** `S1` is what it makes of the state with the line worked off. -/
theorem Inv.lockedDone (g : s.Inv P) {S1 : LSt M L V} (hi : (s.threads i).isSome = true) (step : Official.moves P (s.locked.raw P) (.thread i) = some (S1.raw P)) {loc1 : Tid → Option Place}
    (good : S1.GoodAt P [] loc1) (line : S1.line = []) (st : S1.Settled)
    (th : ∀ j, j ≠ i → (s.locked.threads j).isSome = true → (S1.threads j).isSome = true) : Done P i s S1.gives := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have st' : S1.gives.Settled := by rw [gives_is good]; exact givesTo_settled st _
  refine ⟨?_, ⟨⟨loc1, good.gives⟩, fun _ => st'⟩, fun j n => .inr fun e => ?_⟩
  rotate_left
  · show ((S1.threads j).map _).isSome = true
    rw [Option.isSome_map]; exact th j n e
  rw [abs_raw P s, abs_empty (S := S1.gives) line]
  exact By.trans (.one step (.inr ((g.locked).quiet g'.toShape (locked_line s))) (g'.calm i (by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi; rw [locked_thread gg hy]; rfl))) (gives_followed good line st)

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.gives
#print axioms Tasks.LSt.gives_followed
#print axioms Tasks.LSt.Inv.lockedDone
