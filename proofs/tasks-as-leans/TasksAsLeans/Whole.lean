import TasksAsLeans.Over

/-!
# The end of a task whose thread is over with it, whole

`S` is slean's state with the line worked off, before the end. Official Lean gets from there to `S` with the value stored, the entry worked off, and those
told that have their value.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V}

theorem works1_tellBy {g : LTh L → Bool} (hg : ForNew g) (A : Tid → Prop) (q : ∀ p, ∀ t ∈ S.queue p, A t)
    (th : ∀ t, A t → S.threads (t + 1) = none ∧ t < S.nextTask) (e : Entry) (a : ∀ t ∈ e.free, A t) :
    (S.tellBy g).works1 e = (S.works1 e).tellBy g :=
  (works1_tr (tellBy_hidden hg A) id_plain (tellBy_sees g A q th) e a).1

theorem hasIt_keeps {D W : LSt M L V} (k : Keeps D W) : hasIt W = hasIt D := by
  have : W.has = D.has := by funext t; rw [has_iff, has_iff, k.val]
  funext h; unfold hasIt; rw [this]

/-- What's asked of the state for telling: who has been told waits for one that has its value, and who waits is at a `wait`. -/
structure Waits (P : Prog M L V) (W : LSt M L V) : Prop where
  shape : W.Shape P
  told : ∀ i h, W.threads i = some h → h.told = true → h.waits.any (·.any W.has) = true
  wait : ∀ i h, W.threads i = some h → AtWait P h
  over : ∀ i, W.nextTask + 1 ≤ i → W.threads i = none

attribute [local irreducible] works1 in
/-- **From the stored value on, with no `sync` task set free:** official Lean gets to where slean is once the entry is worked off. -/
theorem after_store {D : LSt M L V} {i : Thr} {below : List (Frame L)} {w se : Bool}
    {ls : List (List Tid)} {l : List Tid} (o lk : Option Holder) (hl : Mine (D.raw P 0 o) i w lk) (g : D.Ready P i below w se) (hf : ∀ q fs, below ≠ .hands q :: fs) (f : D.Handed i (l ++ ls.flatten))
    (noThread : ∀ p, ∀ t ∈ D.queue p, D.threads (t + 1) = none ∧ t < D.nextTask) (wt : Waits P (D.works1 { free := l ++ ls.flatten, settle := se })) :
    By P (.thread i) (handing (D.raw P 0 o) i l (ls.map .hands ++ below) w lk) (((D.tellBy (hasIt D)).works1 { free := l ++ ls.flatten, settle := se }).raw P) := by
  refine (hold_followed (P := P) g hf ls l o lk hl f).trans ?_
  have k := works1_keeps D { free := l ++ ls.flatten, settle := se }
  have a := again_mark (P := P) wt.told wt.wait _ wt.over
  rw [hasIt_keeps k] at a
  rw [works1_tellBy (hasIt_new D) (fun t => D.threads (t + 1) = none ∧ t < D.nextTask) noThread (fun _ h => h) _
    (fun t ht => by obtain ⟨_, a2, x, _, _, a5⟩ := f.free.2 t ht; exact ⟨a5, a2⟩), ← a]
  -- nothing can start after the hold, so nobody comes
  have ⟨q', _⟩ := hands_queue (D.none_ se) (l ++ ls.flatten) D g.queue f.free f.notQueued
  have st : (D.works1 { free := l ++ ls.flatten, settle := se }).Settled := by rw [works1_is]; exact starts_leaves _ (Nat.le_refl _) q'
  have ln : (D.works1 { free := l ++ ls.flatten, settle := se }).line = [] := (works1_line ..).trans g.line
  have stm : (D.works1 { free := l ++ ls.flatten, settle := se }).mark.Settled := by
    rcases st with h | h | h
    · left; unfold idle at *; rw [mark_same.1, mark_same.2.1]; exact h
    · right; left; rw [mark_room]; exact h
    · right; right; refine ⟨?_, h.2⟩; rw [mark_first, h.1]; rfl
  refine agains_followed _ rfl (stm.quiet wt.shape.mark (by show _ ++ [] = []; rw [ln]; rfl)) (fun j hj => Nat.le_of_not_lt fun q => ?_) _
  have o := wt.over j q
  have hj : ((((D.works1 { free := l ++ ls.flatten, settle := se }).threads j).map _).bind _).isSome = true := hj
  rw [o] at hj; cases hj

end Tasks.LSt

#print axioms Tasks.LSt.after_store
