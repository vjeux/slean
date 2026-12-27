import TasksAsLeans.Steps
import TasksAsLeans.Give

/-!
# No thread is taken for another one's

`GoodAt.calm`: whoever gets a thread by a step of official Lean's thread `i` has none before it, unless it's `i` itself.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V} {loc : Tid → Option Place} {k : Nat} {o : Option Holder}

theorem GoodAt.calm {lim : List Tid} (g : S.GoodAt P lim loc) (i : Thr) (hs : (S.threads i).isSome = true) : Calm P (S.raw P k o) (.thread i) := by
  have il : i ≤ S.nextTask := Nat.le_of_not_lt fun q => by rw [g.threads i q] at hs; cases hs
  refine ⟨il, ?_⟩
  intro h hh hw
  have hh : (S.threads i).bind (S.thread P) = some h := hh
  cases hi : S.threads i with
  | none => rw [hi] at hh; cases hh
  | some y =>
    rw [hi] at hh
    have ok := g.thread i y hi
    -- a new task's number is nobody's yet
    have new : S.tasks S.nextTask = none ∧ (S.threads (S.nextTask + 1)).bind (S.thread P) = none := by
      refine ⟨?_, by rw [g.threads _ (Nat.lt_succ_self _)]; rfl⟩
      cases hx : S.tasks S.nextTask with
      | none => rfl
      | some x => exact absurd ((g.there _).mp (by simp [hx])) (Nat.lt_irrefl _)
    have runs : ∀ c l gs, h.frames = .runs c l :: gs → match h.frames with
        | .hands (t :: _) :: _ | .adds t _ :: _ => t + 1 = i ∨ (S.raw P k o).threads (t + 1) = none
        | .runs _ l :: _ => match P.act l with
          | .spawn _ _ _ | .dep _ _ _ _ | .promise _ => (S.raw P k o).tasks (S.raw P k o).nextTask = none ∧ (S.raw P k o).threads ((S.raw P k o).nextTask + 1) = none
          | _ => True
        | _ => True := fun c l gs e => by
      rw [e]; dsimp only
      cases P.act l <;> first | trivial | exact new
    have own : ∀ t pl, loc t = some pl → pl ≠ .runs (t + 1) → t + 1 = i ∨ (S.raw P k o).threads (t + 1) = none := fun t pl hl n => .inr (by
      show (S.threads (t + 1)).bind _ = none
      rw [g.own t pl hl n]; rfl)
    -- what official Lean's thread shows on top
    have top : ∀ f fs, y.frames = f :: fs → ((∃ c l, f = .runs c l) ∧ ∃ c l gs, h.frames = .runs c l :: gs) ∨ (∃ F, f.abs = some F ∧ h.frames = F :: fs.filterMap LFr.abs) ∨ f.abs = none := fun f fs hf => by
      cases f with
      | runs c l =>
        left; refine ⟨⟨c, l, rfl⟩, ?_⟩
        have e : y.frames.filterMap LFr.abs = .runs c l :: fs.filterMap LFr.abs := by rw [hf]; rfl
        simp only [Option.bind_some, LSt.thread, e, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hh
        cases hw1 : y.waits with
        | none => rw [hw1] at hh; cases hh; exact ⟨c, l, _, rfl⟩
        | some ts =>
          rw [hw1] at hh
          dsimp only at hh
          split at hh
          · cases hh; exact ⟨c, l, _, rfl⟩
          · split at hh
            · split at hh <;> (cases hh; exact ⟨_, _, _, rfl⟩)
            · cases hh; exact ⟨c, l, _, rfl⟩
      | hands q => right; left; exact ⟨.hands q, rfl, by simp only [Option.bind_some, LSt.thread, hf, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hh; cases hw1 : y.waits <;> (rw [hw1] at hh; cases hh; rfl)⟩
      | looked t t1 l => right; left; exact ⟨.looked t t1 l, rfl, by simp only [Option.bind_some, LSt.thread, hf, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hh; cases hw1 : y.waits <;> (rw [hw1] at hh; cases hh; rfl)⟩
      | adds t t1 => right; left; exact ⟨.adds t t1, rfl, by simp only [Option.bind_some, LSt.thread, hf, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hh; cases hw1 : y.waits <;> (rw [hw1] at hh; cases hh; rfl)⟩
      | starts t => right; left; exact ⟨.starts t, rfl, by simp only [Option.bind_some, LSt.thread, hf, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hh; cases hw1 : y.waits <;> (rw [hw1] at hh; cases hh; rfl)⟩
    cases hf : y.frames with
    | nil => exact absurd hf ok.more
    | cons f fs =>
      have st := ok.stack; rw [hf] at st
      rcases top f fs hf with ⟨_, c, l, gs, e⟩ | ⟨F, a, e⟩ | a
      · exact runs c l gs e
      · rw [e]
        cases f with
        | runs c l => cases a; have := runs c l _ e; rw [e] at this; exact this
        | hands q => cases a; cases q with
          | nil => trivial
          | cons t rest => exact own t _ ((g.mem (.left i) t).mp (by simp [at_, hi, hf, leftOver])) (by simp)
        | looked t t1 l => cases a; trivial
        | starts t => cases a; trivial
        | adds t t1 =>
          cases a
          have lt : loc t = some (.runs i) := g.runs_there hi (by rw [hf]; exact List.mem_cons_self ..)
          by_cases e : t + 1 = i
          · exact .inl e
          · exact own t _ lt fun q => e (by cases q; rfl)
      · cases f with
        | _ => cases a

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.calm
