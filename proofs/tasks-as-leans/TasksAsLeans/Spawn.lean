import TasksAsLeans.New

/-! # `Task.spawn`, and `Task.map` or `Task.bind` of a task that has a value -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-- slean's state after it: the new task stands in the line. -/
theorem new_done (g : s.Inv P) (h : s.At i c l fs w) {x : Task L V} {f : Option Tid} {cd : Option V → L} (hf : s.Fits x f cd) (hk : x.kind ≠ .sync) (l' : L)
    (lean : ∀ S : LSt M L V, S.At i c l fs w → S.nextTask = s.nextTask → Keeps s S → Official.moves P (S.raw P) (.thread i) =
      (Official.enqueue (newRaw (S.raw P) s.nextTask x) i (.runs c l' :: fs.filterMap LFr.abs) s.nextTask).bind fun a => some (Official.unlock a i)) :
    Done P i s (s.tr (put s.nextTask x) (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [{ free := [s.nextTask], settle := false }] 1 0) := by
  have st := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have line := locked_line s
  have hl : s.locked.At i c l fs w := locked_thread gg h
  have nx : s.locked.nextTask = s.nextTask := (go_shut s.line s).2.2
  have hf' : s.locked.Fits x f cd := ⟨hf.val, hf.dead, hf.promise, hf.deps, hf.canceled, hf.code, fun u e => hasIn (locked_keeps s) (hf.from_ u e)⟩
  have hid0 := put_hides gg h x l'
  have hid : s.Hides (put s.nextTask x) i (some { frames := .runs c l' :: fs, worker := w }) [{ free := [s.nextTask], settle := false }] 1 0 :=
    ⟨⟨_, h, by simp, by simp, by simp⟩, hid0.no, hid0.yes, hid0.plain, hid0.val, rfl⟩
  have gN := new_limbo gg h hf l'
  have ns : ∀ u ∈ [s.nextTask], (s.withNew x i c l' fs w).isSync u = false := fun u hu => by
    cases List.mem_singleton.mp hu
    have tx : (s.withNew x i c l' fs w).tasks s.nextTask = some x := by show put _ _ _ _ = _; simp [put]
    unfold isSync; rw [tx]; simp only [Option.any_some]
    cases hd : x.kind with
    | sync => exact absurd hd hk
    | _ => simp
  refine ⟨?_, ⟨?_, fun hl0 => ?_⟩, fun j n => .inl (hid.past gg n)⟩
  · rw [abs_raw, abs_raw, hid.locked gg]
    have fo := new_followed g' line st hl hf' hk l' (by rw [nx]; exact lean _ hl nx (locked_keeps s))
    simp only [locked.go]
    have e : ({ s.locked.tr (put s.nextTask x) (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [{ free := [s.nextTask], settle := false }] 1 0 with line := [] } : LSt M L V) =
        s.locked.withNew x i c l' fs w := by
      unfold withNew then_
      rw [nx]
      simp only [tr, line, List.append_nil]
    rw [e, ← nx]; exact fo
  · -- the invariant: it stands in the line
    have m := gN.made
    obtain ⟨l2, g2⟩ := gN.handsIn false ns (by simpa using m)
    refine ⟨l2, ?_⟩
    have e : ({ s.withNew x i c l' fs w with line := (s.withNew x i c l' fs w).line ++ endEntry [s.nextTask] false } : LSt M L V) =
        s.tr (put s.nextTask x) (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [{ free := [s.nextTask], settle := false }] 1 0 := by
      unfold withNew then_
      simp only [tr, List.append_nil, endEntry, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← e]; exact g2
  · have : s.line ++ [({ free := [s.nextTask], settle := false } : Entry)] = [] := hl0
    simp at this

/-- What slean's step makes of it, as that. -/
theorem new_is (h : s.At i c l fs w) (x : Task L V) (l' : L) :
    ({ ({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x with line := s.line ++ [{ free := [s.nextTask], settle := false }] } : LSt M L V).goes i (.runs c l' :: fs) =
      s.tr (put s.nextTask x) (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [{ free := [s.nextTask], settle := false }] 1 0 := by
  rw [← goes_at1 h]
  simp only [setTask, Nat.add_zero]
  congr 1

/-- A `sync` one's beginning, as slean's step has it. -/
theorem new_begins (h : s.At i c l fs w) {x : Task L V} {f : Option Tid} {cd : Option V → L} (hf : s.Fits x f cd) (hn : s.tasks s.nextTask = none) (l' : L) :
    ((({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x).begins s.nextTask).map (fun a => a.1.goes i (.runs (some s.nextTask) a.2 :: .runs c l' :: fs)) =
      some (s.then_ (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) (cd (f.bind fun u => (s.tasks u).bind (·.val))) :: .runs c l' :: fs, worker := w }) 1 0) := by
  have fv : (f.bind fun u => ((upd s.tasks s.nextTask (some x)) u).bind (·.val)) = f.bind fun u => (s.tasks u).bind (·.val) := by
    cases f with
    | none => rfl
    | some u =>
      have n : u ≠ s.nextTask := fun e => by
        have := hf.from_ u rfl
        unfold LSt.has at this; rw [e, hn] at this; cases this
      simp only [Option.bind_some, upd, n, ↓reduceIte]
  have hx : (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x).tasks s.nextTask = some x := by simp [setTask, upd]
  unfold LSt.begins
  rw [hx]
  simp only [Option.bind_eq_bind, Option.bind_some, hf.code]
  have fv' : (f.bind fun u => ((({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x).tasks u).bind (·.val)) = f.bind fun u => (s.tasks u).bind (·.val) := fv
  rw [fv']
  unfold then_
  rw [← goes_at1 h]
  simp only [setTask, List.append_nil, Nat.add_zero, upd_twice]
  congr 1

end Tasks.LSt

#print axioms Tasks.LSt.new_done
#print axioms Tasks.LSt.new_begins
