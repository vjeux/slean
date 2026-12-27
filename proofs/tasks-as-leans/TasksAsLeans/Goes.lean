import TasksAsLeans.Still
import TasksAsLeans.Past

/-!
# The steps that take no lock, with nothing assumed but the invariant

`Inv.goes`: a thread that only goes on in its own code, or changes the memory, keeps the invariant. With that and `Alone.lean` each such step is one step of
official Lean's.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- The thread `i` runs `c`, is at `l` and waits for nothing. -/
def At (s : LSt M L V) (i : Thr) (c : Option Tid) (l : L) (fs : List (LFr L)) (w : Bool) : Prop := s.threads i = some { frames := .runs c l :: fs, worker := w }

/-- The task whose thread `i` is has begun. -/
theorem GoodAt.fresh (g : s.GoodAt P [] loc) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) : s.Fresh i := fun t x hx e => by
  cases hl : loc t with
  | none => exact g.nowhere t x hx hl
  | some pl =>
    by_cases ep : pl = .runs (t + 1)
    · subst ep; rw [e] at hl
      have m := (g.mem (.runs i) t).mpr hl
      simp only [at_, show s.threads i = _ from h, Option.elim_some] at m
      obtain ⟨y, hy, hc⟩ := (g.thread i _ h).begun t m
      rw [hx] at hy; cases hy; exact hc
    · have := g.own t pl hl ep
      rw [e, show s.threads i = _ from h] at this; cases this

/-- **Such a step keeps the invariant.** -/
theorem Inv.goes (g : s.Inv P) {i : Thr} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) (m : M) :
    (({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs)).Inv P := by
  have own : ({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs) = s.own (fun _ => m) i (fun _ => .runs c l' :: fs) := by
    have h' : s.threads i = _ := h
    simp only [LSt.goes, goesAs, LSt.own, isWorker, h']
    congr 1; funext j
    simp only [upd]
    split
    · next e => subst e; simp [h']
    · next n => cases s.threads j <;> simp
  rw [own]
  have th : ∀ j, j ≠ i → (s.own (fun _ => m) i (fun _ => .runs c l' :: fs)).threads j = s.threads j := fun j n => by
    simp only [LSt.own, n, ↓reduceIte]; cases s.threads j <;> rfl
  have ti : (s.own (fun _ => m) i (fun _ => .runs c l' :: fs)).threads i = some { frames := .runs c l' :: fs, worker := w } := by
    simp [LSt.own, show s.threads i = _ from h]
  obtain ⟨⟨loc, g⟩, st⟩ := g
  have at' : ∀ pl, (s.own (fun _ => m) i (fun _ => .runs c l' :: fs)).at_ [] pl = s.at_ [] pl := fun pl => by
    cases pl with
    | left j | runs j =>
      simp only [at_]
      by_cases e : j = i
      · subst e; rw [ti, show s.threads j = _ from h]; cases c <;> rfl
      · rw [th j e]
    | _ => rfl
  refine ⟨⟨loc, ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, fun t pl hl n => ?_, g.over, g.promise, g.dead, g.nowhere,
    g.there, fun j hj => ?_, fun j y hy => ?_, by rw [own_withTask]; exact g.made⟩⟩, fun hl => ?_⟩
  · have := g.own t pl hl n
    by_cases e : t + 1 = i
    · rw [e, show s.threads i = _ from h] at this; cases this
    · rw [th _ e]; exact this
  · have := g.threads j hj
    by_cases e : j = i
    · subst e; rw [show s.threads j = _ from h] at this; cases this
    · rw [th _ e]; exact this
  · by_cases e : j = i
    · subst e
      rw [ti] at hy; cases hy
      have ok := g.thread j _ h
      exact ⟨by simp, by cases c <;> exact ok.stack, ok.calm, by cases c <;> exact ok.begun, ok.worker, ⟨rfl, rfl, rfl⟩, ok.plain⟩
    · rw [th j e] at hy; exact g.thread j y hy
  · rcases st hl with h1 | h1 | h1
    · left; rw [own_idle]; exact h1
    · right; left; rw [own_room]; exact h1
    · right; right; refine ⟨?_, h1.2⟩; rw [own_first, h1.1]; rfl

theorem Inv.goes' (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} (l' : L) {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) : (s.goes i (.runs c l' :: fs)).Inv P :=
  g.goes h s.mem

/-- What's to be proved of each kind of step of the thread `i`: slean's next state is one that official Lean gets to, with a step of its thread `i` among those that
it takes, and the invariant holds in it. And what's in the line starts what it would have started. -/
def Done (P : Prog M L V) (i : Thr) (s s1 : LSt M L V) : Prop := By P (.thread i) (s.abs P) (s1.abs P) ∧ s1.Inv P ∧ Passes i s s1

theorem Inv.passes (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) (l' : L) (m : M) :
    Passes i s (({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs)) := fun j _ => .inl (by
  have h' : s.threads i = _ := h
  have own : ({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs) = s.own (fun _ => m) i (fun _ => .runs c l' :: fs) := by
    simp only [LSt.goes, goesAs, LSt.own, isWorker, h']
    congr 1; funext j
    simp only [upd]
    split
    · next e => subst e; simp [h']
    · next n => cases s.threads j <;> simp
  rw [own]
  obtain ⟨loc, g⟩ := g.good
  exact own_past g (by rw [h']; rfl) _ _)
theorem Inv.passes' (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) (l' : L) : Passes i s (s.goes i (.runs c l' :: fs)) :=
  g.passes h l' s.mem

theorem Inv.fresh (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) : s.Fresh i := by
  obtain ⟨_, g⟩ := g.good; exact g.fresh h

/-- One step of official Lean's, where slean's thread goes on in its own code. -/
theorem Inv.one (g : s.Inv P) {s1 : LSt M L V} {i : Thr} (hi : (s.threads i).isSome = true) (e : Official.moves P (s.abs P) (.thread i) = some (s1.abs P)) (k : s1.Inv P)
    (p : Passes i s s1) : Done P i s s1 := by
  obtain ⟨_, g'⟩ := g.good
  obtain ⟨_, gl⟩ := g'.go s.line rfl
  have gl : s.locked.GoodAt P [] _ := gl
  exact ⟨.one e (.inr (g.locked.quiet gl.toShape (locked_line s))) (gl.calm i (by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi; rw [locked_thread g' hy]; rfl)), k, p⟩

section
variable {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

theorem mem_done (g : s.Inv P) (h : s.At i c l fs w) {f : M → Option (M × L)} {m : M} {l' : L} (a : P.act l = .mem f) (e : f s.mem = some (m, l')) :
    Done P i s (({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (mem_followed P (g.fresh h) h a e) (g.goes h m) (g.passes h _ m)
theorem peek_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : Option V → L} (a : P.act l = .peek t k) :
    Done P i s (s.goes i (.runs c (k ((s.tasks t).bind (·.val))) :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (peek_followed P (g.fresh h) h a) (g.goes' _ h) (g.passes' h _)
theorem wait_there_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : V → L} {v : V} (a : P.act l = .wait t k) (e : (s.tasks t).bind (·.val) = some v) :
    Done P i s (s.goes i (.runs c (k v) :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (wait_there_followed P (g.fresh h) h a e) (g.goes' _ h) (g.passes' h _)
theorem waitAny_there_done (g : s.Inv P) (h : s.At i c l fs w) {ts : List Tid} {k : Tid → L} {t : Tid} (a : P.act l = .waitAny ts k)
    (e : ts.find? s.has = some t) : Done P i s (s.goes i (.runs c (k t) :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (waitAny_there_followed P (g.fresh h) h a e) (g.goes' _ h) (g.passes' h _)
theorem finished_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : Phase → L} (a : P.act l = .phase t k) (e : s.has t = true) :
    Done P i s (s.goes i (.runs c (k .finished) :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (finished_followed P (g.fresh h) h a e) (g.goes' _ h) (g.passes' h _)
theorem resolve_there_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {v : V} {k : L} (a : P.act l = .resolve t v k) (e : s.has t = true)
    (pr : (s.tasks t).any (·.promise) = true) : Done P i s (s.goes i (.runs c k :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (resolve_there_followed P (g.fresh h) h a e pr) (g.goes' _ h) (g.passes' h _)
theorem cancel_there_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : L} (a : P.act l = .cancel t k) (e : s.has t = true) :
    Done P i s (s.goes i (.runs c k :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (cancel_there_followed P (g.fresh h) h a e) (g.goes' _ h) (g.passes' h _)
theorem drop_there_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : L} (a : P.act l = .drop t k) (e : s.has t = true) :
    Done P i s (s.goes i (.runs c k :: fs)) := g.one (by rw [show s.threads i = _ from h]; rfl) (drop_there_followed P (g.fresh h) h a e) (g.goes' _ h) (g.passes' h _)
theorem canceled_done (g : s.Inv P) (h : s.At i c l fs w) {k : Bool → L} (a : P.act l = .canceled k) :
    Done P i s (s.goes i (.runs c (k (c.isSome && (s.shut || (c.bind s.tasks).any (·.canceled)))) :: fs)) :=
  g.one (by rw [show s.threads i = _ from h]; rfl) (canceled_followed P (g.fresh h) h a) (g.goes' _ h) (g.passes' h _)
end

end Tasks.LSt

#print axioms Tasks.LSt.Inv.goes
#print axioms Tasks.LSt.mem_done
#print axioms Tasks.LSt.canceled_done
