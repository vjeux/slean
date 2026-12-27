import TasksAsLeans.Holds

/-!
# All that's left in the thread's lists is handed on: official Lean's side

`Q` is the state with nothing in the line, in which the thread `i` stands in the loop of `resolve_core` with the lists `ls` and then `below`; what's handed on is in
the limbo. Without a `sync` one official Lean goes through all of them (`through_all`); with one it goes up to that, which begins (`through_sync`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s Q : LSt M L V} {loc : Tid → Option Place} {i : Thr}

/-- Official Lean's thread in the loop, with the lists `ls` on top. -/
def loops (a : State M L V) (i : Thr) (ls : List (List Tid)) (below : List (Frame L)) (w : Bool) (lk : Option Holder) : State M L V :=
  on a i (ls.map .hands ++ below) w lk

theorem below_nohands {T : Table L V} {fs : List (LFr L)} (st : Stack T i (Line.left fs).2) : ∀ q gs, (Line.left fs).2.filterMap LFr.abs ≠ .hands q :: gs := fun p gs h => by
  have ⟨_, lb⟩ := left_is fs
  cases hb' : (Line.left fs).2 with
  | nil => rw [hb'] at h; cases h
  | cons f gs' =>
    rw [hb'] at h st
    cases f with
    | hands p' => exact lb p' gs' hb'
    | runs _ _ | looked _ _ _ | adds _ _ | starts _ => simp [LFr.abs] at h

/-- **No `sync` one:** `se`: a worker's thread is over with it. -/
theorem through_all {ls : List (List Tid)} (g : Q.GoodAt P ls.flatten loc) (line : Q.line = []) {fs : List (LFr L)} {w se : Bool}
    (st : Stack Q.tasks i (Line.left fs).2) (ti : Q.threads i = restOf (Line.left fs).2 w) (il : i ≤ Q.nextTask)
    (hw : w.toNat = (if (Line.left fs).2.isEmpty then 0 else w.toNat) + se.toNat) (hm : Q.withTask + se.toNat ≤ Q.made)
    (ns : ∀ u ∈ ls.flatten, Q.isSync u = false) (ni : ∀ u ∈ ls.flatten, u + 1 ≠ i) (ne : ls ≠ []) {lk : Option Holder}
    (ml : Mine (Q.raw P 0 none) i w lk) :
    By P (.thread i) (loops (Q.raw P 0 none) i ls ((Line.left fs).2.filterMap LFr.abs) w lk)
      (((Q.tellBy (tellG Q.has true false)).works1 { free := ls.flatten, settle := se }).raw P) := by
  cases ls with
  | nil => exact absurd rfl ne
  | cons l ls =>
    have rd := g.toReady (se := se) line st ti il hw hm
    have hd := g.toHanded (i := i) ns ni
    have ga : ∃ loc', (Q.works1 { free := l ++ ls.flatten, settle := se }).GoodAt P [] loc' := by
      have g' : Q.GoodAt P (l ++ ls.flatten) loc := g
      exact g'.entry se ns
    obtain ⟨loc', g2⟩ := ga
    have a := after_store (P := P) (ls := ls) (l := l) none lk ml rd (below_nohands st) hd (fun p t ht => g.has_thread (.inl ⟨p, ht⟩)) g2.toWaits
    have e : hasIt Q = tellG Q.has true false := by
      funext h; unfold hasIt tellG; simp only [Bool.true_or, Bool.and_true]; rw [Bool.or_comm]
    rw [e] at a
    exact a

/-! ## Up to a `sync` one -/

/-- The state in which the `sync` task `t` has begun on `i`, above what's left. -/
abbrev begunOn (Q : LSt M L V) (i : Thr) (t : Tid) (l : L) (gs : List (LFr L)) (w : Bool) : LSt M L V :=
  Q.then_ (starts1 t) i (some { frames := .runs (some t) l :: gs, worker := w }) 0 0

theorem begins_is {t : Tid} {x : Task L V} {f : Option Tid} {c : Option V → L} (hx : Q.tasks t = some x) (hc : x.code = some (f, c)) :
    Q.begins t = some ({ Q with tasks := fun d => starts1 t d (Q.tasks d) }, c (f.bind fun f => (Q.tasks f).bind (·.val))) := by
  have : upd Q.tasks t (some { x with code := none }) = fun d => starts1 t d (Q.tasks d) := by
    funext d; simp only [upd, starts1]; split
    · next e => subst e; rw [hx]; rfl
    · rfl
  simp only [LSt.begins, hx, Option.bind_eq_bind, Option.bind_some, hc, setTask, this]
  rfl

theorem starts1_val (t d : Tid) (y : Option (Task L V)) : (starts1 t d y).bind (·.val) = y.bind (·.val) := by
  unfold starts1; split
  · cases y <;> rfl
  · rfl

/-- Nobody who waits for good would be told now. -/
def NoneAsked (Q : LSt M L V) : Prop := ∀ j h, Q.threads j = some h → h.asked = true → h.waits.any (·.any Q.has) = false

/-- To tell those who gave up no place is nothing that official Lean's state shows. -/
theorem early_raw (na : Q.NoneAsked) {k : Nat} {o : Option Holder} : (Q.tellBy (tellG Q.has false true)).raw P k o = Q.raw P k o := by
  have e : ∀ j, ((Q.tellBy (tellG Q.has false true)).raw P k o).threads j = (Q.raw P k o).threads j := fun j => by
    show ((Q.threads j).map fun h => { h with told := tellG Q.has false true h }).bind (Q.thread P) = (Q.threads j).bind (Q.thread P)
    cases hj : Q.threads j with
    | none => rfl
    | some h =>
      show Q.thread P { h with told := tellG Q.has false true h } = Q.thread P h
      have whole : tellG Q.has false true h = h.told → Q.thread P { h with told := tellG Q.has false true h } = Q.thread P h := fun q => by rw [q]
      by_cases hl : h.lends = true
      · exact whole (by simp [tellG, hl])
      · by_cases hq : h.asked = true
        · exact whole (by simp [tellG, na j h hj hq])
        · have l0 : h.lends = false := by simpa using hl
          have q0 : h.asked = false := by simpa using hq
          simp only [LSt.thread, l0, q0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have : (Q.tellBy (tellG Q.has false true)).raw P k o = { Q.raw P k o with threads := ((Q.tellBy (tellG Q.has false true)).raw P k o).threads } := rfl
  rw [this, funext e]

/-- One entry on a state with nothing in the line: the threads that there are stay, new ones wait for nothing. -/
theorem works1_noneAsked (g : Q.GoodAt P [] loc ∨ ∃ l, Q.GoodAt P l loc) (line : Q.line = []) (e : Entry) (ne : ∀ u ∈ e.free, Q.threads (u + 1) = none) (na : Q.NoneAsked) :
    (Q.works1 e).NoneAsked := by
  have q0 : ({ Q with line := [] } : LSt M L V) = Q := by cases Q; simp only at line; subst line; rfl
  have go : locked.go [e] Q = Q.works1 e := by simp only [locked.go]; rw [q0]
  have hh : (Q.works1 e).has = Q.has := by funext u; rw [has_iff, has_iff, (works1_keeps Q e).val]
  have th : ∀ p, ∀ t ∈ Q.queue p, Q.threads (t + 1) = none := fun p t ht => by
    rcases g with g | ⟨_, g⟩ <;> exact (g.has_thread (.inl ⟨p, ht⟩)).1
  intro j h hj hq
  rw [hh]
  cases hQ : Q.threads j with
  | none =>
    have := GoodAt.newThread [e] hQ (by rw [go]; exact hj)
    rw [this.1]; rfl
  | some y =>
    have := go_apart (j := j) [e] (s := Q) (fun p t ht e' => by have := th p t ht; rw [e', hQ] at this; cases this)
      (fun e' he t ht e2 => by cases List.mem_singleton.mp he; have := ne t ht; rw [e2, hQ] at this; cases this)
    rw [go, hj, hQ] at this; cases this
    exact na j h hQ hq

end Tasks.LSt

#print axioms Tasks.LSt.through_all
#print axioms Tasks.LSt.early_raw
#print axioms Tasks.LSt.works1_noneAsked
