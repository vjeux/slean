/-!
# A session elsewhere asks about a constant when it needs it (spec 027 FR39, spec 006 FR19)

`Meta`'s engine decodes a constant once and keeps it for later questions. Between two questions the elaborator has declared more, taken
something back, or declared a name again: the next question is in another environment, and what's kept has to hold there. The engine used
to go through every constant of the file that it had, at each new environment, and ask whether that has the same object. Now it asks about
a constant when a question next needs it. This file proves that every question gets the same, whatever the questions and the environments
are (`later_is_the_same`): in both forms what the environment that it's in has by the name (`it_has_what_there_is`,
`at_once_it_has_what_there_is`).

A constant of the file is known by its object, which the session holds: so nothing else can be at its address, and the same object says the
same for good. What's decoded from one is `say`, a function of the object, and that's all the model needs of decoding.

**A name isn't looked up again in the environment that it was found in** (`seen`, a bit for each name in the code). Going on in another one
takes that back for the names of `here`, the file's own and those that nothing had: exactly those of which another environment may say
something else (`Session.Right.here`). An import's constant is the same in each environment of the file (`imports_stay`), so its bit stays.

**What was brought and isn't there any more goes at some time or other** (`forget`): nobody can tell, since a constant that's kept is asked about
before it's used, and one that isn't is brought again (`it_has_what_there_is` holds with `forget` at any place).

**What isn't here.**
- That the environment doesn't change while a question is in it: it's an object that nothing writes. A task may add a constant meanwhile (a theorem's
  proof on a thread of its own), so `there` can say "none" at one moment and have one at the next. The loader waits for that where an answer goes by
  it, and `has` doesn't: it says "not the same" then, and the constant is brought by the loader, as it is by the other form.
- That a constant is never used but through `Checker::constant`: `held_const` is private to the checker, and has no other caller.
- The constants that belong with one (an inductive type's constructors): `Checker::ensure` asks for each of them by the same rule, so each has what
  this says of it.
- What's kept of a constant beside that: its value is kept with it (`OwnConst`) and goes with it. Its values at universe levels go by its number, another one
  for each that's brought (`AtLevels`). So one that was declared again never gets what was kept of the one before.
- A step that has to have asked for each constant itself (spec 027 FR75) has none of the file's own as it begins: `forget` of all of them.

| here | in the code | as read |
|---|---|---|
| `Session` | `ports/slean-meta-arena/src/checker.rs` `Checker::take_session` | `c03b8370` |
| `goOn`, and `forget` | `ports/slean-meta-arena/src/checker.rs` `Checker::enter` | `c9381ea5` |
| `ask`: a name that it's done with, and one that the engine's own environment has | `ports/slean-meta-arena/src/checker.rs` `Checker::ensure` | `0f124e61` |
| the same: whether it's still the same, else brought | `ports/slean-meta-arena/src/checker.rs` `Checker::load_const` | `56440bc3` |
| the same: what's brought | `ports/slean-meta-arena/src/checker.rs` `Checker::bring` | `2521d242` |
| the answer | `ports/slean-meta-arena/src/checker.rs` `Checker::constant` | `af8d753e` |
| the same: of the engine's own environment, the file, an import | `ports/slean-meta-arena/src/checker.rs` `Checker::held_const` | `42d02792` |
| `there` | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Loader::load_from` | `d2cdeda8` |
| whether `there` has this object | `ports/slean-lean/src/meta/arena.rs` `Constants::has` | `05fc2ad7` |
| the same, by the name | `ports/slean-lean/src/env/environment.rs` `holds_now` | `64f60dc5` |
| when a session goes on, and in what | `ports/slean-lean/src/meta/arena.rs` `enter_session` | `5cf50a3a` |
| the same: from question to question | `ports/slean-lean/src/meta/arena.rs` `continue_session` | `777c8d7e` |
-/

namespace ConstantsWhenAsked

variable {Name Obj Said : Type} [DecidableEq Name] [DecidableEq Obj]

/-- What an environment has by a name: a constant of an import, one of the file's own, or none. -/
inductive Has (Obj : Type) where
  | imported (o : Obj)
  | own (o : Obj)
  | nothing
  deriving DecidableEq

/-- What a question gets of it. -/
def Has.said (say : Obj → Said) : Has Obj → Option Said
  | .imported o | .own o => some (say o)
  | .nothing => none

abbrev Env (Name Obj : Type) := Name → Has Obj

/-- The environments of one file: an import's constants are the same in each, and none of the file's own has the name of one. -/
def OfOneFile (envs : List (Env Name Obj)) : Prop :=
  ∀ a ∈ envs, ∀ b ∈ envs, ∀ n o, a n = .imported o → b n = .imported o

/-- What a session has: what was said of an import's constants, the file's own with their objects, the names that it's done with, and those of them
that say so only of the environment that it's in. -/
structure Session (Name Obj Said : Type) where
  imports : Name → Option Said
  own : Name → Option (Obj × Said)
  seen : Name → Bool
  here : List Name

def Session.new : Session Name Obj Said := ⟨fun _ => none, fun _ => none, fun _ => false, []⟩

/-- Another environment: what says so only of the last one isn't done any more. -/
def Session.goOn (s : Session Name Obj Said) : Session Name Obj Said :=
  { s with seen := fun n => s.seen n && !s.here.contains n, here := [] }

/-- Lets go of the file's own constants by these names, which nobody is done with. -/
def Session.forget (s : Session Name Obj Said) (gone : Name → Bool) : Session Name Obj Said :=
  { s with own := fun n => if gone n && !s.seen n then none else s.own n }

/-- What the session has by a name. -/
def Session.held (s : Session Name Obj Said) (n : Name) : Option Said := ((s.own n).map (·.2)).or (s.imports n)

/-- A question needs the constant `n` in the environment `there`: what it gets, and the session after it. -/
def Session.ask (say : Obj → Said) (there : Env Name Obj) (s : Session Name Obj Said) (n : Name) : Session Name Obj Said × Option Said :=
  let s : Session Name Obj Said :=
    if s.seen n then s
    else match s.own n with
      | some (o, _) =>
        -- (one that it had is asked about, and stays if it's the same)
        if there n = .own o then { s with seen := fun m => m = n || s.seen m, here := n :: s.here } else bring s
      | none => bring s
  (s, s.held n)
where
  bring (s : Session Name Obj Said) : Session Name Obj Said :=
    let seen m := m = n || s.seen m
    let without m := if m = n then none else s.own m
    match there n with
    | .imported o => { s with imports := fun m => if m = n then some (say o) else s.imports m, own := without, seen }
    | .own o => { s with own := fun m => if m = n then some (o, say o) else s.own m, seen, here := n :: s.here }
    | .nothing => { s with own := without, seen, here := n :: s.here }

/-- What holds of a session in the environment `there`. -/
structure Session.Right (say : Obj → Said) (there : Env Name Obj) (s : Session Name Obj Said) : Prop where
  /-- What's kept of a constant is what its object says. -/
  own : ∀ n o x, s.own n = some (o, x) → x = say o
  /-- An import's constant is that of this environment. -/
  imports : ∀ n x, s.imports n = some x → ∃ o, there n = .imported o ∧ x = say o
  /-- A name that it's done with has what the environment has. -/
  seen : ∀ n, s.seen n → s.held n = (there n).said say
  /-- Those that say so only of this environment are listed: all that no import has. -/
  here : ∀ n, s.seen n → n ∈ s.here ∨ ∃ o, there n = .imported o
  /-- And of a name that an import has there's none of the file's. -/
  apart : ∀ n, s.seen n → ∀ o, there n = .imported o → s.own n = none

omit [DecidableEq Name] [DecidableEq Obj] in
theorem right_new (say : Obj → Said) (there : Env Name Obj) : (Session.new : Session Name Obj Said).Right say there where
  own _ _ _ h := by simp [Session.new] at h
  imports _ _ h := by simp [Session.new] at h
  seen _ h := by simp [Session.new] at h
  here _ h := by simp [Session.new] at h
  apart _ h := by simp [Session.new] at h

omit [DecidableEq Obj] in
/-- In another environment of the file. -/
theorem Session.Right.goOn {say : Obj → Said} {a b : Env Name Obj} {s : Session Name Obj Said} (h : s.Right say a) (same : ∀ n o, a n = .imported o → b n = .imported o) :
    s.goOn.Right say b where
  own := h.own
  imports n x hx := by
    obtain ⟨o, ho, rfl⟩ := h.imports n x hx
    exact ⟨o, same n o ho, rfl⟩
  seen n hn := by
    simp only [Session.goOn, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    rcases h.here n hn.1 with hh | ⟨o, ho⟩
    · exact absurd hh hn.2
    · have := h.seen n hn.1
      rw [ho] at this
      rw [same n o ho]
      exact this
  here n hn := by
    simp only [Session.goOn, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    rcases h.here n hn.1 with hh | ⟨o, ho⟩
    · exact absurd hh hn.2
    · exact .inr ⟨o, same n o ho⟩
  apart n hn o ho := by
    simp only [Session.goOn, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    rcases h.here n hn.1 with hh | ⟨o', ho'⟩
    · exact absurd hh hn.2
    · exact h.apart n hn.1 o' ho'

omit [DecidableEq Name] [DecidableEq Obj] in
theorem Session.Right.forget {say : Obj → Said} {there : Env Name Obj} {s : Session Name Obj Said} (h : s.Right say there) (gone : Name → Bool) :
    (s.forget gone).Right say there where
  own n o x hx := by
    simp only [Session.forget] at hx
    split at hx
    · cases hx
    · exact h.own n o x hx
  imports := h.imports
  seen n hn := by
    have hn' : s.seen n = true := hn
    have : (s.forget gone).held n = s.held n := by simp [Session.held, Session.forget, hn']
    rw [this]
    exact h.seen n hn'
  here := h.here
  apart n hn o ho := by
    have hn' : s.seen n = true := hn
    simp only [Session.forget, hn']
    simpa using h.apart n hn' o ho

/-- A question gets what the environment has, and the session stays right. -/
theorem Session.Right.ask {say : Obj → Said} {there : Env Name Obj} {s : Session Name Obj Said} (h : s.Right say there) (n : Name) :
    (s.ask say there n).2 = (there n).said say ∧ (s.ask say there n).1.Right say there := by
  -- (what's brought)
  have brings : ((Session.ask.bring say there n s).held n = (there n).said say) ∧ (Session.ask.bring say there n s).Right say there := by
    unfold Session.ask.bring
    split
    · next o ho =>
      refine ⟨by simp [Session.held, ho, Has.said], ?_, ?_, ?_, ?_, ?_⟩
      · intro m o' x hx
        dsimp only at hx
        split at hx
        · cases hx
        · exact h.own m o' x hx
      · intro m x hx
        dsimp only at hx
        split at hx
        · next e => subst e; exact ⟨o, ho, (Option.some.inj hx).symm⟩
        · exact h.imports m x hx
      · intro m hm
        by_cases e : m = n
        · subst e; simp [Session.held, ho, Has.said]
        · have := h.seen m (by simpa [e] using hm)
          simpa [Session.held, e] using this
      · intro m hm
        by_cases e : m = n
        · subst e; exact .inr ⟨o, ho⟩
        · exact h.here m (by simpa [e] using hm)
      · intro m hm o' ho'
        by_cases e : m = n
        · simp [e]
        · simpa [e] using h.apart m (by simpa [e] using hm) o' ho'
    · next o ho =>
      refine ⟨by simp [Session.held, ho, Has.said], ?_, h.imports, ?_, ?_, ?_⟩
      · intro m o' x hx
        dsimp only at hx
        split at hx
        · cases hx; rfl
        · exact h.own m o' x hx
      · intro m hm
        by_cases e : m = n
        · subst e; simp [Session.held, ho, Has.said]
        · have := h.seen m (by simpa [e] using hm)
          simpa [Session.held, e] using this
      · intro m hm
        by_cases e : m = n
        · subst e; exact .inl (.head _)
        · exact (h.here m (by simpa [e] using hm)).imp (.tail _) id
      · intro m hm o' ho'
        by_cases e : m = n
        · subst e; rw [ho] at ho'; cases ho'
        · simpa [e] using h.apart m (by simpa [e] using hm) o' ho'
    · next hno =>
      have none : s.imports n = none := by
        cases hi : s.imports n with
        | none => rfl
        | some x => obtain ⟨o, ho, _⟩ := h.imports n x hi; rw [hno] at ho; cases ho
      refine ⟨by simp [Session.held, hno, Has.said, none], ?_, h.imports, ?_, ?_, ?_⟩
      · intro m o' x hx
        dsimp only at hx
        split at hx
        · cases hx
        · exact h.own m o' x hx
      · intro m hm
        by_cases e : m = n
        · subst e; simp [Session.held, hno, Has.said, none]
        · have := h.seen m (by simpa [e] using hm)
          simpa [Session.held, e] using this
      · intro m hm
        by_cases e : m = n
        · subst e; exact .inl (.head _)
        · exact (h.here m (by simpa [e] using hm)).imp (.tail _) id
      · intro m hm o' ho'
        by_cases e : m = n
        · simp [e]
        · simpa [e] using h.apart m (by simpa [e] using hm) o' ho'
  unfold Session.ask
  by_cases hs : s.seen n = true
  · simp only [hs, ite_true]
    exact ⟨h.seen n hs, h⟩
  · simp only [hs, ite_false, Bool.false_eq_true]
    split
    · next o x hown =>
      by_cases ht : there n = .own o
      · simp only [ht, ite_true]
        have hx := h.own n o x hown
        refine ⟨by simp [Session.held, hown, hx, Has.said], h.own, h.imports, ?_, ?_, ?_⟩
        · intro m hm
          by_cases e : m = n
          · subst e; simp [Session.held, hown, hx, ht, Has.said]
          · exact h.seen m (by simpa [e] using hm)
        · intro m hm
          by_cases e : m = n
          · subst e; exact .inl (.head _)
          · exact (h.here m (by simpa [e] using hm)).imp (.tail _) id
        · intro m hm o' ho'
          by_cases e : m = n
          · subst e; rw [ht] at ho'; cases ho'
          · exact h.apart m (by simpa [e] using hm) o' ho'
      · simp only [ht, ite_false]
        exact brings
    · exact brings

/-! ## Runs -/

/-- What happens to a session: a question needs a constant, it goes on in another environment, or something that nobody is done with goes. -/
inductive Step (Name Obj : Type) where
  | ask (n : Name)
  | goOn (there : Env Name Obj)
  | forget (gone : Name → Bool)

/-- What the questions get, one after the other. -/
def answers (say : Obj → Said) : List (Step Name Obj) → Env Name Obj → Session Name Obj Said → List (Option Said)
  | [], _, _ => []
  | .ask n :: steps, there, s => (s.ask say there n).2 :: answers say steps there (s.ask say there n).1
  | .goOn there :: steps, _, s => answers say steps there s.goOn
  | .forget gone :: steps, there, s => answers say steps there (s.forget gone)

/-- What there is by each name, in the environment that the question is in. -/
def truth (say : Obj → Said) : List (Step Name Obj) → Env Name Obj → List (Option Said)
  | [], _ => []
  | .ask n :: steps, there => (there n).said say :: truth say steps there
  | .goOn there :: steps, _ => truth say steps there
  | .forget _ :: steps, there => truth say steps there

def environments : List (Step Name Obj) → List (Env Name Obj)
  | [] => []
  | .goOn there :: steps => there :: environments steps
  | _ :: steps => environments steps

/-- **Each question gets what the environment that it's in has by the name,** whatever was asked before, wherever that was, and whatever went meanwhile. -/
theorem it_has_what_there_is (say : Obj → Said) (steps : List (Step Name Obj)) (there : Env Name Obj) (s : Session Name Obj Said) (h : s.Right say there)
    (file : OfOneFile (there :: environments steps)) : answers say steps there s = truth say steps there := by
  induction steps generalizing there s with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | ask n =>
      simp only [answers, truth]
      rw [(h.ask n).1, ih there _ (h.ask n).2 file]
    | goOn b =>
      simp only [answers, truth]
      refine ih b _ (h.goOn fun n o ho => file there (.head _) b (.tail _ (.head _)) n o ho) ?_
      exact fun x hx y hy => file x (.tail _ hx) y (.tail _ hy)
    | forget gone =>
      simp only [answers, truth]
      exact ih there _ (h.forget gone) file

/-! ## The form that asked about all of them at once -/

/-- Whether the session has one of the file's own by the name `n`, and `there` the same. -/
def Session.same (there : Env Name Obj) (s : Session Name Obj Said) (n : Name) : Bool := (s.own n).any fun p => there n = .own p.1

/-- Another environment: each of the file's own constants that it has another one for, or none, goes, and the others stay done with. -/
def Session.goOnAtOnce (there : Env Name Obj) (s : Session Name Obj Said) : Session Name Obj Said :=
  { s with own := fun n => if s.same there n then s.own n else none
           seen := fun n => s.seen n && (s.same there n || !s.here.contains n)
           here := s.here.filter (s.same there) }

theorem Session.Right.goOnAtOnce {say : Obj → Said} {a b : Env Name Obj} {s : Session Name Obj Said} (h : s.Right say a)
    (same : ∀ n o, a n = .imported o → b n = .imported o) (back : ∀ n o, b n = .imported o → a n = .imported o) : (s.goOnAtOnce b).Right say b where
  own n o x hx := by
    simp only [Session.goOnAtOnce] at hx
    split at hx
    · exact h.own n o x hx
    · cases hx
  imports n x hx := by
    obtain ⟨o, ho, rfl⟩ := h.imports n x hx
    exact ⟨o, same n o ho, rfl⟩
  seen n hn := by
    simp only [Session.goOnAtOnce, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    obtain ⟨hs, hn | hn⟩ := hn
    · have hn' := hn
      simp only [Session.same, Option.any_eq_true, decide_eq_true_eq] at hn
      obtain ⟨⟨o, x⟩, ho, hn⟩ := hn
      simp [Session.held, Session.goOnAtOnce, hn', ho, hn, Has.said, h.own n o x ho]
    · obtain ⟨o, ho⟩ := (h.here n hs).resolve_left hn
      have hseen := h.seen n hs
      have hown := h.apart n hs o ho
      rw [ho] at hseen
      simp only [Session.held, hown] at hseen
      simp only [Session.held, Session.goOnAtOnce, hown, same n o ho, ite_self]
      exact hseen
  here n hn := by
    simp only [Session.goOnAtOnce, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    obtain ⟨hs, hn | hn⟩ := hn
    · rcases h.here n hs with hh | ⟨o, ho⟩
      · exact .inl (List.mem_filter.mpr ⟨hh, hn⟩)
      · exact .inr ⟨o, same n o ho⟩
    · obtain ⟨o, ho⟩ := (h.here n hs).resolve_left hn
      exact .inr ⟨o, same n o ho⟩
  apart n hn o ho := by
    simp only [Session.goOnAtOnce, Bool.and_eq_true] at hn
    have := h.apart n hn.1 o (back n o ho)
    simp [Session.goOnAtOnce, this]

/-- The same run with it. -/
def answersAtOnce (say : Obj → Said) : List (Step Name Obj) → Env Name Obj → Session Name Obj Said → List (Option Said)
  | [], _, _ => []
  | .ask n :: steps, there, s => (s.ask say there n).2 :: answersAtOnce say steps there (s.ask say there n).1
  | .goOn there :: steps, _, s => answersAtOnce say steps there (s.goOnAtOnce there)
  | .forget _ :: steps, there, s => answersAtOnce say steps there s

theorem at_once_it_has_what_there_is (say : Obj → Said) (steps : List (Step Name Obj)) (there : Env Name Obj) (s : Session Name Obj Said) (h : s.Right say there)
    (file : OfOneFile (there :: environments steps)) : answersAtOnce say steps there s = truth say steps there := by
  induction steps generalizing there s with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | ask n =>
      simp only [answersAtOnce, truth]
      rw [(h.ask n).1, ih there _ (h.ask n).2 file]
    | goOn b =>
      simp only [answersAtOnce, truth]
      refine ih b _ (h.goOnAtOnce (fun n o ho => file there (.head _) b (.tail _ (.head _)) n o ho)
        (fun n o ho => file b (.tail _ (.head _)) there (.head _) n o ho)) ?_
      exact fun x hx y hy => file x (.tail _ hx) y (.tail _ hy)
    | forget gone => exact ih there _ h file

/-- **Asked later, each question gets the same as when all constants are asked about at each new environment.** -/
theorem later_is_the_same (say : Obj → Said) (steps : List (Step Name Obj)) (there : Env Name Obj) (file : OfOneFile (there :: environments steps)) :
    answers say steps there .new = answersAtOnce say steps there .new := by
  rw [it_has_what_there_is say steps there .new (right_new say there) file, at_once_it_has_what_there_is say steps there .new (right_new say there) file]

/-! ## Controls: what goes wrong without a part of it -/

namespace Controls

/-- `0` is an import's, and `1` the file's own, an object for each environment. -/
def env (one : Has Nat) : Env Nat Nat := fun n => if n = 0 then .imported 10 else if n = 1 then one else .nothing

def run : List (Step Nat Nat) := [.ask 1, .ask 0, .goOn (env .nothing), .ask 1, .goOn (env (.own 12)), .ask 1, .ask 0]

example : answers id run (env (.own 11)) .new = [some 11, some 10, none, some 12, some 10] := by decide

/-- A session that goes on without taking anything back goes on with what the last environment had. -/
def without : List (Step Nat Nat) → Env Nat Nat → Session Nat Nat Nat → List (Option Nat)
  | [], _, _ => []
  | .ask n :: steps, there, s => (s.ask id there n).2 :: without steps there (s.ask id there n).1
  | .goOn there :: steps, _, s => without steps there s
  | .forget _ :: steps, there, s => without steps there s

example : without run (env (.own 11)) .new = [some 11, some 10, some 11, some 11, some 10] := by decide

/-- An import whose constant changed in the middle of a file would not be noticed: that's why it's an assumption. -/
example : answers id [.ask 0, .goOn (fun _ => .imported 13), .ask 0] (env .nothing) .new = [some 10, some 10] := by decide

end Controls

#print axioms it_has_what_there_is
#print axioms later_is_the_same

end ConstantsWhenAsked
