/-!
# A file is processed before its references are there (`server/watchdog/to_come.rs`, spec 043 FR12)

A file worker tells the client that a file is processed as soon as it is, and collects the version's references for the watchdog behind that. The
watchdog bends go-to answers with these, and answers requests for uses and renames from them. So the worker announces them first, and the watchdog
holds a question that would be answered from an earlier version's until they have come.

This file has the watchdog's table as the code has it, for any number of workers, versions, questions and steps, with what's on the way from each
worker in the order in which it said it, and proves that

1. an answer is made from the texts that the client had when it asked, in all documents: from no references of a later version, and of a version
   that it had been told is processed from all of them (`right`);
2. every question is answered once, or its client is told once why there's no answer, or it still waits or is with a worker: none is lost
   (`each_once`);
3. a question waits only for references that were announced and haven't come, and for at least one such (`waits_for_something`), which their worker
   still owes (`owed`); once these have come, or the client has opened, changed or closed a document, or the worker has ended, nobody waits for
   them any more (`released`, `overtaken`, `let_go`);
4. where nothing is to come, a question is answered at once, as if there were no table (`at_once`).

## What a step is

The table lies behind one lock, and each of its functions runs with it held, together with the look at the references that what it gives back is
answered by: one step. That references come to the watchdog is a step before the one that the table hears of it.

Taken as given: a client's versions rise with each change, and its questions have ids of their own (the protocol says so); a worker's messages
arrive in the order in which it said them; no worker says anything of a version that it wasn't sent; the watchdog never puts an earlier version's
references in the place of a later one's, and a later one's go in the place of an earlier one's; and a worker that ends since a document's imports
have changed hasn't said that this version is processed, for it ends before the first command.

| here | in the code | as read |
|---|---|---|
| `changed` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::changed` | `3bf11865` |
| `closed` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::closed` | `736db7f0` |
| `overtake` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::overtaken` | `be057e5f` |
| `ended` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::ended` | `420399cf` |
| `restarted` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::restarted` | `521278a8` |
| `State.hear`: `announced` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::announced` | `5dddaf75` |
| `hear`, `ready` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::there` | `9c664fca` |
| `ask` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::ask` | `a41449f4` |
| `Step.handOn` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::hand_on` | `71d4d1d1` |
| `askBack` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::ask_back` | `74d1bed8` |
| `State.ToCome` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::to_come` | `8235be7d` |
| `State.Latest` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::is_latest` | `b3660e2d` |
| `State.now` | `ports/slean-lean/src/server/server/watchdog/to_come.rs` `ToCome::now` | `178f3f68` |
| a step, and what its questions are answered by | `ports/slean-lean/src/server/server/watchdog.rs` `step_to_come` | `c9dc44b9` |
| `Given.there` | `ports/slean-lean/src/server/server/watchdog.rs` `references_now` | `2f666065` |
| what's answered, and who's told why not | `ports/slean-lean/src/server/server/watchdog.rs` `at_once` | `8a9d72a7` |
| the same | `ports/slean-lean/src/server/server/watchdog.rs` `file_changed` | `aab5b440` |
| the same | `ports/slean-lean/src/server/server/watchdog.rs` `respond_by` | `fc3023b2` |
| `Step.ask` | `ports/slean-lean/src/server/server/watchdog.rs` `handle_reference_request` | `d3dc26bc` |
| `Step.handOn` | `ports/slean-lean/src/server/server/watchdog.rs` `forward_request_to_worker` | `bcc0b767` |
| `Step.change` | `ports/slean-lean/src/server/server/watchdog.rs` `handle_did_change` | `cc555a49` |
| `Step.open`, `Step.restart` | `ports/slean-lean/src/server/server/watchdog.rs` `start_file_worker` | `a2942c05` |
| `Step.open`, of one that's open: `Step.close` before | `ports/slean-lean/src/server/server/watchdog.rs` `handle_did_open` | `0745358d` |
| `Step.close` | `ports/slean-lean/src/server/server/watchdog.rs` `erase_file_worker` | `a190751c` |
| `Step.come`, `Step.hear`, `Step.askBack` | `ports/slean-lean/src/server/server/watchdog.rs` `forward_messages_handle_message` | `cd99ab80` |
| `Step.end` | `ports/slean-lean/src/server/server/watchdog.rs` `main_loop` | `b58ee2e9` |
| `State.come` | `ports/slean-lean/src/server/server/references.rs` `references_update_worker_refs` | `bb8664ed` |
| `State.come` | `ports/slean-lean/src/server/server/references.rs` `references_finalize_worker_refs` | `ca4704c4` |
| `Step.say` | `ports/slean-lean/src/server/server/file_worker.rs` `report_handle_tasks` | `0d5e422b` |
| `Step.say`: the last ones | `ports/slean-lean/src/server/server/file_worker.rs` `report_snapshots_fast` | `2a06886d` |
| `Step.say`: a fast report | `ports/slean-lean/src/server/server/file_worker/fast_report.rs` `Reporting::poll` | `422a9b6c` |
| `Step.say`: a fast report's references | `ports/slean-lean/src/server/server/file_worker/fast_report.rs` `Reporting::send_refs` | `eaddf64a` |
-/

namespace ReferencesToCome

open Classical

/-! ## What there is of one worker -/

/-- What a worker says to the watchdog. -/
inductive Message
  | announced (version : Nat)
  | processed (version : Nat)
  /-- Some of a version's references, while the client sees commands of it in progress. -/
  | part (version : Nat)
  /-- All references of a version, or those that were still lacking, by whatever notification: the update behind an announcement, a fast report's,
  the final ones. (What a task adds that the client doesn't see, a linter say, comes with the final ones, in official Lean as well.) -/
  | whole (version : Nat)

def Message.version : Message → Nat
  | .announced v | .processed v | .part v | .whole v => v

/-- What the table has of an open document. -/
structure Document where
  version : Nat
  toCome : Bool

/-- A worker, its document, and what's between it, the watchdog and the client. -/
structure State where
  /-- `ToCome::documents` -/
  document : Option Document
  /-- The version that the client has, while it has the document open. -/
  text : Option Nat
  /-- The version that the client sent last. -/
  sent : Nat
  /-- The latest version of which references came to the watchdog. (An earlier one's go when these come.) -/
  newest : Nat
  /-- The latest version all of whose references did. -/
  whole : Nat
  /-- The latest version of which the client was told that it's processed. -/
  told : Nat
  /-- The latest version whose references the worker announced, or sent all of. -/
  said : Nat
  /-- The versions whose references the worker announced and hasn't sent. -/
  owes : Nat → Prop
  /-- What's on the way from the worker, the first first. -/
  way : List Message
  /-- It has ended by itself. -/
  ended : Prop

namespace State

def new : State := ⟨none, none, 0, 0, 0, 0, 0, fun _ => False, [], False⟩

/-- `ToCome::to_come`: whether this document's references are to come. -/
def ToCome (o : State) : Prop := ∃ d, o.document = some d ∧ d.toCome = true

/-- `ToCome::is_latest` -/
def Latest (o : State) (v : Nat) : Prop := ∃ d, o.document = some d ∧ d.version ≤ v

/-- `ToCome::now` -/
def now (o : State) (v : Nat) (toCome : Bool) : State := { o with document := some ⟨v, toCome⟩ }

/-- The client opens the document at `v`, or changes it to that. -/
def sends (o : State) (v : Nat) : State := { o with text := some v, sent := v }

/-- What a worker says at once: that a version is processed only behind its references or behind their announcement, and no part of the
references between their announcement and all of them. -/
def Says (o : State) (m : Message) : Prop :=
  m.version ≤ o.sent ∧ match m with
    | .announced _ | .whole _ => True
    | .processed v => v ≤ o.said
    | .part v => ¬ o.owes v

def say (o : State) : Message → State
  | .announced v => { o with way := o.way ++ [.announced v], said := max o.said v, owes := fun u => o.owes u ∨ v = u }
  | .whole v => { o with way := o.way ++ [.whole v], said := max o.said v, owes := fun u => o.owes u ∧ v ≠ u }
  | .processed v => { o with way := o.way ++ [.processed v] }
  | .part v => { o with way := o.way ++ [.part v] }

/-- References come to where answers are made from (`references_update_worker_refs`, `references_finalize_worker_refs`). -/
def come (o : State) : Message → State
  | .part v => { o with newest := max o.newest v }
  | .whole v => { o with newest := max o.newest v, whole := max o.whole v }
  | .announced _ | .processed _ => o

/-- That what `m` brings has come. -/
def Came (o : State) : Message → Prop
  | .part v => v ≤ o.newest
  | .whole v => v ≤ o.whole
  | .announced _ | .processed _ => True

/-- What the table has once `m` is heard. -/
noncomputable def hear (o : State) : Message → State
  | .announced v => if o.Latest v then o.now v true else o
  | .processed v => { o with told := max o.told v }
  | .part v | .whole v => if o.Latest v then o.now v false else o

/-- That all references of `v` are there, or it's no matter, or they're to come. -/
def Known (o : State) (v : Nat) : Prop :=
  v ≤ o.sent ∧ (v ≤ o.whole ∨ v < o.sent ∨ o.ended ∨ o.text = none ∨ o.ToCome)

/-- A message by which all references of `v`, or of a later version, are there or to come. -/
def Brings (v : Nat) : Message → Prop
  | .announced u | .whole u => v ≤ u
  | .processed _ | .part _ => False

/-- Whether references of `v` are owed once `l` is heard, where they were (`p`) before. -/
def After (v : Nat) : Prop → List Message → Prop
  | p, [] => p
  | p, .announced u :: l => After v (p ∨ u = v) l
  | p, .whole u :: l => After v (p ∧ u ≠ v) l
  | p, .processed _ :: l | p, .part _ :: l => After v p l

/-- That no part of `v`'s references is in `l` where they're owed. -/
def Orderly (v : Nat) : Prop → List Message → Prop
  | _, [] => True
  | p, .announced u :: l => Orderly v (p ∨ u = v) l
  | p, .whole u :: l => Orderly v (p ∧ u ≠ v) l
  | p, .processed _ :: l => Orderly v p l
  | p, .part u :: l => (u = v → ¬ p) ∧ Orderly v p l

theorem after_announced {v u : Nat} {p : Prop} {l : List Message} : After v p (.announced u :: l) ↔ After v (p ∨ u = v) l := Iff.rfl
theorem after_whole {v u : Nat} {p : Prop} {l : List Message} : After v p (.whole u :: l) ↔ After v (p ∧ u ≠ v) l := Iff.rfl
theorem orderly_announced {v u : Nat} {p : Prop} {l : List Message} : Orderly v p (.announced u :: l) ↔ Orderly v (p ∨ u = v) l := Iff.rfl
theorem orderly_whole {v u : Nat} {p : Prop} {l : List Message} : Orderly v p (.whole u :: l) ↔ Orderly v (p ∧ u ≠ v) l := Iff.rfl

theorem After.mono {v : Nat} {l : List Message} : ∀ {p q : Prop}, (p → q) → After v p l → After v q l := by
  induction l with
  | nil => exact fun h => h
  | cons m l ih =>
    intro p q h
    cases m with
    | announced u => exact ih (Or.imp h id)
    | whole u => exact ih (And.imp h id)
    | processed u => exact ih h
    | part u => exact ih h

theorem Orderly.mono {v : Nat} {l : List Message} : ∀ {p q : Prop}, (p → q) → Orderly v q l → Orderly v p l := by
  induction l with
  | nil => exact fun _ h => h
  | cons m l ih =>
    intro p q h
    cases m with
    | announced u => exact ih (Or.imp h id)
    | whole u => exact ih (And.imp h id)
    | processed u => exact ih h
    | part u => exact fun ⟨a, b⟩ => ⟨fun e hp => a e (h hp), ih h b⟩

theorem after_append (v : Nat) (l r : List Message) : ∀ p, After v p (l ++ r) = After v (After v p l) r := by
  induction l with
  | nil => intro p; rfl
  | cons m l ih => intro p; cases m <;> exact ih _

theorem orderly_append (v : Nat) (l r : List Message) : ∀ p, Orderly v p (l ++ r) ↔ Orderly v p l ∧ Orderly v (After v p l) r := by
  induction l with
  | nil => intro p; simp [Orderly, After]
  | cons m l ih =>
    intro p
    cases m with
    | announced u => exact ih _
    | whole u => exact ih _
    | processed u => exact ih _
    | part u => exact (and_congr_right fun _ => ih _).trans and_assoc.symm

/-- What holds of each worker at each moment. -/
structure Sound (o : State) : Prop where
  document : ∀ d, o.document = some d → d.version = o.sent
  gone : o.document = none → o.ended ∨ o.text = none
  text : ∀ v, o.text = some v → v = o.sent
  newest : o.newest ≤ o.sent
  whole : o.whole ≤ o.newest
  way : ∀ m ∈ o.way, m.version ≤ o.sent
  processed : ∀ a v b, o.way = a ++ .processed v :: b → o.Known v ∨ ∃ m ∈ a, Brings v m
  said : o.Known o.said ∨ ∃ m ∈ o.way, Brings o.said m
  told : o.Known o.told
  orderly : ∀ v, Orderly v (o.ToCome ∧ o.sent = v) o.way
  owes : ∀ v, After v (o.ToCome ∧ o.sent = v) o.way → o.owes v

theorem sound_new : new.Sound := by
  constructor <;> simp [new, Known, ToCome, Orderly, After]

/-- A change after which every version that was known is, and nothing is to come that wasn't. -/
theorem Sound.keep {o t : State} (h : o.Sound) (document : ∀ d, t.document = some d → d.version = t.sent)
    (gone : t.document = none → t.ended ∨ t.text = none) (text : ∀ v, t.text = some v → v = t.sent) (sent : o.sent ≤ t.sent)
    (newest : t.newest = o.newest) (whole : t.whole = o.whole) (way : t.way = o.way) (told : t.told = o.told) (said : t.said = o.said)
    (owes : t.owes = o.owes) (known : ∀ v, o.Known v → t.Known v) (toCome : ∀ v, t.ToCome ∧ t.sent = v → o.ToCome ∧ o.sent = v) :
    t.Sound where
  document := document
  gone := gone
  text := text
  newest := by rw [newest]; exact Nat.le_trans h.newest sent
  whole := by rw [whole, newest]; exact h.whole
  way := by rw [way]; exact fun m hm => Nat.le_trans (h.way m hm) sent
  processed := by rw [way]; exact fun a v b e => (h.processed a v b e).imp (known v) id
  said := by rw [way, said]; exact h.said.imp (known _) id
  told := by rw [told]; exact known _ h.told
  orderly := by rw [way]; exact fun v => (h.orderly v).mono (toCome v)
  owes := by rw [way, owes]; exact fun v a => h.owes v (a.mono (toCome v))

theorem not_toCome {o : State} {v : Nat} : ¬ (o.now v false).ToCome := by
  rintro ⟨d, hd, h⟩
  simp only [now, Option.some.injEq] at hd
  rw [← hd] at h
  cases h

theorem Sound.changes {o : State} (h : o.Sound) {v : Nat} (later : o.sent < v) : ((o.sends v).now v false).Sound := by
  refine h.keep ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl ?_ ?_
  · intro d hd
    simp only [now, Option.some.injEq] at hd
    rw [← hd]
    rfl
  · exact fun e => by simp [now] at e
  · exact fun u e => (Option.some.inj e).symm
  · exact Nat.le_of_lt later
  · exact fun u k => ⟨Nat.le_trans k.1 (Nat.le_of_lt later), .inr (.inl (Nat.lt_of_le_of_lt k.1 later))⟩
  · exact fun u a => absurd a.1 not_toCome

theorem sound_opened (v : Nat) : ((new.sends v).now v false).Sound := by
  constructor <;> simp [new, sends, now, Known, ToCome, Orderly, After]

theorem Sound.closes {o : State} (h : o.Sound) : { o with document := none, text := none }.Sound := by
  refine h.keep (by simp) (fun _ => .inr rfl) (by simp) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl ?_ ?_
  · exact fun u k => ⟨k.1, .inr (.inr (.inr (.inl rfl)))⟩
  · rintro u ⟨⟨d, hd, _⟩, _⟩
    cases hd

theorem Sound.ends {o : State} (h : o.Sound) : { o with document := none, ended := True }.Sound := by
  refine h.keep (by simp) (fun _ => .inl trivial) h.text (Nat.le_refl _) rfl rfl rfl rfl rfl rfl ?_ ?_
  · exact fun u k => ⟨k.1, .inr (.inr (.inl trivial))⟩
  · rintro u ⟨⟨d, hd, _⟩, _⟩
    cases hd

/-- Another worker goes on with the document, whose text is as it was. What the last one sent of this version may be gone. -/
def again (o : State) : State := { o with document := some ⟨o.sent, false⟩, whole := 0, said := 0, owes := fun _ => False, way := [] }

theorem Sound.again {o : State} (h : o.Sound) (working : o.told < o.sent) : o.again.Sound where
  document := fun d hd => by
    simp only [State.again, Option.some.injEq] at hd
    rw [← hd]
    rfl
  gone := fun e => by simp [State.again] at e
  text := h.text
  newest := h.newest
  whole := Nat.zero_le _
  way := by simp [State.again]
  processed := by simp [State.again]
  said := .inl ⟨Nat.zero_le _, .inl (Nat.le_refl _)⟩
  told := ⟨h.told.1, .inr (.inl working)⟩
  orderly := fun _ => trivial
  owes := fun v a => absurd (show (o.now o.sent false).ToCome from a.1) (not_toCome (o := o) (v := o.sent))

/-- Where one of a list with one more at its end stands. -/
theorem in_longer {α : Type} {l a b : List α} {m x : α} (h : l ++ [m] = a ++ x :: b) :
    (∃ b', l = a ++ x :: b') ∨ (a = l ∧ x = m) := by
  induction a generalizing l with
  | nil =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact .inr ⟨rfl, h.1.symm⟩
    | cons y l =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact .inl ⟨l, by rw [h.1]; rfl⟩
  | cons y a ih =>
    cases l with
    | nil => exact absurd (congrArg List.length h) (by simp)
    | cons z l =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨b', e⟩ | ⟨e, e'⟩
      · exact .inl ⟨b', by rw [e]; rfl⟩
      · exact .inr ⟨by rw [e], e'⟩

theorem Sound.says {o : State} (h : o.Sound) {m : Message} (says : o.Says m) : (o.say m).Sound := by
  have longer : ∀ {v}, (o.Known v ∨ ∃ x ∈ o.way, Brings v x) → o.Known v ∨ ∃ x ∈ o.way ++ [m], Brings v x :=
    fun h => h.imp id fun ⟨x, hx, b⟩ => ⟨x, List.mem_append_left _ hx, b⟩
  have latest : ∀ v, Brings v m → o.Known (max o.said v) ∨ ∃ x ∈ o.way ++ [m], Brings (max o.said v) x := by
    intro v b
    rcases Nat.le_total v o.said with le | le
    · rw [Nat.max_eq_left le]
      exact longer h.said
    · rw [Nat.max_eq_right le]
      exact .inr ⟨m, List.mem_append_right _ (List.mem_singleton.2 rfl), b⟩
  have way : ∀ x ∈ o.way ++ [m], x.version ≤ o.sent := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.way x hx
    · rw [List.mem_singleton.1 hx]
      exact says.1
  have older : ∀ a v b, o.way ++ [m] = a ++ .processed v :: b → m ≠ .processed v → o.Known v ∨ ∃ x ∈ a, Brings v x := by
    intro a v b e not
    rcases in_longer e with ⟨b', e⟩ | ⟨_, e⟩
    · exact h.processed a v b' e
    · exact absurd e.symm not
  have orderly : ∀ v, (∀ u, m = .part u → ¬ o.owes u) → Orderly v (o.ToCome ∧ o.sent = v) (o.way ++ [m]) := by
    intro v no
    refine (orderly_append v _ _ _).2 ⟨h.orderly v, ?_⟩
    cases m with
    | part u => exact ⟨fun e a => no u rfl (e ▸ h.owes v a), trivial⟩
    | _ => trivial
  cases m with
  | announced v =>
    refine ⟨h.document, h.gone, h.text, h.newest, h.whole, way, fun a u b e => older a u b e nofun, latest v (Nat.le_refl v), h.told, ?_, ?_⟩
    · exact fun u => orderly u nofun
    · intro u a
      simp only [say, after_append, After] at a
      exact a.imp (h.owes u) id
  | whole v =>
    refine ⟨h.document, h.gone, h.text, h.newest, h.whole, way, fun a u b e => older a u b e nofun, latest v (Nat.le_refl v), h.told, ?_, ?_⟩
    · exact fun u => orderly u nofun
    · intro u a
      simp only [say, after_append, After] at a
      exact a.imp (h.owes u) id
  | processed v =>
    refine ⟨h.document, h.gone, h.text, h.newest, h.whole, way, ?_, longer h.said, h.told, fun u => orderly u nofun, ?_⟩
    · intro a u b e
      rcases in_longer e with ⟨b', e⟩ | ⟨at_end, e⟩
      · exact h.processed a u b' e
      · cases e
        rw [at_end]
        have le : v ≤ o.said := says.2
        rcases h.said with k | ⟨x, hx, b⟩
        · refine .inl ⟨Nat.le_trans le k.1, ?_⟩
          rcases k.2 with k | k | k
          · exact .inl (Nat.le_trans le k)
          · exact .inr (.inl (Nat.lt_of_le_of_lt le k))
          · exact .inr (.inr k)
        · refine .inr ⟨x, hx, ?_⟩
          cases x with
          | announced y => exact Nat.le_trans le b
          | whole y => exact Nat.le_trans le b
          | _ => exact b.elim
    · intro u a
      simp only [say, after_append, After] at a
      exact h.owes u a
  | part v =>
    refine ⟨h.document, h.gone, h.text, h.newest, h.whole, way, fun a u b e => older a u b e nofun, longer h.said, h.told, ?_, ?_⟩
    · intro u
      refine orderly u fun x e => ?_
      cases e
      exact says.2
    · intro u a
      simp only [say, after_append, After] at a
      exact h.owes u a

theorem Sound.comes {o : State} (h : o.Sound) {m : Message} (hm : m ∈ o.way) : (o.come m).Sound := by
  have le := h.way m hm
  have known : ∀ {t : State} {v}, o.Known v → t.sent = o.sent → t.ended = o.ended → t.text = o.text → t.document = o.document →
      o.whole ≤ t.whole → t.Known v := by
    intro t v k s e x d w
    refine ⟨by rw [s]; exact k.1, ?_⟩
    rw [s, e, x]
    simp only [ToCome, d]
    exact k.2.imp (fun a => Nat.le_trans a w) id
  cases m with
  | announced v => exact h
  | processed v => exact h
  | part v =>
    exact ⟨h.document, h.gone, h.text, Nat.max_le.2 ⟨h.newest, le⟩, Nat.le_trans h.whole (Nat.le_max_left _ _), h.way,
      fun a u b e => (h.processed a u b e).imp (fun k => known k rfl rfl rfl rfl (Nat.le_refl _)) id,
      h.said.imp (fun k => known k rfl rfl rfl rfl (Nat.le_refl _)) id, known h.told rfl rfl rfl rfl (Nat.le_refl _), h.orderly, h.owes⟩
  | whole v =>
    have more : o.whole ≤ max o.whole v := Nat.le_max_left _ _
    refine ⟨h.document, h.gone, h.text, Nat.max_le.2 ⟨h.newest, le⟩, ?_, h.way,
      fun a u b e => (h.processed a u b e).imp (fun k => known k rfl rfl rfl rfl more) id,
      h.said.imp (fun k => known k rfl rfl rfl rfl more) id, known h.told rfl rfl rfl rfl more, h.orderly, h.owes⟩
    exact Nat.max_le.2 ⟨Nat.le_trans h.whole (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- The next message is heard: where every version that was known still is, what the message brings is, and nothing more is to come than
what's owed behind it. -/
theorem Sound.heard {o t : State} (h : o.Sound) {m : Message} {rest : List Message} (e : o.way = m :: rest) (way : t.way = rest)
    (document : ∀ d, t.document = some d → d.version = o.sent) (gone : t.document = none → o.ended ∨ o.text = none)
    (text : t.text = o.text) (sent : t.sent = o.sent) (newest : t.newest = o.newest) (whole : t.whole = o.whole) (said : t.said = o.said)
    (owes : t.owes = o.owes) (ended : t.ended = o.ended) (known : ∀ v, o.Known v → t.Known v) (brings : ∀ v, Brings v m → t.Known v)
    (told : t.Known t.told) (orderly : ∀ v, Orderly v (t.ToCome ∧ o.sent = v) rest)
    (after : ∀ v, After v (t.ToCome ∧ o.sent = v) rest → o.owes v) : t.Sound := by
  have left : ∀ {l v}, (o.Known v ∨ ∃ x ∈ m :: l, Brings v x) → t.Known v ∨ ∃ x ∈ l, Brings v x := by
    rintro l v (k | ⟨x, hx, b⟩)
    · exact .inl (known v k)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl (brings v b)
      · exact .inr ⟨x, hx, b⟩
  exact {
    document := by rw [sent]; exact document
    gone := by rw [ended, text]; exact gone
    text := by rw [text, sent]; exact h.text
    newest := by rw [newest, sent]; exact h.newest
    whole := by rw [whole, newest]; exact h.whole
    way := by rw [way, sent]; exact fun x hx => h.way x (by rw [e]; exact List.mem_cons_of_mem _ hx)
    processed := by
      rw [way]
      exact fun a v b er => left (h.processed (m :: a) v b (by rw [e, er]; rfl))
    said := by rw [way, said]; exact left (by rw [← e]; exact h.said)
    told := told
    orderly := by rw [way, sent]; exact orderly
    owes := by rw [way, sent, owes]; exact after }

theorem latest_is {o : State} (h : o.Sound) {v : Nat} (le : v ≤ o.sent) (latest : o.Latest v) : v = o.sent := by
  obtain ⟨d, hd, l⟩ := latest
  have := h.document d hd
  omega

/-- One that's no longer the latest is no matter. -/
theorem past {o : State} (h : o.Sound) {u v : Nat} (le : v ≤ o.sent) (not : ¬ o.Latest v) (b : u ≤ v) : o.Known u := by
  refine ⟨Nat.le_trans b le, ?_⟩
  cases hd : o.document with
  | none => exact .inr (.inr ((h.gone hd).imp id .inl))
  | some d =>
    have : ¬ d.version ≤ v := fun l => not ⟨d, hd, l⟩
    have := h.document d hd
    exact .inr (.inl (by omega))

theorem Sound.hears {o : State} (h : o.Sound) {m : Message} {rest : List Message} (e : o.way = m :: rest) (came : o.Came m) :
    (hear { o with way := rest } m).Sound := by
  have le : m.version ≤ o.sent := h.way m (by rw [e]; exact List.mem_cons_self ..)
  have orderly := h.orderly
  have owes := h.owes
  rw [e] at orderly owes
  -- (what's off the way changes nothing else)
  have off : ∀ {v}, o.Known v → { o with way := rest }.Known v := id
  cases m with
  | processed v =>
    refine h.heard e rfl h.document h.gone rfl rfl rfl rfl rfl rfl rfl (fun _ => id) (fun _ b => b.elim) ?_ orderly owes
    have known : o.Known v := by
      rcases h.processed [] v rest e with k | ⟨_, hx, _⟩
      · exact k
      · exact absurd hx (by simp)
    rcases Nat.le_total v o.told with a | a
    · simp only [hear, Nat.max_eq_left a]
      exact h.told
    · simp only [hear, Nat.max_eq_right a]
      exact known
  | announced v =>
    by_cases latest : o.Latest v
    · have is := latest_is h le latest
      have latest' : { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_true]
      have toCome : (now { o with way := rest } v true).ToCome := ⟨_, rfl, rfl⟩
      refine h.heard e rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [now, Option.some.injEq] at hd
        rw [← hd]
        exact is
      · exact fun e => by simp [now] at e
      · exact fun u k => ⟨k.1, .inr (.inr (.inr (.inr toCome)))⟩
      · exact fun u b => ⟨Nat.le_trans b le, .inr (.inr (.inr (.inr toCome)))⟩
      · exact ⟨h.told.1, .inr (.inr (.inr (.inr toCome)))⟩
      · exact fun u => orderly_announced.1 (orderly u) |>.mono fun a => .inr (is.trans a.2)
      · exact fun u a => owes u (after_announced.2 (a.mono fun a => .inr (is.trans a.2)))
    · have latest' : ¬ { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_false]
      refine h.heard e rfl h.document h.gone rfl rfl rfl rfl rfl rfl rfl (fun _ => id) (fun u b => past h le latest b) h.told ?_ ?_
      · exact fun u => orderly_announced.1 (orderly u) |>.mono .inl
      · exact fun u a => owes u (after_announced.2 (a.mono .inl))
  | part v =>
    by_cases latest : o.Latest v
    · have is := latest_is h le latest
      have latest' : { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_true]
      have none : ¬ o.ToCome := fun t => (orderly v).1 rfl ⟨t, is.symm⟩
      have known : ∀ u, o.Known u → (now { o with way := rest } v false).Known u := by
        rintro u ⟨a, b | b | b | b | b⟩
        · exact ⟨a, .inl b⟩
        · exact ⟨a, .inr (.inl b)⟩
        · exact ⟨a, .inr (.inr (.inl b))⟩
        · exact ⟨a, .inr (.inr (.inr (.inl b)))⟩
        · exact absurd b none
      refine h.heard e rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl known (fun _ b => b.elim) (known _ h.told) ?_ ?_
      · intro d hd
        simp only [now, Option.some.injEq] at hd
        rw [← hd]
        exact is
      · exact fun e => by simp [now] at e
      · exact fun u => (orderly u).2.mono fun a => absurd a.1 not_toCome
      · exact fun u a => owes u (a.mono fun a => absurd a.1 not_toCome)
    · have latest' : ¬ { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_false]
      exact h.heard e rfl h.document h.gone rfl rfl rfl rfl rfl rfl rfl (fun _ => id) (fun _ b => b.elim) h.told (fun u => (orderly u).2) owes
  | whole v =>
    have there : v ≤ o.whole := came
    by_cases latest : o.Latest v
    · have is := latest_is h le latest
      have latest' : { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_true]
      have known : ∀ u, u ≤ o.sent → (now { o with way := rest } v false).Known u :=
        fun u a => ⟨a, .inl (Nat.le_trans a (is ▸ there))⟩
      refine h.heard e rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl (fun u k => known u k.1) (fun u b => known u (Nat.le_trans b le))
        (known _ h.told.1) ?_ ?_
      · intro d hd
        simp only [now, Option.some.injEq] at hd
        rw [← hd]
        exact is
      · exact fun e => by simp [now] at e
      · exact fun u => orderly_whole.1 (orderly u) |>.mono fun a => absurd a.1 not_toCome
      · exact fun u a => owes u (after_whole.2 (a.mono fun a => absurd a.1 not_toCome))
    · have latest' : ¬ { o with way := rest }.Latest v := latest
      simp only [hear, latest', ite_false]
      -- (where these were to come, they'd be the latest version's)
      have other : ∀ u, o.ToCome ∧ o.sent = u → (o.ToCome ∧ o.sent = u) ∧ v ≠ u := by
        rintro u ⟨⟨d, hd, c⟩, s⟩
        refine ⟨⟨⟨d, hd, c⟩, s⟩, fun e => latest ⟨d, hd, ?_⟩⟩
        have := h.document d hd
        omega
      refine h.heard e rfl h.document h.gone rfl rfl rfl rfl rfl rfl rfl (fun _ => id) ?_ h.told ?_ ?_
      · exact fun u b => ⟨Nat.le_trans b le, .inl (Nat.le_trans b there)⟩
      · exact fun u => orderly_whole.1 (orderly u) |>.mono (other u)
      · exact fun u a => owes u (after_whole.2 (a.mono (other u)))

end State

/-! ## The table, and what there is when a question is answered -/

variable {Worker : Type}

/-- A question, with what its client had when it asked: the version of each document that was open, and the latest one of each of which it had
been told that it's processed. -/
structure Question (Worker : Type) where
  id : Nat
  texts : Worker → Option Nat
  told : Worker → Nat

/-- A question that waits, with the workers that it waits for. -/
structure Waiting (Worker : Type) extends Question Worker where
  of : Worker → Prop

/-- A question that was answered, with what there was then. -/
structure Given (Worker : Type) where
  question : Question Worker
  there : Worker → State
  /-- That a worker gave it back when the client had changed something since, and nothing was to come: it's answered as if there were no table. -/
  late : Prop

structure World (Worker : Type) where
  of : Worker → State
  /-- `ToCome::waiting` -/
  waiting : List (Waiting Worker)
  /-- `ToCome::handed_on` -/
  handedOn : Nat → Prop
  /-- The questions that a worker answers first. -/
  out : List (Question Worker)
  asked : List Nat
  given : List (Given Worker)
  /-- The questions whose client was told that a file has changed. -/
  overtaken : List Nat
  /-- The questions whose client was told that a worker has ended. -/
  inVain : List Nat

noncomputable def put (f : Worker → State) (w : Worker) (o : State) : Worker → State := fun u => if u = w then o else f u

theorem put_same (f : Worker → State) (w : Worker) (o : State) : put f w o w = o := by simp [put]
theorem put_other (f : Worker → State) {w u : Worker} (o : State) (h : u ≠ w) : put f w o u = f u := by simp [put, h]

/-- A question that waits for `w` no more. -/
def without (w : Worker) (q : Waiting Worker) : Waiting Worker := { q with of := fun u => q.of u ∧ u ≠ w }

def Free (q : Waiting Worker) : Prop := ∀ u, ¬ q.of u

/-- `ToCome::overtaken`, and that the clients of what it gives are told so. -/
def overtake (s : World Worker) : World Worker :=
  { s with waiting := [], handedOn := fun _ => False, overtaken := s.overtaken ++ s.waiting.map (·.id) }

/-- `ToCome::changed` -/
noncomputable def changed (s : World Worker) (w : Worker) (v : Nat) : World Worker :=
  overtake { s with of := put s.of w (((s.of w).sends v).now v false) }

/-- `ToCome::closed` -/
noncomputable def closed (s : World Worker) (w : Worker) : World Worker :=
  overtake { s with of := put s.of w { s.of w with document := none, text := none } }

/-- `ToCome::ended`, and that the clients of what it gives are told so. -/
noncomputable def ended (s : World Worker) (w : Worker) : World Worker :=
  { s with
    of := put s.of w { s.of w with document := none, ended := True }
    waiting := s.waiting.filter (fun q => ! decide (q.of w))
    inVain := s.inVain ++ (s.waiting.filter (fun q => decide (q.of w))).map (·.id) }

/-- `ToCome::restarted`, and that the clients of what it gives are told that the file has changed. -/
noncomputable def restarted (s : World Worker) (w : Worker) : World Worker :=
  { s with
    of := put s.of w (s.of w).again
    waiting := s.waiting.filter (fun q => ! decide (q.of w))
    overtaken := s.overtaken ++ (s.waiting.filter (fun q => decide (q.of w))).map (·.id) }

/-- The end of `ToCome::there`, and that what it gives is answered, by what's there now (`step_to_come`). -/
noncomputable def ready (s : World Worker) (w : Worker) : World Worker :=
  let all := s.waiting.map (without w)
  { s with
    waiting := all.filter (fun q => ! decide (Free q))
    given := s.given ++ (all.filter (fun q => decide (Free q))).map (fun q => ⟨q.toQuestion, s.of, False⟩) }

/-- `ToCome::announced`, `ToCome::there`, and what else there is to hear. -/
noncomputable def hear (s : World Worker) (w : Worker) (m : Message) (rest : List Message) : World Worker :=
  let o := { s.of w with way := rest }
  let t := { s with of := put s.of w (o.hear m) }
  match m with
  | .part v | .whole v => if o.Latest v then ready t w else t
  | .announced _ | .processed _ => t

/-- `ToCome::ask`, and that what it gives is answered. -/
noncomputable def ask (s : World Worker) (late : Prop) (q : Question Worker) : World Worker :=
  if ∀ w, ¬ (s.of w).ToCome then { s with given := s.given ++ [⟨q, s.of, late⟩] }
  else { s with waiting := s.waiting ++ [⟨q, fun w => (s.of w).ToCome⟩] }

/-- `ToCome::ask_back`, and that what it gives is answered, or its client told that a file has changed. -/
noncomputable def askBack (s : World Worker) (q : Question Worker) : World Worker :=
  let t := { s with handedOn := fun i => s.handedOn i ∧ i ≠ q.id }
  if s.handedOn q.id ∨ ∀ w, ¬ (s.of w).ToCome then ask t (¬ s.handedOn q.id) q else { t with overtaken := s.overtaken ++ [q.id] }

inductive Step : World Worker → World Worker → Prop
  | «open» (s) (w : Worker) (v : Nat) : s.of w = .new → Step s (changed s w v)
  | change (s) (w : Worker) (u v : Nat) : (s.of w).text = some u → u < v → Step s (changed s w v)
  | close (s) (w : Worker) : Step s (closed s w)
  | «end» (s) (w : Worker) : Step s (ended s w)
  | restart (s) (w : Worker) : (s.of w).told < (s.of w).sent → Step s (restarted s w)
  | say (s) (w : Worker) (m : Message) : (s.of w).Says m → Step s { s with of := put s.of w ((s.of w).say m) }
  | come (s) (w : Worker) (m rest) : (s.of w).way = m :: rest → Step s { s with of := put s.of w ((s.of w).come m) }
  | hear (s) (w : Worker) (m rest) : (s.of w).way = m :: rest → (s.of w).Came m → Step s (hear s w m rest)
  | ask (s) (id : Nat) : Step s (ask { s with asked := id :: s.asked } False ⟨id, fun w => (s.of w).text, fun w => (s.of w).told⟩)
  | handOn (s) (id : Nat) : id ∉ s.asked →
      Step s { s with
        asked := id :: s.asked
        handedOn := fun i => s.handedOn i ∨ i = id
        out := ⟨id, fun w => (s.of w).text, fun w => (s.of w).told⟩ :: s.out }
  | askBack (s) (q : Question Worker) (a b) : s.out = a ++ q :: b → Step s (askBack { s with out := a ++ b } q)

/-- Nothing has been said, sent or asked. -/
def Start (s : World Worker) : Prop :=
  (∀ w, s.of w = .new) ∧ s.waiting = [] ∧ (∀ i, ¬ s.handedOn i) ∧ s.out = [] ∧ s.asked = [] ∧ s.given = [] ∧ s.overtaken = [] ∧ s.inVain = []

inductive Reachable : World Worker → Prop
  | start {s} : Start s → Reachable s
  | step {s t} : Reachable s → Step s t → Reachable t

/-! ## What holds at each moment -/

/-- What an answer has to have been made from, of a worker: the text that the client had when it asked; and of a document that it had open, at `v`,
all references of a version no earlier than the one that it had been told is processed, and none of a version later than `v`. (Nothing is said of
one that wasn't processed yet, and of one whose worker had ended by itself.) -/
def Right (q : Question Worker) (o : State) (w : Worker) : Prop :=
  o.text = q.texts w ∧ ∀ v, q.texts w = some v → (q.told w ≤ o.whole ∨ q.told w < v ∨ o.ended) ∧ o.newest ≤ v

/-- What's known of a worker for a question that has the client's texts as they are. -/
structure Fresh (q : Question Worker) (o : State) (w : Worker) : Prop where
  text : o.text = q.texts w
  known : o.Known (q.told w)
  told : q.told w ≤ o.told

/-- That this worker doesn't hold the question up. -/
def Settled (q : Question Worker) (o : State) (w : Worker) : Prop :=
  q.told w ≤ o.whole ∨ q.told w < o.sent ∨ o.ended ∨ o.text = none

theorem right_of {q : Question Worker} {o : State} {w : Worker} (h : o.Sound) (fresh : Fresh q o w) (settled : Settled q o w) : Right q o w := by
  refine ⟨fresh.text, fun v hv => ?_⟩
  have text : o.text = some v := fresh.text.trans hv
  have is := h.text v text
  refine ⟨?_, is ▸ h.newest⟩
  rcases settled with a | a | a | a
  · exact .inl a
  · exact .inr (.inl (is ▸ a))
  · exact .inr (.inr a)
  · rw [a] at text
    cases text

theorem settled_of {q : Question Worker} {o : State} {w : Worker} (fresh : Fresh q o w) (none : ¬ o.ToCome) : Settled q o w := by
  rcases fresh.known.2 with a | a | a | a | a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr a))
  · exact absurd a none

/-- What a question that waits has of a worker. -/
def Fine (q : Waiting Worker) (o : State) (w : Worker) : Prop :=
  Fresh q.toQuestion o w ∧ (q.of w → o.ToCome) ∧ (¬ q.of w → Settled q.toQuestion o w)

theorem Fine.of {q : Waiting Worker} {o t : State} {w : Worker} (h : Fine q o w) (text : t.text = o.text) (told : o.told ≤ t.told)
    (known : ∀ v, o.Known v → t.Known v) (toCome : o.ToCome → t.ToCome) (settled : Settled q.toQuestion o w → Settled q.toQuestion t w) :
    Fine q t w :=
  ⟨⟨text.trans h.1.text, known _ h.1.known, Nat.le_trans h.1.told told⟩, fun a => toCome (h.2.1 a), fun a => settled (h.2.2 a)⟩

structure Good (s : World Worker) : Prop where
  sound : ∀ w, (s.of w).Sound
  waiting : ∀ q ∈ s.waiting, ¬ Free q ∧ ∀ w, Fine q (s.of w) w
  out : ∀ q ∈ s.out, q.id ∈ s.asked ∧ (s.handedOn q.id → ∀ w, Fresh q (s.of w) w)
  given : ∀ g ∈ s.given, (∀ w, (g.there w).Sound) ∧ (¬ g.late → ∀ w, Right g.question (g.there w) w)

/-- What's said of every worker, from what's said of one and what's said of the others. -/
theorem each {p : Worker → Prop} (w : Worker) (one : p w) (others : ∀ u, u ≠ w → p u) : ∀ u, p u := by
  intro u
  by_cases h : u = w
  · exact h ▸ one
  · exact others u h

theorem each_put {f : Worker → State} {w : Worker} {o : State} {p : Worker → State → Prop} (one : p w o) (others : ∀ u, u ≠ w → p u (f u)) :
    ∀ u, p u (put f w o u) :=
  each w (by rw [put_same]; exact one) fun u hu => by rw [put_other _ _ hu]; exact others u hu

theorem mem_ready {s : World Worker} {w : Worker} {q : Waiting Worker} :
    q ∈ (ready s w).waiting ↔ (∃ p ∈ s.waiting, without w p = q) ∧ ¬ Free q := by
  simp [ready, List.mem_filter]

theorem mem_ready_given {s : World Worker} {w : Worker} {g : Given Worker} :
    g ∈ (ready s w).given ↔ g ∈ s.given ∨ ∃ p ∈ s.waiting, Free (without w p) ∧ ⟨p.toQuestion, s.of, False⟩ = g := by
  simp only [ready, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨_, ⟨⟨p, hp, rfl⟩, free⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, free, rfl⟩
  · rintro (h | ⟨p, hp, free, rfl⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨⟨p, hp, rfl⟩, free⟩, rfl⟩

/-- The client's texts are others: nobody waits any more, and no question that's with its worker has them. -/
theorem Good.overtakes {s : World Worker} (h : Good s) {w : Worker} {o : State} (sound : o.Sound) :
    Good (overtake { s with of := put s.of w o }) where
  sound := each_put (p := fun _ o => o.Sound) sound fun u _ => h.sound u
  waiting := by simp [overtake]
  out := fun q hq => ⟨(h.out q hq).1, fun no => no.elim⟩
  given := h.given

/-- One worker's part changes, and what it had said and what the client has of it stay. -/
theorem Good.keeps {s t : World Worker} (h : Good s) {w : Worker} {o : State} (sound : o.Sound) (text : o.text = (s.of w).text)
    (told : (s.of w).told ≤ o.told) (known : ∀ v, (s.of w).Known v → o.Known v) (fine : ∀ q ∈ s.waiting, Fine q o w)
    (of : t.of = put s.of w o) (waiting : t.waiting = s.waiting) (out : t.out = s.out) (handedOn : t.handedOn = s.handedOn)
    (asked : t.asked = s.asked) (given : t.given = s.given) : Good t where
  sound := by rw [of]; exact each_put (p := fun _ o => o.Sound) sound fun u _ => h.sound u
  waiting := by
    rw [of, waiting]
    exact fun q hq => ⟨(h.waiting q hq).1, each_put (p := fun u o => Fine q o u) (fine q hq) fun u _ => (h.waiting q hq).2 u⟩
  out := by
    rw [of, out, handedOn, asked]
    refine fun q hq => ⟨(h.out q hq).1, fun on => ?_⟩
    have fresh := (h.out q hq).2 on
    exact each_put (p := fun u o => Fresh q o u) ⟨text.trans (fresh w).text, known _ (fresh w).known, Nat.le_trans (fresh w).told told⟩
      fun u _ => fresh u
  given := by rw [given]; exact h.given

/-- The same, and nobody waits for that worker any more. -/
theorem Good.readied {s t : World Worker} (h : Good s) {w : Worker} {o : State} (sound : o.Sound) (text : o.text = (s.of w).text)
    (told : (s.of w).told ≤ o.told) (known : ∀ v, (s.of w).Known v → o.Known v) (settled : ∀ q ∈ s.waiting, Settled q.toQuestion o w)
    (of : t.of = put s.of w o) (waiting : t.waiting = s.waiting) (out : t.out = s.out) (handedOn : t.handedOn = s.handedOn)
    (asked : t.asked = s.asked) (given : t.given = s.given) : Good (ready t w) := by
  have fresh : ∀ q ∈ s.waiting, ∀ u, Fresh q.toQuestion (t.of u) u := by
    rw [of]
    intro q hq
    have fine := (h.waiting q hq).2
    exact each_put (p := fun u o => Fresh q.toQuestion o u)
      ⟨text.trans (fine w).1.text, known _ (fine w).1.known, Nat.le_trans (fine w).1.told told⟩ fun u _ => (fine u).1
  have sounds : ∀ u, (t.of u).Sound := by
    rw [of]
    exact each_put (p := fun _ o => o.Sound) sound fun u _ => h.sound u
  have own : ∀ q ∈ s.waiting, Settled q.toQuestion (t.of w) w := by rw [of, put_same]; exact settled
  have others : ∀ u, u ≠ w → t.of u = s.of u := fun u hu => by rw [of, put_other _ _ hu]
  refine ⟨sounds, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨p, hp, rfl⟩, notFree⟩ := mem_ready.1 hq
    rw [waiting] at hp
    refine ⟨notFree, fun u => ⟨fresh p hp u, fun ⟨hu, ne⟩ => ?_, fun not => ?_⟩⟩
    · rw [show (ready t w).of u = s.of u from others u ne]
      exact ((h.waiting p hp).2 u).2.1 hu
    · by_cases ne : u = w
      · exact ne ▸ own p hp
      · rw [show (ready t w).of u = s.of u from others u ne]
        exact ((h.waiting p hp).2 u).2.2 fun hu => not ⟨hu, ne⟩
  · intro q hq
    simp only [ready, out, handedOn, asked] at hq ⊢
    refine ⟨(h.out q hq).1, fun on => ?_⟩
    have fresh := (h.out q hq).2 on
    rw [of]
    exact each_put (p := fun u o => Fresh q o u) ⟨text.trans (fresh w).text, known _ (fresh w).known, Nat.le_trans (fresh w).told told⟩
      fun u _ => fresh u
  · intro g hg
    rcases mem_ready_given.1 hg with hg | ⟨p, hp, free, rfl⟩
    · rw [given] at hg
      exact h.given g hg
    · rw [waiting] at hp
      refine ⟨sounds, fun _ u => ?_⟩
      refine right_of (sounds u) (fresh p hp u) ?_
      by_cases ne : u = w
      · exact ne ▸ own p hp
      · show Settled p.toQuestion (t.of u) u
        rw [others u ne]
        exact ((h.waiting p hp).2 u).2.2 fun hu => free u ⟨hu, ne⟩

/-- Who waited for that worker is told that it won't come. -/
theorem Good.stops {s t : World Worker} (h : Good s) {w : Worker} {o : State} (sound : o.Sound) (text : o.text = (s.of w).text)
    (told : o.told = (s.of w).told) (sent : o.sent = (s.of w).sent) (settled : ∀ v ≤ (s.of w).told, v < o.sent ∨ o.ended)
    (of : t.of = put s.of w o) (waiting : t.waiting = s.waiting.filter (fun q => ! decide (q.of w))) (out : t.out = s.out)
    (handedOn : t.handedOn = s.handedOn) (asked : t.asked = s.asked) (given : t.given = s.given) : Good t := by
  have fresh : ∀ q : Question Worker, Fresh q (s.of w) w → Fresh q o w ∧ Settled q o w := by
    intro q f
    have a := settled _ f.told
    exact ⟨⟨text.trans f.text, ⟨sent ▸ f.known.1, .inr (a.imp id .inl)⟩, told ▸ f.told⟩, .inr (a.imp id .inl)⟩
  refine ⟨?_, ?_, ?_, by rw [given]; exact h.given⟩
  · rw [of]
    exact each_put (p := fun _ o => o.Sound) sound fun u _ => h.sound u
  · rw [of, waiting]
    intro q hq
    obtain ⟨hq, not⟩ := List.mem_filter.1 hq
    have not : ¬ q.of w := by simpa using not
    obtain ⟨notFree, fine⟩ := h.waiting q hq
    have now := fresh q.toQuestion (fine w).1
    exact ⟨notFree, each_put (p := fun u o => Fine q o u) ⟨now.1, fun a => absurd a not, fun _ => now.2⟩ fun u _ => fine u⟩
  · rw [of, out, handedOn, asked]
    refine fun q hq => ⟨(h.out q hq).1, fun on => ?_⟩
    have all := (h.out q hq).2 on
    exact each_put (p := fun u o => Fresh q o u) (fresh q (all w)).1 fun u _ => all u

theorem Good.says {s : World Worker} (h : Good s) {w : Worker} {m : Message} (says : (s.of w).Says m) :
    Good { s with of := put s.of w ((s.of w).say m) } := by
  refine h.keeps ((h.sound w).says says) ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl
  · cases m <;> rfl
  · cases m <;> exact Nat.le_refl _
  · cases m <;> exact fun _ => id
  · intro q hq
    have := (h.waiting q hq).2 w
    cases m <;> exact this.of rfl (Nat.le_refl _) (fun _ => id) id id

theorem Good.comes {s : World Worker} (h : Good s) {w : Worker} {m : Message} (hm : m ∈ (s.of w).way) :
    Good { s with of := put s.of w ((s.of w).come m) } := by
  have more : (s.of w).whole ≤ ((s.of w).come m).whole := by cases m <;> simp only [State.come] <;> omega
  have same : ((s.of w).come m).text = (s.of w).text ∧ ((s.of w).come m).sent = (s.of w).sent ∧
      ((s.of w).come m).ended = (s.of w).ended ∧ ((s.of w).come m).document = (s.of w).document ∧ ((s.of w).come m).told = (s.of w).told := by
    cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨text, sent, ended, document, told⟩ := same
  have known : ∀ v, (s.of w).Known v → ((s.of w).come m).Known v := by
    rintro v ⟨le, a⟩
    refine ⟨sent ▸ le, ?_⟩
    rw [sent, ended, text]
    simp only [State.ToCome, document]
    exact a.imp (fun a => Nat.le_trans a more) id
  refine h.keeps ((h.sound w).comes hm) text (told ▸ Nat.le_refl _) known ?_ rfl rfl rfl rfl rfl rfl
  intro q hq
  obtain ⟨fresh, toCome, settled⟩ := (h.waiting q hq).2 w
  refine ⟨⟨text.trans fresh.text, known _ fresh.known, told ▸ fresh.told⟩, fun a => ?_, fun a => ?_⟩
  · simpa only [State.ToCome, document] using toCome a
  · simp only [Settled, sent, ended, text]
    exact (settled a).imp (fun a => Nat.le_trans a more) id

theorem Good.hears {s : World Worker} (h : Good s) {w : Worker} {m : Message} {rest : List Message} (e : (s.of w).way = m :: rest)
    (came : (s.of w).Came m) : Good (hear s w m rest) := by
  let o : State := { s.of w with way := rest }
  have sound : (o.hear m).Sound := (h.sound w).hears e came
  have le : m.version ≤ (s.of w).sent := (h.sound w).way m (by rw [e]; exact List.mem_cons_self ..)
  have fine := fun q hq => (h.waiting q hq).2 w
  -- Where the table's part of this worker stays as it is:
  have still : o.hear m = o → Good { s with of := put s.of w (o.hear m) } := fun same =>
    h.keeps sound (by rw [same]) (by rw [same]; exact Nat.le_refl _) (by rw [same]; exact fun _ => id)
      (by rw [same]; exact fun q hq => (fine q hq).of rfl (Nat.le_refl _) (fun _ => id) id id)
      rfl rfl rfl rfl rfl rfl
  cases m with
  | processed v =>
    have more : (s.of w).told ≤ max (s.of w).told v := Nat.le_max_left _ _
    refine h.keeps sound rfl more (fun _ => id) (fun q hq => ?_) rfl rfl rfl rfl rfl rfl
    exact ⟨⟨(fine q hq).1.text, (fine q hq).1.known, Nat.le_trans (fine q hq).1.told more⟩, (fine q hq).2⟩
  | announced v =>
    by_cases latest : o.Latest v
    · have is : o.hear (.announced v) = o.now v true := by simp only [State.hear, latest, ite_true]
      have toCome : (o.now v true).ToCome := ⟨_, rfl, rfl⟩
      have known : ∀ u, (s.of w).Known u → (o.now v true).Known u := fun u k => ⟨k.1, .inr (.inr (.inr (.inr toCome)))⟩
      refine h.keeps sound (by rw [is]; rfl) (by rw [is]; exact Nat.le_refl _) (by rw [is]; exact known) ?_ rfl rfl rfl rfl rfl rfl
      rw [is]
      exact fun q hq => ⟨⟨(fine q hq).1.text, known _ (fine q hq).1.known, (fine q hq).1.told⟩, fun _ => toCome, (fine q hq).2.2⟩
    · exact still (by simp only [State.hear, latest, ite_false])
  | part v =>
    by_cases latest : o.Latest v
    · have is : o.hear (.part v) = o.now v false := by simp only [State.hear, latest, ite_true]
      have none : ¬ (s.of w).ToCome := by
        have orderly := (h.sound w).orderly v
        rw [e] at orderly
        exact fun a => orderly.1 rfl ⟨a, (State.latest_is (h.sound w) le latest).symm⟩
      have known : ∀ u, (s.of w).Known u → (o.now v false).Known u := by
        rintro u ⟨a, b | b | b | b | b⟩
        · exact ⟨a, .inl b⟩
        · exact ⟨a, .inr (.inl b)⟩
        · exact ⟨a, .inr (.inr (.inl b))⟩
        · exact ⟨a, .inr (.inr (.inr (.inl b)))⟩
        · exact absurd b none
      simp only [hear, show State.Latest { s.of w with way := rest } v from latest, ite_true]
      refine h.readied (o := o.hear (.part v)) sound (by rw [is]; rfl) (by rw [is]; exact Nat.le_refl _) (by rw [is]; exact known) ?_
        rfl rfl rfl rfl rfl rfl
      rw [is]
      exact fun q hq => (fine q hq).2.2 fun a => none ((fine q hq).2.1 a)
    · simp only [hear, show ¬ State.Latest { s.of w with way := rest } v from latest, ite_false]
      exact still (by simp only [State.hear, latest, ite_false])
  | whole v =>
    by_cases latest : o.Latest v
    · have is : o.hear (.whole v) = o.now v false := by simp only [State.hear, latest, ite_true]
      have there : ∀ u, (s.of w).Known u → u ≤ (s.of w).whole :=
        fun u k => Nat.le_trans k.1 (State.latest_is (h.sound w) le latest ▸ came)
      simp only [hear, show State.Latest { s.of w with way := rest } v from latest, ite_true]
      refine h.readied (o := o.hear (.whole v)) sound (by rw [is]; rfl) (by rw [is]; exact Nat.le_refl _) ?_ ?_ rfl rfl rfl rfl rfl rfl
      · rw [is]
        exact fun u k => ⟨k.1, .inl (there u k)⟩
      · rw [is]
        exact fun q hq => .inl (there _ (fine q hq).1.known)
    · simp only [hear, show ¬ State.Latest { s.of w with way := rest } v from latest, ite_false]
      exact still (by simp only [State.hear, latest, ite_false])

theorem Good.asks {s : World Worker} (h : Good s) {q : Question Worker} (late : Prop) (fresh : ∀ w, Fresh q (s.of w) w) : Good (ask s late q) := by
  unfold ask
  by_cases none : ∀ w, ¬ (s.of w).ToCome
  · simp only [none, not_false_eq_true, implies_true, ite_true]
    refine ⟨h.sound, h.waiting, h.out, fun g hg => ?_⟩
    rcases List.mem_append.1 hg with hg | hg
    · exact h.given g hg
    · rw [List.mem_singleton.1 hg]
      exact ⟨h.sound, fun _ w => right_of (h.sound w) (fresh w) (settled_of (fresh w) (none w))⟩
  · simp only [none, ite_false]
    refine ⟨h.sound, fun p hp => ?_, h.out, h.given⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.waiting p hp
    · rw [List.mem_singleton.1 hp]
      exact ⟨none, fun w => ⟨fresh w, id, settled_of (fresh w)⟩⟩

theorem Good.asksBack {s : World Worker} (h : Good s) {q : Question Worker} {a b : List (Question Worker)} (e : s.out = a ++ q :: b) :
    Good (askBack { s with out := a ++ b } q) := by
  have mine := h.out q (by rw [e]; simp)
  let t : World Worker := { s with out := a ++ b, handedOn := fun i => s.handedOn i ∧ i ≠ q.id }
  have g : Good t := by
    refine ⟨h.sound, h.waiting, fun p hp => ?_, h.given⟩
    have := h.out p (by
      rw [e]
      rcases List.mem_append.1 hp with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    exact ⟨this.1, fun on => this.2 on.1⟩
  unfold askBack
  by_cases on : s.handedOn q.id
  · simp only [on, true_or, ite_true]
    exact g.asks _ (mine.2 on)
  · by_cases none : ∀ w, ¬ (s.of w).ToCome
    · simp only [none, not_false_eq_true, implies_true, or_true, ite_true, ask]
      refine ⟨g.sound, g.waiting, g.out, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact h.given x hx
      · rw [List.mem_singleton.1 hx]
        exact ⟨h.sound, fun notLate => absurd on notLate⟩
    · simp only [on, none, or_self, ite_false]
      exact ⟨g.sound, g.waiting, g.out, g.given⟩

theorem good {s : World Worker} (h : Reachable s) : Good s := by
  induction h with
  | start h =>
    obtain ⟨of, waiting, _, out, _, given, _, _⟩ := h
    exact ⟨fun w => by rw [of]; exact State.sound_new, by simp [waiting], by simp [out], by simp [given]⟩
  | step _ step h =>
    cases step with
    | «open» w v new => exact h.overtakes (by rw [new]; exact State.sound_opened v)
    | change w u v text later => exact h.overtakes ((h.sound w).changes ((h.sound w).text u text ▸ later))
    | close w => exact h.overtakes (h.sound w).closes
    | «end» w =>
      exact h.stops (h.sound w).ends rfl rfl rfl (fun _ _ => .inr trivial) rfl rfl rfl rfl rfl rfl
    | restart w working =>
      exact h.stops ((h.sound w).again working) rfl rfl rfl (fun v le => .inl (Nat.lt_of_le_of_lt le working)) rfl rfl rfl rfl rfl rfl
    | say w m says => exact h.says says
    | come w m rest e => exact h.comes (by rw [e]; exact List.mem_cons_self ..)
    | hear w m rest e came => exact h.hears e came
    | ask id =>
      have g : Good { ‹World Worker› with asked := id :: (‹World Worker›).asked } :=
        ⟨h.sound, h.waiting, fun q hq => ⟨List.mem_cons_of_mem _ (h.out q hq).1, (h.out q hq).2⟩, h.given⟩
      exact g.asks False fun w => ⟨rfl, (h.sound w).told, Nat.le_refl _⟩
    | handOn id new =>
      refine ⟨h.sound, h.waiting, fun q hq => ?_, h.given⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨List.mem_cons_self .., fun _ w => ⟨rfl, (h.sound w).told, Nat.le_refl _⟩⟩
      · refine ⟨List.mem_cons_of_mem _ (h.out q hq).1, fun on => (h.out q hq).2 (on.resolve_right fun e => new ?_)⟩
        exact e ▸ (h.out q hq).1
    | askBack q a b e => exact h.asksBack e

/-! ## What follows -/

/-- An answer is made from the texts that the client had when it asked. Of a document that it had open, at `v`, no references of a later version are
there; and where the client had been told that `v` is processed, all of `v`'s are, unless its worker had ended by itself. (But for an answer that
would have been the same without the table.) -/
theorem right {s : World Worker} (h : Reachable s) {g : Given Worker} (hg : g ∈ s.given) (notLate : ¬ g.late) (w : Worker) :
    (g.there w).text = g.question.texts w ∧ ∀ v, g.question.texts w = some v →
      (g.there w).newest ≤ v ∧ (g.question.told w = v → (g.there w).whole = v ∧ (g.there w).newest = v ∨ (g.there w).ended) := by
  obtain ⟨sound, right⟩ := (good h).given g hg
  obtain ⟨text, all⟩ := right notLate w
  refine ⟨text, fun v hv => ⟨(all v hv).2, fun told => ?_⟩⟩
  obtain ⟨a, b⟩ := all v hv
  have := (sound w).whole
  rcases a with a | a | a
  · exact .inl ⟨by omega, by omega⟩
  · exact absurd (told ▸ a) (Nat.lt_irrefl _)
  · exact .inr a

/-- A question waits for some worker, and only for such whose references were announced and haven't come. -/
theorem waits_for_something {s : World Worker} (h : Reachable s) {q : Waiting Worker} (hq : q ∈ s.waiting) :
    (∃ w, q.of w) ∧ ∀ w, q.of w → (s.of w).ToCome :=
  ⟨Classical.not_forall_not.1 ((good h).waiting q hq).1, fun w a => (((good h).waiting q hq).2 w).2.1 a⟩

/-- And a worker whose references are to come, once all that it said is heard, still owes them: it said that it would send them, and hasn't. -/
theorem owed {s : World Worker} (h : Reachable s) {w : Worker} (toCome : (s.of w).ToCome) (way : (s.of w).way = []) :
    (s.of w).owes (s.of w).sent := by
  have := ((good h).sound w).owes (s.of w).sent
  rw [way] at this
  exact this ⟨toCome, rfl⟩

/-- Where nothing is to come, nobody waits: a question is answered at once. -/
theorem at_once {s : World Worker} (none : ∀ w, ¬ (s.of w).ToCome) (late : Prop) (q : Question Worker) : (ask s late q).waiting = s.waiting := by
  simp only [ask, none, not_false_eq_true, implies_true, ite_true]

/-- Once the client opens, changes or closes a document, nobody waits any more. -/
theorem overtaken (s : World Worker) (w : Worker) (v : Nat) : (changed s w v).waiting = [] ∧ (closed s w).waiting = [] := ⟨rfl, rfl⟩

/-- Once the references that a worker announced have come, nobody waits for them any more; who waited for these alone is answered. -/
theorem released {s : World Worker} (w : Worker) : (∀ q ∈ (ready s w).waiting, ¬ q.of w) ∧
    ∀ q ∈ s.waiting, (∀ u, q.of u → u = w) → ∃ g ∈ (ready s w).given, g.question = q.toQuestion := by
  refine ⟨fun q hq => ?_, fun q hq alone => ?_⟩
  · obtain ⟨⟨p, _, rfl⟩, _⟩ := mem_ready.1 hq
    exact fun h => h.2 rfl
  · exact ⟨_, mem_ready_given.2 (.inr ⟨q, hq, fun u h => h.2 (alone u h.1), rfl⟩), rfl⟩

/-- Once a worker has ended, nobody waits for it any more. -/
theorem let_go (s : World Worker) (w : Worker) : (∀ q ∈ (ended s w).waiting, ¬ q.of w) ∧ ∀ q ∈ (restarted s w).waiting, ¬ q.of w :=
  ⟨fun q hq => by simpa using (List.mem_filter.1 hq).2, fun q hq => by simpa using (List.mem_filter.1 hq).2⟩

/-! ## Each question is answered once -/

/-- The questions, by what has become of them. -/
def all (s : World Worker) : List Nat :=
  s.given.map (·.question.id) ++ s.overtaken ++ s.inVain ++ s.waiting.map (·.id) ++ s.out.map (·.id)

theorem all_perm (s : World Worker) (n : Nat) :
    (all s).count n = (s.given.map (·.question.id)).count n + s.overtaken.count n + s.inVain.count n + (s.waiting.map (·.id)).count n +
      (s.out.map (·.id)).count n := by
  simp only [all, List.count_append]

theorem split_count {α : Type} (p : α → Bool) (f : α → Nat) (l : List α) (n : Nat) :
    ((l.filter (fun a => ! p a)).map f).count n + ((l.filter p).map f).count n = (l.map f).count n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.map_cons,
      List.count_cons] <;> omega

theorem ready_count (s : World Worker) (w : Worker) (n : Nat) : (all (ready s w)).count n = (all s).count n := by
  have ids : (s.waiting.map (without w)).map (·.id) = s.waiting.map (·.id) := by rw [List.map_map]; rfl
  have := split_count (fun q => decide (Free q)) (·.id) (s.waiting.map (without w)) n
  rw [ids] at this
  simp only [all_perm, ready, List.map_append, List.count_append, List.map_map, Function.comp_def] at this ⊢
  omega

theorem ask_count (s : World Worker) (late : Prop) (q : Question Worker) (n : Nat) :
    (all (ask s late q)).count n = (all s).count n + [q.id].count n := by
  unfold ask
  split <;> simp only [all_perm, List.map_append, List.count_append, List.map_cons, List.map_nil] <;> omega

theorem ask_asked (s : World Worker) (late : Prop) (q : Question Worker) : (ask s late q).asked = s.asked := by
  unfold ask
  split <;> rfl

theorem hear_count (s : World Worker) (w : Worker) (m : Message) (rest : List Message) (n : Nat) :
    (all (hear s w m rest)).count n = (all s).count n := by
  cases m <;> simp only [hear]
  · rfl
  · rfl
  · split
    · exact ready_count _ w n
    · rfl
  · split
    · exact ready_count _ w n
    · rfl

/-- Every question is answered once; or its client is told once that a file has changed, or that a worker has ended; or it still waits, or a worker
has it. None is lost, and none is answered twice. -/
theorem each_once {s : World Worker} (h : Reachable s) : (all s).Perm s.asked := by
  rw [List.perm_iff_count]
  induction h with
  | start h =>
    obtain ⟨_, waiting, _, out, asked, given, overtaken, inVain⟩ := h
    simp [all, waiting, out, asked, given, overtaken, inVain]
  | step _ step h =>
    intro n
    have h := h n
    cases step with
    | «open» w v _ => simp only [all_perm, changed, overtake, List.count_append, List.map_nil, List.count_nil] at h ⊢; omega
    | change w u v _ _ => simp only [all_perm, changed, overtake, List.count_append, List.map_nil, List.count_nil] at h ⊢; omega
    | close w => simp only [all_perm, closed, overtake, List.count_append, List.map_nil, List.count_nil] at h ⊢; omega
    | «end» w =>
      have := split_count (fun q => decide (q.of w)) (·.id) (‹World Worker›).waiting n
      simp only [all_perm, ended, List.count_append] at h ⊢
      omega
    | restart w _ =>
      have := split_count (fun q => decide (q.of w)) (·.id) (‹World Worker›).waiting n
      simp only [all_perm, restarted, List.count_append] at h ⊢
      omega
    | say w m _ => exact h
    | come w m rest _ => exact h
    | hear w m rest _ _ =>
      have : (hear ‹World Worker› w m rest).asked = (‹World Worker›).asked := by cases m <;> simp only [hear] <;> (try split) <;> rfl
      rw [this]
      exact (hear_count _ w m rest n).trans h
    | ask id =>
      rw [ask_count, ask_asked]
      simp only [all_perm, List.count_cons, List.count_nil] at h ⊢
      omega
    | handOn id _ =>
      simp only [all_perm, List.count_cons, List.map_cons] at h ⊢
      omega
    | askBack q a b e =>
      simp only [all_perm, e, List.map_append, List.map_cons, List.count_append, List.count_cons] at h
      unfold askBack
      split
      · rw [ask_count, ask_asked]
        simp only [all_perm, List.map_append, List.count_append, List.count_cons, List.count_nil] at h ⊢
        omega
      · simp only [all_perm, List.map_append, List.count_append, List.count_cons, List.count_nil] at h ⊢
        omega

end ReferencesToCome

#print axioms ReferencesToCome.right
#print axioms ReferencesToCome.waits_for_something
#print axioms ReferencesToCome.owed
#print axioms ReferencesToCome.at_once
#print axioms ReferencesToCome.overtaken
#print axioms ReferencesToCome.released
#print axioms ReferencesToCome.let_go
#print axioms ReferencesToCome.each_once
