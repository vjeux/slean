/-!
# What the kernel finds of an environment, found once (`engines/slean-kernel/src/env.rs`, spec 014 FR20, FR29, FR63)

Each question that `Meta` asks the kernel, and each declaration that it's given, began with finding out which of `Nat`, `String`, `Bool` and their operations the environment
has, and whether they have the shapes that the kernel's rules for literals go by: some thirty constants, each looked up with all that belongs to it. That took most of a small
question's time. Now the environment keeps what was found (`Env::builtins`) until one of its constants is another. Which of its constants are a Lean release's own
(`Env::own`, asked by an export's check) has been kept in the same way. And so is which of the operations on numbers are Lean's (`Env::checked`, asked by an export's check, too):
before, each worker asked the kernel for itself whether each of them meets its equations, 1 to 2 ms, and looked for each declaration whether that was still of the same constants.

This file proves:
- `answer_is_of_now`: whatever was added, replaced and hidden, however the store grew, and whoever asked before, what's given is right of the constants as they are now.
  Nobody ever gets what was so before a change. What's right is, of the shapes and of a release's own, what would be found now (`answer_is_what_would_be_found`); and of
  the operations on numbers, that each of those that are said to be Lean's was found to be by a check of these constants, or by its digest.
- `kept_is_found`: where `Env::builtins` gives something, and the check has no constants of its own, the way before (`Vk::find_builtins`) finds the same, whatever this question has
  loaded already or could load. So the shapes come out the same (`same_shapes`). Elsewhere the way before is what runs. (But for a check that sees a part of its environment alone, spec 014 FR116: it
  gets the built-ins of the whole one from whoever makes it, and asks for none of them.)

## What's taken as given

- An environment has one store of terms all its life, which only grows, and a number in it stays what it is. So what was found with a store is found with one that has grown
  (`stays`). For `Env::own` and `Env::checked` the store never grows: only an export's check asks for them, whose store is whole. A question's own terms lie over that store and show
  it as it is.
- `Builtins::of` asks for no name but those in `asked_for` (`reads`). `Env::own` is asked for the same names each time, by `Vk::own` alone.
- What a check says of an operation's equations is right of the environment's constants: it's this kernel's own check, in a session of its own, which has none but these. Of one that
  comes to its bound nothing is said, and then the operation isn't native. So whoever gets an answer of another worker's gets what that one's check has shown.
- A constant changes by `&mut Env` alone, and whoever asks has `&Env`: so nobody asks in the middle of a change, and of several that ask at once one finds it for all
  (`OnceLock`).

| here | in the code | as read |
|---|---|---|
| `Env.has`, and that a change is all that empties `Env.found` | `engines/slean-kernel/src/env.rs` `Env::changes` | `771bd664` |
| `Reached.new`: one that begins with others' constants | `engines/slean-kernel/src/env.rs` `Env::on` | `60973548` |
| `Env.has`: its own, else those that it began with | `engines/slean-kernel/src/env.rs` `Env::get` | `899fd1b7` |
| `Step.add` | `engines/slean-kernel/src/env.rs` `Env::add` | `4c32c42d` |
| the same: that it's a change | `engines/slean-kernel/src/env.rs` `Env::put` | `7969696d` |
| the same, read in place | `engines/slean-kernel/src/env.rs` `Env::add_decl` | `0c449d5b` |
| `Step.replace` | `engines/slean-kernel/src/env.rs` `Env::replace` | `a361a0f4` |
| `Step.hide` | `engines/slean-kernel/src/env.rs` `Env::hide` | `2ec1ccb0` |
| `Step.ask`, `Answer`: a release's own | `engines/slean-kernel/src/env.rs` `Env::own` | `6d79d928` |
| `Step.ask`, `Answer`, and `Walk` | `engines/slean-kernel/src/env.rs` `Env::builtins` | `e695edcd` |
| `Step.ask`: the operations on numbers, by one for all | `engines/slean-kernel/src/env.rs` `Env::checks` | `cf78202c` |
| `Answer` | `engines/slean-kernel/src/env.rs` `Env::checked` | `eef38f6b` |
| who asks that first: a session that begins, with no constants of its own | `engines/slean-kernel/src/nbe/prelude.rs` `Vk::verify_builtins_first` | `6246fa8f` |
| the names, by a store's numbers: kept for good, since those stay (`Looks`) | `engines/slean-kernel/src/env.rs` `Env::names` | `4c64e2ce` |
| that they're all the store's: no number of a session's own | `engines/slean-kernel/src/names.rs` `Names::is_of_base` | `ec80f226` |
| `asked` | `engines/slean-kernel/src/builtins.rs` `asked_for` | `f77f5f6a` |
| `shapes`, which asks for those alone | `engines/slean-kernel/src/builtins.rs` `Builtins::of` | `97fd445e` |
| `related` | `engines/slean-term/src/decl.rs` `ConstantInfo::related` | `ef26b51a` |
| `Finds`, and who asks: with no constants of its own (`alone`) | `engines/slean-kernel/src/nbe/mod.rs` `Vk::find_builtins` | `db63617f` |
| that with a loader the shapes are all; and without one, which operations are found to be Lean's | `engines/slean-kernel/src/nbe/prelude.rs` `Vk::verify_builtins` | `679db1de` |
| `Brings.known` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::ensure_const` | `90cde2a1` |
| `Brings.held`, `Brings.heldFails` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::ensure_slow` | `35616983` |
| `Brings.error`, `Brings.hasNone`, `Brings.loads`, `Brings.loadsFails` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::load_const` | `416924b8` |
| `World.any` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::decl_any` | `655143fc` |
-/

namespace BuiltinsOnce

variable {Store Name Const B : Type}

/-! ## What's kept until a constant is another -/

/-- An environment: the store that its constants' terms are in, the constants, and what was found of them, if anybody asked since the last change. -/
structure Env (Store Name Const B : Type) where
  store : Store
  has : Name → Option Const
  found : Option (Option B)

section Kept

variable [DecidableEq Name] (grows : Store → Store → Prop) (right : Store → (Name → Option Const) → B → Prop)

/-- What's found when it's looked for: something that's right of the constants, or nothing. (The built-ins' shapes give nothing where a constant isn't there, or where the kernel's names
were asked for before the store had them all: that's kept for good, `Env::names`.) -/
def Looks (e : Env Store Name Const B) (a : Option B) : Prop := ∀ b, a = some b → right e.store e.has b

/-- What happens to one, in any order. -/
inductive Step : Env Store Name Const B → Env Store Name Const B → Prop where
  /-- A constant whose name is free. -/
  | add (e) (n : Name) (c : Const) (free : e.has n = none) : Step e { e with has := fun m => if m = n then some c else e.has m, found := none }
  /-- Another constant of a name that's there. -/
  | replace (e) (n : Name) (c : Const) (there : (e.has n).isSome) : Step e { e with has := fun m => if m = n then some c else e.has m, found := none }
  /-- A name whose constant goes: nothing is found by it any more, or what the environment began with (`Env::on`), which had been replaced. -/
  | hide (e) (n : Name) (under : Option Const) : Step e { e with has := fun m => if m = n then under else e.has m, found := none }
  /-- More terms and names are decoded into the store. What was found stays. -/
  | grow (e) (s : Store) (g : grows e.store s) : Step e { e with store := s }
  /-- Somebody asks, and nothing was found since the last change: it's looked for, and kept, also that there's nothing. -/
  | ask (e) (a) (nobody : e.found = none) (is : Looks right e a) : Step e { e with found := some a }

/-- What an environment can be: made empty, or with the constants that it begins with (`Env::on`), and whatever happened to it since. Nothing was found of it yet: what somebody found of the one that has those constants, too,
isn't asked. -/
inductive Reached (s : Store) : Env Store Name Const B → Prop where
  | new (began : Name → Option Const) : Reached s ⟨s, began, none⟩
  | step {e e'} (r : Reached s e) (h : Step grows right e e') : Reached s e'

/-- What whoever asks is given: what's kept, or what he finds. -/
def Answer (e : Env Store Name Const B) (a : Option B) : Prop := e.found = some a ∨ e.found = none ∧ Looks right e a

/-- What's kept is right of the constants as they are now. -/
theorem kept_is_of_now (stays : ∀ s s' has b, grows s s' → right s has b → right s' has b)
    {s : Store} {e : Env Store Name Const B} (r : Reached grows right s e) {b : B} (h : e.found = some (some b)) : right e.store e.has b := by
  induction r with
  | new began => cases h
  | step _ st ih =>
    cases st with
    | add n c free => cases h
    | replace n c there => cases h
    | hide n under => cases h
    | grow s' g => exact stays _ _ _ _ g (ih h)
    | ask a nobody is => exact is b (by simpa using h)

/-- **Whoever is given something is given what's right of the constants as they are now.** -/
theorem answer_is_of_now (stays : ∀ s s' has b, grows s s' → right s has b → right s' has b)
    {s : Store} {e : Env Store Name Const B} (r : Reached grows right s e) {b : B} (h : Answer right e (some b)) : right e.store e.has b := by
  rcases h with h | ⟨_, h⟩
  · exact kept_is_of_now grows right stays r h
  · exact h b rfl

/-- So of what's found by a function, `Builtins::of` and `own::own_of`, it's what that would find now. -/
theorem answer_is_what_would_be_found (find : Store → (Name → Option Const) → Option B)
    (stays : ∀ s s' has b, grows s s' → find s has = some b → find s' has = some b) {s : Store} {e : Env Store Name Const B}
    (r : Reached grows (fun s has b => find s has = some b) s e) {b : B} (h : Answer (fun s has b => find s has = some b) e (some b)) :
    find e.store e.has = some b :=
  answer_is_of_now grows _ stays r h

end Kept

/-! ## What's asked for is there, with all that belongs to it -/

section Walk

variable [DecidableEq Name] (related : Const → List Name)

/-- Those of a list that weren't seen, each once: for which `seen.insert` says so. -/
def unseen (seen : List Name) : List Name → List Name
  | [] => []
  | n :: l => if n ∈ seen then unseen seen l else n :: unseen (n :: seen) l

theorem seen_or_unseen {l seen : List Name} {m : Name} (h : m ∈ l) : m ∈ seen ∨ m ∈ unseen seen l := by
  induction l generalizing seen with
  | nil => cases h
  | cons a l ih =>
    unfold unseen
    split
    · rename_i s
      cases h with
      | head => exact .inl s
      | tail _ h => exact ih h
    · cases h with
      | head => exact .inr (List.mem_cons_self ..)
      | tail _ h =>
        rcases ih (seen := a :: seen) h with h | h
        · cases h with
          | head => exact .inr (List.mem_cons_self ..)
          | tail _ h => exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- The loop in `Env::builtins`: from the names that are left and those that were seen to all that it saw. Where one of them isn't there it gives nothing. -/
inductive Walk (has : Name → Option Const) : List Name → List Name → List Name → Prop
  | done (seen) : Walk has [] seen seen
  | next (left c k seen all) (h : has c = some k)
      (w : Walk has (left ++ unseen seen (related k)) (seen ++ unseen seen (related k)) all) : Walk has (left ++ [c]) seen all

/-- Each of these is there, and so is all that belongs to it. -/
def Closed (has : Name → Option Const) (all : List Name) : Prop := ∀ n ∈ all, ∃ k, has n = some k ∧ ∀ m ∈ related k, m ∈ all

theorem walk_closes {has : Name → Option Const} {left seen all : List Name} (w : Walk related has left seen all)
    (h : ∀ n ∈ seen, n ∈ left ∨ ∃ k, has n = some k ∧ ∀ m ∈ related k, m ∈ seen) :
    (∀ n ∈ seen, n ∈ all) ∧ Closed related has all := by
  induction w with
  | done seen => exact ⟨fun _ h => h, fun n hn => by simpa using h n hn⟩
  | next left c k seen all hc _ ih =>
    have both : ∀ n ∈ seen ++ unseen seen (related k), n ∈ left ++ unseen seen (related k) ∨
        ∃ k', has n = some k' ∧ ∀ m ∈ related k', m ∈ seen ++ unseen seen (related k) := by
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · rcases h n hn with hl | ⟨k', hk, hr⟩
        · rcases List.mem_append.mp hl with hl | hl
          · exact .inl (List.mem_append_left _ hl)
          · have : n = c := by simpa using hl
            subst this
            exact .inr ⟨k, hc, fun m hm => List.mem_append.mpr (seen_or_unseen hm)⟩
        · exact .inr ⟨k', hk, fun m hm => List.mem_append_left _ (hr m hm)⟩
      · exact .inl (List.mem_append_right _ hn)
    obtain ⟨sub, closed⟩ := ih both
    exact ⟨fun n hn => sub n (List.mem_append_left _ hn), closed⟩

end Walk

/-! ## The way before -/

section Before

variable [DecidableEq Name] (related : Const → List Name)

/-- What a question has around it: the environment's constants, the check's own, and a loader, by which a name's constant comes, or none, or an error (`none`). -/
structure World (Name Const : Type) where
  has : Name → Option Const
  own : Name → Option Const
  load : Name → Option (Option Const)

/-- What it did so far: the constants that it loaded (or that there's none), and those whose belongings it has brought. -/
structure Session (Name Const : Type) where
  loaded : Name → Option (Option Const)
  brought : List Name

def Session.loads (s : Session Name Const) (n : Name) (c : Option Const) : Session Name Const :=
  { s with loaded := fun m => if m = n then some c else s.loaded m }

/-- `ensure_const` of one name after the other, up to the first that fails: what the question has then, and whether none failed. -/
inductive Brings (w : World Name Const) : List Name → Session Name Const → Session Name Const → Bool → Prop
  | nil (s) : Brings w [] s s true
  | known {n l s s' r} (h : (s.loaded n).isSome ∨ n ∈ s.brought) (rest : Brings w l s s' r) : Brings w (n :: l) s s' r
  | held {n l s s' s'' r c} (there : (w.own n).or (w.has n) = some c) (its : Brings w (related c) { s with brought := n :: s.brought } s' true)
      (rest : Brings w l s' s'' r) : Brings w (n :: l) s s'' r
  | heldFails {n l s s' c} (there : (w.own n).or (w.has n) = some c) (its : Brings w (related c) { s with brought := n :: s.brought } s' false) :
      Brings w (n :: l) s s' false
  | error {n l s} (gone : (w.own n).or (w.has n) = none) (e : w.load n = none) : Brings w (n :: l) s s false
  | hasNone {n l s s' r} (gone : (w.own n).or (w.has n) = none) (e : w.load n = some none) (rest : Brings w l (s.loads n none) s' r) : Brings w (n :: l) s s' r
  | loads {n l s s' s'' r c} (gone : (w.own n).or (w.has n) = none) (e : w.load n = some (some c)) (its : Brings w (related c) (s.loads n (some c)) s' true)
      (rest : Brings w l s' s'' r) : Brings w (n :: l) s s'' r
  | loadsFails {n l s s' c} (gone : (w.own n).or (w.has n) = none) (e : w.load n = some (some c)) (its : Brings w (related c) (s.loads n (some c)) s' false) :
      Brings w (n :: l) s s' false

/-- The constant of a name: the check's own, the environment's, or a loaded one. -/
def World.any (w : World Name Const) (s : Session Name Const) (n : Name) : Option Const := ((w.own n).or (w.has n)).or (s.loaded n).join

/-- The loop in `find_builtins`: from the names that are to do, and what was found, to what's found at its end. One that can't be brought is none. -/
inductive Finds (w : World Name Const) : List Name → Session Name Const → (Name → Option Const) → (Name → Option Const) → Prop
  | nil (s f) : Finds w [] s f f
  | brought {n l s s' f f' c} (b : Brings related w [n] s s' true) (h : w.any s' n = some c) (rest : Finds w l s' (fun m => if m = n then some c else f m) f') :
      Finds w (n :: l) s f f'
  | isNone {n l s s' f f' ok} (b : Brings related w [n] s s' ok) (h : ok = false ∨ w.any s' n = none) (rest : Finds w l s' f f') : Finds w (n :: l) s f f'

variable {related}

omit [DecidableEq Name] in
theorem held_by_the_environment {w : World Name Const} (alone : ∀ n, w.own n = none) {n : Name} {k : Const} (h : w.has n = some k) : (w.own n).or (w.has n) = some k := by
  rw [alone n, h]; rfl

/-- Nothing is loaded where the environment has it all, and nothing fails. -/
theorem brings_nothing {w : World Name Const} (alone : ∀ n, w.own n = none) {all l : List Name} {s s' : Session Name Const} {r : Bool} (closed : Closed related w.has all)
    (b : Brings related w l s s' r) (sub : ∀ n ∈ l, n ∈ all) : r = true ∧ s'.loaded = s.loaded := by
  have there : ∀ {n l}, (∀ m ∈ n :: l, m ∈ all) → ∃ k, (w.own n).or (w.has n) = some k ∧ ∀ m ∈ related k, m ∈ all := by
    intro n l sub
    obtain ⟨k, hk, hr⟩ := closed n (sub n (List.mem_cons_self ..))
    exact ⟨k, held_by_the_environment alone hk, hr⟩
  induction b with
  | nil s => exact ⟨rfl, rfl⟩
  | known _ _ ih => exact ih fun n hn => sub n (List.mem_cons_of_mem _ hn)
  | held h _ _ ih ih' =>
    obtain ⟨k, hk, hr⟩ := there sub
    cases h.symm.trans hk
    obtain ⟨_, a⟩ := ih hr
    obtain ⟨t, b⟩ := ih' fun n hn => sub n (List.mem_cons_of_mem _ hn)
    exact ⟨t, b.trans a⟩
  | heldFails h _ ih =>
    obtain ⟨k, hk, hr⟩ := there sub
    cases h.symm.trans hk
    cases (ih hr).1
  | error h | hasNone h | loads h | loadsFails h =>
    obtain ⟨k, hk, _⟩ := there sub
    cases h.symm.trans hk

theorem finds_the_environment_s {w : World Name Const} (alone : ∀ n, w.own n = none) {all l : List Name} {s : Session Name Const} {f f' : Name → Option Const}
    (closed : Closed related w.has all)
    (r : Finds related w l s f f') (sub : ∀ n ∈ l, n ∈ all) : ∀ n, (n ∈ l ∨ f n = w.has n) → f' n = w.has n := by
  have any : ∀ {n l}, (∀ m ∈ n :: l, m ∈ all) → ∀ s : Session Name Const, ∃ k, w.has n = some k ∧ w.any s n = some k := by
    intro n l sub s
    obtain ⟨k, hk, _⟩ := closed n (sub n (List.mem_cons_self ..))
    exact ⟨k, hk, by unfold World.any; rw [held_by_the_environment alone hk]; rfl⟩
  induction r with
  | nil s f => exact fun n h => h.resolve_left (by simp)
  | @brought n l s s' f f' c b h rest ih =>
    obtain ⟨k, hk, ha⟩ := any sub s'
    cases h.symm.trans ha
    intro m hm
    refine ih (fun n hn => sub n (List.mem_cons_of_mem _ hn)) m ?_
    by_cases e : m = n
    · subst e; exact .inr (by simp [hk])
    · rcases hm with hm | hm
      · cases hm with
        | head => exact absurd rfl e
        | tail _ hm => exact .inl hm
      · exact .inr (by simp [e, hm])
  | isNone b h rest ih =>
    obtain ⟨k, _, ha⟩ := any sub _
    rcases h with h | h
    · have := (brings_nothing alone closed b (by intro n hn; cases hn with | head => exact sub _ (List.mem_cons_self ..) | tail _ hn => cases hn)).1
      cases h.symm.trans this
    · cases h.symm.trans ha

/-- **Where the walk comes to its end, and the check has no constants of its own, the way before finds of each name that's asked for what the environment has,** whatever the
question had loaded (`s`) and could load. -/
theorem kept_is_found {w : World Name Const} (alone : ∀ n, w.own n = none) {asked all : List Name} {s : Session Name Const} {f : Name → Option Const} (walk : Walk related w.has asked asked all)
    (r : Finds related w asked s (fun _ => none) f) : ∀ n ∈ asked, f n = w.has n := by
  obtain ⟨sub, closed⟩ := walk_closes related walk fun n hn => .inl hn
  exact fun n hn => finds_the_environment_s alone closed r sub n (.inl hn)

/-- So the shapes are the same, which go by the names that are asked for alone. -/
theorem same_shapes {w : World Name Const} (alone : ∀ n, w.own n = none) {asked all : List Name} {s : Session Name Const} {f : Name → Option Const} (shapes : (Name → Option Const) → B)
    (reads : ∀ f g : Name → Option Const, (∀ n ∈ asked, f n = g n) → shapes f = shapes g) (walk : Walk related w.has asked asked all)
    (r : Finds related w asked s (fun _ => none) f) : shapes f = shapes w.has :=
  reads _ _ (kept_is_found alone walk r)

end Before

#print axioms kept_is_of_now
#print axioms answer_is_of_now
#print axioms answer_is_what_would_be_found
#print axioms walk_closes
#print axioms brings_nothing
#print axioms kept_is_found
#print axioms same_shapes

end BuiltinsOnce
