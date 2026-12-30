/-!
# A worker's tables begin as zeros (`engines/slean-kernel/src/nbe/mod.rs`, spec 014 FR48, spec 006 FR19)

A worker of the kernel has five tables in which each key goes to one slot. A slot has the last key that was put there, with what's known of it, and whoever asks for a key is given that
if the slot has just his key. An empty slot had a key that nobody asks for (`u32::MAX`). So all of the five were written before the worker checked anything, 0.9 MiB. Now they begin as
zeroed memory, which the system gives a page at a time, as it's written. But then a slot that nobody has written says that it has something: 0, for the key of zeros.

This file proves that nobody is ever given that. `as_if_empty`: where the key that a slot begins with is never one that's asked for there, each question is answered as in a table whose
slots were empty at first, whatever was put and emptied before it, in whatever order. And each of the five tables is such a one:

- `eval_open`: a term's value in an environment. It's asked for in the empty one, 0, never: that's `eval_closed`'s.
- `eval_closed`: a term's value in the empty environment. The term 0 is asked for as any other. But a term's slot goes by its number, so that's in the first slot, and just that
  one begins with `u32::MAX`, which is no term's number.
- `inst_cache`: what a function's value gives for an argument. The value 0 is `Nat` in every session, and no function.
- `trim_cache`: what a term keeps of an environment, by the set of variables that it reads there. That's asked for a term with a loose variable, which reads one: so it isn't 0. (And
  the number of a set that's too large for a word has a bit of its own, the 63rd.)
- `support_cache`: the variables that a term reads. By the term's number again, and the first slot begins as `eval_closed`'s does.

| here | in the code | as read |
|---|---|---|
| the tables' slots at first: `zeros`, and `firstIsNobodys` of two | `engines/slean-kernel/src/nbe/mod.rs` `Buffers::with` | `1f48512c` |
| that each other slot is zeros | `engines/slean-kernel/src/nbe/mod.rs` `table` | `18708024` |
| `Op.empty` | `engines/slean-kernel/src/nbe/mod.rs` `Dirty::clear` | `7ff8b64b` |
| that it gives a slot `u32::MAX`; and that the first value of a session is `Nat` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::start_session` | `248ed9c3` |
| `get` of `eval_open` and `eval_closed`, and which of them is asked | `engines/slean-kernel/src/nbe/eval.rs` `Vk::eval_node` | `2b05b75d` |
| `Op.put` there | `engines/slean-kernel/src/nbe/eval.rs` `Vk::eval_slow` | `fa7eed91` |
| `get` of `inst_cache` | `engines/slean-kernel/src/nbe/eval.rs` `Vk::inst` | `34e7b5cc` |
| `Op.put` there | `engines/slean-kernel/src/nbe/eval.rs` `Vk::inst_miss` | `85675896` |
| `get` of `trim_cache`, and that nobody asks for a closed term; `Op.put` there | `engines/slean-kernel/src/nbe/mod.rs` `Vk::trim_node` | `6a898958` |
| the same, for a set that's too large for a word | `engines/slean-kernel/src/nbe/mod.rs` `Vk::trim_wide` | `fd627ebc` |
| `get` and `Op.put` of `support_cache` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::support_slow` | `153451a9` |
-/

namespace TablesBeginAsZeros

variable {Slot Key V : Type} [DecidableEq Slot] [DecidableEq Key]

/-- What each slot has: a key, and what's known of it. -/
abbrev Slots (Slot Key V : Type) : Type := Slot → Key × V

/-- What's done with a table: something is put for a key, over what that key's slot has; and a slot is emptied, which gives it a key that's nobody's, and leaves it whatever value. -/
inductive Op (Slot Key V : Type) where
  | put (k : Key) (v : V)
  | empty (s : Slot) (v : V)

/-- A table after that. -/
def does (goes : Key → Slot) (nobodys : Key) (t : Slots Slot Key V) : Op Slot Key V → Slots Slot Key V
  | .put k v => fun s => if s = goes k then (k, v) else t s
  | .empty e v => fun s => if s = e then (nobodys, v) else t s

/-- What it gives whoever asks for a key. -/
def get (goes : Key → Slot) (t : Slots Slot Key V) (k : Key) : Option V := if (t (goes k)).1 = k then some (t (goes k)).2 else none

omit [DecidableEq Key] in
/-- Two tables with which the same was done have the same in each slot, or what they began with. -/
theorem same_or_as_at_first (goes : Key → Slot) (nobodys : Key) (ops : List (Op Slot Key V)) (t u : Slots Slot Key V) (s : Slot) :
    ops.foldl (does goes nobodys) t s = ops.foldl (does goes nobodys) u s ∨
      ops.foldl (does goes nobodys) t s = t s ∧ ops.foldl (does goes nobodys) u s = u s := by
  induction ops generalizing t u with
  | nil => exact .inr ⟨rfl, rfl⟩
  | cons o ops ih =>
    rcases ih (does goes nobodys t o) (does goes nobodys u o) with h | ⟨ht, hu⟩
    · exact .inl h
    · simp only [List.foldl_cons]
      rw [ht, hu]
      cases o with
      | put k v => by_cases h : s = goes k <;> simp [does, h]
      | empty e v => by_cases h : s = e <;> simp [does, h]

/-- **Where no slot begins with a key that's asked for there, a table answers as one that began empty,** whatever was done with it. -/
theorem as_if_empty (goes : Key → Slot) (nobodys : Key) (asked : Key → Prop) (first : Slots Slot Key V) (nobody : ¬ asked nobodys)
    (others : ∀ k, asked k → (first (goes k)).1 ≠ k) (ops : List (Op Slot Key V)) {k : Key} (h : asked k) (v : V) :
    get goes (ops.foldl (does goes nobodys) first) k = get goes (ops.foldl (does goes nobodys) fun _ => (nobodys, v)) k := by
  unfold get
  rcases same_or_as_at_first goes nobodys ops first (fun _ => (nobodys, v)) (goes k) with e | ⟨e, e'⟩
  · rw [e]
  · have nobodys_is_not : nobodys ≠ k := fun is => nobody (is ▸ h)
    simp [e, e', others k h, nobodys_is_not]

/-! ## The five

A number has 32 bits. A key's slot is some function of it, which only matters where the key is a term's number. -/

/-- `u32::MAX`: no term, value or environment has that number. -/
def none32 : Nat := 2 ^ 32 - 1

/-- A slot of zeros. -/
def zeros {Slot Key V : Type} (z : Key) (v : V) : Slots Slot Key V := fun _ => (z, v)

/-- One whose first slot has a key that's nobody's. -/
def firstIsNobodys {Key V : Type} (nobodys z : Key) (v : V) : Slots Nat Key V := fun s => if s = 0 then (nobodys, v) else (z, v)

/-- `eval_open`, by term, environment and universe levels: asked for no term in the environment 0. -/
theorem eval_open (goes : Nat × Nat × Nat → Slot) (ops : List (Op Slot (Nat × Nat × Nat) Nat)) {e env sub : Nat} (term : e < none32) (env0 : env ≠ 0) :
    get goes (ops.foldl (does goes (none32, 0, 0)) (zeros (0, 0, 0) 0)) (e, env, sub) =
      get goes (ops.foldl (does goes (none32, 0, 0)) fun _ => ((none32, 0, 0), 0)) (e, env, sub) :=
  as_if_empty goes _ (fun k => k.1 < none32 ∧ k.2.1 ≠ 0) _ (fun h => Nat.lt_irrefl _ h.1) (fun _ h is => h.2 (by rw [← is]; rfl)) ops ⟨term, env0⟩ 0

/-- `eval_closed`, by term and universe levels: the slot is the term's number modulo how many there are. -/
theorem eval_closed (n : Nat) (ops : List (Op Nat (Nat × Nat) Nat)) {e sub : Nat} (term : e < none32) :
    get (fun k => k.1 % n) (ops.foldl (does (fun k => k.1 % n) (none32, 0)) (firstIsNobodys (none32, 0) (0, 0) 0)) (e, sub) =
      get (fun k => k.1 % n) (ops.foldl (does (fun k => k.1 % n) (none32, 0)) fun _ => ((none32, 0), 0)) (e, sub) := by
  refine as_if_empty _ _ (fun k => k.1 < none32) _ (Nat.lt_irrefl _) (fun k h is => ?_) ops term 0
  unfold firstIsNobodys at is
  split at is
  · exact Nat.lt_irrefl _ ((congrArg Prod.fst is : none32 = k.1) ▸ h)
  · rename_i no
    exact no (by rw [← is]; exact Nat.zero_mod n)

/-- `inst_cache`, by function and argument: the value 0 is no function. -/
theorem inst_cache (goes : Nat × Nat → Slot) (ops : List (Op Slot (Nat × Nat) Nat)) {f x : Nat} (value : f < none32) (isFunction : f ≠ 0) :
    get goes (ops.foldl (does goes (none32, 0)) (zeros (0, 0) 0)) (f, x) = get goes (ops.foldl (does goes (none32, 0)) fun _ => ((none32, 0), 0)) (f, x) :=
  as_if_empty goes _ (fun k => k.1 < none32 ∧ k.1 ≠ 0) _ (fun h => Nat.lt_irrefl _ h.1) (fun _ h is => h.2 (by rw [← is]; rfl)) ops ⟨value, isFunction⟩ 0

/-- `trim_cache`, by environment and the variables that are read of it: asked for no term that reads none. -/
theorem trim_cache (goes : Nat × Nat → Slot) (ops : List (Op Slot (Nat × Nat) Nat)) {env reads : Nat} (isEnv : env < none32) (some' : reads ≠ 0) :
    get goes (ops.foldl (does goes (none32, 0)) (zeros (0, 0) 0)) (env, reads) =
      get goes (ops.foldl (does goes (none32, 0)) fun _ => ((none32, 0), 0)) (env, reads) :=
  as_if_empty goes _ (fun k => k.1 < none32 ∧ k.2 ≠ 0) _ (fun h => Nat.lt_irrefl _ h.1) (fun _ h is => h.2 (by rw [← is]; rfl)) ops ⟨isEnv, some'⟩ 0

/-- `support_cache`, by term. -/
theorem support_cache (n : Nat) (ops : List (Op Nat Nat Nat)) {e : Nat} (term : e < none32) :
    get (· % n) (ops.foldl (does (· % n) none32) (firstIsNobodys none32 0 0)) e = get (· % n) (ops.foldl (does (· % n) none32) fun _ => (none32, 0)) e := by
  refine as_if_empty _ _ (· < none32) _ (Nat.lt_irrefl _) (fun k h is => ?_) ops term 0
  unfold firstIsNobodys at is
  split at is
  · exact Nat.lt_irrefl _ (is ▸ h)
  · rename_i no
    exact no (by rw [← is]; exact Nat.zero_mod n)

/-- Why the first slot of `eval_closed` can't begin as the others: the term 0 would be given a value that nobody found. -/
example : get (fun k : Nat × Nat => k.1 % 4) (zeros (0, 0) 0) (0, 0) = some 0 := rfl

#print axioms same_or_as_at_first
#print axioms as_if_empty
#print axioms eval_open
#print axioms eval_closed
#print axioms inst_cache
#print axioms trim_cache
#print axioms support_cache

end TablesBeginAsZeros
