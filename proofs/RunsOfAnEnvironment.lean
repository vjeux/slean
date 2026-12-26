/-!
# Values bound together make one environment (`engines/slean-kernel/src/nbe/mod.rs`, spec 014 FR109, FR44)

A closure's environment is a list of values, the newest first. slean's kernel numbers its environments, and equal ones have one number: what it
found for a term goes by that. Where a lambda took five arguments, five environments were made, one over the other, and only the last was ever
asked for. Now the newest values, six at most, lie in one node over a frame or the empty environment, and those that are bound together make one.

This file proves that this environment holds what was pushed (`holds`), that it's the very one that single pushes make (`as_one_by_one`), and that
a look at the `i`th value gives the `i`th (`look_right`), for any table, any values and any order in which they came.

`Table.at` is what the kernel has under a number: a frame's or the empty environment's values (`base`), or a node: `run` over `base`. `one` says that
a node is found by all that it has, never by a hash alone: `push_few` compares the base, the number of values and each value. `there`: a node that isn't
there is made with a new number, and what was there stays (the table only grows), so the model has every node there already.

| here | in the code | as read |
|---|---|---|
| `push` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::push_few` | `242c6cd3` |
| `node`, `there`: made where it isn't there | `engines/slean-kernel/src/nbe/mod.rs` `Vk::push_new` | `e882ee89` |
| `push` of one | `engines/slean-kernel/src/nbe/mod.rs` `Vk::push` | `bad34aef` |
| more than six: a frame is made, by `frame_over_run` as before | `engines/slean-kernel/src/nbe/mod.rs` `Vk::push_past_run` | `5faf0add` |
| `as_one_by_one`: what whoever binds several at once asks for | `engines/slean-kernel/src/nbe/mod.rs` `Vk::push_all` | `e03434a1` |
| `look` | `engines/slean-kernel/src/nbe/mod.rs` `Vk::env_get` | `c3409f3b` |
| `look`, one after the other | `engines/slean-kernel/src/nbe/mod.rs` `Vk::env_next` | `dd62ea7f` |
-/

namespace RunsOfAnEnvironment

variable {V : Type}

/-- What lies under a number: values alone (a frame, or the empty environment), or the newest ones (`run`) over such a one. -/
inductive Node (V : Type) where
  | base (vals : List V)
  | run (new : List V) (over : Nat)

structure Table (V : Type) where
  at' : Nat → Node V
  /-- The number of the node that has just these. -/
  node : List V → Nat → Nat
  there : ∀ new over vals, new ≠ [] → at' over = .base vals → at' (node new over) = .run new over
  /-- A node lies over a frame or the empty environment, never over a node. -/
  over_base : ∀ e new over, at' e = .run new over → new ≠ [] ∧ ∃ vals, at' over = .base vals
  one : ∀ e new over, at' e = .run new over → e = node new over

namespace Table

def under (T : Table V) (e : Nat) : List V := match T.at' e with
  | .base vals => vals
  | .run _ _ => []

/-- The values of the environment `e`, the newest first. -/
def vals (T : Table V) (e : Nat) : List V := match T.at' e with
  | .base vals => vals
  | .run new over => new ++ T.under over

/-- `push_few`: `new` pushed in order (the last one is the newest). -/
def push (T : Table V) (e : Nat) (new : List V) : Nat := match T.at' e with
  | .base _ => T.node new.reverse e
  | .run old over => T.node (new.reverse ++ old) over

/-- `env_get`: the `i`th value, 0 the newest. -/
def look (T : Table V) (e : Nat) (i : Nat) : Option V := match T.at' e with
  | .base vals => vals[i]?
  | .run new over => if i < new.length then new[i]? else (T.under over)[i - new.length]?

/-- **Theorem.** Values pushed together are on top, in order. -/
theorem holds (T : Table V) (e : Nat) (new : List V) (some : new ≠ []) : T.vals (T.push e new) = new.reverse ++ T.vals e := by
  unfold push vals
  cases h : T.at' e with
  | base vals =>
    rw [T.there _ _ _ (by simpa using some) h]
    simp [under, h]
  | run old over =>
    obtain ⟨_, _, b⟩ := T.over_base _ _ _ h
    simp only
    rw [T.there _ _ _ (by simp [some]) b]
    simp

/-- **Theorem.** It's the environment that pushing them one after the other makes. -/
theorem as_one_by_one (T : Table V) : ∀ (new : List V) (e : Nat), new ≠ [] → T.push e new = new.foldl (fun e v => T.push e [v]) e
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | v :: w :: vs, e, _ => by
    have two : T.push e (v :: w :: vs) = T.push (T.push e [v]) (w :: vs) := by
      cases h : T.at' e with
      | base vals =>
        have first : T.push e [v] = T.node [v] e := by simp [push, h]
        rw [first]
        simp [push, h, T.there [v] e _ (by simp) h]
      | run old over =>
        obtain ⟨_, _, b⟩ := T.over_base _ _ _ h
        have first : T.push e [v] = T.node (v :: old) over := by simp [push, h]
        rw [first]
        simp [push, h, T.there (v :: old) over _ (by simp) b]
    rw [two, as_one_by_one T (w :: vs) _ (by simp), List.foldl_cons (l := w :: vs)]

/-- **Theorem.** Two environments of one content over one base are one. -/
theorem one_number (T : Table V) {e e' : Nat} {new over} (h : T.at' e = .run new over) (h' : T.at' e' = .run new over) : e = e' :=
  (T.one _ _ _ h).trans (T.one _ _ _ h').symm

theorem look_right (T : Table V) (e i : Nat) : T.look e i = (T.vals e)[i]? := by
  unfold look vals
  cases T.at' e with
  | base vals => rfl
  | run new over =>
    simp only
    split
    · next h => rw [List.getElem?_append_left h]
    · next h => rw [List.getElem?_append_right (by omega)]

/-- **Control.** There are such tables: this one has the empty environment and a node for each number of values that are all alike. -/
def ofUnits : Table Unit where
  at' e := if e = 0 then .base [] else .run (List.replicate e ()) 0
  node new _ := new.length
  there new over vals some h := by
    have : over = 0 := by false_or_by_contra; simp_all
    subst this
    have : new.length ≠ 0 := by simpa using some
    simp only [this, ite_false, Node.run.injEq, and_true]
    exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
  over_base e new over h := by
    by_cases z : e = 0
    · simp [z] at h
    · simp only [z, ite_false, Node.run.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using z, [], by simp⟩
  one e new over h := by
    by_cases z : e = 0
    · simp [z] at h
    · simp only [z, ite_false, Node.run.injEq] at h
      rw [← h.1, List.length_replicate]

end Table

#print axioms Table.holds
#print axioms Table.as_one_by_one
#print axioms Table.one_number
#print axioms Table.look_right

end RunsOfAnEnvironment
