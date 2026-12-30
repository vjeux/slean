/-!
# A list that only grows is read without a lock (`engines/slean-base/src/grows.rs`, spec 010 FR117)

Each category of a grammar has a parser for its antiquotations (`$x:term`). Lean makes it anew whenever somebody parses in that category; it goes by the category's name alone. slean makes
it once for the process and puts it behind the others that it has. What's in the list stays there as it is. So threads that parse at the same time go through it without a lock, and write
nothing: each goes from the first entry on to the one with its own name, and where the list ends it puts its own there. Of two that are at the end at once one makes his entry and the other
waits for that (std's `OnceLock`), then looks at it like at any other. Whoever makes an entry takes it as it is.

**What's to be shown,** for any number of threads and whatever each does between two steps of another one:

* `gets_its_own`: whoever gets a parser gets the one that's made of his own name, as Lean's code makes it;
* `made_once`: no name is there twice, however many ask for it at the same moment;
* `goes_on`: each step brings a thread to its value or one entry on, past an entry that's there: so nobody is on the way for longer than there are categories.

Not here: that a `OnceLock` is set by one thread alone, and that the parser is a function of the name, which `mk_category_antiquot_parser` is. What a thread is given is marked persistent before
anybody sees it: nobody counts who has it, and it's never freed.

| here | in the code | as read |
|---|---|---|
| `step` | `engines/slean-base/src/grows.rs` `Grows::find_or_add` | `889644e3` |
| `asks`, `make` | `ports/slean-lean/src/parser/safe/extension.rs` `category_antiquot_fn` | `74b15e71` |
| `make` | `ports/slean-lean/src/parser/safe/extension.rs` `mk_category_antiquot_parser` | `b555cefa` |
| that what's in the list is never written again | `engines/lean-obj/src/statics.rs` `constant` | `041bb1c5` |
-/

namespace ListThatGrows

variable {Name Value : Type} [DecidableEq Name] (make : Name → Value)

/-- Where a thread is that asks for a name's value: at a place of the list, or done. -/
inductive At (Value : Type) where
  | place (i : Nat)
  | has (v : Value)

/-- What's in the list, and where each of the threads is. -/
structure World (Name Value : Type) where
  list : List (Name × Value)
  at_ : Nat → At Value

variable (asks : Nat → Name)

/-- One step of the thread `t`, of any: it takes the value where the name is its own, goes on where it's another one, and at the end puts its own there. (Of two at the end at once
one puts his there, and the other one, who has waited for that, finds it: his step comes after.) -/
def step (w : World Name Value) (t : Nat) : World Name Value :=
  match w.at_ t with
  | .has _ => w
  | .place i => match w.list[i]? with
    | some (n, v) => { w with at_ := fun u => if u = t then (if n = asks t then .has v else .place (i + 1)) else w.at_ u }
    | none => { list := w.list ++ [(asks t, make (asks t))], at_ := fun u => if u = t then .has (make (asks t)) else w.at_ u }

/-- Any threads, in any order. -/
def run (w : World Name Value) (ts : List Nat) : World Name Value := ts.foldl (step make asks) w

/-- What holds at each moment: each has what is made of its name, no name is there twice, whoever is at a place has met no entry of his own before it, and isn't past the end. -/
structure Right (w : World Name Value) : Prop where
  own : ∀ e ∈ w.list, e.2 = make e.1
  once : (w.list.map (·.1)).Nodup
  has : ∀ t v, w.at_ t = .has v → v = make (asks t)
  met : ∀ t i, w.at_ t = .place i → i ≤ w.list.length ∧ asks t ∉ (w.list.take i).map (·.1)

theorem right_step (w : World Name Value) (r : Right make asks w) (t : Nat) : Right make asks (step make asks w t) := by
  unfold step
  split
  · exact r
  · next i hi =>
    obtain ⟨le, met⟩ := r.met t i hi
    split
    · next n v e =>
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp e
      refine ⟨r.own, r.once, fun u x h => ?_, fun u j h => ?_⟩
      · by_cases hu : u = t
        · subst hu
          simp only [ite_true] at h
          split at h
          · next eq =>
            cases h
            have := r.own (n, v) (e ▸ List.getElem_mem lt)
            simpa [eq] using this
          · cases h
        · simp only [hu, ite_false] at h
          exact r.has u x h
      · by_cases hu : u = t
        · subst hu
          simp only [ite_true] at h
          split at h
          · cases h
          · next ne =>
            cases h
            refine ⟨lt, ?_⟩
            rw [List.take_succ_eq_append_getElem lt, List.map_append, List.mem_append, not_or]
            refine ⟨met, ?_⟩
            simp only [e, List.map_cons, List.map_nil, List.mem_singleton]
            exact fun h => ne h.symm
        · simp only [hu, ite_false] at h
          exact r.met u j h
    · next e =>
      have ge : w.list.length ≤ i := List.getElem?_eq_none_iff.mp e
      have eq : i = w.list.length := Nat.le_antisymm le ge
      subst eq
      rw [List.take_length] at met
      refine ⟨fun x hx => ?_, ?_, fun u x h => ?_, fun u j h => ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact r.own x h
        · simp only [List.mem_singleton] at h
          subst h
          rfl
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨r.once, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact met ha
      · by_cases hu : u = t
        · subst hu
          simp only [ite_true] at h
          cases h
          rfl
        · simp only [hu, ite_false] at h
          exact r.has u x h
      · by_cases hu : u = t
        · subst hu
          simp only [ite_true] at h
          cases h
        · simp only [hu, ite_false] at h
          obtain ⟨a, b⟩ := r.met u j h
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          rwa [List.take_append_of_le_length a]

/-- **Theorem.** Whatever other threads do meanwhile, whoever gets something gets what is made of his own name. -/
theorem gets_its_own (w : World Name Value) (r : Right make asks w) (ts : List Nat) (t : Nat) (v : Value) (h : (run make asks w ts).at_ t = .has v) : v = make (asks t) := by
  have : Right make asks (run make asks w ts) := by
    unfold run
    induction ts generalizing w with
    | nil => exact r
    | cons u ts ih => exact ih _ (right_step make asks w r u) h
  exact this.has t v h

theorem right_run (w : World Name Value) (r : Right make asks w) (ts : List Nat) : Right make asks (run make asks w ts) := by
  unfold run
  induction ts generalizing w with
  | nil => exact r
  | cons u ts ih => exact ih _ (right_step make asks w r u)

/-- **Theorem.** Each name's value is made once: no name is in the list twice, however many ask for it at the same moment. -/
theorem made_once (w : World Name Value) (r : Right make asks w) (ts : List Nat) : ((run make asks w ts).list.map (·.1)).Nodup :=
  (right_run make asks w r ts).once

omit [DecidableEq Name] in
/-- At the start nobody is anywhere but at the first place, and the list is empty. -/
theorem right_start : Right make asks ⟨[], fun _ => .place 0⟩ :=
  ⟨by simp, by simp, by simp, fun _ i h => by cases h; simp⟩

/-- How far a thread is still from its value: nobody goes back, and nobody waits for more than the names that there are. -/
theorem goes_on (w : World Name Value) (t i : Nat) (h : w.at_ t = .place i) :
    (∃ v, (step make asks w t).at_ t = .has v) ∨ (step make asks w t).at_ t = .place (i + 1) ∧ i < w.list.length := by
  unfold step
  simp only [h]
  split
  · next n v e =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp e
    simp only [ite_true]
    split
    · exact .inl ⟨v, rfl⟩
    · exact .inr ⟨rfl, lt⟩
  · exact .inl ⟨make (asks t), by simp⟩

/-- Control: who puts his value there without a look at the entry that came there meanwhile makes a name's twice. -/
theorem without_a_second_look : ∃ (l : List (Nat × Nat)), l = [(7, 7)] ++ [(7, 7)] ∧ ¬ (l.map (·.1)).Nodup := ⟨_, rfl, by decide⟩

#print axioms gets_its_own
#print axioms made_once
end ListThatGrows
