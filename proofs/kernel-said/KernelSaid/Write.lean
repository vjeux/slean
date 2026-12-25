import KernelSaid.Walk

/-!
How the kernel writes down what it read (`Fingerprints::name`, `level` and `expr`, engines/slean-kernel/src/fingerprint.rs). Its store has
each name, level and term by a number of its own. The text has those that a constant is made of, each once and its parts before it, in three
sections, and gives them other numbers, in the order of the walk. `write_right`: the entry that a term gets says that term.
-/

namespace KernelSaid

/-- A natural number as the store has it, and as an entry does: one below 2^64, or its digits, 64 bits each, the lowest first. -/
inductive Number where
  | small (n : Nat)
  | big (limbs : List Nat)
  deriving DecidableEq, Repr

/-- What a name, a level or a term says beside its parts. A name's hash is the one that it keeps. (What metadata say isn't written, only that
they're there.) -/
inductive Label where
  | anonymous | str (bytes : List Nat) (hash : Nat) | num (n : Number) (hash : Nat)
  | zero | succ | max | imax | param | levelMVar
  | bvar (i : Nat) | mvar | sort | const | app | lam (info : Nat) | pi (info : Nat) | letE (nondep : Nat)
  | nat (n : Number) | text (bytes : List Nat) | mdata | proj (i : Nat)
  deriving DecidableEq, Repr

inductive Kind where
  | name | level | term
  deriving DecidableEq, Repr

/-- A name, a level or a term, by its number: one of a store, or an entry of a text. -/
abbrev No := Kind × Nat

abbrev Entry := Node Label No

/-- The entries of each section, the last one first. -/
structure Text where
  names : List Entry := []
  levels : List Entry := []
  terms : List Entry := []

def Text.of (t : Text) : Kind → List Entry
  | .name => t.names
  | .level => t.levels
  | .term => t.terms

def Text.push (t : Text) (e : Entry) : Kind → Text
  | .name => { t with names := e :: t.names }
  | .level => { t with levels := e :: t.levels }
  | .term => { t with terms := e :: t.terms }

/-- The entry with the number `n`: the first one has 1. -/
def nth : List Entry → Nat → Option Entry
  | [], _ => none
  | e :: es, n => if n = es.length + 1 then some e else nth es n

/-- What is never written: it has the number 0. -/
def Label.unwritten : Label → Option No
  | .anonymous => some (.name, 0)
  | .zero => some (.level, 0)
  | _ => none

/-- The node of an entry. -/
def Text.at (t : Text) : No → Option Entry
  | (.name, 0) => some ⟨.anonymous, []⟩
  | (.level, 0) => some ⟨.zero, []⟩
  | (k, n) => nth (t.of k) n

/-- What's written so far, and which entry each of the store's names, levels and terms got. -/
structure Written where
  text : Text := {}
  no : List (No × No) := []

abbrev Store := No → Option Entry

mutual
/-- Writes `x` if it isn't written yet, its parts first; its entry. (`depth`: more than terms are nested. The code goes by a stack of its own
instead.) -/
def write (store : Store) : Nat → No → Written → Option (No × Written)
  | 0, _, _ => none
  | depth + 1, x, w =>
    match w.no.lookup x with
    | some n => some (n, w)
    | none => match store x with
      | none => none
      | some o => match o.label.unwritten with
        | some n => if o.parts = [] then some (n, w) else none
        | none => match writeAll store depth o.parts w with
          | none => none
          | some (ns, w) =>
            let n := (x.1, (w.text.of x.1).length + 1)
            some (n, { text := w.text.push ⟨o.label, ns⟩ x.1, no := (x, n) :: w.no })
/-- The same of each of these, the first one first. -/
def writeAll (store : Store) : Nat → List No → Written → Option (List No × Written)
  | _, [], w => some ([], w)
  | depth, x :: xs, w =>
    match write store depth x w with
    | none => none
    | some (n, w) => match writeAll store depth xs w with
      | none => none
      | some (ns, w) => some (n :: ns, w)
end

/-! ### The proof -/

/-- Nothing that's written changes. -/
def Text.Before (s t : Text) : Prop := ∀ n e, s.at n = some e → t.at n = some e

theorem Text.Before.refl (t : Text) : t.Before t := fun _ _ h => h

theorem Text.Before.trans {s t u : Text} (h : s.Before t) (k : t.Before u) : s.Before u := fun n e x => k n e (h n e x)

theorem nth_length : ∀ {es : List Entry} {n e}, nth es n = some e → 0 < n ∧ n ≤ es.length
  | _ :: es, n, e, h => by
    unfold nth at h
    split at h
    · next hn => exact ⟨hn ▸ Nat.succ_pos _, Nat.le_of_eq hn⟩
    · exact ⟨(nth_length h).1, Nat.le_succ_of_le (nth_length h).2⟩

theorem nth_cons {es : List Entry} {e f : Entry} {n} (h : nth es n = some f) : nth (e :: es) n = some f := by
  have := (nth_length h).2
  unfold nth
  rwa [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le this))]

theorem Text.of_push (t : Text) (e : Entry) (k l : Kind) : (t.push e k).of l = if l = k then e :: t.of l else t.of l := by
  cases k <;> cases l <;> rfl

theorem Text.at_written {t : Text} {k : Kind} {n : Nat} {e : Entry} (h : nth (t.of k) n = some e) : t.at (k, n) = some e := by
  have pos := (nth_length h).1
  cases n with
  | zero => exact absurd pos (Nat.lt_irrefl _)
  | succ n => cases k <;> exact h

theorem Text.before_push (t : Text) (e : Entry) (k : Kind) : t.Before (t.push e k) := by
  intro (l, n) f h
  have later : nth (t.of l) n = some f → (t.push e k).at (l, n) = some f := fun h => by
    apply Text.at_written
    rw [Text.of_push]
    split
    · exact nth_cons h
    · exact h
  cases n with
  | zero => cases l with
    | name => exact h
    | level => exact h
    | term => exact later h
  | succ n => cases l <;> exact later h

theorem Text.at_push (t : Text) (e : Entry) (k : Kind) : (t.push e k).at (k, (t.of k).length + 1) = some e := by
  apply Text.at_written
  rw [Text.of_push, ite_eq_left rfl]
  unfold nth
  exact ite_eq_left rfl

/-- An entry says the same whatever is written after it. -/
theorem Stands.later {s t : Text} (h : s.Before t) {n u} (k : Stands s.at n u) : Stands t.at n u := by
  induction k with
  | node there len _ ih => exact .node (h _ _ there) len ih

theorem Same.later {At : Type} {s t : Text} {heap : At → Option (Node Label At)} (h : s.Before t) {n a} (k : Same s.at heap n a) :
    Same t.at heap n a :=
  let ⟨u, l, m⟩ := k
  ⟨u, l.later h, m⟩

theorem mem_of_lookup {x n : No} : ∀ {l : List (No × No)}, l.lookup x = some n → (x, n) ∈ l
  | (y, m) :: l, h => by
    unfold List.lookup at h
    split at h
    · next e => cases h; exact (eq_of_beq e) ▸ .head _
    · exact .tail _ (mem_of_lookup h)

/-- What's true of what is written: the entry that a term got says just what the term does. -/
def Written.Right (store : Store) (w : Written) : Prop := ∀ {x n}, (x, n) ∈ w.no → Same w.text.at store n x

theorem nothing_right {store : Store} : ({} : Written).Right store := fun h => nomatch h

mutual
/-- **What's written for a term says that term,** and all that was written before is as it was. -/
theorem write_right {store : Store} : ∀ {depth x} {v w : Written} {n}, v.Right store → write store depth x v = some (n, w) →
    w.Right store ∧ v.text.Before w.text ∧ Same w.text.at store n x
  | 0, _, _, _, _, _, h => by simp [write] at h
  | depth + 1, x, v, w, n, hv, h => by
    unfold write at h
    split at h
    · next m hm =>
      cases h
      exact ⟨hv, .refl _, hv (mem_of_lookup hm)⟩
    · split at h
      · cases h
      · next o ho =>
        split at h
        · next m hm =>
          split at h
          · next hp =>
            cases h
            obtain ⟨label, parts⟩ := o
            cases hp
            have here : v.text.at n = some ⟨label, []⟩ := by
              cases label <;> first | (cases hm; rfl) | cases hm
            exact ⟨hv, .refl _, .node label [], .node here rfl fun i hi => absurd hi (Nat.not_lt_zero _),
              .node ho rfl fun i hi => absurd hi (Nat.not_lt_zero _)⟩
          · cases h
        · split at h
          · cases h
          · next ns u hu =>
            cases h
            have ⟨ru, vu, len, each⟩ := writeAll_right hv hu
            have uw := u.text.before_push ⟨o.label, ns⟩ x.1
            have new := same_of_parts (u.text.at_push ⟨o.label, ns⟩ x.1) ho rfl len fun c hc => (each c hc).later uw
            refine ⟨fun hy => ?_, vu.trans uw, new⟩
            cases hy with
            | head => exact new
            | tail _ hy => exact (ru hy).later uw
theorem writeAll_right {store : Store} : ∀ {depth xs} {v w : Written} {ns}, v.Right store → writeAll store depth xs v = some (ns, w) →
    w.Right store ∧ v.text.Before w.text ∧ ns.length = xs.length ∧ ∀ c ∈ ns.zip xs, Same w.text.at store c.1 c.2
  | _, [], _, _, _, hv, h => by
    unfold writeAll at h
    cases h
    exact ⟨hv, .refl _, rfl, fun _ h => nomatch h⟩
  | depth, x :: xs, v, w, ns, hv, h => by
    unfold writeAll at h
    split at h
    · cases h
    · next n u hu =>
      split at h
      · cases h
      · next ms w' hw =>
        cases h
        have ⟨ru, vu, one⟩ := write_right hv hu
        have ⟨rw', uw, len, each⟩ := writeAll_right ru hw
        refine ⟨rw', vu.trans uw, congrArg (· + 1) len, fun c hc => ?_⟩
        cases hc with
        | head => exact one.later uw
        | tail _ hc => exact each c hc
end

end KernelSaid
