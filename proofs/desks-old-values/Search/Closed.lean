import Std.Data.HashSet
import Std.Data.HashMap
/-! # What a search has to show

A search through all that can happen may be wrong itself. So what it finds is checked by functions of a few lines, of which it's proved here what their yes means, whatever the search did:

* `isClosed`: the start is among these states, whatever comes next from one of them is among them, too, and none of them is wrong. Then nothing wrong can happen (`nothing_wrong`).
* `leadsTo`: this way, a choice at each step, ends in a wrong state. Then that can happen (`it_can_happen`). -/
namespace Search

variable {S : Type} (nexts : S → List S) (start : S) (wrong : S → Bool)

inductive Reachable : S → Prop where
  | start : Reachable start
  | step {s s' : S} (h : Reachable s) (n : s' ∈ nexts s) : Reachable s'

def isClosed [BEq S] [Hashable S] (all : Std.HashSet S) : Bool :=
  all.contains start && all.toList.all fun s => !wrong s && (nexts s).all all.contains

def leadsTo (s : S) : List Nat → Bool
  | [] => wrong s
  | k :: way => match (nexts s)[k]? with
    | some s' => leadsTo s' way
    | none => false

variable {nexts start wrong}

/-- **Theorem 1.** -/
theorem nothing_wrong [BEq S] [Hashable S] [LawfulBEq S] [LawfulHashable S] {all : Std.HashSet S} (h : isClosed nexts start wrong all = true) {s : S} (r : Reachable nexts start s) :
    wrong s = false := by
  simp only [isClosed, Bool.and_eq_true, List.all_eq_true, Std.HashSet.mem_toList, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  have is_there : s ∈ all := by
    induction r with
    | start => simpa using h.1
    | step _ n ih => simpa using (h.2 _ ih).2 _ n
  exact (h.2 s is_there).1

/-- **Theorem 2.** -/
theorem it_can_happen {way : List Nat} (h : leadsTo nexts wrong start way = true) : ∃ s, Reachable nexts start s ∧ wrong s = true := by
  suffices ∀ s, Reachable nexts start s → leadsTo nexts wrong s way = true → ∃ s, Reachable nexts start s ∧ wrong s = true from this start .start h
  clear h
  induction way with
  | nil => exact fun s r h => ⟨s, r, h⟩
  | cons k way ih =>
    intro s r h
    simp only [leadsTo] at h
    split at h
    · next s' e => exact ih s' (.step r (List.mem_of_getElem? e)) h
    · exact absurd h (by simp)

/-! ## The search itself, of which nothing has to be proved -/

inductive Found (S : Type) where
  /-- All states that there are, and none is wrong. -/
  | all (states : Array S)
  /-- A way to a wrong one. -/
  | way (states : Nat) (choices : List Nat)
  /-- There are more than it was to look at. -/
  | tooMany

def search [BEq S] [Hashable S] (nexts : S → List S) (start : S) (wrong : S → Bool) (most : Nat) : Found S := Id.run do
  -- (each state by its number, and how it was come to: from which one, and by which of its choices)
  let mut seen : Std.HashSet S := (∅ : Std.HashSet S).insert start
  let mut states := #[start]
  let mut before : Array (Nat × Nat) := #[(0, 0)]
  let mut i := 0
  while i < states.size do
    let s := states[i]?.getD start
    if wrong s then
      let mut (way, at_) := (([] : List Nat), i)
      while at_ != 0 do
        let (b, k) := before[at_]!
        way := k :: way
        at_ := b
      return .way states.size way
    for (s', k) in (nexts s).zipIdx do
      if !seen.contains s' then
        if states.size ≥ most then return .tooMany
        seen := seen.insert s'
        states := states.push s'
        before := before.push (i, k)
    i := i + 1
  return .all states

/-- No wrong state can be come to, and that's checked. -/
def never [BEq S] [Hashable S] (nexts : S → List S) (start : S) (wrong : S → Bool) (most : Nat := 2000000) : Bool :=
  match search nexts start wrong most with
  | .all states => isClosed nexts start wrong (.ofArray states)
  | _ => false

/-- One can, and that's checked. -/
def sometimes [BEq S] [Hashable S] (nexts : S → List S) (start : S) (wrong : S → Bool) (most : Nat := 2000000) : Bool :=
  match search nexts start wrong most with
  | .way _ choices => leadsTo nexts wrong start choices
  | _ => false

theorem never_right [BEq S] [Hashable S] [LawfulBEq S] [LawfulHashable S] {nexts : S → List S} {start : S} {wrong : S → Bool} {most : Nat} (h : never nexts start wrong most = true) :
    ∀ s, Reachable nexts start s → wrong s = false := by
  intro s r
  simp only [never] at h
  split at h
  · exact nothing_wrong h r
  · exact absurd h (by simp)

theorem sometimes_right [BEq S] [Hashable S] {nexts : S → List S} {start : S} {wrong : S → Bool} {most : Nat} (h : sometimes nexts start wrong most = true) :
    ∃ s, Reachable nexts start s ∧ wrong s = true := by
  simp only [sometimes] at h
  split at h
  · exact it_can_happen h
  · exact absurd h (by simp)

end Search
