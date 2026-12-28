import Lean.Meta.DiscrTree.Util
import Lean.Meta.Tactic.Simp.SimpTheorems
/-! # A lemma that takes out another one leaves the trees as they are

A set of `simp` lemmas is two trees and four sets and maps of names. A lemma `← h` that's added takes out `h`, and `h` takes out `← h`, with the definition of that name and all that it's
unfolded by (`eraseFwdIfBwd`, `eraseCore`). All of that is in the names. A tree keeps the lemma, and who meets it there asks the names. (spec 012 FR5)

* **`apart`: the trees go by the lemmas alone that were put in, and the names by the entries alone.** So a file with lemmas that take out others has the trees that any file with these
  lemmas has, and goes on from a running file's (`KeyTrees.lean`, `Nodes.lean`). Its names are made as Lean makes them, one entry after the other, beginning with nothing.
* **`none_taken`: where the names that plain inserts leave have no `h` beside a `← h`, no entry has taken out anything on the way:** then these are Lean's names, and shared as well. It's
  asked of the names at the end and of the lemmas `← h` alone (`Place::may_take_out`, `TakesOut::does`), whichever of the two came first.
* The control, at the end: whoever has each `← h` ask only for what came before it misses the `h` that comes after it.

**Taken for granted:** what a set of names is: `has` after `insert` (`Has`). That `eraseCore` leaves the trees: it's `partial` in Lean, so nothing can be proved of it; the last lines run Lean's own
`addSimpEntry` beside this model, trees and names.

| here | in the code | as read |
|---|---|---|
| `named` | `ports/slean-tables/src/simp.rs` `add_lemma` | `b01a5f86` |
| `names` | `ports/slean-tables/src/simp.rs` `add_entry` | `226c2764` |
| `erase` | `ports/slean-tables/src/simp.rs` `erase_core` | `1922b30c` |
| `Origin.converse` | `ports/slean-tables/src/simp.rs` `converse` | `e2f97b14` |
| `add` | `ports/slean-lean/src/simp/simp_theorems.rs` `add_simp_theorem` | `209bd89b` |
| `apart`, `none_taken`: which of the two is given | `ports/slean-tables/src/lib.rs` `Kind::import` | `bbe4d055` |
-/
namespace TakenOut
open Lean Meta

-- `T`: the trees. `S`: the names of the lemmas, and `R`: the definitions to unfold, what each is unfolded by, and what was taken out.
variable {T S R : Type} (put : SimpTheorem → T → T) (has : Origin → S → Bool) (insert : Origin → S → S) (erase : Origin → S × R → S × R) (other : SimpEntry → R → R)

/-- What adding a lemma does to the names: its converse goes, if it's there (`eraseFwdIfBwd`), and it comes. -/
def named (o : Origin) (n : S × R) : S × R :=
  let n := match o.converse with
    | some c => if has c n.1 then erase c n else n
    | none => n
  (insert o n.1, n.2)

/-- What an entry does to them. -/
def names (n : S × R) : SimpEntry → S × R
  | .thm l => named has insert erase l.origin n
  | e => (n.1, other e n.2)

/-- Lean's `addSimpEntry`. -/
def add (d : T × S × R) (e : SimpEntry) : T × S × R :=
  (match e with | .thm l => put l d.1 | _ => d.1, names has insert erase other d.2 e)

/-- The lemmas among these entries. -/
def lemmas (E : List SimpEntry) : List SimpTheorem := E.filterMap fun
  | .thm l => some l
  | _ => none

/-- **Theorem.** The trees go by the lemmas alone, and the names by the entries alone, whatever's in the trees. -/
theorem apart (E : List SimpEntry) (d : T × S × R) :
    E.foldl (add put has insert erase other) d = ((lemmas E).foldl (fun t l => put l t) d.1, E.foldl (names has insert erase other) d.2) := by
  induction E generalizing d with
  | nil => rfl
  | cons e E ih => rw [List.foldl_cons, ih]; cases e <;> rfl

/-! ## Where nothing is taken out -/

/-- The names by inserts alone. -/
def plain (n : S × R) : SimpEntry → S × R
  | .thm l => (insert l.origin n.1, n.2)
  | e => (n.1, other e n.2)

/-- What a set is. -/
def Has : Prop := ∀ a b s, has a (insert b s) = (b == a || has a s)

/-- A lemma from right to left, `← h`. -/
def back : Origin → Bool
  | .decl _ _ inv => inv
  | _ => false

theorem name_eq {a b : Name} : (a == b) = true ↔ a = b := by simp

/-- A lemma and its converse, whichever of the two it's asked of. -/
theorem converse_swap {a b c : Origin} (h : a.converse = some c) (e : (b == c) = true) : ∃ d, b.converse = some d ∧ (a == d) = true ∧ back a = !back b := by
  match a, h with
  | .decl n p i, h =>
    simp only [Origin.converse, Option.some.injEq] at h
    subst h
    match b, e with
    | .decl m q j, e =>
      have e : (m == n && j == !i) = true := e
      rw [Bool.and_eq_true, name_eq, beq_iff_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨.decl m q (!!i), rfl, ?_, by simp [back]⟩
      show (m == m && i == !!i) = true
      simp

variable {has insert}

/-- What's there stays there. -/
theorem stays (H : Has has insert) (E : List SimpEntry) (n : S × R) (a : Origin) (h : has a n.1 = true) : has a (E.foldl (plain insert other) n).1 = true := by
  induction E generalizing n with
  | nil => exact h
  | cons e E ih =>
    refine ih _ ?_
    cases e with
    | thm l =>
      show has a (insert l.origin n.1) = true
      rw [H, h, Bool.or_true]
    | toUnfold => exact h
    | toUnfoldThms => exact h

/-- What's there came with one of the entries. -/
theorem has_same (H : Has has insert) (none : S) (empty : ∀ a, has a none = false) (E : List SimpEntry) (r : R) (a : Origin)
    (h : has a (E.foldl (plain insert other) (none, r)).1 = true) : ∃ l, SimpEntry.thm l ∈ E ∧ (l.origin == a) = true := by
  suffices ∀ (E : List SimpEntry) (n : S × R), has a (E.foldl (plain insert other) n).1 = true → has a n.1 = true ∨ ∃ l, SimpEntry.thm l ∈ E ∧ (l.origin == a) = true by
    rcases this E _ h with h | h
    · rw [empty] at h; cases h
    · exact h
  intro E
  induction E with
  | nil => exact fun _ h => .inl h
  | cons e E ih =>
    intro n h
    rcases ih _ h with h | ⟨l, hl, e⟩
    · cases e with
      | thm l =>
        rw [plain, H, Bool.or_eq_true] at h
        exact h.elim (fun h => .inr ⟨l, List.mem_cons_self .., h⟩) .inl
      | toUnfold => exact .inl h
      | toUnfoldThms => exact .inl h
    · exact .inr ⟨l, List.mem_cons_of_mem _ hl, e⟩

/-- **Theorem.** If the names that inserts alone leave have the converse of none of the lemmas `← h`, no entry took out anything, and those are Lean's names. -/
theorem none_taken (H : Has has insert) (none : S) (empty : ∀ a, has a none = false) (r : R) (E : List SimpEntry)
    (asked : ∀ l, SimpEntry.thm l ∈ E → back l.origin = true → ∀ c, l.origin.converse = some c → has c (E.foldl (plain insert other) (none, r)).1 = false) :
    E.foldl (names has insert erase other) (none, r) = E.foldl (plain insert other) (none, r) := by
  -- the entries from some place on, `A` being those before
  suffices ∀ (B A : List SimpEntry), A ++ B = E → B.foldl (names has insert erase other) (A.foldl (plain insert other) (none, r)) = E.foldl (plain insert other) (none, r) from this E [] rfl
  intro B
  induction B with
  | nil => intro A h; rw [List.append_nil] at h; subst h; rfl
  | cons e B ih =>
    intro A h
    have next : names has insert erase other (A.foldl (plain insert other) (none, r)) e = (A ++ [e]).foldl (plain insert other) (none, r) := by
      rw [List.foldl_append]
      show _ = plain insert other _ e
      cases e with
      | toUnfold => rfl
      | toUnfoldThms => rfl
      | thm l =>
        show named has insert erase l.origin _ = (insert l.origin _, _)
        rw [named]
        cases hc : l.origin.converse with
        | none => rfl
        | some c =>
          simp only
          have mem : SimpEntry.thm l ∈ E := by rw [← h]; simp
          -- its converse isn't there: else the one of the two that's from right to left would find the other at the end
          have absent : has c (A.foldl (plain insert other) (none, r)).1 = false := by
            cases there : has c (A.foldl (plain insert other) (none, r)).1 with
            | false => rfl
            | true =>
              exfalso
              have later : ∀ a, has a (A.foldl (plain insert other) (none, r)).1 = true → has a (E.foldl (plain insert other) (none, r)).1 = true := by
                intro a ha
                rw [← h, List.foldl_append]
                exact stays other H _ _ a ha
              cases b : back l.origin with
              | true => exact absurd (later c there) (by rw [asked l mem b c hc]; decide)
              | false =>
                obtain ⟨k, hk, e⟩ := has_same other H none empty A r c there
                obtain ⟨d, hd, same, turned⟩ := converse_swap hc e
                have kE : SimpEntry.thm k ∈ E := by rw [← h]; exact List.mem_append_left _ hk
                have kb : back k.origin = true := by rw [b] at turned; simpa using turned.symm
                have := asked k kE kb d hd
                -- `l` itself comes now, and it's what `k` asks for
                have here : has d (E.foldl (plain insert other) (none, r)).1 = true := by
                  rw [← h, List.foldl_append, List.foldl_cons]
                  refine stays other H _ _ d ?_
                  show has d (insert l.origin _) = true
                  rw [H, same, Bool.true_or]
                rw [this] at here; cases here
          rw [absent]; rfl
    rw [List.foldl_cons, next]
    exact ih _ (by rw [List.append_assoc]; exact h)

/-! ## Lean's own beside this -/

/-- `SimpTheorems` without its trees: what `names` changes. -/
abbrev Rest := PHashSet Name × PHashSet Origin × PHashMap Name (Array Name)

/-- `eraseCore`, by the names alone. (`some n`: as deep as what a definition is unfolded by leads.) -/
def eraseNames : Nat → Origin → PHashSet Origin × Rest → PHashSet Origin × Rest
  | n, o, (lemmas, unfold, erased, by_) =>
    let (lemmas, erased) := (lemmas.erase o, erased.insert o)
    match o, n with
    | .decl d .., n + 1 =>
      let unfold := unfold.erase d
      match by_.find? d with
      | some thms => thms.foldl (init := (lemmas, unfold, erased, by_)) fun s t => eraseNames n (.decl t true false) s
      | none => (lemmas, unfold, erased, by_)
    | .decl d .., 0 => (lemmas, unfold.erase d, erased, by_)
    | _, _ => (lemmas, unfold, erased, by_)

def others : SimpEntry → Rest → Rest
  | .toUnfold n, (unfold, erased, by_) => (unfold.insert n, erased, by_)
  | .toUnfoldThms n thms, (unfold, erased, by_) => (unfold, erased, by_.insert n thms)
  | _, r => r

/-- The model with Lean's own containers and trees. -/
def model (E : List SimpEntry) : (SimpTheoremTree × SimpTheoremTree) × PHashSet Origin × Rest :=
  let put (l : SimpTheorem) (t : SimpTheoremTree × SimpTheoremTree) := if l.post then (t.1, t.2.insertKeyValue l.keys l) else (t.1.insertKeyValue l.keys l, t.2)
  E.foldl (add put (fun o s => s.contains o) (fun o s => s.insert o) (eraseNames 9) others) ((.empty, .empty), {}, {}, {}, {})

/-- All that a walk over a tree meets, and over the names, in the order in which it does. -/
def ofTree (t : SimpTheoremTree) : List String := (t.fold (init := #[]) fun out keys l => out.push s!"{keys.size} {keys.toList.map (·.format)} {l.origin.key} {l.priority}").toList
def ofNames (n : PHashSet Origin × Rest) : List (List String) :=
  let origin | .decl n p i => s!"{n} {p} {i}" | o => s!"{o.key}"
  [(n.1.fold (init := #[]) fun out o => out.push (origin o)).toList, (n.2.1.fold (init := #[]) fun out n => out.push s!"{n}").toList,
    (n.2.2.1.fold (init := #[]) fun out o => out.push (origin o)).toList, (n.2.2.2.foldl (init := #[]) fun out n ts => out.push s!"{n} {ts}").toList]

/-- Entries by chance: lemmas from left to right and back, before the subterms and after them, of few names, definitions to unfold, and lemmas that some are unfolded by, others of these
among them, but none in a circle: Lean's `eraseCore` doesn't end there. -/
def chance (g : StdGen) (n : Nat) : List SimpEntry × StdGen := Id.run do
  let mut (g, all) := (g, [])
  for i in [0:n] do
    let (d, g1) := randNat g 0 11
    let (what, g2) := randNat g1 0 7
    let (other, g3) := randNat g2 0 11
    let (post, g4) := randBool g3
    g := g4
    let named (k : Nat) := Name.num `c k
    all := (match what with
      | 0 => .toUnfold (named d)
      | 1 => .toUnfoldThms (named d) (if d = 0 then #[] else #[named (other % d), .num `by i])
      | _ => .thm { keys := #[.const (.num `s (other % 3)) 1, .star], proof := .const (named d) [], priority := i, post, origin := .decl (named d) post (what < 4), rfl := false }) :: all
  return (all, g)

/-- How many of `n` lists of entries have another set in Lean, how many took out something, and how many of these `none_taken` would have asked for: all of them. -/
def tried (n seed : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let mut g := mkStdGen seed
  let mut (bad, taken, asked, early) := (0, 0, 0, 0)
  for i in [0:n] do
    let (E, g') := chance g (1 + i % 25)
    g := g'
    let d := E.foldl (fun (d : SimpTheorems) e => d.addSimpEntry e) {}
    let m := model E
    unless ofTree d.pre == ofTree m.1.1 && ofTree d.post == ofTree m.1.2 && ofNames (d.lemmaNames, d.toUnfold, d.erased, d.toUnfoldThms) == ofNames m.2 do bad := bad + 1
    let there := (lemmas E).map (·.origin)
    let asks (names : List Origin) (o : Origin) := back o && o.converse.any fun c => names.any (· == c)
    if !d.erased.isEmpty then
      taken := taken + 1
      if there.any (asks there) then asked := asked + 1
      -- (the control: each `← h` asks only for what came before it)
      let before := (List.range there.length).any fun i => there[i]?.any (asks (there.take i))
      if before then early := early + 1
  return (bad, taken, asked, early)

#eval tried 3000 5
#guard let (bad, taken, asked, early) := tried 3000 5; bad == 0 && taken > 1000 && asked == taken && early < taken

#print axioms apart
#print axioms none_taken
end TakenOut
