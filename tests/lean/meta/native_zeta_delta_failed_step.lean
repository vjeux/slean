import Lean

/-!
spec 027 FR20: a `let` variable that only a failed step of a unification unfolded is not one its
value depends on (Meta's `SavedState.restore` takes back `zetaDeltaFVarIds`): `letToHave` stores the
`let` as a `have`, and an auxiliary definition takes the variable as a parameter. The output is
reference Lean's.
-/

open Lean Meta

/-- Its argument does not matter: two applications with other arguments are equal once it is
unfolded, after the comparison of the arguments fails. -/
def Q (_ : Nat) : Type := Nat
def Q.mk {n : Nat} (x : Nat) : Q n := x

def f (n : Nat) : (m : Nat) × Q (n + m) :=
  let m := n + 1
  ⟨m, (Q.mk m : Q (m + m))⟩

/-- `m`'s value matters here. -/
def g (n : Nat) : (m : Nat) × Fin (m + 1) :=
  let m := n + 1
  ⟨m, (0 : Fin (n + 2))⟩

axiom P (n m : Nat) : Q (n + m) → Nat → Prop

theorem h (n : Nat) (hp : ∀ m (q : Q (m + m)), ∃ k, P n m q k) : ∃ m q k, P n m q k := by
  let m := n + 1
  have ⟨k, hk⟩ := hp m (Q.mk m)
  exact ⟨m, _, k, hk⟩

def i (n : Nat) (o : Option Nat) : (m : Nat) × Q (n + m) := by
  let m := n + 1
  refine ⟨m, ?_⟩
  exact (match o with | none => Q.mk m | some y => Q.mk y : Q (m + m))

run_meta do
  for n in [``f, ``g, ``h, ``i] do
    let some v := (← getConstInfo n).value? (allowOpaque := true) | return
    match v.find? (·.isLet) with
    | none => logInfo m!"{n}: no let"
    | some l => logInfo m!"{n}: have := {l.letNondep!}"
  let some h := (← getEnv).constants.map₂.toList.find? fun (n, _) => (`h).isPrefixOf n && n != `h | return
  logInfo m!"{h.1} : {h.2.type}"
