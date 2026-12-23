import Lean
open Lean Meta Elab

/-! `Meta.check` (spec 027 FR66) on terms that aren't type correct, one for each exception that it has, bare and under
binders whose names the messages show; the places where `Meta` itself runs its check: a motive of `rw`, an assignment of
`isDefEq`'s, an answer of instance search; and how many names each takes from the generator. -/

structure P : Prop where
  intro ::
  n : True

def poly.{u} (α : Sort u) : Sort u := α

inductive Pack : Prop
  | mk (n : Nat) : Pack

def nat := mkConst ``Nat
def zero := mkConst ``Nat.zero
def succ (e : Expr) := mkApp (mkConst ``Nat.succ) e

/-- The terms, each with what's wrong with it. -/
def wrong : List (String × Expr) := [
  ("nothing", succ (succ zero)),
  ("a number applied", mkApp zero zero),
  ("an argument of another type", succ (mkConst ``Nat)),
  ("the second of two", mkApp2 (mkConst ``Nat.add) zero (mkConst ``True.intro)),
  ("a constant with no levels", mkConst ``poly),
  ("a constant with two levels", mkApp (mkConst ``poly [Level.one, Level.one]) nat),
  ("a constant that isn't there", succ (mkConst `not.there)),
  ("a binder's type that is no type", .lam `x zero (.bvar 0) .default),
  ("a `∀` over no type", .forallE `x zero nat .default),
  ("a `∀` into no type", .forallE `x nat (.bvar 0) .default),
  ("a `let` of another type", .letE `x nat (mkConst ``True.intro) (.bvar 0) false),
  ("a `have` of another type", .letE `x nat (mkConst ``True.intro) (.bvar 0) true),
  ("a `let`'s type that is no type", .letE `x zero zero (.bvar 0) false),
  ("a value inside a `let`", .letE `x nat (succ (mkConst ``True.intro)) (.bvar 0) false),
  ("a projection out of a proof", .lam `p (mkConst ``Pack) (.proj ``Pack 0 (.bvar 0)) .default),
  ("a projection of no structure", .proj ``P 0 zero),
  ("a field that isn't there", .lam `p (mkConst ``P) (.proj ``P 7 (.bvar 0)) .default),
  ("inside metadata", .mdata {} (succ (mkConst ``True.intro))),
  ("a function before its argument", mkApp (mkApp zero zero) (succ (mkConst ``True.intro)))]

/-- Each of them under binders: `fun (a : Nat) (b : a = a) => let c := a; e` -/
def under (e : Expr) : Expr :=
  .lam `a nat (.lam `b (mkApp3 (mkConst ``Eq [Level.one]) nat (.bvar 0) (.bvar 0))
    (.letE `c nat (.bvar 1) e false) .implicit) .default

def said (x : MetaM Unit) : MetaM Unit := do
  try x; logInfo "fine" catch e => logInfo e.toMessageData

run_meta for (what, e) in wrong do
  logInfo m!"{what}:"
  said (check e)
  said (check (under e))
  let f := .forallE `y nat (.sort 1) .default
  said (check (.lam `f f (.forallE `z (.app (.bvar 0) zero) e .default) .instImplicit))
  logInfo m!"{← isTypeCorrect e} {← isTypeCorrect (under e)}"

/-! At the transparency that's asked for. -/

@[irreducible] def Hidden := Nat
def Seen := Nat

run_meta do
  let f (c : Name) := mkApp (.lam `x (mkConst c) (.bvar 0) .default) zero
  for t in [TransparencyMode.all, .default, .instances, .reducible] do
    logInfo m!"{repr t}"
    said (check (f ``Hidden) t)
    said (check (f ``Seen) t)

/-! What its comparisons assign stays, also where it fails later. -/

run_meta do
  let u ← mkFreshLevelMVar
  let m ← mkFreshExprMVar (some (.sort u)) (userName := `m)
  let e := .lam `x m (succ (.bvar 0)) .default
  check e
  logInfo m!"{← instantiateMVars m} {← instantiateLevelMVars u}"
  let m ← mkFreshExprMVar (some (.sort 1)) (userName := `m)
  said (check (mkApp2 (mkConst ``Nat.add) (mkApp (.lam `x m (.bvar 0) .default) zero) (mkConst ``True.intro)))
  logInfo m!"{← instantiateMVars m}"

/-! Its trace. -/

set_option trace.Meta.check true in
run_meta for (_, e) in wrong.take 4 do said (check e)

/-! Shared parts, a hundred levels deep: each is looked at once. -/

run_meta do
  let rec deep : Nat → Expr → Expr
    | 0, e => e
    | n + 1, e => deep n (mkApp2 (mkConst ``Nat.add) e e)
  said (check (deep 100 zero))
  said (do try check (deep 60 (succ (mkConst ``True.intro))) catch _ => throwError "the last of them is wrong")

/-! `checkApp` and `checkProj`, called by themselves. -/

run_meta do
  said (checkApp (mkConst ``Nat.succ) zero)
  said (checkApp (mkConst ``Nat.succ) (mkConst ``True.intro))
  said (checkApp zero zero)
  withLocalDeclD `p (mkConst ``Pack) fun p => said (checkProj ``Pack 0 p)
  withLocalDeclD `p (mkConst ``P) fun p => said (checkProj ``P 0 p)

/-! Where `Meta` runs it. -/

-- a motive of `rw`
example (n m : Nat) (h : n = m) (v : Fin n) (f : (k : Nat) → Fin k → Prop) (g : f n v) : f m (h ▸ v) := by
  rw [← h]
example (n m : Nat) (h : n = m) (v : Fin n) (p : Fin n → Prop) (q : p v) : p v := by
  rw [h]

-- a value that `isDefEq` gives
run_meta do
  let m ← mkFreshExprMVar (some (.forallE `x nat (.sort 1) .default)) (userName := `f)
  withLocalDeclD `x nat fun x => do
    logInfo m!"{← isDefEq (.app m (succ x)) (mkApp (mkConst ``Fin) (succ x))} {← instantiateMVars m}"

-- an answer of instance search
class Of.{u} (α : Sort u) where
  one : α
instance ofPi.{u, v} {α : Sort u} {β : α → Sort v} [∀ a, Of (β a)] : Of ((a : α) → β a) := ⟨fun _ => Of.one⟩
instance : Of Nat := ⟨1⟩
run_meta do
  let u ← mkFreshLevelMVar
  let α ← mkFreshExprMVar (some (.sort u)) .synthetic (userName := `α)
  let ty := mkApp (mkConst ``Of [.imax u 1]) (.forallE `a α nat .default)
  logInfo m!"{← withReducibleAndInstances (synthInstance? ty)}"

/-! How many names each of these takes from the generator. -/
def counted (what : String) (x : MetaM Unit) : MetaM Unit := do
  let before := (← getNGen).idx
  try x catch _ => pure ()
  logInfo m!"{what}: {(← getNGen).idx - before}"
run_meta do
  let add ← Term.TermElabM.run' <| Term.elabTerm (← `(fun (x y : Nat) => x + y)) none
  let add ← instantiateMVars add
  let all ← Term.TermElabM.run' <| Term.elabTerm (← `(∀ (x y : Nat), x + y = y + x)) none
  let all ← instantiateMVars all
  let lets ← Term.TermElabM.run' <| Term.elabTerm (← `(let a := 1; have b := a; fun (c : Nat) => a + b + c)) none
  let lets ← instantiateMVars lets
  for (n, e) in [("add", add), ("all", all), ("lets", lets)] do
    counted s!"check {n}" (check e)
    counted s!"check {n} again" (check e)
    counted s!"isTypeCorrect {n}" (discard <| isTypeCorrect e)
    counted s!"inferType {n}" (discard <| inferType e)
elab "counting " t:tactic : tactic => do
  let before := (← getNGen).idx
  Tactic.evalTactic t
  logInfo m!"{t}: {(← getNGen).idx - before}"
example (a b c : Nat) (h : a = b) (g : b = c) : a = c := by
  counting rw [h]
  counting rw [g]
example (a b : Nat) (p : Nat → Prop) (h : a = b) (q : p b) : p a := by
  counting rw [h]
  counting exact q
