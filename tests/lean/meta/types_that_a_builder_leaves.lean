import Lean
/-!
spec 027 FR67: what a function of `Lean.Meta.AppBuilder` leaves in `Meta`'s cache of types, those that it asked for on its way. A
later question finds them there and takes fewer names, so they belong to the answer like the names that it took itself. Each
function is asked with an empty cache, asked again, and with what the calls before it left.
-/
open Lean Meta Elab Term
set_option maxHeartbeats 0

inductive Vect (α : Type) : Nat → Type
  | nil : Vect α 0
  | cons (n : Nat) (a : α) (v : Vect α n) : Vect α (n + 1)

def variables : List (String × String) := [
  ("α", "Type"), ("β", "Type"), ("a", "α"), ("b", "α"), ("c", "α"), ("d", "β"), ("f", "α → β"), ("g", "α → β"),
  ("F", "(n : Nat) → Fin (n + 1)"), ("G", "(n : Nat) → Fin (n + 1)"), ("hab", "a = b"), ("hbc", "b = c"), ("hαβ", "α = β"),
  ("had", "HEq a d"), ("hda", "HEq d a"), ("hab'", "HEq a b"), ("hfg", "f = g"), ("hFG", "F = G"), ("p", "Prop"), ("q", "Prop"),
  ("hp", "p"), ("hnp", "¬ p"), ("hpq", "p = q"), ("hpt", "p = True"), ("n", "Nat"),
  ("hv", "Vect.cons 0 n .nil = Vect.cons 0 1 .nil"), ("hP", "∀ x : α, p = q"), ("hId", "id (a = b)")]

/-- Terms made of these: proofs whose types aren't known by a look. -/
def made : List String := ["rfl", "Eq.refl a", "fun x : α => x", "fun x : α => f x", "True.intro", "(3 : Nat)", "congrArg f hab",
  "congrFun hfg a", "Eq.trans hab hbc", "Eq.symm hab", "congr hfg hab", "heq_of_eq hab", "(fun h : a = b => h) hab",
  "(let h := hab; h : a = b)", "congrArg (fun x => (x, x)) hab", "Eq.trans (Eq.symm hab) (Eq.trans hab hbc)", "of_eq_true hpt"]

def parsed (s : String) : TermElabM Syntax := do ofExcept <| Parser.runParserCategory (← getEnv) `term s

partial def withTerms (k : Array Expr → MetaM Unit) : TermElabM Unit := go variables #[]
where
  go (l : List (String × String)) (ts : Array Expr) : TermElabM Unit := do
    match l with
    | (n, ty) :: l => withLocalDeclD (.mkSimple n) (← instantiateMVars (← elabType (← parsed ty))) fun x => go l (ts.push x)
    | [] =>
      let mut ts := ts
      for m in made do
        let e ← withoutErrToSorry <| elabTerm (← parsed m) none
        synthesizeSyntheticMVarsNoPostponing
        ts := ts.push (← instantiateMVars e)
      k (ts.push (← mkFreshExprMVar ts[0]!))

/-- The types that the cache holds. (It's a map alone, one that can be asked for its entries or, since `BudgetedCache`, not.) -/
unsafe def keptU : MetaM (List (ExprConfigCacheKey × Expr)) := do
  let cache : PersistentHashMap ExprConfigCacheKey Expr := unsafeCast (← get).cache.inferType
  return cache.toList
@[implemented_by keptU] opaque keptTypes : MetaM (List (ExprConfigCacheKey × Expr))

/-- A hash of the entries whose order is any. -/
def ofAll (l : List (ExprConfigCacheKey × Expr)) : UInt64 := l.foldl (init := 0) fun h (k, t) => h + mixHash k.expr.hash t.hash

/-- What `what` does: whether it throws, its names, and which types are kept. -/
def ask (what : MetaM Expr) : MetaM (Bool × Nat × Nat × UInt64) := do
  let before := (← getNGen).idx
  let ok ← try discard what; pure true catch _ => pure false
  -- (A constant's type takes no name to work out, and slean may know it from before the cache was emptied.)
  let kept := (← keptTypes).filter (!·.1.expr.isConst)
  return (ok, (← getNGen).idx - before, kept.length, ofAll kept)

/-- Each call with an empty cache, and once more; and all of them after one another. -/
def report (name : String) (calls : Array (MetaM Expr)) : MetaM Unit := do
  let s ← saveState
  let mut (yes, names, again, kept, h) := (0, 0, 0, 0, (7 : UInt64))
  for c in calls do
    s.restore
    modifyThe Meta.State fun s => { s with cache := {} }
    let (ok, n, k, l) ← ask c
    let (_, n', k', l') ← ask c
    if ok then yes := yes + 1
    names := names + n; again := again + n'; kept := kept + k
    h := mixHash h (mixHash (mixHash (hash n) (hash n')) (mixHash (mixHash (hash k) (hash k')) (mixHash l l')))
  s.restore
  modifyThe Meta.State fun s => { s with cache := {} }
  let mut (all, last) := (0, (0, (0 : UInt64)))
  for c in calls do
    let (_, n, k, l) ← ask c
    all := all + n; last := (k, l)
  s.restore
  IO.println s!"{name}: {yes} of {calls.size} terms, {names} names, {again} when asked again, {kept} types kept, {h}; one after {
    ""}another {all} names, {last.1} types, {last.2}"

def ofOne : List (String × (Expr → MetaM Expr)) := [
  ("mkId", mkId), ("mkEqRefl", mkEqRefl), ("mkHEqRefl", mkHEqRefl), ("mkEqSymm", mkEqSymm), ("mkHEqSymm", mkHEqSymm),
  ("mkEqOfHEq", mkEqOfHEq), ("mkEqOfHEq unchecked", fun h => mkEqOfHEq h false), ("mkHEqOfEq", mkHEqOfEq), ("mkEqTrue", mkEqTrue),
  ("mkAndIntroN", fun e => mkAndIntroN [e, mkConst ``True.intro, e])]

def ofTwo : List (String × (Expr → Expr → MetaM Expr)) := [
  ("mkEq", mkEq), ("mkHEq", mkHEq), ("mkEqHEq", mkEqHEq), ("mkExpectedTypeHint", mkExpectedTypeHint),
  ("mkFalseElim", mkFalseElim), ("mkEqTrans", mkEqTrans), ("mkHEqTrans", mkHEqTrans), ("mkCongrArg", mkCongrArg),
  ("mkCongrFun", mkCongrFun), ("mkCongr", mkCongr),
  ("mkEqMP", mkEqMP), ("mkAbsurd", mkAbsurd (mkConst ``Nat)),
  ("mkEqNDRec", fun m h => mkEqNDRec m h h), ("mkEqRec", fun m h => mkEqRec m h h)]

run_elab withTerms fun ts => do
  for t in [TransparencyMode.reducible, .default] do
    withTransparency t do
      IO.println s!"== {repr t}"
      for (n, f) in ofOne do report n (ts.map f)
      for (n, f) in ofTwo do report n (ts.flatMap fun a => ts.map (f a))
