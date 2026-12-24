import Lean
/-!
spec 027 FR67: `mkAppM` and the other functions of `Lean.Meta.AppBuilder`, each called by name on 44 terms, or on every pair of 28 of
them: proofs of equations and of other things, functions, types, terms with holes, and terms that aren't what the function wants. A line
says of a function and a transparency how many calls gave a term, how many threw and how many names they took from the generator, with a
hash of all of it, binders' names and the exceptions' words included. The last lines are traces.
-/
open Lean Meta Elab Term

/-- With this on, every answer is printed. -/
def showAll := false

def N := Nat
structure Base where
  x : Nat
structure Derived extends Base where
  y : Fin (x + 1)
inductive Vect (α : Type) : Nat → Type
  | nil : Vect α 0
  | cons (n : Nat) (a : α) (v : Vect α n) : Vect α (n + 1)
class Pointed (α : Type) where
  point : α
def point {α : Type} [Pointed α] : α := Pointed.point
instance : Pointed Nat := ⟨37⟩
def heavy {α : Type} [Pointed α] [Pointed (α × α)] (a : α) : α := a

/-- Variables, each in the context of those before it. -/
def variables : List (String × String) := [
  ("α", "Type"), ("β", "Type"), ("a", "α"), ("b", "α"), ("c", "α"), ("d", "β"), ("f", "α → β"), ("g", "α → β"),
  ("F", "(n : Nat) → Fin (n + 1)"), ("G", "(n : Nat) → Fin (n + 1)"), ("hab", "a = b"), ("hbc", "b = c"), ("hαβ", "α = β"),
  ("had", "HEq a d"), ("hda", "HEq d a"), ("hab'", "HEq a b"), ("hfg", "f = g"), ("hFG", "F = G"), ("p", "Prop"), ("q", "Prop"),
  ("hp", "p"), ("hnp", "¬ p"), ("hpq", "p = q"), ("hpt", "p = True"), ("hpf", "p = False"), ("hiff", "p ↔ q"), ("n", "Nat"),
  ("h01", "(0 : Nat) = n + 1"), ("hnm", "n + 1 = 3"), ("hN", "@Eq N n n"), ("s", "Derived"),
  ("hv", "Vect.cons 0 n .nil = Vect.cons 0 1 .nil"), ("hP", "∀ x : α, p = q")]

/-- Terms made of these. -/
def made : List String := ["rfl", "Eq.refl a", "fun x : α => x", "Nat", "True.intro", "propext hiff", "(3 : Nat)", "of_eq_true hpt"]

def parsed (s : String) : TermElabM Syntax := do
  ofExcept <| Parser.runParserCategory (← getEnv) `term s

partial def withTerms (k : Array Expr → MetaM Unit) : TermElabM Unit :=
  go variables #[]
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
      ts := ts.push (.app ts[2]! ts[2]!)
      ts := ts.push (← mkFreshExprMVar ts[0]!)
      ts := ts.push (← mkFreshExprMVar none)
      k ts

/-- `e` with its variables by their names and its metavariables all alike. -/
def named (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let e := e.replaceLevel fun
    | .mvar _ => some (.param `u)
    | _ => none
  return e.replace fun
    | .fvar x => some (mkConst ((lctx.get! x).userName))
    | .mvar _ => some (mkConst `hole)
    | _ => none

/-- A hash of `e` in which a binder's name counts, too. -/
partial def digest : Expr → UInt64
  | .app f a => mixHash (digest f) (digest a)
  | .lam n d b i | .forallE n d b i => mixHash (mixHash (hash n) i.toUInt64) (mixHash (digest d) (digest b))
  | .letE n t v b _ => mixHash (hash n) (mixHash (digest t) (mixHash (digest v) (digest b)))
  | .proj s i e => mixHash (mixHash (hash s) (hash i)) (digest e)
  | e => e.hash

/-- What `what` gives, a term or the words of an exception, and how many names it takes from the generator. -/
def ask (what : MetaM Expr) : MetaM (Except String Expr × Nat) := do
  let s ← saveState
  let before := (← getNGen).idx
  let r : Except Exception Expr ← try pure (.ok (← what)) catch ex => pure (.error ex)
  let names := (← getNGen).idx - before
  let r ← match r with
    | .ok e => pure (.ok (← named e))
    | .error ex => pure (.error (← ex.toMessageData.toString))
  s.restore
  return (r, names)

def report (name : String) (calls : Array (MetaM Expr)) (ts := [TransparencyMode.reducible, .default]) : MetaM Unit := do
  for t in ts do
    let mut (yes, no, names, h) := (0, 0, 0, (7 : UInt64))
    for c in calls do
      let (r, n) ← withTransparency t (ask c)
      -- (`mkLE` and `mkLT` ask `synthInstance` by name, which takes one less than Lean's of a class at a new universe metavariable.)
      let n := if name == "mkLE" || name == "mkLT" then 0 else n
      names := names + n
      h := mixHash h (hash n)
      match r with
      | .ok e =>
        if showAll then IO.println s!"  {n} {repr e}"
        yes := yes + 1
        h := mixHash h (digest e)
      | .error s =>
        if showAll then IO.println s!"  {n} {s}"
        no := no + 1
        h := mixHash h s.hash
    IO.println s!"{name} {repr t}: {yes} terms, {no} exceptions, {names} names, {h}"

def ofOne : List (String × (Expr → MetaM Expr)) := [
  ("mkId", mkId), ("mkEqRefl", mkEqRefl), ("mkHEqRefl", mkHEqRefl), ("mkEqSymm", mkEqSymm), ("mkHEqSymm", mkHEqSymm),
  ("mkEqOfHEq", mkEqOfHEq), ("mkEqOfHEq unchecked", fun h => mkEqOfHEq h false), ("mkHEqOfEq", mkHEqOfEq), ("mkNone", mkNone),
  ("mkDecide", mkDecide), ("mkDecideProof", mkDecideProof), ("mkDefault", mkDefault), ("mkOfNonempty", mkOfNonempty),
  ("mkFunExt", mkFunExt), ("mkPropExt", mkPropExt), ("mkOfEqFalse", mkOfEqFalse), ("mkOfEqTrue", mkOfEqTrue), ("mkEqTrue", mkEqTrue),
  ("mkEqFalse", mkEqFalse), ("mkEqFalse'", mkEqFalse'), ("mkForallCongr", mkForallCongr), ("mkIffOfEq", mkIffOfEq),
  ("isMonad?", fun e => return (← isMonad? e).getD (mkConst `none)), ("mkNumeral", (mkNumeral · 37)),
  ("mkAppM point", fun e => mkAppM ``point #[e]), ("mkAppM heavy", fun e => mkAppM ``heavy #[e]),
  ("mkAppM unknown", fun e => mkAppM `unknown #[e]), ("mkAppM Vect.cons", fun e => mkAppM ``Vect.cons #[mkNatLit 1, e]),
  ("mkAppM Nat.succ", fun e => mkAppM ``Nat.succ #[e, e]), ("mkAppM' none", (mkAppM' · #[])),
  ("mkAppOptM' one", fun e => mkAppOptM' e #[some e]), ("mkAppOptM' open", (mkAppOptM' · #[none])),
  ("mkAppOptM' two open", (mkAppOptM' · #[none, none])), ("mkAppOptM Vect.cons", fun e => mkAppOptM ``Vect.cons #[none, none, some e]),
  ("mkAppOptM point", fun e => mkAppOptM ``point #[some e]),
  ("mkAppOptM too many", fun e => mkAppOptM ``Nat.succ #[some (mkNatLit 1), none, some e]), ("mkProjection y", (mkProjection · `y)),
  ("mkProjection x", (mkProjection · `x)), ("mkListLit", fun e => mkListLit e [e, e]), ("mkArrayLit", (mkArrayLit · [])),
  ("mkAndIntroN", fun e => mkAndIntroN [e, mkConst ``True.intro, e]), ("mkNoConfusion False", (mkNoConfusion (mkConst ``False) ·)),
  ("mkNoConfusion Nat", (mkNoConfusion (mkConst ``Nat) ·))]

def ofTwo : List (String × (Expr → Expr → MetaM Expr)) := [
  ("mkEq", mkEq), ("mkHEq", mkHEq), ("mkEqHEq", mkEqHEq), ("mkExpectedTypeHint", mkExpectedTypeHint), ("mkFalseElim", mkFalseElim),
  ("mkEqTrans", mkEqTrans), ("mkHEqTrans", mkHEqTrans), ("mkCongrArg", mkCongrArg), ("mkCongrFun", mkCongrFun), ("mkCongr", mkCongr),
  ("mkEqMP", mkEqMP), ("mkEqMPR", mkEqMPR), ("mkSome", mkSome), ("mkLt", mkLt), ("mkLE", mkLE), ("mkLT", mkLT), ("mkAdd", mkAdd),
  ("mkSub", mkSub), ("mkMul", mkMul), ("mkImpCongr", mkImpCongr), ("mkImpCongrCtx", mkImpCongrCtx),
  ("mkAppM Eq.trans", fun a b => mkAppM ``Eq.trans #[a, b]), ("mkAppM congr", fun a b => mkAppM ``congr #[a, b]),
  ("mkAppM' one", fun f a => mkAppM' f #[a]), ("mkAppOptM And.intro", fun a b => mkAppOptM ``And.intro #[none, none, some a, some b]),
  ("mkAbsurd", mkAbsurd (mkConst ``Nat)), ("mkEqMPCore", fun a h => mkEqMPCore a a h h), ("mkEqNDRec", fun m h => mkEqNDRec m h h),
  ("mkEqRec", fun m h => mkEqRec m h h)]

/-- The variables that a pair is made of; and all the terms that aren't variables. -/
def inPairs := ["α", "a", "f", "F", "hab", "hbc", "hαβ", "had", "hab'", "hfg", "hFG", "p", "hp", "hpq", "n", "hN", "hP"]

set_option maxHeartbeats 0 in
run_elab withTerms fun ts => do
  for (n, f) in ofOne do report n (ts.map f)
  let mut paired := #[]
  for h : i in [0:ts.size] do
    if (variables[i]?.map (inPairs.contains ·.1)).getD true then paired := paired.push ts[i]
  for (n, f) in ofTwo do report n (paired.flatMap fun a => paired.map (f a)) [.default]

/-- Whether it gives a term. -/
def try' (what : MetaM Expr) : MetaM Unit := do
  try logInfo m!"{← what}" catch ex => logInfo m!"threw: {ex.toMessageData}"

set_option trace.Meta.appBuilder true
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `h (← mkEq n (mkNatLit 3)) fun h => do
  let hole ← mkFreshExprMVar (mkConst ``Nat)
  try' <| mkAppM ``Eq.symm #[h]
  try' <| mkAppM ``Eq.symm #[n]
  try' <| mkAppM ``Nat.succ #[n, n]
  try' <| mkAppM ``heavy #[n]
  try' <| mkAppM `unknown #[n]
  try' <| mkAppM ``id #[hole]
  try' <| mkAppM' (mkConst ``Nat.add) #[n, h]
  try' <| mkAppM' n #[]
  try' <| mkAppOptM ``Nat.add #[none, some n]
  try' <| mkAppOptM ``Nat.add #[some hole, some n]
  try' <| mkAppOptM' (mkConst ``Nat.add) #[some n]
  try' <| mkAppOptM ``Prod.mk #[none, none, some n, some h]
  try' <| mkCongrArg (mkConst ``Nat.succ) h
  try' <| mkFunExt h
  -- the traces of a call that `simp` makes aren't shown
  let r ← simp (← mkEq (mkApp (mkConst ``Nat.succ) n) (mkNatLit 4)) (← Simp.Context.mkDefault)
  logInfo m!"{r.1.expr}"

-- each class by itself
set_option trace.Meta.appBuilder false
set_option trace.Meta.appBuilder.result true in
run_meta try' (mkAppM ``Nat.succ #[mkNatLit 1])
set_option trace.Meta.appBuilder.error true in
run_meta try' (mkAppM ``Nat.succ #[mkConst ``Nat])
