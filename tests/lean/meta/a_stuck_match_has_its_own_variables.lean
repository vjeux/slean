import Lean
/-!
spec 027 FR74: the variables that `reduceMatcher?` opens for a `match`'s alternatives are seen where it's stuck: their names, which are Meta's next ones, their types, and how many names the question took. So
it is, too, where a type of an alternative is a class, or has to be unfolded to say so, where a later alternative's type has an earlier variable, where there's none, and where a `match` is reduced.
-/
open Lean Meta

class Shape (α : Type u) where
  sides : Nat

abbrev Short (α : Type u) := Shape α
def Hidden (α : Type u) := Shape α

/-- Each alternative's type is a class. -/
def classy (n : Nat) (a b : Shape Nat) : Shape Nat := match n with | 0 => a | 1 => b | _ => a
def short (n : Nat) (a b : Short Nat) : Short Nat := match n with | 0 => a | 1 => b | _ => a
def hidden (n : Nat) (a b : Hidden Nat) : Hidden Nat := match n with | 0 => a | 1 => b | _ => a
/-- It's a class behind arguments, or after them. -/
def behind (o : Option Nat) (f : Nat → Shape Nat) (a : Shape Nat) : Shape Nat := match o with | some n => f n | none => a
def plain (n : Nat) (a b : Nat) : Nat := match n with | 0 => a | 1 => b | k + 2 => k + a
def onProp (n : Nat) (p q : Prop) : Prop := match n with | 0 => p | 1 => q | _ => p ∧ q
def onType (n : Nat) (α : Type u) (β : Type u) : Type u := match n with | 0 => α | _ => β
def dependent (n : Nat) : Fin (n + 1) := match n with | 0 => 0 | k + 1 => ⟨k, by omega⟩
def twice (n : Nat) (h : n = n) : { m : Nat // m = n } := match n, h with | 0, h => ⟨0, h⟩ | k + 1, h => ⟨k + 1, h⟩
def noCase (x : Empty) : Nat := nomatch x
def one (x : Nat × Nat) : Nat := match x with | (a, b) => a + b
def nested (n m : Nat) : Nat := match n, m with | 0, 0 => 0 | 0, k + 1 => k | j + 1, 0 => j | j + 1, k + 1 => match j with | 0 => k | i + 1 => i + k

/-- Each variable of `e` that isn't among the context's: how far its name is from the generator's `first`, and its type. -/
def own (first : Nat) (e : Expr) : MetaM MessageData := do
  let lctx ← getLCtx
  let mut m := m!""
  for x in (collectFVars {} e).fvarIds do
    if lctx.contains x then continue
    let n := match x.name with | .num _ n => s!"+{n - first}" | n => s!"{n}"
    m := m ++ m!" {n}"
  return m

def ask (e : Expr) (t : TransparencyMode) : MetaM MessageData := do
  let first := (← getNGen).idx
  let r ← withTransparency t (reduceMatcher? e)
  let taken := (← getNGen).idx - first
  let said ← match r with
    | .reduced e => pure m!"reduced {e}:{← own first e}"
    | .stuck e => pure m!"stuck, head {e.getAppFn.isConst}, {e.getAppNumArgs} arguments:{← own first e}"
    | .notMatcher => pure m!"no matcher"
    | .partialApp => pure m!"partial"
  return m!"{repr t}: {said} ({taken} names)"

/-- The `match` in `f`, applied to variables and to `x` for the first one. -/
def asks (f : Name) (x : Option Expr) : MetaM Unit := do
  let c ← mkConstWithFreshMVarLevels f
  forallTelescope (← inferType c) fun xs _ => do
    let ys := match x with | some x => xs.set! 0 x | none => xs
    let some e ← withTransparency .all (delta? (mkAppN c ys)) | throwError "no value"
    let e := e.headBeta
    let mut m := m!"{f} {x}:"
    for t in [TransparencyMode.reducible, .instances, .default, .all] do
      m := m ++ m!"\n  {← ask e t}"
    -- and with the steps traced: the variables are in the context that's shown
    let first := (← getNGen).idx
    let w ← whnfCore e
    m := m ++ m!"\n  whnfCore:{← own first w} ({(← getNGen).idx - first} names)"
    logInfo m

run_meta
  for f in [``classy, ``short, ``hidden, ``plain, ``onProp, ``onType, ``dependent, ``twice, ``nested] do
    asks f none
    for k in [0, 1, 5] do asks f (mkNatLit k)
    withLocalDeclD `z (mkConst ``Nat) fun z => asks f (mkApp (mkConst ``Nat.succ) z)
  asks ``behind none
  asks ``behind (some (← mkAppOptM ``none #[mkConst ``Nat]))
  asks ``behind (some (← mkAppM ``some #[mkNatLit 3]))
  asks ``noCase none
  asks ``one none
  asks ``one (some (← mkAppM ``Prod.mk #[mkNatLit 1, mkNatLit 2]))

-- the variables' types, by a closure that looks at each
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `a (mkConst ``Nat) fun a => do
    let some e ← withTransparency .all (delta? (mkAppN (mkConst ``plain) #[n, a, a])) | return
    let .stuck e ← reduceMatcher? e.headBeta | throwError "it isn't stuck"
    logInfo m!"{(e.getAppArgs.map (·.isLambda)).toList} {e.getAppFn}"

-- with what it does traced
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let first := (← getNGen).idx
    let some e ← withTransparency .all (delta? (mkAppN (mkConst ``plain) #[n, n, n])) | return
    let r ← withOptions (·.setBool `trace.Meta.whnf true) do reduceMatcher? e.headBeta
    resetTraceState
    logInfo m!"traced: {match r with | .stuck _ => "stuck" | _ => "not"} ({(← getNGen).idx - first} names)"
