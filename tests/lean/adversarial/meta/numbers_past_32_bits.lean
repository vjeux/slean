import Lean
/-!
spec 014 FR78: numbers that a metaprogram writes into the state, the options and the extensions of `Meta`, past 32 and 64
bits. Each is the number it is. slean's engine read a depth of 2^32 as 0 and assigned a metavariable that's read-only; a
number of scope arguments, a place among a function's arguments and the steps of `simp` were cut in the same way, and the
sum of a matcher's numbers wrapped.
-/
open Lean Meta Elab
set_option linter.deprecated false

namespace BigNumbers

def bigs : List Nat :=
  [0, 1, 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 32 + 2, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
    2 ^ 64 + 2, 2 ^ 70]

/-- What `x` says, or the first line of its exception, in the state before it. -/
def said (x : MetaM String) : MetaM String := do
  let saved ← getMCtx
  let r ← tryCatchRuntimeEx x fun e => return ((← e.toMessageData.toString).splitOn "\n").headD ""
  setMCtx saved
  return r

def show' (e : Expr) : MetaM String := return toString (← ppExpr e)

def nat (n : Nat) : Expr := mkRawNatLit n
def succ (e : Expr) : Expr := mkApp (mkConst ``Nat.succ) e
def pair (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b

/-! ## The metavariable context -/

axiom L.{u} : Sort u → Prop

def goTo (d : Nat) : MetaM Unit := modifyMCtx fun m => { m with depth := d, levelAssignDepth := d }

-- What is made at one depth and compared at another.
run_meta do
  for d in bigs do
    let mut line := s!"{d}:"
    for e in bigs do
      line := line ++ (← said do
        goTo d
        let m ← mkFreshExprMVar (mkConst ``Nat)
        let u ← mkFreshLevelMVar
        goTo e
        let a ← isDefEq (pair (succ m) (nat 0)) (pair (succ (nat 3)) (nat 0))
        let b ← isDefEq (mkApp (mkConst ``L [u]) (mkSort .zero)) (mkApp (mkConst ``L [.succ .zero]) (mkSort .zero))
        let c ← isLevelDefEq (.max u .zero) (.max (.succ .zero) .zero)
        return s!" {a.toNat}{b.toNat}{c.toNat}{(← m.mvarId!.isAssigned).toNat}")
    IO.println line

/-- `m`, declared with `n` scope arguments. -/
def withArgs (n : Nat) (ty : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar ty
  modifyMCtx fun c => { c with decls := c.decls.insert m.mvarId! { c.getDecl m.mvarId! with numScopeArgs := n } }
  return m

def scopeArgs (e : Expr) : MetaM String := do
  return toString (← (e.collectMVars {}).result.mapM fun m => return (← m.getDecl).numScopeArgs)

run_meta do
  let f := mkConst ``Nat
  let ff ← mkArrow f f
  for n in bigs do
    -- `?m 1 2 =?= 5`
    let a ← said do
      let m ← withArgs n (← mkArrow f ff)
      let r ← isDefEq (pair (mkApp2 m (nat 1) (nat 2)) (nat 0)) (pair (nat 5) (nat 0))
      return s!"{r} {(← instantiateMVars m).isMVar}"
    -- `?m x` under a binder: a new metavariable has one argument more
    let b ← said do withLocalDeclD `x f fun x => do
      let m ← withArgs n ff
      scopeArgs (← instantiateMVars (← mkLambdaFVars #[x] (mkApp m x)))
    -- `?a =?= ?m x` where `?m` has seen more than `?a`
    let c ← said do withLocalDeclD `x f fun x => do
      let a ← mkFreshExprMVar f
      withLocalDeclD `y f fun _ => do
        let m ← withArgs n ff
        let r ← isDefEq (succ a) (succ (mkApp m x))
        return s!"{r} {← scopeArgs (← instantiateMVars a)}"
    IO.println s!"{n}: {a}; {b}; {c}"

-- The number that a message shows for a metavariable.
run_meta do
  for i in bigs do
    IO.println (← said do
      modifyMCtx fun c => { c with mvarCounter := i }
      let m ← mkFreshExprMVar (mkConst ``Nat)
      return s!"{(← m.mvarId!.getDecl).index} {(← getMCtx).mvarCounter}")

/-! ## Limits -/

/-- `tag`: each question has a class of its own, which no cache has an answer for. -/
class C (tag n : Nat) where x : Nat := 0
instance : C tag 0 := {}
instance [C tag n] : C tag (n + 1) := {}

run_meta do
  for s in bigs do
    let ty tag := mkApp2 (mkConst ``C) (mkNatLit (2 * s + tag)) (mkNatLit 3)
    let a ← said do withOptions (·.set `synthInstance.maxSize s) do return s!"{(← synthInstance? (ty 0)).isSome}"
    let b ← said do return s!"{(← synthInstance? (ty 1) (some s)).isSome}"
    let mut line := s!"{s}: {a} {b};"
    for d in bigs do
      let r ← said do
        withOptions (·.set `maxSynthPendingDepth s) do withReader (fun c => { c with synthPendingDepth := d }) do
          let m ← mkFreshExprMVar (mkApp2 (mkConst ``C) (mkNatLit 0) (mkNatLit 2)) .synthetic
          return if ← isDefEq (mkApp3 (mkConst ``C.x) (mkNatLit 0) (mkNatLit 2) m) (mkNatLit 0) then "1" else "0"
      line := line ++ r
    IO.println line

-- `simp` with at most `s` steps, `d` of them taken, and with `s` as the most that a side condition may be deep.
run_meta do
  let e := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (pair (nat 1) (nat 2)) (nat 3)
  let methods := Simp.mkDefaultMethodsCore #[]
  for s in bigs do
    let mut line := s!"{s}:"
    for d in bigs do
      let ctx ← Simp.mkContext { maxSteps := s, maxDischargeDepth := s } (simpTheorems := #[← getSimpTheorems])
      let r ← said do
        let (_, st) ← Simp.SimpM.run ctx { numSteps := d } methods (Simp.simp e)
        return s!"{st.numSteps - d}"
      line := line ++ s!" {r.take 1}"
    IO.println line

-- `exponentiation.threshold`: what's past it isn't computed.
run_meta do
  for s in bigs do
    let mut line := s!"{s}:"
    for n in bigs do
      if n > 100000 && n ≤ s then continue
      let r ← said do withOptions (·.set `exponentiation.threshold s) do
        return if (← Meta.reduceNat? (mkApp2 (mkConst ``Nat.pow) (nat 1) (nat n))).isSome then "1" else "0"
      line := line ++ s!" {r}"
    IO.println line

/-! ## What extensions hold -/

/-- `base`'s definition once more, under a name that a matcher can have. -/
def again (base : Name) (n : Nat) : MetaM Name := do
  let info ← getConstInfoDefn base
  let name := base ++ Name.mkSimple s!"match_{n}"
  addDecl (.defnDecl { info with name, all := [name] })
  setReducibleAttribute name
  return name

def cases (motive : Nat → Type) (x : Nat) (z : Unit → motive 0) (s : (n : Nat) → motive (n + 1)) : motive x :=
  Nat.casesOn x (z ()) (fun n => s n)

-- A matcher with other numbers of parameters and of discriminants.
run_meta do
  let f := mkConst ``Nat
  let mut i := 0
  for p in bigs do
    let mut line := s!"{p}:"
    for d in bigs do
      i := i + 1
      let c ← again ``cases i
      Match.addMatcherInfo c {
        numParams := p, numDiscrs := d, uElimPos? := none, discrInfos := #[{}], overlaps := {},
        altInfos := #[{ numFields := 0, numOverlaps := 0, hasUnitThunk := true },
          { numFields := 1, numOverlaps := 0, hasUnitThunk := false }] }
      let fn (d b : Expr) := Expr.lam `x d b .default
      let app := mkApp4 (mkConst c) (fn f f) (nat 5) (fn (mkConst ``Unit) (nat 7)) (fn f (.bvar 0))
      let a ← said do return match ← reduceMatcher? app with | .reduced _ => "1" | _ => "0"
      let b ← said do return if ← withReducible <| isDefEq (succ app) (succ (nat 4)) then "1" else "0"
      line := line ++ s!" {a}{b}"
    IO.println line

-- A class with an output parameter at `p`: may the query have another value there?
class Out (a b c : Nat) where x : Nat := 0
/-- `classExtension.addEntry`, which wants to know the declaration from 4.36 on. -/
macro "add_class_entry " c:ident env:ident e:term : term =>
  if Lean.version.minor ≥ 36 then `(classExtension.addEntry (log := .decl $c) $env $e) else `(classExtension.addEntry $env $e)
run_meta do
  let .inductInfo i ← getConstInfo ``Out | return
  for p in bigs do
    let c := `BigNumbers.Out ++ Name.mkSimple s!"n{p}"
    addDecl (.axiomDecl { name := c, levelParams := [], type := i.type, isUnsafe := false })
    modifyEnv fun env => add_class_entry c env { name := c, outParams := #[p], outLevelParams := #[p] }
    let query (a b d : Nat) := mkApp3 (mkConst c) (nat a) (nat b) (nat d)
    addDecl (.axiomDecl { name := c ++ `inst, levelParams := [], type := query 1 2 3, isUnsafe := false })
    addInstance (c ++ `inst) .global 1000
    let found (e : Expr) := said do return if (← synthInstance? e).isSome then "1" else "0"
    let open' ← said do
      let m ← mkFreshExprMVar (mkConst ``Nat)
      let r ← synthInstance? (mkApp3 (mkConst c) (nat 1) m (nat 3))
      return s!"{r.isSome}{(← instantiateMVars m).isMVar}"
    IO.println s!"{p}: {← found (query 1 2 3)}{← found (query 9 2 3)}{← found (query 1 9 3)}{← found (query 1 2 9)} {open'}"

-- A congruence theorem whose hypotheses are said to be at `p`.
def when (c : Bool) (a : Nat) : Nat := if c then a else 0
theorem when_congr {c d : Bool} {a b : Nat} (h : c = d) (h' : d = true → a = b) : when c a = when d b := by
  subst h; cases c <;> simp_all [when]
run_meta do
  for p in [4, 5, 6, 2 ^ 32 + 4, 2 ^ 32 + 5, 2 ^ 64 + 4, 2 ^ 64 + 5] do
    let env ← getEnv
    congrExtension.add { theoremName := ``when_congr, funName := ``when, hypothesesPos := #[4, p], priority := 1000 }
    let r ← said do withLocalDeclD `x (mkConst ``Bool) fun x => do
      let e := mkApp2 (mkConst ``when) (← mkAppM ``not #[← mkAppM ``not #[x]]) (pair (nat 1) (nat 2))
      let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
      show' (← simp e ctx).1.expr
    IO.println s!"{p}: {r}"
    setEnv env

-- A projection function with `p` parameters before the structure.
structure Two (α : Type) where
  a : Nat
  b : Nat
def second (α : Type) (s : Two α) : Nat := s.b
run_meta do
  let mut i := 0
  for p in bigs do
    let mut line := s!"{p}:"
    for ofClass in [false, true] do
      i := i + 1
      let c ← again ``second i
      modifyEnv fun env => addProjectionFnInfo env c ``Two.mk p 1 ofClass
      let f := mkConst ``Nat
      let app := mkApp2 (mkConst c) f (mkApp3 (mkConst ``Two.mk) f (nat 5) (nat 6))
      let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
      let a ← said do return if (← simp app ctx).1.expr == nat 6 then "1" else "0"
      let b ← said do
        let m ← mkFreshExprMVar (mkApp (mkConst ``Two) f)
        return if (← getStuckMVar? (mkApp2 (mkConst c) f m)).isSome then "1" else "0"
      let r ← said do return if ← withReducibleAndInstances <| isDefEq (succ app) (succ (nat 6)) then "1" else "0"
      line := line ++ s!" {a}{b}{r}"
    IO.println line

end BigNumbers
