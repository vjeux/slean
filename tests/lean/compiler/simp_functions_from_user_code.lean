import Lean
/-!
spec 023 FR86: a program of the user's calls the simplifier's own functions, which slean's own
simplifier doesn't go through: `SimpM`'s `Monad` and substitution instances, `withInlining`,
`withDiscrCtor`, `simpValue?`, `inlineProjInst?`, `addDefaultAlt` and `attachCodeDecls` answer as
stock Lean's do.
-/

open Lean Compiler LCNF Simp

/-- Runs `x` as the simplifier runs on a declaration `root`. -/
def runSimp (x : SimpM α) : CoreM (α × Simp.State) :=
  CompilerM.run <| ((x.run { declName := `root }).run {}).run {}

/-- `SimpM`'s own `bind` and `pure`, reached through its instance and not specialized away. -/
@[noinline] def twice {m : Type → Type} [Monad m] (x : m Nat) : m Nat := do
  let a ← x
  let b ← x
  return a + b

/-- info: (14, 2) -/
#guard_msgs in
#eval show CoreM _ from do
  let (n, s) ← runSimp (twice (do incVisited; return 7))
  return (n, s.visited)

/-- info: (true, true) -/
#guard_msgs in
#eval show CoreM _ from do
  -- `MonadFVarSubstState`'s `modifySubst` and `MonadFVarSubst`'s `getSubst`.
  let (a, _) ← runSimp do
    let x ← mkParam (pu := .pure) `x (mkConst ``Nat) false
    let y ← mkParam (pu := .pure) `y (mkConst ``Nat) false
    LCNF.addFVarSubst x.fvarId y.fvarId
    let s ← getSubst
    return (s.contains x.fvarId, !s.contains y.fvarId)
  return a

/-- What the simplifier's functions say of each `let` value and each `cases` in `c`. -/
partial def look (c : Code .pure) (out : Array String) : SimpM (Array String) := do
  match c with
  | .let decl k =>
    let mut out := out
    if let some v ← simpValue? decl.value then
      out := out.push s!"{decl.binderName}: {← ppLetValue decl.value} is {← ppLetValue v}"
    if let some (decls, _) ← inlineProjInst? decl.value then
      out := out.push s!"{decl.binderName}: {← ppLetValue decl.value} comes from {decls.size} declarations"
      -- Nothing in them is used: attached, they all go.
      let k' ← attachCodeDecls decls (.unreach (mkConst ``Nat))
      out := out.push s!"  attached: {← ppCode k'}"
    if let some v := (match decl.value with | v@(.const ..) => some v | _ => none) then
      let n ← withInlining v true (return (← read).inlineStack.length)
      out := out.push s!"{decl.binderName}: {n} on the stack"
    look k out
  | .fun decl k _ | .jp decl k => look k (← look decl.value out)
  | .cases cs =>
    let alts ← addDefaultAlt cs.alts
    let mut out := out.push s!"cases on {cs.typeName}: {cs.alts.size} alternatives are {alts.size}"
    for alt in cs.alts do
      if let .alt ctor ps k _ := alt then
        out ← withDiscrCtor cs.discr ctor ps do
          let some info ← findCtor? cs.discr | throwError "no constructor for {ctor}"
          look k (out.push s!"  in {ctor}: {info.getName} of {info.getNumFields} fields")
      else
        out ← look alt.getCode out
    return out
  | _ => return out

/-- [`look`] on the declaration `n` as the first phase leaves it, or as `toLCNF` makes it. -/
def lookAt (n : Name) (fresh := false) : CoreM Unit := do
  let some d ← (if fresh then return some (← CompilerM.run <| toDecl n) else getDeclAt? n .base)
    | throwError "no code of {n}"
  let (lines, s) ← runSimp do
    let d ← d.internalize
    let .code c := d.value | return #[]
    look c #[]
  for l in lines do IO.println l
  IO.println s!"visited {s.visited}, simplified {s.simplified}"

inductive Color | red | green | blue | other (n : Nat)

def sameForThree (c : Color) (n : Nat) : Nat :=
  match c with
  | .red => n + 1
  | .green => n + 1
  | .blue => n + 1
  | .other k => k

def viaMonad (n : Nat) : ReaderT Nat (StateM Nat) Nat := do
  let r ← read
  modify (· + r)
  return r + n + (← get)

structure Two where
  a : Nat
  b : Nat

def projections (x y : Nat) (o : Option Nat) : Nat :=
  let t : Two := ⟨x, y⟩
  let f := Nat.add t.a
  match o with
  | some z => f z + t.b
  | none => match o with
    | some w => w
    | none => f 3

#eval lookAt ``sameForThree
#eval lookAt ``sameForThree (fresh := true)
#eval lookAt ``viaMonad (fresh := true)
#eval lookAt ``projections (fresh := true)
#eval lookAt ``Lean.Meta.instantiateMVarsIfMVarApp
#eval lookAt ``Array.findIdxM? (fresh := true)
