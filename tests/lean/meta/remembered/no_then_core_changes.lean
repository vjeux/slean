import Lean
/-!
spec 027 FR43: every question that answers "no" or throws, the environment changed by `CoreM`'s code, which empties none of
`Meta`'s caches, and the question again in the same `Meta` state, as in no_then_one_change.lean. 1,927 answers.
-/
open Lean Meta Elab

class A (α : Type) where a : Nat
class B (α : Type) where b : Nat
class D (α : Type) (β : outParam Type) where d : Nat
instance ofB (α : Type) [B α] : A α := ⟨B.b α⟩
structure T where t : Nat
structure U where u : Nat
@[irreducible] def hidden : Nat := 5
def plain : Nat := 5
def other5 : Nat := 5
def gen (n : Nat) : Nat := n + 5
def gen' (n : Nat) : Nat := n + 5
@[reducible] def red : Type := T
def semi : Type := T
def rec1 : Nat → Nat
  | 0 => 1
  | n + 1 => rec1 n + 1
def fuel (n : Nat) : Nat := n + 1
opaque f : Nat → Nat
opaque g : Nat → Nat
axiom fg : ∀ x, f x = g x
axiom gf : f 1 = g 1
theorem byG (x : Nat) : g x = x ↔ g x = x := Iff.rfl

abbrev Q := Expr → Expr → Expr → Expr → MetaM MessageData  -- ?m : Nat, ?t : Type, ?i : A T, x : Nat (a local variable)

def nat := mkConst ``Nat
def cls (c : Name) (t : Expr) := mkApp (mkConst c) t

def simps (names : List Name) (e : Expr) : MetaM MessageData := do
  let mut thms : SimpTheorems := {}
  for n in names do thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  return m!"{r.expr}"

def q (n : String) (a : Q) : String × Q := (n, a)

def questions : List (String × Q) := [
  q "hidden =?= 5" (fun _ _ _ _ => do return m!"{← isDefEq (mkConst ``hidden) (mkNatLit 5)}"),
  q "plain =?= 5" (fun _ _ _ _ => do return m!"{← isDefEq (mkConst ``plain) (mkNatLit 5)}"),
  q "plain =?= 5, reducible" (fun _ _ _ _ => do return m!"{← withReducible <| isDefEq (mkConst ``plain) (mkNatLit 5)}"),
  q "plain =?= other5, reducible" (fun _ _ _ _ => do return m!"{← withReducible <| isDefEq (mkConst ``plain) (mkConst ``other5)}"),
  q "gen m =?= gen' m, reducible" (fun m _ _ _ => do return m!"{← withReducible <| isDefEq (mkApp (mkConst ``gen) m) (mkApp (mkConst ``gen') m)}"),
  q "f 1 =?= g 1" (fun _ _ _ _ => do return m!"{← isDefEq (mkApp (mkConst ``f) (mkNatLit 1)) (mkApp (mkConst ``g) (mkNatLit 1))}"),
  q "f m =?= f 1" (fun m _ _ _ => withNewMCtxDepth do return m!"{← isDefEq (mkApp (mkConst ``f) m) (mkApp (mkConst ``f) (mkNatLit 1))}"),
  q "semi =?= T, instances" (fun _ _ _ _ => do return m!"{← withReducibleAndInstances <| isDefEq (mkConst ``semi) (mkConst ``T)}"),
  q "whnfR hidden" (fun _ _ _ _ => do return m!"{← whnfR (mkConst ``hidden)}"),
  q "whnf plain, reducible" (fun _ _ _ _ => do return m!"{← withReducible <| whnf (mkConst ``plain)}"),
  q "whnf hidden" (fun _ _ _ _ => do return m!"{← whnf (mkConst ``hidden)}"),
  q "whnf rec1 m" (fun m _ _ _ => do return m!"{(← whnf (mkApp (mkConst ``rec1) m)).getAppFn.isConstOf ``rec1}"),
  q "whnf (A.a m-instance)" (fun _ _ i _ => do return m!"{(← whnf (mkApp2 (mkConst ``A.a) (mkConst ``T) i)).getAppFn.isConstOf ``A.a}"),
  q "unfold hidden" (fun _ _ _ _ => do return m!"{← unfoldDefinition? (mkConst ``hidden)}"),
  q "unfold plain, reducible" (fun _ _ _ _ => do return m!"{← withReducible <| unfoldDefinition? (mkConst ``plain)}"),
  q "A T" (fun _ _ _ _ => do return m!"{(← synthInstance? (cls ``A (mkConst ``T))).isSome}"),
  q "A red" (fun _ _ _ _ => do return m!"{(← synthInstance? (cls ``A (mkConst ``red))).isSome}"),
  q "A semi" (fun _ _ _ _ => do return m!"{(← synthInstance? (cls ``A (mkConst ``semi))).isSome}"),
  q "B U" (fun _ _ _ _ => do return m!"{(← synthInstance? (cls ``B (mkConst ``U))).isSome}"),
  q "A t" (fun _ t _ _ => do
    match ← trySynthInstance (cls ``A t) with
    | .some _ => return "some"
    | .none => return "none"
    | .undef => return "undef"),
  q "D T _" (fun _ _ _ _ => do return m!"{(← synthInstance? (mkApp2 (mkConst ``D) (mkConst ``T) (← mkFreshExprMVar (mkSort 1)))).isSome}"),
  q "pending instance" (fun _ _ i _ => do return m!"{← Meta.synthPending i.mvarId!}"),
  q "a of a pending instance =?= 1" (fun _ _ i _ => do
    return m!"{← isDefEq (mkApp2 (mkConst ``A.a) (mkConst ``T) i) (mkNatLit 1)}"),
  q "isClass? T" (fun _ _ _ _ => do return m!"{← isClass? (mkConst ``T)}"),
  q "isProp t" (fun _ t _ _ => do return m!"{← isProp t}"),
  q "isType m" (fun m _ _ _ => do return m!"{← isType m}"),
  q "isProof m" (fun m _ _ _ => do return m!"{← isProof m}"),
  q "instance arguments of f" (fun _ _ _ _ => do return m!"{((← getFunInfo (mkConst ``ofB)).paramInfo.map (·.isInstance))}"),
  q "rewrite with fg" (fun _ _ _ _ => do
    let g ← mkFreshExprMVar (← mkEq (mkApp (mkConst ``g) (mkNatLit 1)) (mkNatLit 2))
    let r ← g.mvarId!.rewrite (← g.mvarId!.getType) (mkConst ``fg)
    return m!"{r.eNew}"),
  q "rewrite over m" (fun m _ _ _ => do
    let g ← mkFreshExprMVar (← mkEq (mkApp (mkConst ``f) m) (mkNatLit 2))
    let r ← g.mvarId!.rewrite (← g.mvarId!.getType) (mkConst ``gf)
    return m!"{r.eNew}"),
  q "simp f 1" (fun _ _ _ _ => do simps [``gf] (← mkEq (mkApp (mkConst ``f) (mkNatLit 1)) (mkNatLit 2))),
  q "simp f m" (fun m _ _ _ => do simps [``gf] (← mkEq (mkApp (mkConst ``f) m) (mkNatLit 2))),
  q "simp f x" (fun _ _ _ x => do simps [``gf] (← mkEq (mkApp (mkConst ``f) x) (mkNatLit 2))),
  q "kabstract" (fun m _ _ _ => do
    return m!"{(← kabstract (mkApp (mkConst ``f) (mkConst ``plain)) (mkApp (mkConst ``f) m)).hasLooseBVars}"),
  q "x =?= 3" (fun _ _ _ x => do return m!"{← isDefEq x (mkNatLit 3)}"),
  q "whnf x" (fun _ _ _ x => do return m!"{(← whnf x).isFVar}"),
  q "evalNat m" (fun m _ _ _ => do return m!"{← evalNat m}"),
  q "constructor?" (fun m _ _ _ => do return m!"{(← isConstructorApp? m).isSome} {(← constructorApp'? m).isSome}"),
  q "coercion" (fun _ _ _ _ => do
    match ← coerceSimple? (mkApp (mkConst ``T.mk) (mkNatLit 1)) (mkConst ``U) with
    | .some e => return m!"{e}"
    | .none => return "none"
    | .undef => return "undef"),
  q "type error" (fun m _ _ _ => do return m!"{← isTypeCorrect (mkApp (mkConst ``f) m)}"),
  q "universe u =?= u + 1" (fun _ t _ _ => do
    let u := (← inferType t).sortLevel!
    return m!"{← isLevelDefEq u (.succ u)} {← isLevelDefEq u Level.one}")]

abbrev Ask := MetaM Unit

def inst (name : Name) (type value : Expr) (prio := 1000) (add := true) : MetaM Unit := do
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  setReducibilityStatus name .instanceReducible
  if add then addInstance name .global prio

def newInst (c t : Name) (name : Name) : MetaM Unit :=
  inst name (cls c (mkConst t)) (mkApp2 (mkConst (c ++ `mk)) (mkConst t) (mkNatLit 1))

/-- The same as `x`, run as Core code: Lean's `modifyEnv` there leaves Meta's caches as they are. -/
def core (x : CoreM Unit) : MetaM Unit := liftM x

/-- What changes between two askings; `ask` asks everything again. -/
def changes : List (String × (Expr → Expr → Expr → Expr → Ask → MetaM Unit)) := [
  ("nothing", fun _ _ _ _ ask => ask),
  ("hidden is reducible", fun _ _ _ _ ask => do core (setReducibilityStatus ``hidden .reducible); ask),
  ("plain is reducible", fun _ _ _ _ ask => do core (setReducibilityStatus ``plain .reducible); ask),
  ("plain is irreducible", fun _ _ _ _ ask => do core (setReducibilityStatus ``plain .irreducible); ask),
  ("semi is reducible", fun _ _ _ _ ask => do core (setReducibilityStatus ``semi .reducible); ask),
  ("red is irreducible", fun _ _ _ _ ask => do core (setReducibilityStatus ``red .irreducible); ask),
  ("a class: T", fun _ _ _ _ ask => do
    match addClass (← getEnv) ``T with
    | .ok env => core (setEnv env); ask
    | .error _ => logInfo "error"),
  ("a declaration", fun _ _ _ _ ask => do
    core <| addDecl <| .defnDecl { name := `other, levelParams := [], type := nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }
    ask),
  ("instance B T, by Core", fun _ _ _ _ ask => do
    inst `i6 (cls ``B (mkConst ``T)) (mkApp2 (mkConst ``B.mk) (mkConst ``T) (mkNatLit 1)) (add := false)
    ask
    let env ← getEnv
    newInst ``B ``T `i7
    let env' ← getEnv
    core (setEnv env)
    ask
    core (setEnv env')
    ask),
  ("a unification hint", fun _ _ _ _ ask => do
    core <| addDecl <| .defnDecl { name := `hint1, levelParams := [], type := mkSort 0, value := ← mkEq (mkConst ``plain) (mkConst ``other5), hints := .abbrev, safety := .safe }
    addUnificationHint `hint1 .global
    ask),
  ("a unification hint with a variable", fun _ _ _ _ ask => do
    let value ← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (← mkEq (mkApp (mkConst ``gen) n) (mkApp (mkConst ``gen') n))
    core <| addDecl <| .defnDecl { name := `hint2, levelParams := [], type := ← mkArrow nat (mkSort 0), value, hints := .abbrev, safety := .safe }
    addUnificationHint `hint2 .global
    ask),
  ("reducible and back", fun _ _ _ _ ask => do
    core (setReducibilityStatus ``hidden .reducible)
    ask
    core (setReducibilityStatus ``hidden .irreducible)
    ask),
  ("a rollback of Core", fun _ _ _ _ ask => do
    let s ← (Core.saveState : CoreM _)
    core (setReducibilityStatus ``hidden .reducible)
    ask
    core s.restore
    ask)]

def run (first : Bool) (change : String × (Expr → Expr → Expr → Expr → Ask → MetaM Unit)) : MetaM Unit := do
  withLocalDeclD `x nat fun x => do
    let m ← mkFreshExprMVar nat
    let t ← mkFreshExprMVar (mkSort (.succ (← mkFreshLevelMVar)))
    let i ← mkFreshExprMVar (cls ``A (mkConst ``T)) .synthetic
    let round ← IO.mkRef 0
    let ask : MetaM Unit := do
      round.modify (· + 1)
      for (n, q) in questions do
        let s ← getMCtx
        let r ← try q m t i x catch e => pure m!"throws {e.toMessageData}"
        let r ← addMessageContext r
        let text := ((← r.toString).splitOn "\n").head!
        setMCtx s
        IO.println s!"{change.1} | {← round.get} | {n} | {text.take 100}"
    if first then ask
    change.2 m t i x ask

run_meta do
  for c in changes do
    for first in [true, false] do
      let s ← saveState
      try run first c catch e => IO.println s!"FAILED {c.1}: {← e.toMessageData.toString}"
      s.restore
