import Lean
/-!
spec 023 FR102: a question that ends with an exception leaves the metavariables it assigned until then assigned, and those it
made declared; `checkpointDefEq` takes back what its own comparison did, and nothing else does. slean gave the exception alone.
`rewrite` says why its motive isn't type correct from the check that found it: slean checked the motive again in the state the
first check had left, which saved other values.
-/
open Lean Meta

inductive Vec : Nat → Type
  | nil : Vec 0
  | cons (n : Nat) (a : Nat) (v : Vec n) : Vec (n + 1)
def len {n : Nat} (_ : Vec n) : Nat := n
opaque two : Nat → Nat → Nat
theorem two_three (a : Nat) : two a 3 = a := sorry
theorem add_c (a b : Nat) : a + b = b + a := Nat.add_comm a b
def nat := mkConst ``Nat
def two' (a b : Expr) := mkApp2 (mkConst ``two) a b
def cons (n a v : Expr) := mkApp3 (mkConst ``Vec.cons) n a v
def len' (n v : Expr) := mkApp2 (mkConst ``len) n v
def nobody := Expr.fvar ⟨`nobody⟩

/-- The metavariables' values as they are, and of those they name. -/
def context (ms : Array MVarId) : MetaM String := do
  let mut ms := ms
  let mut out := #[]
  let mut i := 0
  while i < ms.size do
    if let some v := (← getMCtx).eAssignment.find? ms[i]! then
      for m in (v.collectMVars {}).result do unless ms.contains m do ms := ms.push m
      let v := v.replace fun
        | .mvar id => some (.const (.mkSimple s!"?{(ms.idxOf? id).getD 99}") [])
        | .fvar _ => some (.const `v [])
        | _ => none
      out := out.push s!"?{i} := {v}"
    i := i + 1
  return ", ".intercalate out.toList

def ask (what : String) (x : Expr → Expr → MetaM Unit) : MetaM Unit := do
  let a ← mkFreshExprMVar nat
  let b ← mkFreshExprMVar nat
  let r ← try x a b; pure "no exception" catch ex => pure s!"{(← ex.toMessageData.toString).takeWhile (· != '\n')}"
  logInfo m!"{what}: {r}; {← context #[a.mvarId!, b.mvarId!]}"

run_meta withLocalDeclD `x nat fun x => do
  let rw (e : Expr) (rule : Expr) : MetaM Unit := do
    let g ← mkFreshExprSyntheticOpaqueMVar e
    discard <| g.mvarId!.rewrite e rule
  ask "kabstract, the exception at the second instance" fun a b => do
    discard <| kabstract (two' (two' a b) (two' nobody (mkNatLit 4))) (two' b (mkNatLit 3))
  ask "kabstract, the exception at the first" fun a b => do
    discard <| kabstract (two' (two' nobody (mkNatLit 3)) (two' a (mkNatLit 3))) (two' b (mkNatLit 3))
  ask "rw, the exception at the second instance" fun a b => rw (two' (two' a b) (two' nobody (mkNatLit 4))) (mkConst ``two_three)
  ask "rw, the motive isn't type correct" fun a b => do
    a.mvarId!.assign b
    rw (len' (mkNatAdd x b) (cons a b (cons a x (mkConst ``Vec.nil)))) (mkConst ``add_c)
  ask "rw, the rule doesn't fit its argument" fun a b => rw (two' a b) (mkApp (mkConst ``two_three) (mkConst ``True))
  ask "rw, no instance" fun a b => rw (two' (mkNatAdd a b) x) (mkApp2 (mkConst ``add_c) (two' x x) x)
  ask "check" fun a b => check (len' x (cons a b (cons a x (mkConst ``Vec.nil))))
  ask "isTypeCorrect" fun a b => discard <| isTypeCorrect (len' x (cons a b (cons a x (mkConst ``Vec.nil))))
  ask "simp, an unknown variable" fun a b => do
    let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst ``two_three])
    discard <| simp (two' (two' a b) (two' nobody (mkNatLit 3))) ctx
  ask "whnf, the exception inside" fun a b => do
    a.mvarId!.assign b
    b.mvarId!.assign x
    discard <| whnf (.proj ``Prod 0 (two' a nobody))
