import Lean
open Lean Meta

/-! SimpTheorems' `BEq Origin`/`Hashable Origin` instance objects and the Canonicalizer's
pointer-based `BEq ExprVisited`/`Hashable ExprVisited` against Lean: Origin equality ignores
`post` but not `inv`, other origins compare by key; ExprVisited is equal only for the same
object, and its hash agrees for the same object (addresses vary, so only comparisons print). -/

def hashOf {α} [Hashable α] (a : α) : UInt64 := hash a
def beqOf {α} [BEq α] (a b : α) : Bool := a == b

#eval do
  let o1 : Origin := .decl `foo (post := true) (inv := false)
  let o2 : Origin := .decl `foo (post := false) (inv := false)
  let o3 : Origin := .decl `foo (post := true) (inv := true)
  let o4 : Origin := .fvar ⟨`h⟩
  let o5 : Origin := .other `bar
  IO.println s!"{beqOf o1 o2} {beqOf o1 o3} {beqOf o4 o4} {beqOf o4 o5} {beqOf o1 o5}"
  IO.println s!"{hashOf o1} {hashOf o2} {hashOf o3} {hashOf o4} {hashOf o5}"
  let inst : BEq Origin := inferInstance
  let instH : Hashable Origin := inferInstance
  IO.println s!"{inst.beq o1 o2} {instH.hash o3}"

unsafe def visited : IO Unit := do
  let e := mkApp (mkConst ``Nat.succ) (mkNatLit 1)
  let r ← IO.mkRef 1
  let e' := mkApp (mkConst ``Nat.succ) (mkNatLit (← r.get))
  let a : Canonicalizer.ExprVisited := ⟨e⟩
  let b : Canonicalizer.ExprVisited := ⟨e⟩
  let c : Canonicalizer.ExprVisited := ⟨e'⟩
  IO.println s!"{beqOf a b} {beqOf a c} {hashOf a == hashOf b} {hashOf a == hashOf c}"

#eval visited
