import Lean
/-!
spec 023 FR114: dot notation's info. Each access records the value it is on for completion
(`addDotCompletionInfo`), before the field is resolved; `.id` records its expected type
(`resolveDottedIdentFn`'s `CompletionInfo.dotId`). An identifier with fields has its node at its first
component, and its completion for all of it.
-/
open Lean Elab Command in
/-- `#info_trees in c` without the numbers of fresh metavariables, which slean counts otherwise. -/
elab "#trees " "in " c:command : command => do
  elabCommand c
  for t in (← getInfoState).substituteLazy.get.trees do
    let first :: rest := ((← t.format).pretty 100000).splitOn "?_uniq." | return
    logInfo (first ++ String.join (rest.map fun s => "?_uniq" ++ String.ofList (s.toList.dropWhile Char.isDigit)))

structure Point where
  x : Nat
  y : Nat

namespace Point
def swap (p : Point) : Point := ⟨p.y, p.x⟩
def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def origin : Point := ⟨0, 0⟩
end Point

axiom p : Point
axiom f : Nat → Point
axiom h : 1 = 1 ∧ 2 = 2

#trees in
#check p.x
#trees in
#check p.swap.y
#trees in
#check (f 0).swap.add p
#trees in
#check (p.add p).1
#trees in
#check p |>.swap |>.add p |>.x
#trees in
#check h.2.symm
#trees in
#check Point.add .origin (.mk 1 2)
#trees in
#check (Point.add .origin <| .swap p).x
#trees in
example (q : Point) : Point := .swap q
#trees in
example (h : 1 = 1 ∧ 2 = 2) : 2 = 2 ∧ 1 = 1 := ⟨h.right, h.1.symm⟩

-- `elabAppFn` takes `f.{u}` apart under an access, as it does an identifier.
structure Box.{u} (α : Type u) where
  val : α

def Box.twice.{u} {α : Type u} (b : Box.{u} α) : α × α := (b.val, b.val)
def Box.one.{u} : Box.{u} (ULift.{u} Nat) := ⟨⟨1⟩⟩

#trees in
#check Box.one.{0}.val
#trees in
#check Box.one.{0}.twice.1.down
#trees in
#check (Box.mk.{0} 3).twice
#trees in
#check Prod.mk Box.one.{0}.twice Box.one.{1}.val
