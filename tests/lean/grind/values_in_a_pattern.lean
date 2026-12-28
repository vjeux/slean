import Lean
/-!
spec 027 FR80, spec 001 FR5: `is_value x` and `is_strict_value x` of a `grind_pattern`, asked of terms of every kind that they tell apart: numbers, their
negatives and quotients, texts, constructors with values in them and with others, lambdas, and `x + n`. Lean goes down `x + n` by one at a time, so a
large `n` ends at the limit of heartbeats; until Dec 28, 2026 slean's stack ended first, and with it the process.
-/
set_option warn.sorry false

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

axiom F {α : Sort u} : α → Nat
axiom G {α : Sort u} : α → Nat
axiom ofValue {α : Sort u} : ∀ x : α, F x = 1
axiom ofStrict {α : Sort u} : ∀ x : α, G x = 1
grind_pattern ofValue => F x where
  is_value x
grind_pattern ofStrict => G x where
  is_strict_value x

open Lean Meta Elab Term in
/-- For each term whether `F` and `G` of it are 1 for `grind`: whether it's a value, and a strict one. -/
elab "values " es:term,+ : command => Command.runTermElabM fun _ => do
  for e in es.getElems do
    let ask (f : Name) : TermElabM Bool := withoutModifyingState do
      let x ← elabTermAndSynthesize e none
      let goal ← mkFreshExprMVar (← mkEq (← mkAppM f #[x]) (mkNatLit 1))
      try
        let left ← Tactic.run goal.mvarId! do Tactic.evalTactic (← `(tactic| grind -verbose))
        return left.isEmpty
      catch _ => return false
    IO.println s!"{e.raw.reprint.getD "" |>.trimAscii}: {← ask ``F} {← ask ``G}"

variable (n : Nat) (i : Int) (t : Tree) (s : String) (b : BitVec 8)

values 5, n, n + 1, n + 3, n + 400, Nat.succ 4, Nat.succ n, Nat.succ (Nat.succ 7), 2 + 3, Nat.zero, 4 * 5, n * 2
values (5 : Int), (-5 : Int), i, -i, i + 1, (3 / 4 : Int), (3 / i : Int), (i / 3 : Int), (- 3 / 4 : Int), - (- (2 : Int)), Int.ofNat 3, Int.ofNat n, Int.negSucc 3
values "abc", s, 'a', "a" ++ "b", (3 : Fin 5), (3 : UInt8), (3#8 : BitVec 8), b, true, false, ()
values Tree.leaf 3, Tree.leaf n, Tree.node (.leaf 1) (.leaf 2), Tree.node (.leaf n) (.leaf 2), Tree.node (.leaf 1) t, Tree.node (.leaf 1) (.node (.leaf 2) (.leaf (n + 2)))
values [1, 2, 3], [1, n, 3], [1, 2, n], 1 :: [2], (n :: []), ([] : List Nat), #[1, 2], (3, 4), (3, n), (n, 3), some 3, some n, (none : Option Nat), [some (1, 'a'), none]
values fun x : Nat => x, fun _ : Nat => n, some (fun x : Nat => x), Nat.succ, Tree.node, [fun x : Nat => x + n]


section
/- `x + n`, one at a time: as far as the heartbeats go -/
variable (a c : Nat)
set_option maxHeartbeats 20000 in
example (h : F (c + 536870912) = a) : a = 1 := by grind
set_option maxHeartbeats 40000 in
example (h : F (some (c + 536870912)) = a) : a = 1 := by grind
example (h : F [c + 536870912] = a) : a = 1 := by grind
end
