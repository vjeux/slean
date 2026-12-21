/-! spec 027 FR28: `Op.toTree` ends with `synthesizeSyntheticMVars (postpone := .yes)` once its
leaves are elaborated, which synthesizes the instances an earlier term left pending: in
`⟨n, n + 1, n + 2⟩`, the `1`'s `OfNat ?α 1`, stuck at its own tree, is synthesized at `n + 2`'s
(its type `Nat` by then), and the `2`'s stays pending until the definition's end. The tree's own
literals are not synthesized there: Lean's leaves have no expected type yet (`applyCoe` types
them after). The shadow build compares the native answer's pending instances with Lean's. -/

structure P8 where
  a : Nat
  b : Nat
  c : Nat

def f8 (n : Nat) : P8 := ⟨n, n + 1, n + 2⟩

def g8 (n m : Nat) : Bool := n + 1 == m + 2 && m * 3 == 4

#eval (f8 5).c
#eval g8 3 2
