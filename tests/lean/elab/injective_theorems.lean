/-!
Injectivity theorems of inductive types (Lean/Meta/Injective.lean): `C.inj`, the `simp` lemma
`C.injEq`, the on-demand heterogeneous `C.hinj`, and their traces (spec 001 FR1/FR3,
spec 004 FR9).
-/

inductive T where
  | leaf
  | node (a : Nat) (l r : T)
  | tagged {α : Type} (x : α) (h : True)

#check @T.node.inj
#check @T.node.injEq
#check @T.tagged.inj
#check @T.tagged.injEq
#check @T.node.hinj

structure P (α : Type) where
  x : α
  y : Nat
  h : y > 0

#check @P.mk.inj
#check @P.mk.injEq

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons (a : α) (v : Vec α n) : Vec α (n+1)

#check @Vec.cons.inj
#check @Vec.cons.injEq
#check @Vec.cons.hinj

example (a b : Nat) (l r l' r' : T) (h : T.node a l r = T.node b l' r') : a = b := by
  injection h

example (a b : Nat) : (T.node a .leaf .leaf = T.node b .leaf .leaf) = (a = b) := by
  simp

set_option trace.Meta.injective true in
inductive U where
  | mk (n : Nat) (s : String)
