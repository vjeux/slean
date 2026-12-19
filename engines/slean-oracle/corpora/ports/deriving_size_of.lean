/-!
Exercises `Lean.Elab.Deriving.SizeOf.mkSizeOfHandler` (slean-deriving's port): `deriving
instance SizeOf` for inductive types whose instances were not made at declaration time, for a
structure, the error path (a mutual pair: the instances of `Even` already cover `Odd`, so the
second one fails), and a non-inductive type, which the handler leaves to the next one.
-/

set_option genSizeOf false in
inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

deriving instance SizeOf for Tree

#check (inferInstance : SizeOf Tree)
#reduce sizeOf (Tree.node .leaf (.node .leaf .leaf))

set_option genSizeOf false in
mutual
inductive Even where
  | zero : Even
  | succ : Odd → Even
inductive Odd where
  | succ : Even → Odd
end

deriving instance SizeOf for Even, Odd

#reduce sizeOf (Even.succ (Odd.succ .zero))

set_option genSizeOf false in
structure Pair (α : Type) where
  fst : α
  snd : α

deriving instance SizeOf for Pair

#reduce sizeOf (Pair.mk 3 4)

def Alias := Nat

deriving instance SizeOf for Alias
