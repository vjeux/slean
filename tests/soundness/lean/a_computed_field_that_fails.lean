-- by-definition: a type whose computed field can't be made has none, in its code neither
/-! After the error, a value of the type is one without computed fields: what's built and what's taken apart go by the same form. -/

inductive Tree where
  | leaf (n : Nat) (b : Bool)
  | node (l r : Tree)
with
  @[computed_field] text : Tree → String
    | .leaf n b => toString (n + sizeOf (Tree.leaf n b))
    | .node _ _ => "x"

def first : Tree → Nat
  | .leaf n _ => n
  | .node l _ => first l

#eval first (.node (.leaf 7 true) (.leaf 1 false))
#eval Tree.leaf.elim (motive := fun _ => Nat) (.leaf 5 true) rfl (fun n b => n + b.toNat)
theorem first_eq : first (.node (.leaf 7 true) (.leaf 1 false)) = 7 := by rfl
#print axioms first_eq

-- the first type's field could be made, the second's can't
mutual
inductive A where
  | leaf (n : Nat) (b : Bool)
  | node (l : A) (r : B)
with
  @[computed_field] text : A → String
    | .leaf n _ => toString n
    | .node _ _ => "x"
inductive B where
  | leaf (n : UInt64) (b : Bool)
  | node (l : A) (r : B)
with
  @[computed_field] text : B → String
    | .leaf n b => toString (n.toNat + sizeOf (B.leaf n b))
    | .node _ _ => "x"
end

def ofA : A → Nat
  | .leaf n b => n + b.toNat
  | .node _ _ => 100
def ofB : B → Nat
  | .leaf n b => n.toNat + b.toNat
  | .node a _ => ofA a

#eval [ofA (.leaf 7 true), ofB (.leaf 9 false), ofB (.node (.leaf 4 true) (.leaf 9 false))]
#eval A.leaf.elim (motive_1 := fun _ => Nat) (.leaf 7 true) rfl (fun n b => n + b.toNat)
#eval B.leaf.elim (motive_2 := fun _ => Nat) (.leaf 9 true) rfl (fun n b => n.toNat + b.toNat)

-- no value at all
inductive C where
  | a (n : UInt8)
  | b
with
  @[computed_field] text : C → String
    | .a n => nobody n
    | .b => "x"

#eval C.a.elim (motive := fun _ => Nat) (.a 200) rfl (fun n => n.toNat)
