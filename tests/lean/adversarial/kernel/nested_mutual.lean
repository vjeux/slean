/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): nested and mutual inductive types. The
kernel translates nested occurrences (through `List`, `Array`, `Option`, `Prod`, an indexed family
and each other) into a mutual block with auxiliary types, generates `rec`, `rec_<i>`, `casesOn`,
`below`, `brecOn` and `sizeOf` for the original types, and must give them exactly as Lean's kernel
does: the recursors' types are printed, structural recursion over each shape computes by `rfl` and
`decide` through the auxiliary recursors, and the `.olean` is replayed by `leanchecker`.
-/

inductive Rose (α : Type u) where
  | node : α → List (Rose α) → Rose α

inductive ATree where
  | mk : Array ATree → ATree

inductive OTree where
  | leaf
  | node : Option OTree → Option OTree → OTree

inductive PTree where
  | mk : List (Nat × PTree) → PTree

/-- Three containers deep: `List (Array (Option Deep))`. -/
inductive Deep where
  | mk : List (Array (Option Deep)) → Deep

/-- Nested through the same container twice, at two different arguments. -/
inductive Twice where
  | mk : List Twice → List (List Twice) → Twice

mutual
  inductive Even' where
    | zero
    | succ : List Odd' → Even'
  inductive Odd' where
    | succ : Array Even' → Odd'
end

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

/-- Nested through an indexed family, the index a field. -/
inductive VTree where
  | mk : (n : Nat) → Vec VTree n → VTree

/-- Nested under a function: positive, through a parameter of `Prod`. -/
inductive FTree where
  | mk : (Nat → Nat × FTree) → FTree
  | leaf : FTree

/-- A nested occurrence beside a parameter that changes nothing: `Sum`'s two arguments. -/
inductive STree (β : Type) where
  | mk : Sum β (STree β) → List (Sum (STree β) β) → STree β

#check @Rose.rec
#check @Rose.rec_1
#check @ATree.rec
#check @ATree.rec_1
#check @ATree.rec_2
#check @Deep.rec_3
#check @Twice.rec_2
#check @Even'.rec
#check @Odd'.rec
#check @Even'.rec_3
#check @VTree.rec_1
#check @FTree.rec
#check @STree.rec_2
#check @Rose.node.sizeOf_spec
#check @Deep.mk.sizeOf_spec

/-! Structural recursion through each shape, computed by the kernel. -/

mutual
  def Rose.size : Rose α → Nat
    | .node _ cs => 1 + Rose.sizes cs
  def Rose.sizes : List (Rose α) → Nat
    | [] => 0
    | c :: cs => c.size + Rose.sizes cs
end

def r1 : Rose Nat := .node 1 [.node 2 [], .node 3 [.node 4 [], .node 5 []]]
example : r1.size = 5 := rfl
example : r1.size = 5 := by decide
theorem rose_size : r1.size = 5 := by decide

mutual
  def ATree.count : ATree → Nat
    | .mk cs => 1 + ATree.countA cs
  def ATree.countA : Array ATree → Nat
    | ⟨cs⟩ => ATree.countL cs
  def ATree.countL : List ATree → Nat
    | [] => 0
    | c :: cs => c.count + ATree.countL cs
end

def a1 : ATree := .mk #[.mk #[], .mk #[.mk #[]]]
theorem atree_count : a1.count = 4 := by decide

mutual
  def OTree.depth : OTree → Nat
    | .leaf => 0
    | .node l r => 1 + max (OTree.depthO l) (OTree.depthO r)
  def OTree.depthO : Option OTree → Nat
    | none => 0
    | some t => t.depth
end

example : (OTree.node (some (.node none (some .leaf))) none).depth = 2 := rfl

mutual
  def Even'.n : Even' → Nat
    | .zero => 0
    | .succ os => 1 + Odd'.ns os
  def Odd'.n : Odd' → Nat
    | .succ es => 1 + Even'.ns es.toList
  def Odd'.ns : List Odd' → Nat
    | [] => 0
    | o :: os => o.n + Odd'.ns os
  def Even'.ns : List Even' → Nat
    | [] => 0
    | e :: es => e.n + Even'.ns es
end

example : (Even'.succ [.succ #[.zero, .zero]]).n = 2 := by decide

def VTree.nodes : VTree → Nat
  | .mk _ v => 1 + go v
where
  go {n} : Vec VTree n → Nat
    | .nil => 0
    | .cons t v => t.nodes + go v

example : (VTree.mk 2 (.cons (.mk 0 .nil) (.cons (.mk 0 .nil) .nil))).nodes = 3 := rfl

/-! The recursors compute on constructors (iota through the auxiliary types). -/

example (motive_1 : Rose Nat → Sort u) (motive_2 : List (Rose Nat) → Sort u)
    (node : (a : Nat) → (cs : List (Rose Nat)) → motive_2 cs → motive_1 (.node a cs))
    (nil : motive_2 []) (cons : (h : Rose Nat) → (t : List (Rose Nat)) → motive_1 h → motive_2 t →
      motive_2 (h :: t)) :
    @Rose.rec Nat motive_1 motive_2 node nil cons (.node 7 []) = node 7 [] nil := rfl

#print axioms rose_size
#print axioms atree_count
