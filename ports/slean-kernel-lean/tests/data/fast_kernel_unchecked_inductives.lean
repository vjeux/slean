import Lean

/-! The inductive types and structures the elaborator adds without checking (`add(d, false)`, which
checks an inductive block and generates its constants all the same) are the fast kernel's
(spec 014 FR15): a plain type, an indexed family, a structure, a mutual and a nested block, and a structure whose
constructor's type holds metadata (a `match`), which its generated recursor holds too. -/

inductive Color where
  | red | green | blue
  deriving Repr, DecidableEq

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

structure Point where
  x : Nat
  y : Nat
  deriving Repr

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

inductive Tree where
  | node : List Tree → Tree

structure WithMatch where
  f : Nat → Option Nat
  h : ∀ n, (match f n with | some e => e | none => 0) = 0

def Tree.size : Tree → Nat
  | .node ts => 1 + (ts.attach.map fun ⟨t, _⟩ => t.size).sum

#eval Color.green
#eval ({ x := 1, y := 2 } : Point)
#eval (Tree.node [.node [], .node [.node []]]).size
#check @Vec.rec
#check @Even.rec
#check @Tree.rec_1
#check @WithMatch.rec
