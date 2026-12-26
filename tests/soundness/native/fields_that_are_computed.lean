-- by-definition-before: 4.38.0 lean4#16925 lean4#16926 lean4#17150
/-! Types with computed fields: their values have a form of their own in compiled code, which each `match` has to know. -/

class Weight (α : Type) where
  weight : α → Nat

instance itself : Weight Nat := ⟨fun n => n⟩

inductive Cell (α : Type) (w : Weight α) (z : Nat) where
  | blank
  | bar
  | letter (x : α)
with
  @[computed_field] wt : (α : Type) → (w : Weight α) → (z : Nat) → Cell α w z → Nat
    | _, _, z, .blank => z
    | _, _, z, .bar => z
    | _, w, _, .letter x => w.weight x

/-- With this, there's a copy of `Cell.wt` for `itself`. -/
def weightOf (c : Cell Nat itself 0) : Nat := Cell.wt Nat itself 0 c

@[noinline] def same (n : Nat) : Nat := n

def total (c : Cell Nat itself 0) (n : Nat) : Nat :=
  let d : Cell Nat itself 0 := match c with
    | .blank => .bar
    | .bar => .blank
    | .letter _ => c
  let p := same n
  Cell.wt Nat itself 0 d + p

def totals (n : Nat) : List Nat := [total (.letter n) 0, total .bar n, total .blank n, weightOf (.letter n)]

theorem totals_eq : totals 5 = [5, 5, 5, 5] := by decide
theorem totals_eq' : totals 5 = [5, 5, 5, 5] := by native_decide

/-- All that its constructors hold is proofs. -/
inductive Order (a b : Nat) where
  | lt (h : a < b)
  | eq (h : a = b)
  | gt (h : b < a)
with
  @[computed_field, macro_inline] sign : (a b : Nat) → Order a b → Nat
    | _, _, .lt _ => 1
    | _, _, .eq _ => 0
    | _, _, .gt _ => 2

def order (a b : Nat) : Order a b :=
  if h : a < b then .lt h
  else if e : a = b then .eq e
  else .gt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) fun e' => e e'.symm)

def isGreater {a b : Nat} : Order a b → Bool
  | .gt _ => true
  | _ => false

def orders (a b : Nat) : List (Nat × Bool) := [(order a b).sign, (order b a).sign, (order a a).sign].zip [isGreater (order a b), isGreater (order b a), isGreater (order a a)]

theorem orders_eq : orders 1 0 = [(2, true), (1, false), (0, false)] := by decide
theorem orders_eq' : orders 1 0 = [(2, true), (1, false), (0, false)] := by native_decide

/-- One constructor's function comes where the type isn't its other form yet. -/
inductive Leaf where
  | a
  | b (x : Nat)
  | c (x : Nat)
with
  @[computed_field] tag : Leaf → Nat
    | .a => 10
    | .b x => x + 1
    | .c x => x + 2

@[noinline] def leafA : Leaf := .a

def isLeafA (b : Bool) (y : Leaf) : Nat :=
  let e : Leaf := match b with
    | true => inline (inline leafA)
    | false => y
  match e with
  | .a => 100
  | _ => 200

theorem isLeafA_eq : (isLeafA true (.b 5), isLeafA false (.b 5), isLeafA false .a) = (100, 200, 100) := by decide
theorem isLeafA_eq' : (isLeafA true (.b 5), isLeafA false (.b 5), isLeafA false .a) = (100, 200, 100) := by native_decide

#print axioms totals_eq'
#print axioms orders_eq'
#print axioms isLeafA_eq'

def main : IO Unit := do
  IO.println s!"{totals (same 5)}"
  IO.println s!"{orders (same 1) (same 0)}"
  IO.println s!"{isLeafA (same 1 == 1) (.b 5)} {isLeafA (same 1 == 2) (.b 5)} {(Leaf.c (same 7)).tag}"
#eval main
