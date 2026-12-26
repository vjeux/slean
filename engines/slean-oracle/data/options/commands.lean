import Lean
/-!
`cargo xtask oracle options` (spec 040 FR127) asks this file with every value of every option. What commands, linters, tactics and derived
instances say, by the defaults of most of them.
-/
def unused (n m : Nat) : Nat := n
def shadow (nil : List Nat) : Nat := nil.length
def pat : Nat × Nat → Nat | (a, b) => a
theorem unused_simp (a b : Nat) : a + b = b + a := by simp [Nat.add_comm, Nat.mul_comm]
theorem looping (a b : Nat) (h : a = b) : b = a := by simp [h.symm, h]
theorem unnecessary (a : Nat) (h : a = 1) : a = 1 := by simpa using h
section
variable (n : Nat) [Inhabited Nat] (h : n = n)
theorem section_var : 1 = 1 := by rfl
omit [Inhabited Nat] in
theorem omitted : n = n := h
end
@[deprecated Nat.add_comm (since := "2024-01-01")] theorem old : 1 = 1 := rfl
example : 1 = 1 := old
@[deprecated "no more" (since := "2024-01-01")] def oldDef := 1
#eval oldDef
/-- A doc. -/ def documented := 1
def noDoc := 1
instance : Coe Nat String := ⟨toString⟩
def coerced : String := (1 : Nat)
def dup.dup := 1
namespace A def c := 1 end A
namespace B def c := 2 end B
open A B in
#check c
open A in
open Nat in
#check c
theorem rcases_pat (h : ∃ x : Nat, x = 1 ∧ x < 2) : True := by
  obtain ⟨x, h1, h2⟩ := h
  rcases h1 with rfl | _
  trivial
def prop : 1 = 1 := rfl
theorem unreachable (p : Prop) (h : p) : p := by exact h <;> skip
theorem seq (p q : Prop) (h : p) (g : q) : p ∧ q := by constructor <;> assumption
theorem rwa_ (a b : Nat) (h : a = b) (g : b = 1) : a = 1 := by rwa [h]
inductive Color | red | green | blue deriving Repr, DecidableEq, Ord, Hashable, Inhabited, BEq
#print Color.toCtorIdx
#check @Color.red.sizeOf_spec
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (a : α) (v : Vec α n) : Vec α (n + 1)
#check @Vec.cons.inj
#check @Vec.cons.injEq
#check @Vec.noConfusionType
inductive Fixed (α : Type) (n : Nat) : Nat → Type | mk : Fixed α n n
#check @Fixed.rec
structure P1 where (x : Nat)
structure P2 where (x : Nat) (y : Nat)
structure PP extends P1, P2 where (z : Nat)
#print PP
#check @PP.casesOn
def matching : Nat → Nat → Nat | 0, 0 => 1 | 0, _ => 2 | _, 0 => 3 | _, _ => 4
#print matching
def redundant : Nat → Nat | 0 => 1 | n => n | 5 => 6
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
#print fib
#check @fib.induct
#check @fib.eq_def
#check @fib.eq_1
def ack : Nat → Nat → Nat | 0, n => n + 1 | m + 1, 0 => ack m 1 | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
#print ack
#check @ack.eq_1
#print axioms ack
def wf (xs : List Nat) : Nat := match xs with | [] => 0 | x :: xs => x + wf (xs.filter (· < x))
termination_by xs.length
decreasing_by simp; exact Nat.lt_succ_of_le (List.length_filter_le _ _)
def loop (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 2 = 0 then continue
    s := s + i
  repeat
    if s > 10 then break
    s := s + 1
  return s
#eval loop 10
#eval (Color.red, some 1, #[1, 2], "a", 'b', 1.5)
structure NoRepr where (f : Nat)
#eval (⟨1⟩ : NoRepr)
#eval IO.println "a"
#eval (2 : Nat) ^ 300 % 7
#guard_msgs in #eval 1
/-- info: 2 -/
#guard_msgs in #eval 1
example (p : Nat → Prop) (h : ∀ x, p x) : p 1 := by grind
example (a b c : Nat) (h : a < b) (g : b < c) : a < c := by grind
example (f : Nat → Nat) (h : f 1 = 2) (g : f 2 = 3) : f (f 1) = 4 := by grind
example (a b : Nat) : max a b = max b a := by grind
example (x y : Nat) (h : x ≤ y) : x ≤ y + 1 := by omega
example (x : Nat) : x + 0 = x := by try?
example (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by simp?; omega
example (p q r : Prop) : (p → q) → (q → r) → p → r := by tauto
example (a b : Nat) (h : a = b) : b = a := by sorry
example (x : BitVec 8) (h : x < 5) : x < 6 := by bv_decide
example (x : BitVec 8) : x < 5 := by bv_decide
private def hidden := 1
#check hidden
open Lean in
run_cmd logInfo m!"{mkConst ``hidden} {mkNatLit 3} {mkFVar ⟨`a⟩} {← Elab.Command.liftTermElabM (Meta.mkFreshExprMVar none)}"
#check (fun (x : Nat) => (fun (y : Nat) => x + y) x)
set_option pp.analyze true in
#check fun (xs : List Nat) (h : xs ≠ []) => (xs.head h, (default : Nat), (⟨1, by decide⟩ : Fin 3), id (α := Nat) 1, (fun x => x : Nat → Nat))
set_option pp.raw true in
#check fun (x : Nat) => x + 1
set_option pp.showLetValues false in
example : let x := 1; x = 1 := by intro x; trace_state; rfl
namespace Loops
set_option autoImplicit true
structure Point (α : Type) where
  x : α
  y : α := x
  deriving Repr, BEq, Hashable, Inhabited, DecidableEq
#eval ({ x := 1 } : Point Nat)
#print Point
class Shape (α : Type) where
  area : α → Nat
instance : Shape (Point Nat) := ⟨fun p => p.x * p.y⟩
#eval Shape.area ({ x := 2, y := 3 } : Point Nat)
def sum (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    if x > 3 then break
    s := s + x
  while s < 100 do s := s * 2 + 1
  return s
#eval sum [1, 2, 3, 4, 5]
theorem t1 (a b c : Nat) (h : a = b) (g : b = c) : a = c := by simp_all
theorem t2 (p q : Prop) : p ∧ q → q ∧ p := by grind
theorem t3 (x : Nat) (h : x < 5) : x * 2 < 10 := by omega
example (xs : List Nat) : (xs ++ []).length = xs.length := by simp?
example (x y : Nat) : x + y = y + x := by exact?
inductive Tree (α : Type) | leaf | node (l : Tree α) (v : α) (r : Tree α)
  deriving Repr
def Tree.size : Tree α → Nat | leaf => 0 | node l _ r => l.size + 1 + r.size
#print axioms t2
#check @Tree.size.induct
theorem Tree.size_leaf : (Tree.leaf : Tree α).size = 0 := by rfl
example (t : Tree Nat) (h : t.size = 0) : t = .leaf := by cases t <;> simp [Tree.size] at h ⊢
example (a b : Nat) : a = b := by
  induction a with
  | zero => skip
  | succ n ih => trace_state; sorry
def f (n : Nat) : Nat := match n, n with | 0, _ => 1 | n + 1, _ => f n + 1
termination_by n
#print f
#eval f 10
example : ∃ x : Nat, x > 3 := ⟨_, by decide⟩
mutual
def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n
end
#eval isEven 100
example (x : BitVec 8) : x &&& x = x := by bv_decide
end Loops
