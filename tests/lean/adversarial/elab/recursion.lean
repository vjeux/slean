import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): recursive definitions. Which way each is compiled
(structural over which argument, well-founded with which measure, a fixpoint, `partial`, `unsafe`), what
is refused and with which message, what the equation, unfolding and induction theorems say, and what
reduces: mutual and nested groups, `where` and `let rec` with what they capture, indexed families,
`termination_by` with holes and `?`, `decreasing_by`, measures that need `sizeOf` or an attached proof,
and definitions that only look recursive.
-/
set_option pp.proofs true

/-! ## Structural -/
def add : Nat → Nat → Nat | n, 0 => n | n, m + 1 => add n m + 1
#print axioms add
#print add
#check @add.eq_1
#check @add.eq_2
#check @add.eq_def
#check @add.induct
#check @add.induct_unfolding
#check @add.fun_cases
example : add 2 3 = 5 := rfl
example (n m : Nat) : add n (m + 1) = add n m + 1 := rfl
example (n m : Nat) : add (n + 1) m = add n m + 1 := rfl
def two : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => two n
#check @two.eq_3
#check @two.induct
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
example : fib 10 = 55 := rfl
example : fib 10 = 55 := by decide
def chooses (a b : Nat) : Nat := match b with | 0 => a | b + 1 => chooses (a + 1) b
termination_by structural b
def wrongArg (a b : Nat) : Nat := match b with | 0 => a | b + 1 => wrongArg (a + 1) b
termination_by structural a
def notSmaller : Nat → Nat | 0 => 0 | n + 1 => notSmaller (n + 1)
def notStructural (n : Nat) : Nat := if n = 0 then 0 else notStructural (n / 2)
termination_by structural n
inductive Tree (α : Type) | leaf | node (l : Tree α) (x : α) (r : Tree α)
def Tree.size : Tree α → Nat | leaf => 0 | node l _ r => l.size + 1 + r.size
def Tree.mirror : Tree α → Tree α | leaf => leaf | node l x r => node r.mirror x l.mirror
#check @Tree.mirror.induct
theorem Tree.size_mirror (t : Tree α) : t.mirror.size = t.size := by induction t with | leaf => rfl | node l x r hl hr => simp only [mirror, size, hl, hr]; omega
theorem Tree.size_mirror' (t : Tree α) : t.mirror.size = t.size := by fun_induction mirror t <;> simp_all only [size]; omega
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (x : α) (v : Vec α n) : Vec α (n + 1)
def Vec.toList : Vec α n → List α | nil => [] | cons x v => x :: v.toList
def Vec.append : Vec α n → Vec α m → Vec α (m + n) | nil, w => w | cons x v, w => cons x (v.append w)
def Vec.head : Vec α (n + 1) → α | cons x _ => x
#check @Vec.append.eq_2
#check @Vec.append.induct
example : (Vec.append (.cons 1 .nil) (.cons 2 .nil)).toList = [1, 2] := rfl

/-! ## Mutual and nested -/
mutual
def even : Nat → Bool | 0 => true | n + 1 => odd n
def odd : Nat → Bool | 0 => false | n + 1 => even n
end
#print axioms even
#check @even.induct
#check @even.mutual_induct
example : even 10 = true := rfl
example : even 101 = false := by decide
mutual
def a1 (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => b1 n
def b1 (n : Nat) : Nat := a1 n
end
mutual
def a2 (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => b2 n
termination_by (n, 0)
def b2 (n : Nat) : Nat := a2 n
termination_by (n, 1)
end
mutual
def a3 (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => b3 n
termination_by n
def b3 (n : Nat) : Nat := a3 n
end
inductive Rose | node (cs : List Rose)
def Rose.count : Rose → Nat | node cs => 1 + countAll cs
where countAll : List Rose → Nat | [] => 0 | c :: cs => c.count + countAll cs
#print axioms Rose.count
example : (Rose.node [.node [], .node [.node []]]).count = 4 := rfl
def Rose.count' : Rose → Nat | node cs => 1 + (cs.attach.map fun ⟨c, _⟩ => c.count').sum
#check @Rose.count'.eq_1
def Rose.depth : Rose → Nat | node cs => (cs.map (·.depth)).foldl max 0 + 1
def Rose.bad : Rose → Nat | node cs => (cs.reverse.map (·.bad)).sum
mutual
inductive Ev : Nat → Prop | zero : Ev 0 | succ : Od n → Ev (n + 1)
inductive Od : Nat → Prop | succ : Ev n → Od (n + 1)
end
theorem Ev.double (h : Ev n) : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩

/-! ## Well-founded -/
def log2 (n : Nat) : Nat := if h : n ≤ 1 then 0 else log2 (n / 2) + 1
#print axioms log2
#check @log2.eq_1
#check @log2.eq_def
#check @log2.induct
example : log2 1024 = 10 := by simp [log2]
example : log2 1024 = 10 := by decide
example : log2 1024 = 10 := by native_decide
def ack : Nat → Nat → Nat | 0, m => m + 1 | n + 1, 0 => ack n 1 | n + 1, m + 1 => ack n (ack (n + 1) m)
termination_by n m => (n, m)
#check @ack.eq_3
def ackAuto : Nat → Nat → Nat | 0, m => m + 1 | n + 1, 0 => ackAuto n 1 | n + 1, m + 1 => ackAuto n (ackAuto (n + 1) m)
def asks (n m : Nat) : Nat := if n > m then asks (n - 1) m else if m > 0 then asks n (m - 1) else 0
termination_by?
def up (n : Nat) (limit : Nat) : Nat := if n < limit then up (n + 1) limit else n
def up' (n : Nat) (limit : Nat) : Nat := if n < limit then up' (n + 1) limit else n
termination_by limit - n
#check @up.eq_1
#check @up.induct
def neverDown (n : Nat) : Nat := neverDown (n + 1)
def neverDown' (n : Nat) : Nat := neverDown' (n + 1)
termination_by n
def needsProof (n : Nat) : Nat := if h : n % 3 = 0 ∧ n > 0 then needsProof (n / 3) else n
decreasing_by exact Nat.div_lt_self h.2 (by decide)
def failsProof (n : Nat) : Nat := if n % 3 = 0 then failsProof (n / 3) else n
decreasing_by omega
def usesSorry (n : Nat) : Nat := if n % 3 = 0 then usesSorry (n / 3) else n
decreasing_by sorry
def gcd (a b : Nat) : Nat := if h : b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
example : gcd 12 18 = 6 := by simp [gcd]
example : gcd 12 18 = 6 := by unfold gcd; simp; unfold gcd; simp [gcd]
def listLen (xs : List Nat) : Nat := if h : xs = [] then 0 else listLen xs.tail + 1
termination_by xs.length
decreasing_by cases xs with | nil => contradiction | cons => simp
def overString (s : String) (i : Nat) : Nat := if i ≥ s.length then 0 else overString s (i + 1) + 1
def lexed (p : Nat × Nat) : Nat := match p with | (0, 0) => 0 | (0, m + 1) => lexed (0, m) | (n + 1, m) => lexed (n, m + 5)
termination_by p
def wrongOrder (n m : Nat) : Nat := if n = 0 then m else wrongOrder (n - 1) (m + 1)
termination_by m
def extraArg (n : Nat) : Nat → Nat := fun k => if n = 0 then k else extraArg (n - 1) (k + 1)
termination_by n
def tooMany (n : Nat) : Nat := if n = 0 then 0 else tooMany (n - 1)
termination_by a b => a
def notRecursive (n : Nat) : Nat := n
termination_by n
def notRecursive' (n : Nat) : Nat := n
decreasing_by omega
@[semireducible] def reduces (n : Nat) : Nat := if n = 0 then 0 else reduces (n - 1)
example : reduces 3 = 0 := rfl
example : reduces 0 = 0 := rfl

/-! ## `let rec`, `where`, captures -/
def outer (k : Nat) (xs : List Nat) : List Nat :=
  let rec go (acc : List Nat) : List Nat → List Nat | [] => acc.reverse | x :: xs => go (x + k :: acc) xs
  go [] xs
#check @outer.go
#check @outer.go.eq_2
#check @outer.go.induct
def outer2 (k : Nat) : Nat := helper k + helper2 k
where
  helper : Nat → Nat | 0 => k | n + 1 => helper n + helper2 n
  helper2 (n : Nat) : Nat := n * k
#check @outer2.helper
def inProof (n : Nat) : n + 0 = n := by
  let rec aux : ∀ m : Nat, m = m | 0 => rfl | m + 1 => by have := aux m; rfl
  exact aux n
def twoLevels (n : Nat) : Nat := f n where
  f (m : Nat) : Nat :=
    let rec g : Nat → Nat | 0 => n | k + 1 => g k + m
    g m + n
#check @twoLevels.f.g
def shadow (n : Nat) : Nat := let rec shadow (m : Nat) : Nat := match m with | 0 => n | m + 1 => shadow m; shadow n
#eval shadow 5

/-! ## `partial`, `unsafe`, fixpoints -/
partial def collatz (n : Nat) : Nat := if n ≤ 1 then 0 else collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) + 1
#eval collatz 27
#print axioms collatz
example : collatz 1 = 0 := rfl
partial def noInhabitant (n : Nat) : Fin 0 := noInhabitant n
partial def inhabits (α : Type) (n : Nat) : Option α := inhabits α n
unsafe def loops (n : Nat) : Fin 0 := loops n
def usesUnsafe : Fin 0 := loops 0
def whileOption (p : α → Bool) (f : α → α) (x : α) : Option α := do if p x then whileOption p f (f x) else return x
partial_fixpoint
#check @whileOption.eq_1
#check @whileOption.partial_correctness
def tailRec (n : Nat) : Nat := if n = 0 then 0 else tailRec (n + 1)
partial_fixpoint
def notMonotone (n : Nat) : Nat := if n = 0 then 0 else notMonotone (n + 1) + 1
partial_fixpoint
def stream (n : Nat) : Prop := n > 0 ∧ stream (n + 1)
coinductive_fixpoint
#check @stream.coinduct
def reach (n : Nat) : Prop := n = 0 ∨ reach (n - 1)
inductive_fixpoint
#check @reach.induct

/-! ## Theorems, instances and examples that call themselves -/
theorem ind (n : Nat) : 0 + n = n := by cases n with | zero => rfl | succ n => exact congrArg (· + 1) (ind n)
theorem loop (n : Nat) : n = n := loop n
instance decEven : (n : Nat) → Decidable (∃ m, n = m + m)
  | 0 => .isTrue ⟨0, rfl⟩
  | 1 => .isFalse (by omega)
  | n + 2 => match decEven n with | .isTrue h => .isTrue (h.elim fun m h => ⟨m + 1, by omega⟩) | .isFalse h => .isFalse fun ⟨m, hm⟩ => h ⟨m - 1, by omega⟩
example : ∃ m, 10 = m + m := by decide
example : ¬ ∃ m, 11 = m + m := by decide
example (n : Nat) : Nat := _example n
abbrev loopType : Nat → Type | 0 => Nat | n + 1 => Nat × loopType n
example : loopType 2 := (1, 2, 3)
def noncomputableRec (n : Nat) : Nat := match n with | 0 => Classical.choice ⟨3⟩ | n + 1 => noncomputableRec n
noncomputable def noncomputableRec' (n : Nat) : Nat := match n with | 0 => Classical.choice ⟨3⟩ | n + 1 => noncomputableRec' n
#print axioms noncomputableRec'
def typeFamily : (b : Bool) → (n : Nat) → match b with | true => Nat | false => String
  | true, 0 => (0 : Nat) | true, n + 1 => Nat.succ (typeFamily true n) | false, _ => "s"
#eval (typeFamily true 4 : Nat)
#check @typeFamily.eq_2
