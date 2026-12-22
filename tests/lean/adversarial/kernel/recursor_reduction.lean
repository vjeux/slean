/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): reduction by recursors. Recursors on literals
(a numeral is `Nat.zero` or `Nat.succ` of the numeral below only when a recursor asks), long
iterations, lists and strings, indexed families whose index equations the reduction must solve,
casts along equality proofs that reduce by K, `noConfusion`, well-founded definitions unfolded by
the kernel (`decide +kernel`), `Acc.rec`, structural recursion through `brecOn`, and mutual and
overlapping matches. Each theorem is closed by `rfl` or `decide +kernel`: the kernel computes it.
-/

/-! Recursors on literals. -/

theorem rec_lit : Nat.rec (motive := fun _ => Nat) 7 (fun n r => n + r) 5 = 17 := rfl
theorem rec_iter : Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 2) 2000 = 4000 := by decide +kernel
theorem rec_lit_succ (n : Nat) : Nat.rec (motive := fun _ => Nat) 7 (fun n _ => n) (n + 5) = n + 4 := rfl
theorem cases_lit : Nat.casesOn (motive := fun _ => Nat) 1 0 (fun n => n) = 0 := rfl
theorem cases_big : Nat.casesOn (motive := fun _ => Nat) (2^64) 0 (fun n => n) = 2^64 - 1 := rfl
theorem rec_bool : Nat.rec (motive := fun _ => Bool) true (fun _ b => !b) 1001 = false := by decide +kernel

def fibs : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibs n; (b, a + b)
theorem fib_100 : (fibs 100).1 = 354224848179261915075 := by decide +kernel
theorem fib_1000 : (fibs 1000).1 % 10^12 = 166849228875 := by decide +kernel

/-! Lists, options, strings and characters. -/

theorem sum_range : ((List.range 200).foldl (· + ·) 0) = 19900 := by decide +kernel
theorem rev_rev : ((List.range 50).reverse.reverse) = List.range 50 := by decide +kernel
theorem string_len : "αβγ𝔸".length = 4 := by decide +kernel
theorem string_bytes : "αβγ𝔸".utf8ByteSize = 10 := by decide +kernel
theorem string_append : "αβ" ++ "γ𝔸" = "αβγ𝔸" := by decide +kernel
theorem string_get : "αβγ𝔸".toList.getLast? = some '𝔸' := by decide +kernel
theorem string_eq : ("a" == "a") = true ∧ ("a" == "b") = false := by decide +kernel
theorem char_lt : 'a' < 'b' ∧ ¬ 'b' < 'a' := by decide +kernel

/-! Indexed families, casts and `noConfusion`. -/

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def Vec.head : Vec α (n + 1) → α | .cons a _ => a
def Vec.toList : Vec α n → List α | .nil => [] | .cons a v => a :: v.toList
def Vec.map (f : α → β) : Vec α n → Vec β n | .nil => .nil | .cons a v => .cons (f a) (v.map f)
def Vec.append : Vec α m → Vec α n → Vec α (n + m)
  | .nil, w => w
  | .cons a v, w => .cons a (v.append w)
def Vec.zip : Vec α n → Vec β n → Vec (α × β) n
  | .nil, .nil => .nil
  | .cons a v, .cons b w => .cons (a, b) (v.zip w)
def v123 : Vec Nat 3 := .cons 1 (.cons 2 (.cons 3 .nil))

theorem vec_head : v123.head = 1 := rfl
theorem vec_append : (v123.append v123).toList = [1, 2, 3, 1, 2, 3] := rfl
theorem vec_zip : (v123.zip (v123.map (· * 10))).toList = [(1, 10), (2, 20), (3, 30)] := rfl
theorem vec_cast : (Eq.mp (congrArg (Vec Nat) (Nat.add_comm 1 2)) v123).toList = [1, 2, 3] := rfl
theorem vec_cast_var (n : Nat) (h : n = 3) : (h ▸ v123 : Vec Nat n).toList = [1, 2, 3] := by
  cases h; rfl
theorem vec_cast_rec : (@Eq.rec Nat 3 (fun k _ => Vec Nat k) v123 (1 + 2) rfl).toList = [1, 2, 3] := rfl
theorem no_conf (a b c d : Nat) (h : some (a, b) = some (c, d)) : a = c ∧ b = d := by
  injection h with h; injection h with h₁ h₂; exact ⟨h₁, h₂⟩
theorem no_conf_ne : (some 3 : Option Nat) ≠ none := nofun
theorem vec_no_conf (h : Vec.cons 1 (Vec.nil : Vec Nat 0) = Vec.cons 2 .nil) : False := by
  cases h

inductive Term' : Type → Type 1 where
  | nat : Nat → Term' Nat
  | bool : Bool → Term' Bool
  | ite : Term' Bool → Term' α → Term' α → Term' α
  | add : Term' Nat → Term' Nat → Term' Nat
def Term'.eval : Term' α → α
  | .nat n => n
  | .bool b => b
  | .ite c t e => if c.eval then t.eval else e.eval
  | .add a b => a.eval + b.eval
theorem eval_ite : (Term'.ite (.bool false) (.nat 1) (.add (.nat 2) (.nat 3))).eval = 5 := rfl

/-! Well-founded recursion: the kernel unfolds it, `Acc` proofs and all, where the elaborator
does not. -/

def log2' (n : Nat) : Nat := if h : n < 2 then 0 else 1 + log2' (n / 2)
termination_by n
decreasing_by omega
theorem log2_1000 : log2' 1000 = 9 := by decide +kernel

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
theorem ack_2_3 : ack 2 3 = 9 := by simp [ack]

/-- error: Tactic `decide` failed to reduce -/
#guard_msgs (substring := true) in
/-- The termination proof of a lexicographic recursion holds `propext`, which is stuck. -/
example : ack 2 3 = 9 := by decide +kernel

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example : log2' 1000 = 9 := rfl

noncomputable def accDepth (n : Nat) (h : Acc (fun a b : Nat => a + 1 = b) n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun n _ ih => match n, ih with
    | 0, _ => 0
    | k + 1, ih => ih k rfl + 1) h
theorem acc_depth : accDepth 3 (Acc.intro 3 fun _ h => Acc.intro _ fun _ h' => Acc.intro _ fun _ h'' =>
    Acc.intro _ fun _ h''' => by omega) = 3 := by rfl

/-! Mutual and overlapping matches. -/

mutual
  def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n
  def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n
end
theorem even_101 : isEven 101 = false ∧ isOdd 101 = true := by decide +kernel

def overlap : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | 5, 5 => 2
  | n + 3, m + 3 => n * 10 + m
  | n, m => n + m
theorem overlaps : (overlap 0 9, overlap 9 0, overlap 5 5, overlap 5 6, overlap 7 2, overlap 1 1) =
    (0, 1, 2, 23, 9, 2) := rfl

#print axioms rec_iter
#print axioms vec_cast
#print axioms no_conf
#print axioms log2_1000
#print axioms ack_2_3
#print axioms acc_depth
#print axioms string_append
