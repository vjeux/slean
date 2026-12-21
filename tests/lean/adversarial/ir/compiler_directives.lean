/-!
Adversarial IR test (spec 006 FR16, spec 015 FR2): what the compiler is told to do, and what it erases.
Replaced implementations (`implemented_by`, `@[csimp]`), inlining and specialization in every
combination, pointer equality, opaque and
partial definitions; types, proofs and universe levels erased from arguments and fields; casts
along equality proofs; matches on strings, characters, big numbers, nested patterns with
overlap, and values taken out of dependent types.
-/

/-! Replaced implementations: the compiled program runs the replacement, a proof sees the definition. -/

@[noinline] def fastImpl (n : Nat) : Nat := n * 1000
@[implemented_by fastImpl] def slowSpec (n : Nat) : Nat := n + 1
def revNaive (xs : List α) : List α := match xs with | [] => [] | x :: xs => revNaive xs ++ [x]
def revAcc (xs acc : List α) : List α := match xs with | [] => acc | x :: xs => revAcc xs (x :: acc)
theorem revAcc_eq (xs acc : List α) : revAcc xs acc = revNaive xs ++ acc := by induction xs generalizing acc <;> simp_all [revAcc, revNaive]
def revFast (xs : List α) : List α := revAcc xs []
@[csimp] theorem revNaive_eq : @revNaive = @revFast := by funext α xs; simp [revFast, revAcc_eq]
def weird (n : Nat) : Nat := n
def weird' (n : Nat) : Nat := n + 0
@[csimp] theorem weird_eq : weird = weird' := rfl
unsafe def peekImpl (x : Nat) : Nat := if ptrAddrUnsafe x % 2 == 1 then x else x + 0
@[implemented_by peekImpl] opaque peek (x : Nat) : Nat

/-! Inlining and specialization. -/

@[inline] def inl (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[macro_inline] def orElse' (c : Bool) (x y : Nat) : Nat := match c with | true => x | false => y
@[specialize] def iter (n : Nat) (f : α → α) (x : α) : α := match n with | 0 => x | n + 1 => iter n f (f x)
@[specialize] def sumBy [Add α] [OfNat α 0] (f : β → α) (xs : List β) : α := match xs with | [] => 0 | x :: xs => f x + sumBy f xs
@[noinline] def usesAll (k : Nat) : List Nat :=
  [inl (· + k) 1, inl (inl (· * 2)) k, orElse' (k > 3) 5 (panicky k), iter k (· * 2 + 1) 0, (iter 3 (fun (a, b) => (b, a + b)) (1, k)).2,
   sumBy (fun x => x * k) [1, 2, 3], (sumBy (α := UInt8) (fun x : Nat => x.toUInt8) [200, 100]).toNat]
where panicky (k : Nat) : Nat := k * 100

/-! Closed terms. -/

def table : Array Nat := (Array.range 5).map (· * 7)
def closedBig : Nat := 3^200 % 1000000007
def closedList : List Nat := (List.range 10).filter (· % 3 == 1)
@[noinline] def usesClosed (n : Nat) : Nat := closedBig + n + closedList.length + table.getD n 0

/-! Erasure: types, proofs, levels, and casts. -/

structure Bounded (lo hi : Nat) where
  val : Nat
  ge : lo ≤ val
  le : val ≤ hi
@[noinline] def clamp (lo hi : Nat) (h : lo ≤ hi) (n : Nat) : Bounded lo hi :=
  if h₁ : n < lo then ⟨lo, Nat.le_refl _, h⟩ else if h₂ : hi < n then ⟨hi, h, Nat.le_refl _⟩ else ⟨n, by omega, by omega⟩
@[noinline] def castVec (n m : Nat) (h : n = m) (v : { xs : Array Nat // xs.size = n }) : { xs : Array Nat // xs.size = m } := h ▸ v
@[noinline] def typed (α : Type) [ToString α] [Inhabited α] (x : Option α) : String := toString (x.getD default)
def universeLift (x : ULift.{1} Nat) : ULift.{2} Nat := ⟨x.down * 2⟩
@[noinline] def existsElim (n : Nat) (h : ∃ k, n = k + 1) : Nat := match n, h with | 0, h => absurd h (by simp) | k + 1, _ => k
inductive Expr' : Type → Type 1 where
  | nat (n : Nat) : Expr' Nat
  | bool (b : Bool) : Expr' Bool
  | plus (a b : Expr' Nat) : Expr' Nat
  | eq {α : Type} [BEq α] (a b : Expr' α) : Expr' Bool
  | cond (c : Expr' Bool) (t e : Expr' α) : Expr' α
  | pair (a : Expr' α) (b : Expr' β) : Expr' (α × β)
@[noinline] def Expr'.eval : Expr' α → α
  | .nat n => n
  | .bool b => b
  | .plus a b => a.eval + b.eval
  | @Expr'.eq _ i a b => @BEq.beq _ i a.eval b.eval
  | .cond c t e => if c.eval then t.eval else e.eval
  | .pair a b => (a.eval, b.eval)

/-! Matches. -/

@[noinline] def matchStr (s : String) : Nat := match s with | "" => 0 | "a" => 1 | "é" => 2 | "ab" => 3 | s => s.length + 10
@[noinline] def matchChar (c : Char) : Nat := match c with | 'a' => 1 | '\n' => 2 | '𝔸' => 3 | c => c.toNat
@[noinline] def matchBig (n : Nat) : Nat := match n with | 18446744073709551616 => 1 | 9223372036854775807 => 2 | 0 => 3 | 340282366920938463463374607431768211456 => 4 | n => n % 97 + 100
@[noinline] def nestedMatch (x : Option (Nat × List (Bool ⊕ Nat))) : Nat := match x with
  | none => 0
  | some (0, []) => 1
  | some (n + 1, []) => n + 2
  | some (0, .inl true :: _) => 3
  | some (n, .inl b :: .inr k :: _) => n * 10 + k + if b then 1 else 2
  | some (n, [.inr k]) => n + k
  | some (n, xs) => n + xs.length + 1000
@[noinline] def overlapping (a b c : Nat) : Nat := match a, b, c with
  | 0, _, _ => 1 | _, 0, _ => 2 | _, _, 0 => 3 | 1, 1, _ => 4 | 1, _, 1 => 5 | n + 2, m + 2, _ => n * 10 + m | n, m, k => n + m + k + 100
@[noinline] def fieldsOf (p : (Nat × UInt8) × (Float × Char)) : String := match p with
  | ((0, u), (f, _)) => s!"zero {u} {f}" | ((n, 7), (_, c)) => s!"seven {n} {c}" | ((n, u), (f, c)) => s!"{n} {u} {f} {c}"

/-! Opaque, partial and unsafe definitions. -/

partial def unbounded (n k : Nat) : Nat := if n * n > k then n else unbounded (n + 1) k
opaque opaqueNat : Nat := 9
instance : Inhabited (Nat → Nat) := ⟨fun n => n + 77⟩
partial def noBase (f : Nat → Nat) : Nat → Nat := fun n => if n == 0 then f 0 else noBase f (n / 2)

def main (args : List String) : IO Unit := do
  let k := args.length
  IO.println s!"{slowSpec (k + 4)} {revNaive [k, 1, 2]} {weird (k + 3)} {peek (k + 8)} {peek (2^70 + k)}"
  IO.println s!"{usesAll k} {usesAll (k + 5)} {usesClosed k} {usesClosed (k + 3)} {usesClosed 50}"
  IO.println s!"{(clamp 3 9 (by decide) k).val} {(clamp 3 9 (by decide) (k + 5)).val} {(clamp 3 9 (by decide) 100).val} {(castVec 3 3 rfl ⟨#[1, 2, k], rfl⟩).val}"
  IO.println s!"{typed Nat none} {typed Nat (some k)} {typed String (some "x")} {typed Bool none} {typed (Nat × Nat) none} {(universeLift ⟨k + 4⟩).down} {existsElim (k + 6) ⟨k + 5, rfl⟩}"
  let e : Expr' (Nat × Bool) := .pair (.cond (.eq (.nat k) (.nat 0)) (.plus (.nat 2) (.nat 3)) (.nat 9)) (.eq (.bool true) (.eq (.nat 1) (.nat 2)))
  IO.println s!"{e.eval}"
  IO.println s!"{["", "a", "é", "ab", "abc", "é "].map matchStr} {['a', '\n', '𝔸', 'b'].map matchChar} {[2^64, 2^63 - 1, 0, 2^128, 2^128 + 1, 5].map matchBig}"
  IO.println s!"{[none, some (0, []), some (4, []), some (0, [.inl true]), some (0, [.inl false, .inr 5]), some (2, [.inl true, .inr 7]), some (3, [.inr 4]), some (3, [.inr 4, .inr 1])].map nestedMatch}"
  IO.println s!"{(List.range 4).flatMap fun a => (List.range 4).map fun b => overlapping a b (a + b + k)} {overlapping 1 2 0} {overlapping 1 3 1} {overlapping 1 1 0}"
  IO.println s!"{fieldsOf ((k, 3), (1.5, 'c'))} {fieldsOf ((k + 1, 7), (1.5, 'c'))} {fieldsOf ((k + 2, 8), (0.25, 'é'))}"
  IO.println s!"{unbounded 0 (k + 1000)} {opaqueNat} {noBase (· + 5) (k + 100)} {(default : Nat → Nat) k}"

#eval main []
#eval (slowSpec 4, peek 3)
example : slowSpec 4 = 5 := rfl
theorem native_replaced : slowSpec 4 = 4000 := by native_decide
#print axioms native_replaced
