import Lean
/-!
`cargo xtask oracle options` (spec 040 FR127) asks this file with every value of every option. What few files show: linters that are off by
default, deprecations, constructions of large types, the equations of functions, and what the compiler makes.
-/
open Lean Meta Elab
namespace Outer
namespace Inner
def here := 1
end Inner
end Outer
namespace Inner
def there := 1
end Inner
namespace Outer
open Inner in
#check here
end Outer
universe u v w
structure OnlyMax (α : Type (max u v)) where a : α
def onlyMax (α : Type (max u v)) := α
theorem dec_unused (p : Prop) [Decidable p] (h : p) : p := h
theorem dec_eq_unused {α : Type} [DecidableEq α] (a : α) : a = a := rfl
theorem all_focus (p q : Prop) (h : p ∧ q) : p ∧ p := by constructor <;> exact h.1
theorem focus_one (p : Prop) (h : p) : p := by skip <;> exact h
theorem rwa_not (a b : Nat) (h : a = b) : a = b := by rwa [h]
theorem simpa_not (a : Nat) : a + 0 = a := by simpa
theorem rcases_unused (h : ∃ x : Nat, True ∧ x = 1) : True := by rcases h with ⟨x, hx, rfl⟩; exact hx
theorem ext_unused (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by ext x y; exact h x
def index (xs : List Nat) (k : Nat) : Nat := xs[k]! + (xs.take k).length
def index2 (xs : List Nat) (n : Nat) : Nat := xs[n]! + (xs.drop n).length
def lists (foo : List Nat) (bar : Array Nat) := foo.length + bar.size
private def P.twice := 1
def Dup.Mid.Dup := 1
class Cls (α : Type) where c : α
def notReducible : Cls Nat := ⟨1⟩
def instanceLike : Inhabited Nat := ⟨1⟩
@[simp] theorem var_head (f : Nat → Nat) (h : ∀ x, f x = x) (x : Nat) : f x = x := h x
@[simp] theorem lam_head : (fun x : Nat => x + 0) = id := by funext; simp
instance badOrder {α β : Type} [Inhabited α] : Inhabited (β → β) := ⟨id⟩
local notation "sec" => zzz
section
variable (sv : Nat)
local notation "svn" => sv + 1
#check svn
end
inductive ManyD | a | b | c | d (n : Nat) | e (n m : Nat) | f | g | h | i | j | k (s : String)
  deriving DecidableEq, BEq, Ord, Repr, Hashable
#check @ManyD.noConfusionType
#print instOrdManyD.ord
#print instBEqManyD.beq
#print instDecidableEqManyD.decEq
inductive Few | a (n : Nat) | b (m : Nat) (x : Few) deriving BEq, Ord, DecidableEq
#print instOrdFew.ord
#check @Few.noConfusionType
def manyMissing : ManyD → ManyD → Nat | .a, .a => 1 | .b, .c => 2
def rowMajor : Nat → Nat → Nat → Nat | 0, 0, 0 => 1 | _, 1, 0 => 2 | _, _, 1 => 3 | a, b, c => a + b + c
#print rowMajor.match_1
@[inline] def rec1 : Nat → Nat | 0 => 0 | n + 1 => rec1 n + 1
@[inline_if_reduce] def rec2 : Nat → Nat | 0 => 0 | n + 1 => rec2 n + 1
def useRec (n : Nat) := rec1 (n + 3) + rec2 4
set_option trace.compiler.ir.result true in
def irOf (xs : Array Nat) (n : Nat) : Nat := xs.foldl (init := n) fun a b => a * b + n
set_option trace.Compiler.saveMono true in
def lcOf (p : Nat × Nat) : Nat := match p with | (0, b) => b | (a + 1, b) => a * b
def noEq (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 2 else 3
#check @noEq.eq_1
#check @noEq.eq_def
def deep (n m : Nat) : Nat := match n with | 0 => (match m with | 0 => 1 | k + 1 => k) | n + 1 => (match m with | 0 => deep n 0 | k + 1 => k)
#check @deep.eq_1
#check @deep.eq_3
#check @deep.eq_4
example (n : Nat) (h : (if n = 0 then (if n = 1 then 1 else 2) else 3) = 2) : n = 0 := by
  split at h
  · assumption
  · trace_state; contradiction
example (a b : Nat) : (if a = b then (if b = a then 1 else 2) else 3) ≤ 3 := by split <;> trace_state <;> (try split) <;> decide
example (a b c : Nat) (f : Nat → Nat) (h : f a = b) (g : f b = c) (hh : a = b) : c = f (f a) := by grind
example (x y z : Int) (h : x * y = 1) (g : y * z = x) (k : x * x + y * y = z) : x * y * y * z = x * z := by grind
example (p : Nat → Nat → Prop) (h : ∀ x y, p x y → p y x) (g : p 1 2) : p 2 1 := by grind
example (p : Nat → Prop) (h : ∀ x, p x → p (x + 1)) (g : p 0) : p 9 := by grind
example (xs ys : List Nat) : (xs ++ ys ++ xs).length = 2 * xs.length + ys.length := by grind
example (x y : BitVec 32) : x + y = y + x := by grind
example (n : Nat) (h : n = 1) : n + 1 = 2 := by cbv
example : (List.range 5).length = 5 := by decide_cbv
example : (fun (x : Nat) (h : x = 1) => x) 1 rfl = 1 := by dsimp only
example (h : 1 + 1 = 2) (f : (1 + 1 = 2) → Nat) : f h = f rfl := by dsimp only [Nat.reduceAdd]
example : ∃ x : Nat, x = 1 := by apply Exists.intro; trace_state; rfl
theorem aux_shown : ∀ n : Nat, n = n | 0 => by trace_state; rfl | n + 1 => by trace_state; rfl
example : 1 = 1 := by
example (p q : Prop) (h : p) (g : q) : p ∧ q := by constructor
example : let x := 5; x = 5 := by intro x; trace_state; rfl
def longLet : Nat := let a := 1; let b := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]; a + b.length
#print longLet
#check (inferInstanceAs (Inhabited (Nat → Nat)))
def Wrapped := Nat
instance : Add Wrapped := inferInstanceAs (Add Nat)
instance : Monad (fun α => Unit → α) where pure a _ := a; bind f g u := g (f u) u
#print instAddWrapped
#check @Nat.rec (fun _ => Nat) 0 (fun _ x => x) 1
#check (Classical.choose ⟨1, rfl⟩ : Nat)
#check fun (α : Type u) (β : Type v) => (α × β)
#check (⟨1, by decide⟩ : { n : Nat // n < 2 })
#check @Subtype.mk
#eval show MetaM Unit from do logInfo m!"{← mkFreshLevelMVar} {mkSort (← mkFreshLevelMVar)} {← mkFreshExprMVar (mkConst ``Nat)}"
run_meta do
  let mut e := mkNatLit 1
  for _ in [0:60] do e ← mkAppM ``Nat.succ #[e]
  logInfo e
run_meta logInfo m!"{mkMData (KVMap.empty.insert `a (.ofNat 1)) (mkNatLit 1)}"
run_meta logInfo m!"{mkApp (mkConst ``Nat.succ) (mkNatLit 1) |>.instantiate1 (.bvar 1)} {Expr.app (.bvar 3) (.bvar 1)}"
run_cmd logInfo (← `(def f (x : Nat) := x + (1 : Nat)))
#eval show CoreM Unit from do for i in [0:3] do IO.println (repr (List.replicate 60 i))
syntax "dep_stx" : term
macro_rules | `(dep_stx) => `(1)
deprecated_syntax termDep_stx "use 1" (since := "2025-01-01")
#eval dep_stx
theorem funInd (n : Nat) : deep n 0 = 1 := by fun_induction deep n 0 <;> trace_state <;> simp_all
def «with space» := 1
#check «with space»
attribute [reducible] Nat.add
@[app_unexpander OnlyMax] def bad : PrettyPrinter.Unexpander | `($_ $a) => `($a) | _ => throw ()
/-- error: a -/ syntax (name := docd) "docd" : tactic
/-- again -/ macro_rules | `(tactic| docd) => `(tactic| skip)
example (h : ∃ x : Nat, x = 1) : True := by extract_lets a; trivial
theorem pending [∀ x : Nat, Inhabited (Fin (x + 1))] : True := trivial
#synth Inhabited (Fin (3 + 1))
example (x : Nat) (h : x = 2) : x = 2 := by
  show_term exact h
def loopy (n : Nat) : Nat := Id.run do
  let mut i := 0
  while i < n do
    if i = 7 then return i
    i := i + 1
  return i + 1
#eval loopy 5
set_option linter.unusedVariables.analyzeTactics false in
theorem tacUnused (n : Nat) : True := by have x := n; let y := 3; trivial
