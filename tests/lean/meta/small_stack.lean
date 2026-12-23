/-!
spec 023 FR6, spec 014 FR94: a file elaborates at the stack size its `--tstack` gives, however small,
where Lean's does. The room a native question may recurse into was the thread's stack less a fixed 32 MiB,
so with `--tstack=32768` or less every question declined as a deep recursion, and no declaration
elaborated (tests/elab_bench/simp_congr.lean, which Lean runs at `--tstack=16384`). And the kernel
answered no question of `Meta`'s with less than 64 MiB left, so a project that builds with
`--tstack=65536` lost each `grind` that asks one (`decimals`).
-/

def dir : System.FilePath := "small_stack_dir"

def src : String := "
inductive V where | a | b
example : 1 + 1 = 2 := rfl
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
theorem fib_10 : fib 10 = 55 := by simp [fib]
theorem comm (a b : Nat) : a + b = b + a := by omega
example (p q : Prop) (hp : p) (hq : q) : q ∧ p := by constructor <;> assumption
#eval fib 20
#print axioms comm
"

/-- A bit of everything that elaborates, evaluates or asks the kernel. (Stock Lean needs some 4 MiB for
it, its interpreter's `deep 5000` the most.) -/
def everything : String := "
import Lean
open Lean Meta Elab

theorem decimals (a : Rat) (h : a = 779 / 10 ^ 3) : a + 1 = 1779 / 10 ^ 3 := by grind
theorem anyField {K : Type} [Grind.Field K] [Grind.IsCharP K 0] (a : K) (h : a = 1 / (2 + 1)) :
    a * (2 + 1) = 1 := by grind
theorem lists (xs ys : List Nat) (h : xs = ys ++ [1]) : 1 ∈ xs := by grind

inductive Exp where
  | var (n : Nat)
  | app (f : String) (args : List Exp)
  deriving Repr, BEq, Inhabited

structure Point where
  x : Nat
  y : Nat := x + 1
  deriving Repr, DecidableEq, Hashable, Ord, ToJson, FromJson

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

mutual
def Exp.size : Exp → Nat
  | .var _ => 1
  | .app _ args => 1 + sizes args
def sizes : List Exp → Nat
  | [] => 0
  | t :: ts => t.size + sizes ts
end

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem ack_1 (n : Nat) : ack 1 n = n + 2 := by
  induction n with
  | zero => simp [ack]
  | succ n ih => simp [ack, ih]

theorem twice (n : Nat) : Even (n + n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have : n + 1 + (n + 1) = n + n + 1 + 1 := by omega
    rw [this]
    exact .succ (.succ ih)

example : (List.range 200).foldl (· + ·) 0 = 19900 := by decide +kernel
example : ∀ x : Fin 12, x.val < 12 := by decide
example : (2 ^ 300) % 1000007 = 2 ^ 300 % 1000007 := by rfl
example (a b c : Nat) (h : a < b) : a + c < b + c := by calc
  a + c < b + c := Nat.add_lt_add_right h c
example (f : Nat → Nat) (h : ∀ x, f x = x) (xs : List Nat) : xs.map f = xs := by induction xs <;> simp_all
example (a b : Nat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by grind
example (x : Nat) (h : 0 + x = 3) : x = 3 := by
  conv at h => lhs; rw [Nat.zero_add]
  exact h
example : 1 = 2 := by decide
example (n : Nat) : n = n + 1 := by omega
theorem wrong : 2 + 2 = 5 := by rfl

syntax \"nested \" num : term
macro_rules
  | `(nested $n) => match n.getNat with
    | 0 => `(Nat.zero)
    | k + 1 => `(Nat.succ (nested $(Syntax.mkNumLit (toString k))))
#eval nested 60
example : nested 60 = 60 := rfl

elab \"count \" : command => do
  let mut n := 0
  for (c, _) in (← getEnv).constants.map₂.toList do
    if (`Exp).isPrefixOf c then n := n + 1
  logInfo m!\"some constants: {decide (n > 10)}\"
count

def deep : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + deep n
#eval deep 5000
#eval (toJson ({ x := 3 } : Point)).compress
#eval repr (Exp.app \"f\" [.var 1, .app \"g\" []])
#eval (Exp.app \"f\" [.var 1, .app \"g\" []]).size
#eval gcd' 1071 462
#reduce (fun x => x + 2) 3

run_meta
  let e ← mkEq (mkNatLit 3) (← mkAdd (mkNatLit 1) (mkNatLit 2))
  checkWithKernel e
  logInfo m!\"{← whnf (mkNatAdd (mkNatLit 1) (mkNatLit 2))} {← isProp e} {← inferType e}\"
  try checkWithKernel (mkApp e e) catch ex => logInfo ex.toMessageData

#print axioms decimals
#print axioms twice
"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  for (name, src, sizes) in
      [("Small.lean", src, [1024, 16384, 32768, 65536]), ("Everything.lean", everything, [8192, 65536])] do
    let file := dir / name
    IO.FS.writeFile file src
    for kb in sizes do
      let out ← IO.Process.output {
        cmd := (← IO.appPath).toString
        args := #[s!"--tstack={kb}", file.toString]
      }
      IO.println s!"--tstack={kb}: exit {out.exitCode}\n{out.stdout}{out.stderr}"
