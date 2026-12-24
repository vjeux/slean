import Lean
open Lean Meta

/-! spec 002 FR35: what a number hashes to in each of Lean's own types that hold one, from 0 to 10^50. From 4.37 on a literal's
hash is of all its words, and a number's own is still its lowest one. -/

def numbers : List Nat := [0, 1, 5, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 64 + 2 ^ 63, 2 ^ 70 + 5, 2 ^ 128 - 1, 2 ^ 128,
  2 ^ 128 + 1, 2 ^ 192 + 2 ^ 64, 10 ^ 50]
def line {α : Type} (what : String) (f : Nat → α) (h : α → UInt64) : IO Unit := do
  IO.println s!"{what}: {" ".intercalate (numbers.map fun n => toString (h (f n)))}"

#eval line "Nat" id hash
#eval line "Int" (fun n => (n : Int)) hash
#eval line "Int, negative" (fun n => -(n : Int)) hash
#eval line "Fin" (fun n => (⟨n % 2 ^ 100, Nat.mod_lt _ (by decide)⟩ : Fin (2 ^ 100))) hash
#eval line "BitVec" (fun n => BitVec.ofNat 200 n) hash
#eval line "String.Pos.Raw" (fun n => (⟨n⟩ : String.Pos.Raw)) hash
#eval line "Name" (fun n => Name.num `a n) hash
#eval line "Literal" Literal.natVal hash
#eval line "Literal.hash" Literal.natVal Literal.hash
#eval line "Expr, a literal" (fun n => Expr.lit (.natVal n)) hash
#eval line "Expr, applied" (fun n => mkApp (.lit (.natVal n)) (.lit (.natVal n))) hash
#eval line "Expr, a field" (fun n => Expr.proj `a n (.lit (.natVal n))) hash
#eval line "Expr, a numeral" mkNatLit hash
#eval line "ExprStructEq" (fun n => ({ val := .lit (.natVal n) } : ExprStructEq)) hash
#eval line "HeadIndex, a literal" (fun n => HeadIndex.lit (.natVal n)) hash
#eval line "HeadIndex, a field" (fun n => HeadIndex.proj `a n) hash
#eval line "DiscrTree, a literal" (fun n => DiscrTree.Key.lit (.natVal n)) hash
#eval line "DiscrTree, a constant" (fun n => DiscrTree.Key.const `a n) hash
#eval line "DiscrTree, a variable" (fun n => DiscrTree.Key.fvar ⟨`a⟩ n) hash
#eval line "DiscrTree, a field" (fun n => DiscrTree.Key.proj `a n n) hash
#eval line "LazyDiscrTree, a literal" (fun n => LazyDiscrTree.Key.lit (.natVal n)) hash
#eval line "LazyDiscrTree, a constant" (fun n => LazyDiscrTree.Key.const `a n) hash
#eval line "LazyDiscrTree, a variable" (fun n => LazyDiscrTree.Key.fvar ⟨`a⟩ n) hash
#eval line "LazyDiscrTree, a field" (fun n => LazyDiscrTree.Key.proj `a n n) hash
#eval line "a list" (fun n => [Literal.natVal n, .natVal n]) hash
#eval line "an array" (fun n => #[Literal.natVal n, .natVal n]) hash
#eval line "a pair" (fun n => (n, Literal.natVal n)) hash
#eval line "an option" (fun n => some (Literal.natVal n)) hash
#eval line "LCNF" Compiler.LCNF.LitValue.nat hash

/-- The same with the instances taken as values, so that no compiled code of this file puts the functions into its own. -/
@[noinline, nospecialize] def through {α : Type} (i : Hashable α) (f : Nat → α) : List UInt64 := numbers.map fun n => i.hash (f n)
#eval through inferInstance Literal.natVal
#eval through inferInstance fun n => LazyDiscrTree.Key.lit (.natVal n)
#eval through inferInstance fun n => DiscrTree.Key.lit (.natVal n)
#eval through inferInstance fun n => HeadIndex.lit (.natVal n)
