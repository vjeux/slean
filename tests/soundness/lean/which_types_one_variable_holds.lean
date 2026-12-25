-- by-definition: stock Lean's answer isn't asked
import Lean
/-!
Two variables have the same expression, `g x`, and each its type. The compiler's `Code.cse` is asked whether the first one stands for the
second. Where types are gone, it does if it can hold the second one's values; before that, if both types will be one.
-/
open Lean Compiler LCNF

/-- A type that nobody compiled: a metaprogram adds it to the environment alone. -/
def never : InductiveType := { name := `NeverCompiled, type := .sort 1, ctors := [⟨`NeverCompiled.mk, .const `NeverCompiled []⟩] }
#eval addDecl (.inductDecl [] 0 [never] false)

def one (phase : Phase) (first second : Expr) : CoreM Bool := CompilerM.run (phase := phase) do
  let x : FVarId := ⟨`x⟩
  let value : LetValue .pure := .const `g [] #[.fvar x]
  let a ← mkLetDecl `a first value
  let b ← mkLetDecl `b second value
  match ← Code.cse false (.let a (.let b (.return b.fvarId))) with
  | .let _ (.return v) => return v == a.fvarId
  | _ => return false

def nat := mkConst ``Nat
def bytes := mkConst ``ByteArray
def byte := mkConst ``UInt8
def bit := mkConst ``Bool
def char := mkConst ``Char
def word := mkConst ``UInt32
def any := mkConst ``lcAny
def unknown := mkConst `NeverCompiled
def arrayOf (α : Expr) := mkApp (mkConst ``Array [0]) α
def fn (α β : Expr) := mkForall `x .default α β

def ask (phase : Phase) (pairs : List (Expr × Expr)) : CoreM Unit := do
  for (a, b) in pairs do
    IO.println s!"{a}, {b}: {← one phase a b}; {b}, {a}: {← one phase b a}"

#eval ask .mono [
  (nat, nat), (byte, bit), (word, char), (byte, word), (byte, nat), (byte, bytes),
  (nat, bytes), (any, bytes), (any, nat), (any, byte),
  (fn nat nat, fn nat bytes), (fn nat nat, fn bytes nat), (fn nat byte, fn nat nat), (fn byte nat, fn nat nat), (fn byte nat, fn bit nat),
  (any, fn byte any), (any, fn byte nat), (bytes, fn nat nat), (nat, unknown), (unknown, unknown),
  (fn any nat, fn (markBorrowed (fn byte any)) nat), (fn (markBorrowed bytes) nat, fn bytes nat)]
#eval ask .base [
  (nat, nat), (word, char), (byte, bit), (byte, word), (nat, mkConst ``Int), (arrayOf word, arrayOf char), (fn word nat, fn char nat),
  (nat, unknown), (unknown, unknown)]
