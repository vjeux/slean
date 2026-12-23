import Lean
/-!
A tactic's configuration has fields of any type `EvalTerm` and `EvalExpr` have an instance of: each is read from
literals first, then from what the term evaluates to.
-/
open Lean Meta Elab Tactic
structure Settings where
  name : Name := `x
  value : DataValue := .ofNat 3
  number : Nat := 1
  integer : Int := -1
  text : String := "a"
  flag : Bool := false
  numbers : List Nat := []
  maybe : Option Name := none
  names : Array Name := #[]
  pair : Nat × Name := (1, `y)
  nested : Option (List (Option Name)) := none
  values : List DataValue := []
  deriving Repr
declare_config_elab elabSettings Settings
syntax "config" Parser.Tactic.optConfig : tactic
elab_rules : tactic | `(tactic| config $c:optConfig) => do
  let c ← elabSettings c
  logInfo m!"{repr c}"
example : True := by config; trivial
example : True := by config (name := `bar.baz); trivial
example : True := by config (name := Name.anonymous); trivial
example : True := by config (name := .anonymous); trivial
example : True := by config (name := .str .anonymous "q"); trivial
example : True := by config (name := .num `a 5) (number := 3 + 4); trivial
example : True := by config (name := .num `a 18446744073709551617); trivial
example : True := by config (name := `a ++ `b) (numbers := [1, 2]) (maybe := some `z) (names := #[`p, `q]); trivial
example : True := by config (name := ``Nat) (maybe := ``Nat.add); trivial
example : True := by config (name := ``NoSuchThing); trivial
example : True := by config (name := ((`a))); trivial
example : True := by config (name := "a"); trivial
example : True := by config (name := 5); trivial
example : True := by config (value := .ofString "x"); trivial
example : True := by config (value := "x"); trivial
example : True := by config (value := `n); trivial
example : True := by config (value := ``Nat); trivial
example : True := by config (value := DataValue.ofName `n); trivial
example : True := by config (value := true) (text := "b" ++ "c"); trivial
example : True := by config (value := -5); trivial
example : True := by config (value := 18446744073709551617); trivial
example : True := by config (value := x); trivial
example : True := by config (values := [1, "a", `b, true, -2]); trivial
example : True := by config (values := [1, x]); trivial
example : True := by config (number := 18446744073709551617) (integer := -9223372036854775809); trivial
example : True := by config (number := -1); trivial
example : True := by config (pair := (3, `z)) (nested := some [none, some `a, `b]); trivial
example : True := by config (pair := (3, 4)); trivial
example : True := by config +flag -flag; trivial
example : True := by config +name; trivial
example : True := by config +noSuchOption; trivial
example (n : Name) (k : Nat) : True := by config (name := n); trivial
example (n : Name) (k : Nat) : True := by config (number := k); trivial
namespace Private
private def hidden : Nat := 3
example : True := by config (name := ``hidden); trivial
end Private
#eval show TermElabM _ from do
  for s in [← `(`a.b), ← `(``Nat.add), ← `(``Nat.nope), ← `(5), ← `("s"), ← `(-5), ← `(true), ← `((`c)), ← `(_)] do
    try
      let (n, e) ← ConfigEval.EvalTerm.evalNameStx s
      logInfo m!"{s}: {repr n} {e}"
    catch e => logInfo m!"{s}: {e.toMessageData}"
    try
      let (v, e) ← ConfigEval.EvalTerm.evalDataValueStx s
      logInfo m!"{s}: {repr v} {e}"
    catch e => logInfo m!"{s}: {e.toMessageData}"
