import Lean
/-!
spec 036 FR5 Layer 2 (v4.33, v4.34): a term with several readings that all come out right is an error, and its message has the
type of each, asked for in that reading's environment. Before v4.35 that's `withEnv` in `MetaM`, which empties `Meta`'s caches,
there and back: what comes after the error searches for its instances again, and takes names for that.
-/
open Lean Elab Term

inductive Stmt where
  | one (n : Nat)
  | block (l : List Stmt)

syntax (name := blockOf) "‖" term "‖" : term
syntax (name := lengthOf) "‖" term "‖" : term
@[macro blockOf] def expandBlockOf : Macro := fun stx => `(Stmt.block [$(⟨stx[1]⟩), .one 1])
@[macro lengthOf] def expandLengthOf : Macro := fun stx => `(List.length [$(⟨stx[1]⟩), .one 2])

run_elab logInfo m!"{← mkFreshId}"
example : Nat := ‖Stmt.one 2‖ + 1
run_elab logInfo m!"{← mkFreshId}"
example := ‖Stmt.one 2‖ + ‖Stmt.one 2‖
run_elab logInfo m!"{← mkFreshId}"
example : List Nat := [‖Stmt.one 2‖] ++ [‖Stmt.one 3‖]
run_elab logInfo m!"{← mkFreshId}"
set_option trace.Meta.synthInstance true in
example : Nat := ‖Stmt.one 2‖ + 1

namespace One
def f (_ : Nat) : Nat := 1
end One
namespace Two
def f (_ : Nat) : List Nat := []
end Two
open One Two
example := (f 0, (inferInstance : Inhabited Nat))
run_elab logInfo m!"{← mkFreshId}"
