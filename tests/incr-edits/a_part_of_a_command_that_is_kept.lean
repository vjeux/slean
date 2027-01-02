-- spec 043 FR43: where a proof is edited at its end, Lean's own snapshot gives its statement back, and its first part. What these went by counts all the same, and goes into the next snapshot: here the statement of `a`, what its first
-- tactic says, and so what `#check a` says go by how `lem` is proved.
import Lean
open Lean Elab Term Meta
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  says_proof_of lem
  skip
  rfl
#check a
theorem b : True := by
  trivial
-- incr-edits: next version (declined)
-- spec 043 FR43: where a proof is edited at its end, Lean's own snapshot gives its statement back, and its first part. What these went by counts all the same, and goes into the next snapshot: here the statement of `a`, what its first
-- tactic says, and so what `#check a` says go by how `lem` is proved.
import Lean
open Lean Elab Term Meta
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  says_proof_of lem
  skip
  exact rfl
#check a
theorem b : True := by
  trivial
-- incr-edits: next version (declined)
-- spec 043 FR43: where a proof is edited at its end, Lean's own snapshot gives its statement back, and its first part. What these went by counts all the same, and goes into the next snapshot: here the statement of `a`, what its first
-- tactic says, and so what `#check a` says go by how `lem` is proved.
import Lean
open Lean Elab Term Meta
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : by_proof_of lem := by
  says_proof_of lem
  skip
  exact rfl
#check a
theorem b : True := by
  trivial
-- incr-edits: next version (spliced)
-- spec 043 FR43: where a proof is edited at its end, Lean's own snapshot gives its statement back, and its first part. What these went by counts all the same, and goes into the next snapshot: here the statement of `a`, what its first
-- tactic says, and so what `#check a` says go by how `lem` is proved.
import Lean
open Lean Elab Term Meta
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : by_proof_of lem := by
  says_proof_of lem
  skip
  exact (rfl)
#check a
theorem b : True := by
  trivial
-- incr-edits: next version (declined)
-- spec 043 FR43: where a proof is edited at its end, Lean's own snapshot gives its statement back, and its first part. What these went by counts all the same, and goes into the next snapshot: here the statement of `a`, what its first
-- tactic says, and so what `#check a` says go by how `lem` is proved.
import Lean
open Lean Elab Term Meta
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  says_proof_of lem
  skip
  exact (rfl)
#check a
theorem b : True := by
  trivial
