import Lean
open Lean Meta

/-!
spec 004 FR3: `unresolveNameGlobal?` (with `tryResolve` and `unresolveNameCore`),
`unresolveNameGlobal` and the `AvoidingLocals` variants (over the caller's dictionaries) are
ported. This prints slean's results, compared with Lean's.
-/

namespace A.B
def foo := 1
private def bar := 2
end A.B
namespace C
export A.B (foo)
end C
def root.x := 3
namespace D
def root := 4
end D

def names : List Name := [``Nat.succ, ``A.B.foo, ``List.map, ``root.x, ``D.root, ``A.B.bar]

#eval show MetaM Unit from do
  for n in names do
    IO.println s!"{if isPrivateName n then "private" else toString n}: {← unresolveNameGlobal? n} {← unresolveNameGlobal? n (fullNames := true)} {← unresolveNameGlobal? n (allowHorizAliases := true)} {← unresolveNameGlobal n}"

open Nat in
#eval show MetaM Unit from do
  IO.println s!"open Nat: {← unresolveNameGlobal? ``Nat.succ}"

open A.B in
#eval show MetaM Unit from do
  IO.println s!"open A.B: {← unresolveNameGlobal? ``A.B.foo} {← unresolveNameGlobal? ``A.B.foo (filter := fun n => pure (n.getNumParts > 1))}"

open C in
#eval show MetaM Unit from do
  IO.println s!"open C: {← unresolveNameGlobal? ``A.B.foo} {← unresolveNameGlobal? ``A.B.foo (allowHorizAliases := true)}"

open Nat in
#eval show MetaM Unit from do
  withLocalDeclD `succ (mkConst ``Nat) fun _ => do
    IO.println s!"avoiding locals: {← unresolveNameGlobalAvoidingLocals? ``Nat.succ} {← unresolveNameGlobalAvoidingLocals ``Nat.zero} {← unresolveNameGlobalAvoidingLocals? ``Nat.succ (fullNames := true)}"
