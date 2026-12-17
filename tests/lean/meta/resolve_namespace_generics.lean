import Lean
open Lean Elab Command

/-!
spec 004 FR3: `resolveNamespaceCore`, `resolveNamespace` and `resolveUniqueNamespace`
(Lean/ResolveName.lean, over the caller's dictionaries, as the compiled code builds them) are
ported, their errors included. These print slean's results, compared with Lean's.
-/

namespace Foo.Bar
def x := 1
end Foo.Bar
namespace Baz.Foo.Bar
def y := 1
end Baz.Foo.Bar

def show' (x : CommandElabM String) : CommandElabM Unit := do
  try IO.println (← x) catch e => IO.println s!"error: {← e.toMessageData.toString}"

#eval show' do return s!"{← resolveNamespace (mkIdent `Foo)}"
#eval show' do return s!"{← resolveNamespaceCore `Foo.Bar}"
#eval show' do return s!"{← resolveNamespaceCore `NoSuch (allowEmpty := true)}"
#eval show' do return s!"{← resolveNamespaceCore `NoSuch}"
#eval show' do return s!"{← resolveNamespaceCore `«a b»}"
#eval show' do return s!"{← resolveUniqueNamespace (mkIdent `Foo)}"
#eval show' do return s!"{← resolveNamespace ⟨Syntax.missing⟩}"

namespace Baz
#eval show' do return s!"{← resolveNamespace (mkIdent `Foo)}"
#eval show' do return s!"{← resolveUniqueNamespace (mkIdent `Foo)}"
#eval show' do return s!"{← resolveUniqueNamespace (mkIdent `Foo.Bar)}"
end Baz

namespace A.N
def a := 1
end A.N
namespace B.N
def b := 1
end B.N
open A B in
#eval show' do return s!"{← resolveNamespace (mkIdent `N)}"
open A B in
#eval show' do return s!"{← resolveUniqueNamespace (mkIdent `N)}"

-- The monadic `resolveGlobalName` (its private-in-public check runs only while exporting).
def Boo.x := 1
def Foo.x := 2
def Foo.x.y := 3
open Foo in
#eval show' do return s!"{← resolveGlobalName `x} {← resolveGlobalName `x.y} {← resolveGlobalName `x.z.w}"
open Foo Boo in
#eval show' do return s!"{← resolveGlobalName `x} {← resolveGlobalName `x.y} {← resolveGlobalName (enableLog := false) `x.z.w}"
#eval show' do return s!"{← resolveGlobalName `NoSuch.thing}"

-- `resolveGlobalConstNoOverloadCore`, `ensureNoOverload`, `filterFieldList` and
-- `ensureNonAmbiguous`, their errors included.
open Foo Boo in
#eval show' do return s!"{← resolveGlobalConstNoOverloadCore `x}"
#eval show' do return s!"{← resolveGlobalConstNoOverloadCore `Foo.x}"
#eval show' do return s!"{← resolveGlobalConstNoOverloadCore `Foo.x.z}"
#eval show' do return s!"{← resolveGlobalConstNoOverloadCore `NoSuch}"
#eval show' do return s!"{← ensureNonAmbiguous (mkIdent `x) [`Foo.x]}"
#eval show' do return s!"{← ensureNonAmbiguous (mkIdent `x) [`Foo.x, `Boo.x]}"
#eval show' do
  let l : List (Name × List String) := [(`Foo.x, []), (`Boo.x, ["y"])]
  return s!"{← filterFieldList `x l}"
#eval show' do
  let l : List (Name × List String) := [(`Boo.x, ["y"])]
  return s!"{← filterFieldList `x l}"

-- `resolveGlobalConst`, `resolveGlobalConstNoOverload` and `preprocessSyntaxAndResolve`
-- (preresolved identifiers from quotations included).
open Foo Boo in
#eval show' do return s!"{← resolveGlobalConst (mkIdent `x)}"
open Foo Boo in
#eval show' do return s!"{← resolveGlobalConstNoOverload (mkIdent `x)}"
#eval show' do return s!"{← resolveGlobalConstNoOverload (mkIdent `Foo.x)}"
#eval show' do
  let stx ← `(Nat.add)
  return s!"{← resolveGlobalConst stx}"
#eval show' do return s!"{← resolveGlobalConst Syntax.missing}"
#eval show' do return s!"{← resolveGlobalConst (mkIdent `NoSuch)}"
