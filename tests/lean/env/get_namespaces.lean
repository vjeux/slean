import Lean
open Lean

/-!
spec 001 FR1: `Environment.getNamespaces` in Rust (the all-Rust finish line, spec 002 DEC-9):
the iterator over `namespacesExt`'s state, imported namespaces (the state's hash map) and the
file's own (its persistent map) alike, stepped by interpreted code. Each output must match the
reference.
-/

namespace Foo.Bar
def x := 1
end Foo.Bar

namespace Baz
end Baz

def countNamespaces (env : Environment) (p : Name → Bool) : Nat := Id.run do
  let mut n := 0
  for ns in env.getNamespaces do
    if p ns then n := n + 1
  return n

-- The file's own namespaces (the persistent map part).
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println (countNamespaces env (fun ns => ns == `Foo || ns == `Foo.Bar || ns == `Baz))

-- Imported namespaces (the hash map part): every one under `Lean.Meta`, and a few by name.
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println (decide (countNamespaces env (fun ns => (`Lean.Meta).isPrefixOf ns) > 100))
  IO.println (countNamespaces env (fun ns => ns == `Lean.Meta || ns == `Lean.Elab || ns == `Nat))

-- Every namespace, sorted: the same set as the reference's.
#eval show CoreM Unit from do
  let env ← getEnv
  let mut all : Array Name := #[]
  for ns in env.getNamespaces do
    all := all.push ns
  let sorted := all.qsort Name.lt
  IO.println all.size
  IO.println (sorted.extract 0 10)
  IO.println (hash (sorted.foldl (fun s n => s ++ n.toString ++ ";") ""))
