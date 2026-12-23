-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 015 FR34, spec 003 FR16): environments imported without
`leakEnv` and freed, one after the other, and values of theirs evaluated. An import holds the names it
was given, which are freed with it, and the next one's can be made where they were. The first imports'
module has no native code; the next ones' have, and slean took them for it, so that a builtin
reference had no value ("its IR body is unreachable").
-/
open Lean

namespace NativeCodeOfFreedImports

/-- `s` as a name whose objects are its own at every call. -/
@[noinline] def fresh (s : String) (i : Nat) : Name :=
  s.splitOn "." |>.foldl (init := .anonymous) fun n c => .str n (c.take (c.length + i) |>.toString)

/-- `use` in an environment importing `mod` alone, freed when it returns. -/
@[noinline] unsafe def withImport (mod : Name) (use : Environment → IO α) : IO α := do
  use (← importModules #[{ module := mod }] {} (leakEnv := false))

/-- Imports `Plain` (no native code) once per name, asking for a constant's native code. -/
@[noinline] unsafe def plain (names : Array Name) : IO Nat := do
  let native : Options := Options.empty.setBool `interpreter.prefer_native true
  let mut sum := 0
  for i in [0:names.size] do
    sum := sum + (← withImport names[i]! fun env =>
      IO.ofExcept (env.evalConst Nat native (.mkSimple s!"plain{i}") (checkMeta := false)))
  return sum

@[noinline] unsafe def addrs (names : Array Name) : Array USize := names.map fun n => ptrAddrUnsafe n

/-- A name object for `s` at one of the addresses `at_`, or any after many tries. -/
@[noinline] unsafe def nameAt (s : String) (z : Nat) (at_ : Array USize) : Name := Id.run do
  let mut held := #[]
  for i in [0:20000] do
    let n := fresh s (i + z)
    if at_.contains (ptrAddrUnsafe n) then return n
    held := held.push n
  return fresh s z

/-- Whether the builtin reference `c` of module `mod` can be read. -/
@[noinline] unsafe def readRef (mod c : Name) : IO String := do
  try
    withImport mod fun env => do
      let r ← IO.ofExcept (env.evalConst (IO.Ref (Array NonScalar)) {} c (checkMeta := false))
      discard <| r.get
      return "read"
  catch e => return s!"error: {e}"

unsafe def run (z : Nat) : IO Unit := do
  let dir ← IO.FS.createTempDir
  let text := (List.range 400).map fun i => s!"def plain{i} : Nat := {i}\n"
  IO.FS.writeFile (dir / "Plain.lean") ("prelude\nimport Init.Prelude\n" ++ String.join text)
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-R", dir.toString, "-o", (dir / "Plain.olean").toString, (dir / "Plain.lean").toString] }
  unless out.exitCode == 0 do throw <| IO.userError (out.stdout ++ out.stderr)
  searchPathRef.modify (dir :: ·)
  let names := (Array.range (400 + z)).map (fresh "Plain")
  let old := addrs names
  IO.println s!"plain0 + ... + plain399 = {← plain names}"
  for (m, c) in [("Lean.InternalExceptionId", `Lean.internalExceptionsRef),
                 ("Lean.Linter.Init", `Lean.Linter.builtinLinterSetsRef),
                 ("Lean.ResolveName", `Lean.reservedNamePredicatesRef),
                 ("Lean.Elab.Command", `Lean.Elab.Command.lintersRef)] do
    IO.println s!"{c}: {← readRef (nameAt m z old) c}"
  IO.FS.removeDirAll dir

end NativeCodeOfFreedImports

#eval NativeCodeOfFreedImports.run 0
