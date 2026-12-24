-- check-output
import Lean
/-!
A build replaces modules while an import runs. The import comes to the module `M` twice, first plainly and then as `all`,
and `M`, or `M` and the module `C` below it, are replaced in between. What the import has of `M` stays what it was where it
came to it first: with the new `M` over the old `C`, or the new private part of `M` beside its old exported one, the kernel
would have `x := 1` of one version and `theorem t : x = 2` of the other, and take a proof of `1 = 2` (spec 017 FR82).

(Two modules that are read one after the other are another matter: where the second one is replaced before it's read, stock
Lean and slean have both versions.)
-/
open Lean

namespace ReplacedWhileImported

/-- The files of the modules `texts`, by their endings. -/
def built (texts : List (String × String)) : IO (List (String × ByteArray)) := IO.FS.withTempDir fun dir => do
  for (m, text) in texts do
    IO.FS.writeFile (dir / s!"{m}.lean") text
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString, args := #["-o", s!"{m}.olean", s!"{m}.lean"], cwd := dir
      env := #[("SLEAN_PACK", some "0"), ("LEAN_PATH", some ".")] }
    unless out.exitCode == 0 do throw <| IO.userError (out.stdout ++ out.stderr)
  let files := (← dir.readDir).qsort (·.fileName < ·.fileName) |>.filter (!·.fileName.endsWith ".lean")
  files.toList.mapM fun f => return (f.fileName, ← IO.FS.readBinFile f.path)

def nat : Expr := mkConst ``Nat
def eq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) nat a b

/-- What the environment says of `x` and `t`, and whether the kernel takes a proof of `1 = 2` or `2 = 1` made of `t`. -/
def told (env : Environment) : String := Id.run do
  let some x := env.find? `x | return "no x"
  let some t := env.find? `t | return "no t"
  let mut said := s!"x := {x.value?.bind (·.nat?)}; t : x = {(t.type.appArg!).nat?}"
  for (n, m) in [(1, 2), (2, 1)] do
    let (a, b) := (mkNatLit n, mkNatLit m)
    let d := Declaration.thmDecl {
      name := `boom, levelParams := [], type := eq a b
      value := mkApp6 (mkConst ``Eq.trans [1]) nat a (mkConst `x) b (mkApp2 (mkConst ``rfl [1]) nat (mkConst `x)) (mkConst `t) }
    if (env.addDeclCore 0 0 d none).toOption.isSome then said := said ++ s!"; {n} = {m} is proved"
  return said

/-- An import at `level` that comes to `M` as `first` and then as `second` says, `new` put in place of `old` in between. -/
unsafe def ask (level : OLeanLevel) (first second : Import) (old new : List (String × ByteArray)) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let put (files : List (String × ByteArray)) : IO Unit := do
    for (f, bytes) in files do
      -- (each renamed over the one there, as a build writes them)
      IO.FS.writeBinFile (dir / "new") bytes
      IO.FS.rename (dir / "new") (dir / f)
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let mut said := ""
  try
    put old
    let ((), s) ← (do
      importModulesCore #[first] level
      put new
      importModulesCore #[second] level : ImportStateM Unit).run
    let env ← finalizeImport s #[second] {} 0 (leakEnv := false) (loadExts := false) (level := level)
    said := told env
  catch e => said := s!"no: {(toString e).replace (toString dir) "<dir>"}"
  searchPathRef.set saved
  IO.println s!"  {repr level}, {first}, then {second}: {said}"

unsafe def run : IO Unit := do
  let c (n : Nat) := ("C", s!"module\n@[expose] public def x : Nat := {n}\n")
  let above (n : Nat) := ("M", s!"module\npublic import C\npublic theorem t : x = {n} := by rfl\n")
  let alone (text : String) (n : Nat) := ("M", s!"module\npublic def x : Nat := {text}\npublic theorem t : x = {n} := by rfl\n")
  let private_ (n : Nat) := ("M", s!"module\npublic def x : Nat := 1\npublic theorem t : x = 1 := by rfl\ndef hid : Nat := {n}\n")
  let ways : List (Import × Import) := [
    ({ module := `M }, { module := `M, importAll := true }),
    ({ module := `M, isMeta := true }, { module := `M, importAll := true }),
    ({ module := `M }, { module := `M, isMeta := true }),
    ({ module := `M, importAll := true }, { module := `M })]
  for (what, old, new) in [
      ("M and C, which it imports", ← built [c 1, above 1], ← built [c 2, above 2]),
      ("M alone, of the same form", ← built [alone "1" 1], ← built [alone "1 + 1" 2]),
      ("M alone, of another form", ← built [alone "1" 1], ← built [private_ 7]),
      ("M alone, its private part another", ← built [private_ 1], ← built [private_ 2])] do
    IO.println s!"{what}:"
    for level in [OLeanLevel.exported, .server] do
      for (first, second) in ways do ask level first second old new

end ReplacedWhileImported

#eval ReplacedWhileImported.run
