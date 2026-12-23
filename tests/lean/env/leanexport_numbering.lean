-- min-lean: 4.35.0 (`LeanExport` is new there)
import LeanExport.Basic
import LeanExport.Parse

/-!
spec 014 FR11: `leanexport`'s numbering through `dumpEnv` (whose indices slean keeps in Rust) and
through `M.run` (the state's maps) is lean4export's in every case, including a literal exported
again while its first export runs: with a custom prelude whose `Char.ofNat` is the literal itself,
exporting the literal exports `Char.ofNat`, which exports the literal. The map then gives the
literal a second index and the next value the same one, which `parseStream` rejects
(upstream lean4#16705 changes this; v4.36.0 does not). Each export is printed, then parsed.
-/

open Lean

def mkEnv (decls : List Declaration) : IO Environment := do
  decls.foldlM (init := ← mkEmptyEnvironment) fun env d =>
    match env.addDeclCore 0 0 d none (doCheck := false) with
    | .ok env => pure env
    | .error _ => throw <| .userError s!"cannot add {d.getNames}"

def reentrantEnv : IO Environment := do
  let str : Expr := .const `String []
  let lit : Expr := .lit (.strVal "x")
  mkEnv [
    .axiomDecl { name := `String, levelParams := [], type := .sort 1, isUnsafe := false },
    .axiomDecl { name := `f, levelParams := [], type := .forallE `a str str .default,
                 isUnsafe := false },
    .defnDecl { name := ``Char.ofNat, levelParams := [], type := str, value := lit,
                hints := .opaque, safety := .safe },
    .defnDecl { name := `root, levelParams := [], type := str, value := .app (.const `f []) lit,
                hints := .opaque, safety := .safe }]

/-- Every kind of name, level, expression and declaration but `quot` (which needs `Eq`). -/
def plainEnv : IO Environment := do
  let u := Level.param `u
  let v := Level.param `v
  let t : Expr := .const `T []
  mkEnv [
    .axiomDecl { name := `A, levelParams := [`u, `v],
                 type := .sort (.max (.succ u) (.imax u (.succ (.succ v)))), isUnsafe := false },
    .inductDecl [] 0 [{ name := `T, type := .sort 1, ctors := [
      { name := `T.a, type := t },
      { name := `T.b, type := .forallE `x t t .default }] }] false,
    .defnDecl { name := `d, levelParams := [`u],
                type := .forallE `α (.sort u) (.forallE `y (.bvar 0) (.bvar 1) .implicit)
                  .instImplicit,
                value := .lam `α (.sort u)
                  (.lam `y (.bvar 0) (.letE `z (.bvar 1) (.bvar 0) (.bvar 0) true) .strictImplicit)
                  .instImplicit,
                hints := .regular 3, safety := .safe },
    .defnDecl { name := Name.mkNum `num 7, levelParams := [], type := t,
                value := .letE `w t (.lit (.natVal 123456789012345678901234567890))
                  (.app (.const `T.b []) (.lit (.natVal 5))) false,
                hints := .abbrev, safety := .partial },
    .thmDecl { name := `th, levelParams := [], type := t, value := .proj `T 0 (.const `T.a []) },
    .opaqueDecl { name := `o, levelParams := [`u, `v], type := .const `A [u, v],
                  value := .mdata (KVMap.empty.insert `k (.ofNat 1)) (.lit (.strVal "a\"b\\c\n\té")),
                  isUnsafe := false },
    .axiomDecl { name := `ax, levelParams := [], type := t, isUnsafe := true }]

/-- The export, then what parsing it gives. -/
def report (out : String) : IO Unit := do
  IO.print out
  let buf ← IO.mkRef { data := out.toUTF8 : IO.FS.Stream.Buffer }
  try
    let exported ← LeanExport.parseStream (.ofBuffer buf)
    IO.println s!"parsed: {exported.constOrder}"
  catch e =>
    IO.println s!"parse error: {e}"

/-- `dumpEnv env (some cs) opts`, then `M.run` with `dumpConstant` on each of `cs`. -/
def bothWays (env : Environment) (cs : List Name) (opts : List String := []) : IO Unit := do
  let (out, ()) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
    LeanExport.dumpEnv env (some cs) opts
  report out
  let (out, ()) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
    LeanExport.M.run env do
      LeanExport.initState env opts
      LeanExport.dumpMetadata
      for c in cs do
        LeanExport.dumpConstant c
  report out

#eval show IO Unit from do
  bothWays (← reentrantEnv) [`root]

#eval show IO Unit from do
  let env ← plainEnv
  let all := [`d, Name.mkNum `num 7, `th, `o, `ax, `T.rec]
  bothWays env all
  bothWays env all ["--export-mdata", "--export-unsafe"]
