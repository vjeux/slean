import Lean
import One
open Lean Elab Command

/-! spec 014 FR99: a file whose own code has made an import of its own, by `importModules`, and goes on in that. Its module says what that import read, and imports
that, whatever the file's source says; so it's checked as any other, over the files that these names lead to. (The test runs what stands here once with each of
the cases below it, beside the modules `One` and `Two`, which say `def one : Nat := 1` and `def two : Nat := 2`, and another `Two` in `other` that says 3.)
On Lean 4.37 such an import has a cache for what it's asked (`importModules`'s `LookupCache`), which is no data: official Lean 4.37.0 saves no snapshot of such a file, by the same words. -/

/-- The file goes on in `env`, with a theorem that `what` is `n`. (Such an environment has no notations, unless somebody loads them.) -/
def goesOnIn (env : Environment) (n : Nat) (what := `two) : CommandElabM Unit := do
  let env := env.setMainModule (← getEnv).mainModule
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst what) (mkRawNatLit n)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)
  match env.addDeclCore 0 0 (.thmDecl { name := `t, levelParams := [], type, value }) none with
  | .ok env => setEnv env
  | .error _ => throwError "`{what}` isn't {n}"

/-- What this file imports, and `Two`. -/
def withTwo : CommandElabM (Array Import) :=
  return (← getEnv).header.imports.push { module := `Two }

-- case: one more
run_cmd do goesOnIn (← importModules (← withTwo) {}) 2
-- ends: well
-- snapshot: external objects cannot be compacted
-- tells: Init,Init,Lean,One,Two
-- tells: 't' does not depend on any axioms

-- case: others
run_cmd do goesOnIn (← importModules #[{ module := `Two }, { module := `Lean.Elab.Command, isMeta := true }] {}) 2
-- ends: well
-- snapshot: external objects cannot be compacted
-- tells: Two,Lean.Elab.Command
-- tells: 't' does not depend on any axioms

-- case: one more, from another file
/-! Whoever imports the module reads the `Two` that its name leads to. -/
run_cmd do goesOnIn (← importModules (← withTwo) {} (arts := .insert {} `Two ⟨#[#["other/Two.olean"]]⟩)) 3
-- writes: import failed: the module 'Two' was read from 'other/Two.olean', and its name leads to '
-- snapshot: external objects cannot be compacted

-- case: one more, by a file's own finish
/-! What `finalizeImport` makes is no import's, for it takes whatever it's given. -/
run_cmd do
  let mods ← withTwo
  let (_, s) ← importModulesCore mods |>.run
  goesOnIn (← finalizeImport s mods {} 0 true false .private) 2
-- ends: the file's own code

-- case: a module
/-! Whether the file is a `module` stays what its source says. -/
run_cmd do goesOnIn (← importModules #[{ module := `Init }] {} (level := .exported)) 0 ``Nat.zero
-- writes: the module's header isn't what its source says
-- snapshot: external objects cannot be compacted
