import Lake
open Lake DSL

/-! A precompiled library of Lean code alone: slean makes no shared library of it, and runs it as one. -/

package memory

@[default_target]
lean_lib Memory where
  precompileModules := true
