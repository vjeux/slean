import Lean
open Lean

/-! WrapInstance's four `register_builtin_option`s (their initFns), against Lean: names,
defaults and descriptions as `getOptionDecl` reports them, and the options set in a section. -/

#eval show CoreM Unit from do
  for n in [`backward.inferInstanceAs.wrap, `backward.inferInstanceAs.wrap.reuseSubInstances,
      `backward.inferInstanceAs.wrap.instances, `backward.inferInstanceAs.wrap.data] do
    let d ← getOptionDecl n
    IO.println s!"{n} {d.defValue} {d.descr}"

set_option backward.inferInstanceAs.wrap false in
set_option backward.inferInstanceAs.wrap.data false in
instance : Inhabited Nat := inferInstanceAs (Inhabited Nat)
