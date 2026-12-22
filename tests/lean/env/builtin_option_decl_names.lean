import Lean
import Lake
/-!
spec 002 FR24: each option that Lean and Lake register at start-up, whole: its name, default, description and
deprecation, and the declaration name Lean's own `decl_name%` gives, a private one for an option declared outside a
`public section` of a `module` file (`_private.<M>.0.<namespace>.<name>`), which the language server's references
(`.ilean`) to `set_option` name too. `mvcgen.warning` had no deprecation, so that `set_option` gave no warning, and
`tactic.tryOnEmptyBy` a public name.
-/
open Lean

#eval show IO Unit from do
  for (n, d) in (← getOptionDecls).toList do
    let deprecation := match d.deprecation? with
      | some p => s!", deprecated since {p.since} (text {p.text?}, new name {p.newName?})"
      | none => ""
    IO.println s!"{n} = {repr d.defValue} [{d.name}, {d.declName}] {repr d.descr}{deprecation}"

set_option mvcgen.warning false
