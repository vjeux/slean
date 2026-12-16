import Lean
/-!
Spec 001 FR1: the token kinds' formatters and parenthesizers of src/Lean/Parser.lean (`ident`,
`num`, `scientific`, `char`, `str`), which `@[builtin_formatter]`/`@[builtin_parenthesizer]`
register under the kinds, through `ppTerm` and `#check`, with output compared to the reference
Lean's.
-/
open Lean Elab Command PrettyPrinter

#eval show CommandElabM Unit from do
  for stx in [← `(x), ← `(42), ← `(1.5e3), ← `('c'), ← `("s\n"), ← `(f x 2 'a' "b" 0.25),
      ← `((x + 1) * 2), ← `(fun y => y.1 + 3)] do
    let fmt ← liftCoreM <| ppTerm stx
    logInfo m!"{fmt}"

#check (fun (x : Nat) => x + 1, 'c', "str", 2.5, 1e-3)
#check fun (s : String) => s ++ "a\tb"
