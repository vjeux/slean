import Lean

/-!
The formatter and the parenthesizer on wide syntax: a list literal of 3,000 elements (one node of
almost 6,000 arguments) and an application of 1,000 arguments that each need parentheses,
pretty-printed with `ppTerm`. slean moves the syntax traverser and updates the format stack in
place, where taking a new reference to them made each step copy the current node's arguments or
the whole stack (perf/OPPORTUNITIES.md: the formatter on large syntax); the output must stay the
reference's (spec 001 FR1).
-/
open Lean Elab Term

def summary (s : String) : String :=
  let cs := s.toList
  s!"{s.length} chars, hash {hash s}: {String.ofList (cs.take 120)} ... {String.ofList (cs.drop (cs.length - 120))}"

-- one wide `sepBy` node
#eval show TermElabM Unit from do
  let elems ← (List.range 3000).toArray.mapM fun i => `(term| $(quote i))
  let stx ← `(term| [$elems,*])
  IO.println (summary (toString (← PrettyPrinter.ppTerm stx)))

-- a wide application whose arguments the parenthesizer wraps
#eval show TermElabM Unit from do
  let args ← (List.range 1000).toArray.mapM fun i => `(term| x + $(quote i))
  let stx ← `(term| f $args*)
  IO.println (summary (toString (← PrettyPrinter.ppTerm stx)))

-- nested wide nodes, with `fill` and `group` over the stack
#eval show TermElabM Unit from do
  let rows ← (List.range 60).toArray.mapM fun r => do
    let cols ← (List.range 60).toArray.mapM fun c => `(term| $(quote (r * 60 + c)))
    `(term| #[$cols,*])
  let stx ← `(term| #[$rows,*])
  IO.println (summary (toString (← PrettyPrinter.ppTerm stx)))
