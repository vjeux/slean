/-!
spec 023 FR72: join points under a growing scope. Each `let aᵢ₊₁ := if x == i then aᵢ + 1 else aᵢ * 2`
below becomes a join point whose scope holds every binding before it. JoinPointCommonArgs asks
which jump arguments were in scope where each join point was defined, and the context extender
backtracks the scope after each `cases` alternative. Both used to copy the whole scope per join point
and per alternative; now one is a stamp per variable and the other an undo trail. The results must
not change: the reference's output, and `xtask compiler-diff`'s identical C.
-/
set_option maxRecDepth 100000

open Lean in
/-- `if_chain% n x`: `let a0 := x; let a1 := if x == 0 then a0 + 1 else a0 * 2; …; aₙ`. -/
macro "if_chain%" n:num x:ident : term => do
  let names := (List.range (n.getNat + 1)).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
  let mut body : Term := names[n.getNat]!
  for i in (List.range n.getNat).reverse do
    let prev := names[i]!
    let next := names[i + 1]!
    body ← `(let $next := if $x == $(quote i) then $prev + 1 else $prev * 2; $body)
  `(let $(names[0]!) := $x; $body)

def chain (x : Nat) : Nat := if_chain% 600 x

#eval chain 7 % 1000
#eval chain 599 % 1000
