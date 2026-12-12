import Lean
/-! spec 017 FR4: `SubExpr`'s panics (`Pos.head`/`Pos.tail` of the root, `Pos.push` past the
fourth child, `bindingBody!`/`bindingDomain!` of a non-binder) report Lean's message and return
the default, in Rust. -/
open Lean

#eval SubExpr.Pos.root.head
#eval SubExpr.Pos.root.tail
#eval (SubExpr.Pos.root.push 4).toString
#eval (SubExpr.bindingBody! ⟨.sort .zero, .root⟩).pos.toString
#eval (SubExpr.bindingDomain! ⟨.sort .zero, .root⟩).expr
