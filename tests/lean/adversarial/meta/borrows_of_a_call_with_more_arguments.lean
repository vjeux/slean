import Lean
/-! spec 002 FR36: `inferBorrow` of a call with more arguments than its function has parameters. Lean asks for `ps[i]!`, past the array, where
it uses the parameter: compiled, that's for an argument that is a variable alone. -/
open Lean Compiler LCNF
def par (n : Name) (borrow := false) (ty : Expr := .const `obj []) : Param .impure := { fvarId := ⟨n⟩, binderName := n, type := ty, borrow }
def args (s : String) : Array (Arg .impure) := (s.toList.map fun c => if c == '_' then .erased else .fvar ⟨.mkSimple c.toString⟩).toArray
/-- `def f x y := … ; def g a b := f args` -/
def decls (as : Array (Arg .impure)) (self : Bool) : Array (Decl .impure) :=
  let g : LetDecl .impure := { fvarId := ⟨`r⟩, binderName := `r, type := .const `obj [], value := .fap (if self then `g else `f) as }
  let body : Code .impure := .let g (.return ⟨`r⟩)
  #[{ name := `f, levelParams := [], type := .const `obj [], params := #[par `x, par `y], value := .code (.return ⟨`x⟩), inlineAttr? := none },
    { name := `g, levelParams := [], type := .const `obj [], params := #[par `a, par `b], value := .code body, inlineAttr? := none }]
run_meta withoutModifyingEnv do
  for self in [false, true] do for s in ["", "a", "ab", "_b", "ab_", "ab__", "aba", "ab_a", "ab_a_", "___", "__ab", "abab_"] do
    IO.println s!"{self} {s}:"
    let r ← try
      let ds ← CompilerM.run (phase := .impure) (inferBorrow.run (decls (args s) self))
      pure s!"{ds.map fun d => d.params.map (·.borrow)}"
    catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println r
