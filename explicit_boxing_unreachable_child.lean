import Lean
open Lean Compiler LCNF

def obj : Expr := .const `obj []

def show' : Code .impure → String
  | .return f => s!"return {f.name}"
  | .jmp f args => s!"jmp {f.name} {args.size}"
  | .unreach t => s!"unreach {t}"
  | .let d k => s!"let {d.binderName} : {d.type} := ...; {show' k}"
  | .jp d _ => s!"jp {d.binderName}"
  | .cases cs => s!"cases {cs.alts.size}"
  | _ => "other"

#eval show CoreM Unit from do
  let ds ← (do
    let p ← mkParam `x obj false
    let y ← mkLetDecl `y obj (.fap `noSuchFunction #[.fvar p.fvarId])
    let code : Code .impure := .let y (.return y.fvarId)
    let d : Decl .impure := {
      name := `testDecl
      levelParams := []
      type := obj
      params := #[p]
      value := .code code
      safe := true
      recursive := false
      inlineAttr? := none
    }
    let ds ← explicitBoxing.run #[d]
    explicitRc.run ds).run (phase := .impure)
  for d in ds do
    match d.value with
    | .code c => IO.println s!"{d.name}: {show' c}"
    | .extern .. => IO.println s!"{d.name}: extern"
