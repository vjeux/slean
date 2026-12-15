/-!
spec 001 FR11 (same panics): LCNF.ExplicitBoxing's `unreachable!`s on a call of a
function with no impure signature (`tryCorrectLetDeclType` 301:45, `visitLet` 336:45) panic as the
original does and the pass goes on with `pure default` (the default type, then the default code,
`jmp [anonymous] #[]`); ExplicitRC on that code then panics on its `FVarIdMap` (a tree map) and on
`findFunDecl?`'s `get!`. A Mathlib file whose instance the kernel rejected took this path (perf-rt,
Dec 12). The passes run in a child `lean` with `LEAN_BACKTRACE=0`: a panic's backtrace (the native
stack) differs between implementations.
-/

def inner : String := "import Lean\nopen Lean Compiler LCNF\n\ndef obj : Expr := .const `obj []\n\ndef show' : Code .impure → String\n  | .return f => s!\"return {f.name}\"\n  | .jmp f args => s!\"jmp {f.name} {args.size}\"\n  | .unreach t => s!\"unreach {t}\"\n  | .let d k => s!\"let {d.binderName} : {d.type} := ...; {show' k}\"\n  | .jp d _ => s!\"jp {d.binderName}\"\n  | .cases cs => s!\"cases {cs.alts.size}\"\n  | _ => \"other\"\n\n#eval show CoreM Unit from do\n  let ds ← (do\n    let p ← mkParam `x obj false\n    let y ← mkLetDecl `y obj (.fap `noSuchFunction #[.fvar p.fvarId])\n    let code : Code .impure := .let y (.return y.fvarId)\n    let d : Decl .impure := {\n      name := `testDecl\n      levelParams := []\n      type := obj\n      params := #[p]\n      value := .code code\n      safe := true\n      recursive := false\n      inlineAttr? := none\n    }\n    let ds ← explicitBoxing.run #[d]\n    explicitRc.run ds).run (phase := .impure)\n  for d in ds do\n    match d.value with\n    | .code c => IO.println s!\"{d.name}: {show' c}\"\n    | .extern .. => IO.println s!\"{d.name}: extern\"\n"

#eval show IO Unit from do
  IO.FS.writeFile "explicit_boxing_unreachable_child.lean" inner
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["explicit_boxing_unreachable_child.lean"]
    env := #[("LEAN_BACKTRACE", "0")]
  }
  IO.print out.stderr
  IO.print out.stdout
  IO.println s!"exit code {out.exitCode}"
