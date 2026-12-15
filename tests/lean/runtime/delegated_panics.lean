/-!
spec 001 FR11 (same panics): slean-data's ports of the last functions that called their compiled
originals on an error path print and return what the originals do: `mkAppRange` and
`mkAppRevRange` past the end of their arrays (`args[i]!`: once per index, building on with the
default expression), `getRevArg!`, `getRevArg!'`, `updateFVar!`, `updateForallE!`,
`updateLambdaE!`, `updateLetE!` and `replaceFn` (the default under the applications) on the
wrong expression, `identComponents?` and `identComponents` on a non-identifier and with a field
count past 2^64, the `trace.Elab.reuse` reports of `eqWithInfoAndTraceReuse` and
`structRangeEqWithTraceReuse`, `modToFilePath` on a numeric component and `findOLean`'s unknown
package. They run in a child `lean` with `LEAN_BACKTRACE=0`: a panic's backtrace (the native
stack) differs between implementations.
-/

def inner : String := "import Lean\nopen Lean\n\ndef a : Expr := .const `a []\ndef f : Expr := .const `f []\n\n#eval mkAppRange f 0 2 #[a, a]\n#eval mkAppRange f 1 4 #[a, a]\n#eval mkAppRange f 3 1 #[a]\n#eval Expr.mkAppRevRange f 0 3 #[a]\n#eval Expr.mkAppRevRange f 1 2 #[a, a]\n#eval (mkAppN f #[a, a]).getRevArg! 1\n#eval (mkAppN f #[a, a]).getRevArg! 5\n#eval (Expr.mdata {} (mkAppN f #[a])).getRevArg!' 0\n#eval (Expr.mdata {} (mkAppN f #[a])).getRevArg!' 3\n#eval a.updateFVar! ⟨`x⟩\n#eval (Expr.fvar ⟨`y⟩).updateFVar! ⟨`x⟩\n#eval a.updateForallE! a a\n#eval a.updateLambdaE! a a\n#eval a.updateLetE! a a a\n#eval (mkAppN (.fvar ⟨`g⟩) #[a, a]).replaceFn `h\n#eval (mkAppN f #[a]).replaceFn `h\n#eval (Expr.sort .zero).replaceFn `h\n\n#eval (Syntax.missing).identComponents? none\n#eval (Syntax.missing).identComponents\n#eval (mkIdent `a.b.c).raw.identComponents (some 100000000000000000000)\n#eval (mkIdent `a.b.c).raw.identComponents (some 1)\ndef orig : Syntax :=\n  .ident (SourceInfo.original \"\".toRawSubstring ⟨0⟩ \"\".toRawSubstring ⟨5⟩) \"a.b.c\".toRawSubstring `a.b.c []\n#eval orig.identComponents? (some 100000000000000000000)\n#eval orig.identComponents? (some 1)\n#eval orig.identComponents (some 100000000000000000000)\n#eval orig.identComponents? none\n#eval Syntax.eqWithInfoAndTraceReuse (Options.empty.setBool `trace.Elab.reuse true) (mkIdent `a) (mkIdent `b)\n#eval Syntax.eqWithInfoAndTraceReuse Options.empty (mkIdent `a) (mkIdent `b)\n#eval Syntax.structRangeEqWithTraceReuse (Options.empty.setBool `trace.Elab.reuse true) (mkAtom \"x\") (mkIdent `b)\n#eval Syntax.structRangeEqWithTraceReuse (Options.empty.setBool `trace.Elab.reuse true) (mkIdent `b) (mkIdent `b)\n\n#eval modToFilePath \"base\" (.str (.num (.str .anonymous \"A\") 2) \"B\") \"olean\"\n#eval modToFilePath \"base\" (.num (.str .anonymous \"A\") 1) \"olean\"\n#eval modToFilePath \"base\" (.num .anonymous 1) \"\"\n#eval modToFilePath \"base\" `A.B \"olean\"\n#eval show IO Unit from do\n  try\n    discard <| findOLean `NoSuchPackageXyz.X\n  catch e =>\n    -- the search path entries differ between toolchains: the first line only\n    IO.println ((toString e).splitOn \"\\n\" |>.head!)\n#eval show IO Unit from do\n  let p ← findOLean `Init.Prelude\n  IO.println (p.fileName)\n"

#eval show IO Unit from do
  IO.FS.writeFile "delegated_panics_child.lean" inner
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["delegated_panics_child.lean"]
    env := #[("LEAN_BACKTRACE", "0")]
  }
  IO.print out.stderr
  IO.print out.stdout
  IO.println s!"exit code {out.exitCode}"
