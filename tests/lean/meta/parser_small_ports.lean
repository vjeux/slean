import Lean
open Lean Parser

/-! Lean.Parser's isQuotableCharDefault, addQuotDepth (through nested quotations, where the
quotation depth decides what an antiquotation is) and instHashableParserCacheKey against Lean. -/

#eval ['\\', '"', '\'', 'r', 'n', 't', 'x', 'a', '0'].map isQuotableCharDefault

#eval "a\tb\n\"c\"" -- quoted chars in a string literal

open Elab Term in
#eval show TermElabM Unit from do
  let x ← `(1 + 2)
  let q ← `(fun y => $x + y)
  let qq ← `(`(f $$(y) $(x)))
  IO.println s!"{q.raw.getKind} {q.raw[1].getKind} {q.raw[1][3].getKind}"
  IO.println s!"{qq.raw.getKind}"

unsafe def hashKey (k : ParserCacheKey) : CoreM UInt64 := do
  let inst ← IO.ofExcept <| (← getEnv).evalConst (Hashable ParserCacheKey) (← getOptions) ``instHashableParserCacheKey
  return inst.hash k

#eval show CoreM Unit from do
  let k : ParserCacheKey := { prec := 0, quotDepth := 1, suppressInsideQuot := false, savedPos? := none, parserName := `term, pos := ⟨42⟩ }
  let k2 : ParserCacheKey := { k with parserName := .anonymous }
  IO.println s!"{(← hashKey k) == hash k} {(← hashKey k2) == hash k2} {(← hashKey k) == (← hashKey { k with quotDepth := 7 })}"
