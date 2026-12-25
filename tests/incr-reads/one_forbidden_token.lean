-- spec 043 FR30: Lean 4.33's parsers have one token at most that they don't take (`forbiddenTk?`), where later versions have an array of them.
-- Where a parser noted that it was is told of with such a token and without one, and what a parser that noted nothing has isn't.
import Lean
open Lean Elab Command Meta

unsafe def askThe (f : Name) (w : Syntax) : CommandElabM Unit := do
  let f ← liftCoreM <| evalConst (Syntax → CommandElabM String) f
  discard <| f w
@[implemented_by askThe] opaque ask (f : Name) (w : Syntax) : CommandElabM Unit
elab "ask " f:ident w:ident : command => ask f.getId w

@[noinline] def noted (c : Parser.CacheableParserContext) : Option Nat := c.savedPos?.map (·.byteIdx)
def besideAToken (_ : Syntax) : CommandElabM String := do return s!"{noted { prec := 0, savedPos? := some ⟨5⟩, forbiddenTk? := some "x" }}"
-- reads: a place
ask besideAToken abc
def withoutAToken (_ : Syntax) : CommandElabM String := do return s!"{noted { prec := 10, quotDepth := 1, savedPos? := some ⟨5⟩ }}"
-- reads: a place
ask withoutAToken abc
def nothingNoted (_ : Syntax) : CommandElabM String := do return s!"{noted { prec := 10, forbiddenTk? := some "x" }}"
-- reads: no place
ask nothingNoted abc
def nothingAtAll (_ : Syntax) : CommandElabM String := do return s!"{noted { prec := 0 }}"
-- reads: no place
ask nothingAtAll abc

@[noinline] def upTo (e : Parser.ParserCacheEntry) : Nat := e.newPos.byteIdx
def ofAKeptAnswer (_ : Syntax) : CommandElabM String := do return s!"{upTo { stx := .missing, lhsPrec := 0, newPos := ⟨5⟩, errorMsg := none }}"
-- reads: a place
ask ofAKeptAnswer abc
