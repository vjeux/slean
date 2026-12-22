import Lean
/-!
spec 023 FR107: a parser's state is a structure: a program can start one anywhere, with a stack of any height, and run
a trailing parser with nothing at its left. No parser fails on such a state otherwise than in Lean.
-/
open Lean Parser
def positions : List Nat := [0, 1, 3, 100, 4294967296, 2 ^ 63 - 1]
def text (s : ParserState) : String :=
  s!"{s.stxStack.size} {s.stxStack.toSubarray.toArray} {s.pos.byteIdx} {s.errorMsg.map toString}"
def functions : List (String × ParserFn) := [("whitespace", whitespace), ("ident", identFn), ("number", numLitFn), ("token", tokenFn ["x"]), ("string", strLitFn), ("char", charLitFn),
  ("name", nameLitFn), ("symbol", symbolFn "+"), ("eoi", eoiFn), ("term", (categoryParser `term 0).fn), ("app", Term.app.fn), ("arrow", Term.arrow.fn), ("in", Command.in.fn),
  ("fields", Term.proj.fn), ("many", manyFn identFn), ("sepBy", sepByFn true identFn (symbolFn ",")), ("not followed", notFollowedByFn identFn "identifier"), ("take", takeWhileFn (· != 'b')),
  ("column", checkColGeFn "column"), ("no space", checkNoWsBeforeFn "space"), ("node", nodeFn `k identFn), ("trailing node", trailingNodeFn `k identFn), ("longest", longestMatchFn none [(ident, 0), (numLit, 0)]),
  ("shift", fun c s => s.next c s.pos), ("restore", fun _ s => s.restore 0 ⟨2⟩), ("shrink", fun _ s => s.shrinkStack 7), ("keep new error", fun _ s => (s.mkUnexpectedError "a").keepNewError 5)]
#eval show CoreM Unit from do
  let env ← getEnv
  for input in ["a + 1", "", "\"x", "é→b,c", "fun x => x"] do
    let tokens := getTokenTable env
    for (n, f) in functions do
      for p in positions do
        let s := f.run (mkInputContext input "<input>") { env, options := {} } tokens { pos := ⟨p⟩, cache := initCacheForInput input }
        IO.println s!"{n} on {repr input} from {p}: {text s}"
