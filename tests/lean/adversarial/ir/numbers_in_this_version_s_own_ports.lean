module
import all Lean.Server.FileWorker.SemanticHighlighting
import all Lean.Syntax
import all Lean.Expr
import all Lean.Meta.Match.Match
import all Lean.Meta.Basic
import all Lean.Compiler.LCNF.Basic
import all Lean.CoreM
import Lean
open Lean Meta Elab Server FileWorker

/-! spec 002 FR35: ports whose code is another on this version's branch than on `main`, with positions and numbers of any size: a token
cut at its lines (Lean 4.36 has no `splitStr` any more) and a docstring's tokens, a token's trailing text, arguments by their index, the
keys and names of the elaborator's tables, literals of a type, how many parameters a matcher's alternative has. -/

/-- Numbers around every size that a machine word has. -/
def numbers : List Nat := [0, 1, 2, 3, 5, 2^31, 2^32 - 1, 2^32, 2^32 + 1, 2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^64 + 1, 2^64 + 2, 2^70 + 1]
def pos (n : Nat) : String.Pos.Raw := ⟨n⟩
def c (n : Name) : Expr := .const n []

def pieces (m : FileMap) (a b : Nat) : String :=
  toString <| (splitStr m (Syntax.ofRange ⟨pos a, pos b⟩)).map fun x => x.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)
/-- Tokens of texts whose lines are where they are. -/
def ofTexts : List String := numbers.flatMap fun a => (numbers.filter (a ≤ · || a < 9)).flatMap fun b => ["ab\ncd\n", "é", "a\né\n\nb"].map fun s => s!"{a} {b} {pieces s.toFileMap a b}"
/-- Tokens of texts whose lines are said to be anywhere. -/
def ofLines : List String := numbers.flatMap fun a => numbers.flatMap fun b => ["ab\ncd\n", "é€"].map fun s => s!"{a} {b} {pieces { source := s, positions := #[pos 0, pos b, pos (b + a)] } 1 a}"

/-- The tokens of a docstring's code block whose text spans `a` to `b`. -/
def ofBlock (m : FileMap) (a b : Nat) : String :=
  let info (a b : Nat) : SourceInfo := .synthetic (pos a) (pos b) true
  let block : Syntax := .node .none `Lean.Doc.Syntax.codeblock #[.atom (info 0 1) "```", .node .none `null #[.ident (info 0 1) "x".toRawSubstring `x [], .node .none `null #[]],
    .atom (info 0 1) "|", .node (info a b) `str #[.atom (info a b) "\"t\""], .atom (info 0 1) "```"]
  let tokens := collectSyntaxBasedSemanticTokens m (.node .none ``Parser.Command.docComment #[.atom (info 0 1) "/--", block])
  toString (tokens.map fun t => (t.stx.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx), t.priority))
def ofBlocks : List String := numbers.flatMap fun a => numbers.map fun b => s!"{a} {b} {ofBlock { source := "ab\ncd\n", positions := #[pos 0, pos b, pos (b + a)] } 1 a}"

def trailing : List String := (List.range 6).flatMap fun a => (List.range 6).flatMap fun b => ["ab\ncd", "é\né"].map fun s => s!"{a} {b} {(Syntax.chooseNiceTrailStop ⟨s, pos a, pos b⟩).byteIdx}"
def app : Expr := mkAppN (c `f) #[c `a, .mdata {} (c `b), c `d]
def arguments : List String := numbers.map fun n =>
  s!"{n} {app.getRevArg! n} {app.getRevArg!' n} {app.getArg!' n} {app.getArg! n} {app.getArgD n (c `z)} {app.getBoundedAppFn n} {app.getBoundedAppArgs n} {app.getAppPrefix n}"
def keys : List String :=
  let k (n : Nat) (l : Nat := 0) : SynthInstanceCacheKey := { localInsts := (List.range l).toArray.map fun i => { className := `C, fvar := .fvar ⟨.num `x i⟩ }, type := c `t, synthPendingDepth := n }
  numbers.map fun n => s!"{n} {hash (k n)} {hash (k n 2)} {numbers.map fun m => k n == k m}"
def names : List String := numbers.map fun n =>
  let g : DeclNameGenerator := { namePrefix := `p, idx := n, parentIdxs := [n + 1, 3] }
  s!"{n} {g.idxs} {g.next.idx} {g.mkChild.1.idxs} {g.mkChild.2.idxs}"
def literals : List String := numbers.flatMap fun n => [`UInt8, `UInt16, `UInt32, `UInt64, `USize].map fun t =>
  s!"{n} {t} {match Compiler.LCNF.LitValue.impureTypeScalarNumLit (c t) n with | .uint8 v => s!"8 {v}" | .uint16 v => s!"16 {v}" | .uint32 v => s!"32 {v}" | .uint64 v => s!"64 {v}" | .usize v => s!"us {v}" | .nat v => s!"nat {v}" | _ => "other"}"
def matcher (fields overlaps : Nat) (unit : Bool) : MatcherApp :=
  { numParams := 0, numDiscrs := 1, altInfos := #[{ numFields := fields, numOverlaps := overlaps, hasUnitThunk := unit }], uElimPos? := none, discrInfos := #[{}], overlaps := {}
    matcherName := `m, matcherLevels := #[], params := #[], motive := c `M, discrs := #[c `d], alts := #[c `a], remaining := #[] }
def alternatives : List String := numbers.flatMap fun n => [(0, false), (n, true)].map fun (o, u) => s!"{n} {(Tactic.Do.SplitInfo.altInfos (.matcher (matcher n o u))).map (·.1)}"
def moved : List String := numbers.map fun n => s!"{n} {Match.List.moveToFront.loop [10, 20, 30] n}"

public section

def main : IO Unit := do
  for l in ofTexts ++ ofLines ++ ofBlocks ++ alternatives ++ trailing ++ arguments ++ keys ++ names ++ literals ++ moved do IO.println l
#eval main
