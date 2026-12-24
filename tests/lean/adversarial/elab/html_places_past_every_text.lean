-- min-lean: 4.36.0 HTML in Lean's syntax is new there
module
public meta import Lean
import Lean.Data.Html.Syntax
import all Lean.Data.Html.Syntax
meta import all Lean.Data.Html.Syntax
open Lean Parser Html.Syntax

/-! spec 002 FR35: where the HTML parsers end and what they say, the piece of a text that an error is about, and the end of a
character reference, from places in the text and past every text. -/

meta def far : List Nat := [2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
meta def info : SourceInfo → String
  | .original l p t e => s!"{l.startPos}-{l.stopPos},{p},{t.startPos}-{t.stopPos},{e}"
  | .synthetic p e c => s!"{p}:{e}:{c}"
  | .none => ""
meta def atom (s : Syntax) : String := match s with | .atom i v => s!"{repr v} {info i}" | _ => "-"
meta def at_ (p : Nat) : Syntax := .node .none `k #[.atom (.original "".toRawSubstring ⟨p⟩ "".toRawSubstring ⟨0⟩) "aé&b"]
#eval ([0, 7] ++ far).forM fun p => IO.println (" | ".intercalate ((([(0, 1), (1, 2), (3, 3)] : List (Nat × Nat)) ++ far.map fun e => (1, e)).map fun (b, e) => atom (subsyntaxNodeAtom (at_ p) ⟨b⟩ ⟨e⟩)))
#eval ([0, 1, 2, 3] ++ far).forM fun i => IO.println s!"{(decodeCharacterReferenceAt.skipAlphanum "ab1;" ⟨i⟩).byteIdx} {(decodeCharacterReferenceAt.skipAlphanum "éa" ⟨i⟩).byteIdx} {(decodeCharacterReferenceAt.skipAlphanum "" ⟨i⟩).byteIdx}"
meta partial def says (s : Syntax) : List String := match s with
  | .node i k as => s!"{k}[{info i}" :: (as.toList.map says).flatten ++ ["]"]
  | .atom i v => [s!"{repr v}[{info i}]"]
  | .ident i r v _ => [s!"{v}[{info i} {r.startPos}-{r.stopPos}]"]
  | .missing => ["-"]
meta def ask (name : String) (p : ParserFn) (texts : List String) : Elab.Command.CommandElabM Unit := do
  for text in texts do for at_ in [0, 1, text.utf8ByteSize] ++ far do
    let env ← getEnv
    let s := p.run (mkInputContext text "<x>") { env, options := {} } (getTokenTable env) ((mkParserState text).setPos ⟨at_⟩)
    IO.println s!"{name} {repr text} {at_}: {s.pos} {s.errorMsg.map toString} {(s.stxStack.extract 0 s.stxStack.size).toList.map says}"
run_cmd ask "char" (satisfyCharFn (· == 'a') ["a"]) ["", "a b", "xé"]
run_cmd ask "comment" comment.fn ["", "<!-- c --> d", "<!-- --!> -->", "<!-- <!-- -->", "x<!--"]
run_cmd ask "symbol" (rawSymbol "ab").fn ["", "ab c", "xab"]; ask "symbol, ws" (rawSymbol "ab" true).fn ["ab c", "xab "]
run_cmd ask "tag" tagName.fn ["", "div x", "xé>"]; ask "text" Html.Syntax.text.fn ["", "a &amp; b", "x<"]
run_cmd ask "content" content.fn ["", "a <b>c</b>", "x<!-- y -->", "</b>"]
meta def ref (p e : Nat) (s : String) (i : Nat) : CoreM String := do
  try let (v, n) ← decodeCharacterReferenceAt s ⟨i⟩ fun a b => subsyntaxNodeAtom (at_ p) a b
      return s!"{repr v} {n.byteIdx}"
  catch ex => return s!"{info ex.getRef.getHeadInfo} {e} {(← ex.toMessageData.toString)}"
run_meta do for p in [0, 5] do for s in ["&amp;x", "&#65;", "&nix;", "&am", ""] do for i in [0, 1] do IO.println s!"{p} {repr s} {i}: {← ref p 0 s i}"
