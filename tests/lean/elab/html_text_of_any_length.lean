import Lean
/-!
spec 002 FR34: the text of an HTML element grows in place. White space in it is one space, or nothing at a line's end beside the
element's tags, and a character reference is its character. A text that is copied for each of its letters takes twenty seconds here.
-/
open Lean

def text : Html → String
  | .text s => s
  | .element _ _ c => text c
  | _ => "?"

def short : List Html := [
  html%{<p>a  b
     c&amp;d&#x1D538; é→𝔸 </p>},
  html%{<p>
    a <!-- between --> b
  </p>},
  html%{<p> &lt;&NotEqualTilde;&gt; </p>},
  html%{<p>a<!-- x -->b <!-- y --> c</p>}]
#eval short.map text

/-- An element with a text of `n` words, elaborated. -/
elab "long " n:num : command => do
  let src := "def long" ++ toString n.getNat ++ " : Lean.Html := html%{<p>" ++ String.join (List.replicate n.getNat "a∀ &amp;\n") ++ "</p>}"
  match Parser.runParserCategory (← getEnv) `command src with
  | .error e => throwError e
  | .ok stx => Elab.Command.elabCommand stx
long 10
#eval text long10
long 100000
#eval (text long100000).length
#eval (text long100000).hash
