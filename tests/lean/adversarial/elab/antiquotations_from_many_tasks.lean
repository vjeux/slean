import Lean
open Lean Parser
/-!
Each category has a parser for its antiquotations, which goes by the category's name. Many tasks parse here at the same moment, each in all the categories and each beginning with another one:
what they get has to be the parser of the category that they asked for. (Official Lean makes it anew at each call.)
-/
declare_syntax_cat adv0
declare_syntax_cat adv1
declare_syntax_cat adv2
declare_syntax_cat adv3
declare_syntax_cat adv4
declare_syntax_cat adv5
declare_syntax_cat adv6
declare_syntax_cat adv7
declare_syntax_cat Adv.a
declare_syntax_cat Adv.b
declare_syntax_cat «adv c»
declare_syntax_cat «adv.d»
syntax "wordzero" : adv0
syntax "wordone" : adv1
syntax "worda" : Adv.a
syntax "wordc" : «adv c»

def categories : Array Name :=
  #[`term, `tactic, `command, `attr, `prio, `prec, `level, `doElem, `stx, `syntax, `structInstFieldDecl, `nowhere,
    `adv0, `adv1, `adv2, `adv3, `adv4, `adv5, `adv6, `adv7, `Adv.a, `Adv.b, `«adv c», `«adv.d»]

/-- What a text is in the category at `k`. -/
def parsed (env : Environment) (k : Nat) (text : String) : String :=
  match runParserCategory env categories[k]! text with
  | .ok stx => s!"{stx.getKind} {stx.isAntiquot} {stx.isAntiquots} {stx}"
  | .error e => e

run_cmd do
  let env ← getEnv
  let n := categories.size
  let one (first : Nat) : Array String := Id.run do
    let mut all := Array.replicate n ""
    for round in [0:8] do
      for i in [0:n] do
        let k := (first + i) % n
        let text := s!"$x:{categories[k]!}"
        let is := "\n    ".intercalate [parsed env k text, parsed env k "$y", parsed env k "$z:nowhere", parsed env k "${"]
        if round > 0 && is != all[k]! then return #[s!"another one in round {round}: {is}"]
        all := all.set! k is
    return all
  let all := (Array.range 64).map fun i => Task.spawn (prio := .dedicated) fun _ => one i
  let all := all.map Task.get
  for i in [1:64] do
    unless all[i]! == all[0]! do logError m!"task {i} got {all[i]!}"
  for (category, is) in categories.zip all[0]! do
    logInfo m!"{category}:\n    {is}"
