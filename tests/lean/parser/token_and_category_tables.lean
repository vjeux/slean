import Lean
/-!
spec 023 FR63: the parser extension's entries are rebuilt at import in Lean's order. The token
table and each category's tables are Lean's: the keys, and under each key the parsers (by the
kinds they produce) with their priorities, in order. Longest-match and priority decisions depend
on that order.
-/
open Lean Parser Elab Command

def kindsOf (p : Parser) : String :=
  let ks := (p.info.collectKinds {}).toList.map (fun (k, _) => toString k)
  toString (ks.toArray.qsort (· < ·)).toList

def entries (ps : List (Parser × Nat)) : String :=
  ", ".intercalate (ps.map fun (p, prio) => s!"{kindsOf p}@{prio}")

def tableDigest (t : TokenMap (Parser × Nat)) : String :=
  "\n".intercalate (t.toList.map fun (k, ps) => s!"{k}: {entries ps}")

#eval show CommandElabM Unit from do
  let env ← getEnv
  let st := parserExtension.getState env
  let tokens := (getTokenTable env).values
  logInfo m!"tokens {tokens.size} hash {hash tokens.toList}"
  let cats := st.categories.toList.toArray.qsort (fun a b => toString a.1 < toString b.1)
  for (name, cat) in cats do
    let t := cat.tables
    let lead := tableDigest t.leadingTable
    let trail := tableDigest t.trailingTable
    logInfo m!"{name}: kinds {cat.kinds.toList.length} leading keys {t.leadingTable.toList.length} hash {hash lead} unindexed {hash (entries t.leadingParsers)} trailing keys {t.trailingTable.toList.length} hash {hash trail} unindexed {hash (entries t.trailingParsers)}"
