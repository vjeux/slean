import Lean.Meta.Instances
/-! Dumps the instance discrimination tree of the environment (root in PersistentHashMap fold
order, children in array order, values in array order). Test input of
slean-db's instance index (tests/indexes.rs). -/
open Lean Meta DiscrTree

def keyStr : Key → String
  | .star => "*"
  | .other => "◾"
  | .arrow => "∀"
  | .lit (.natVal n) => s!"#{n}"
  | .lit (.strVal s) => s!"{repr s}"
  | .lit (.byteArrayVal bs) => bs.quote
  | .const n a => s!"{n.toString (escape := false)}/{a}"
  | .fvar f a => s!"fvar:{f.name.toString (escape := false)}/{a}"
  | .proj s i a => s!"{s.toString (escape := false)}.{i}/{a}"

def entryStr (e : InstanceEntry) : String :=
  s!"{(e.globalName?.getD `_).toString (escape := false)}@{e.priority}"

partial def dumpTrie (k : Key) (t : Trie InstanceEntry) (depth : Nat) (out : IO.FS.Stream) : IO Unit := do
  let pad := String.ofList (List.replicate depth ' ')
  -- Lean v4.37's tries also have `lazy` (merged module roots) and `suffix` nodes: `Trie.force`
  -- views a node as the `chain` or `node` it stands for.
  match t.force.1 with
  | .node vs cs =>
    out.putStrLn s!"{pad}{keyStr k} {(vs.map entryStr).toList}"
    for (k', c) in cs do dumpTrie k' c (depth + 1) out
  | .chain k' c =>
    out.putStrLn s!"{pad}{keyStr k} []"
    dumpTrie k' c (depth + 1) out
  | .lazy _ | .suffix .. => unreachable!


#eval show CoreM Unit from do
  let env ← getEnv
  -- Written to `$DUMP_OUT` when set: `#eval` output on stdout is slow to collect.
  let out ← match (← IO.getEnv "DUMP_OUT") with
    | some p => IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk p .write
    | none => IO.getStdout
  let d := (Meta.instanceExtension.getState env).discrTree
  d.root.foldl (init := (pure () : IO Unit)) (fun acc k t => do acc; dumpTrie k t 0 out) |> liftM (m := IO)
