import Lean.Meta.Tactic.Simp
import Lean.Meta.Tactic.NormCast
import Lean.Meta.Tactic.Grind
/-! Dumps every registered simp set's pre and post discrimination trees (roots in
PersistentHashMap fold order, children and values in array order). Test input of slean-db's simp
index (tests/indexes.rs). -/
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

def thmStr (e : SimpTheorem) : String :=
  s!"{e.origin.key.toString (escape := false)}@{e.priority}"

partial def dumpTrie (k : Key) (t : Trie SimpTheorem) (depth : Nat) (out : IO.FS.Stream) : IO Unit := do
  let pad := String.ofList (List.replicate depth ' ')
  -- Lean v4.37's tries also have `lazy` (merged module roots) and `suffix` nodes: `Trie.force`
  -- views a node as the `chain` or `node` it stands for.
  match t.force.1 with
  | .node vs cs =>
    out.putStrLn s!"{pad}{keyStr k} {(vs.map thmStr).toList}"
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
  -- Registered simp attributes, plus the simp extensions of norm_cast and grind.
  let exts := (← simpExtensionMapRef.get).toArray.map (·.2) ++
    #[NormCast.normCastExt.up, NormCast.normCastExt.down, NormCast.normCastExt.squash, Grind.normExt]
  let exts := exts.qsort (fun a b => a.ext.name.toString < b.ext.name.toString)
  for ext in exts do
    let s := ext.getState env
    out.putStrLn s!"SET {ext.ext.name.toString (escape := false)}"
    out.putStrLn "PRE"
    s.pre.root.foldl (init := (pure () : IO Unit)) (fun acc k t => do acc; dumpTrie k t 0 out) |> liftM (m := IO)
    out.putStrLn "POST"
    s.post.root.foldl (init := (pure () : IO Unit)) (fun acc k t => do acc; dumpTrie k t 0 out) |> liftM (m := IO)
