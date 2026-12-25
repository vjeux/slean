import Lean
/-!
A JSON object is a `Std.TreeMap.Raw`: a program can make one whose nodes say any size, whose keys stand in any order and twice. What reads JSON goes by the
tree, step by step, and asks a size only where Lean does (spec 002 FR36).
-/
open Lean Std
abbrev JT := DTreeMap.Internal.Impl String (fun _ => Json)
/-- `{k₁: v₁, …}` as a chain to the right, each node with the size `n` -/
def chain (n : Nat) (kvs : List (String × Json)) : Json := .obj ⟨⟨kvs.foldr (fun (k, v) (t : JT) => .inner n k v .leaf t) .leaf⟩⟩
def sizes : List Nat := [0, 1, 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 128]
def e {α : Type} (f : α → String) : Except String α → String | .ok a => s!"ok {f a}" | .error e => s!"error {e}"
def j {α : Type} [ToJson α] (x : Except String α) : String := e (fun a : α => (toJson a).compress) x
inductive T where | leaf | node (l : T) (n : Nat) | pair (a : Nat) (b : Nat)
  deriving FromJson, ToJson
structure S where (a : Nat) (b? : Option String) (c : Array Int := #[])
  deriving FromJson, ToJson
/-- the readers of JSON of Lean's that take any object -/
def ask (v : Json) : List (String × String) := [
  ("getTag?", s!"{v.getTag?}"), ("compress", v.compress), ("pretty", v.pretty 30), ("getObj?", e (fun o => s!"{o.size} {o.isEmpty} {o.toList.map (·.1)}") v.getObj?),
  ("getObjVal?", s!"{["a", "b", "node", "l"].map fun k => j (v.getObjVal? k)}"), ("setObjVal!", (v.setObjVal! "a" 5).compress), ("mergeObj", (v.mergeObj (.mkObj [("z", 1)])).compress), ("==", s!"{v == v} {hash v}"),
  ("structure", j (fromJson? v : Except String S)), ("inductive", j (fromJson? v : Except String T)), ("parseTagged", e toString (Json.parseTagged v "node" 2 (some #[`l, `n]))), ("TreeMap", j (fromJson? v : Except String (Std.TreeMap String Nat))),
  ("NameMap", j (fromJson? v : Except String (NameMap Nat))), ("Name", j (fromJson? v : Except String Name)), ("Structured", match (fromJson? v : Except String Json.Structured) with | .ok (.obj o) => s!"{o.size}" | .ok _ => "arr" | .error e => e),
  ("Position", j (fromJson? v : Except String Lsp.Position)), ("LeanOptions", j (fromJson? v : Except String LeanOptions)), ("Import", j (fromJson? v : Except String Import)), ("Message", match (fromJson? v : Except String JsonRpc.Message) with | .ok m => (toJson m).compress | .error e => e)]
#eval show IO Unit from do
  for n in sizes do
    for (what, kvs) in [("nothing", []), ("one", [("node", Json.arr #["leaf", 3])]), ("two", [("a", 1), ("b", "x")]), ("out of order", [("z", 0), ("b", "y"), ("a", 7), ("a", 8)]), ("two tags", [("pair", .arr #[1, 2]), ("node", 1)]), ("a field each", [("node", chain n [("n", 2), ("l", "leaf")])]),
        ("a position", [("character", 3), ("line", 4)]), ("a request", [("params", .null), ("method", "m"), ("jsonrpc", "2.0"), ("id", 1)])] do
      for (name, r) in ask (chain n kvs) do IO.println s!"{n}, {what}, {name}: {r.replace "\n" "⏎"}"
