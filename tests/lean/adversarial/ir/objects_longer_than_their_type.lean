import Std.Data.HashMap
import Std.Data.TreeMap
import Lean.Data.PersistentHashMap
import Lean.Data.PersistentArray
import Lean.Data.Json
import Lean.Expr
/-! Adversarial IR test (spec 016 FR18): an object can have more fields than its type, and a structure's can say another
constructor's number: Lean's runtime makes such ones (`IO.Process.spawn`'s `Child` since Lean 4.37, `UDP.Socket.recv`'s
pair), and compiled code, which goes by the type alone, writes the next value of as many fields into the memory of one
that nobody needs any more. Here every value is made in the memory of such an object, and Lean's functions get it: what
they answer has to be what they answer for the ordinary one. -/
open Std Lean
-- (a term without variables would be a constant, which nobody has alone)
set_option compiler.extract_closed false

/-- (a structure of one field is that field: this one's cell is an object of one field) -/
inductive Cell1 (α : Type) where
  | mk (a : α) | nothing
structure Cell2 (α β : Type) where
  a : α
  b : β
structure Cell3 (α β γ : Type) where
  a : α
  b : β
  c : γ
structure Cell4 (α β γ δ : Type) where
  a : α
  b : β
  c : γ
  d : δ
structure Cell5 (α β γ δ ε : Type) where
  a : α
  b : β
  c : γ
  d : δ
  e : ε
structure Cell6 (α β γ δ ε ζ : Type) where
  a : α
  b : β
  c : γ
  d : δ
  e : ε
  f : ζ
/-- constructors whose numbers aren't 0 -/
inductive Late (α β : Type) where
  | no (a : α) | nor (a : α) (b : β) | this (a : α) (b : β)

@[noinline] unsafe def one {α : Type} (a : α) : Cell1 α := unsafeCast (Cell3.mk a "behind it" "and more")
@[noinline] unsafe def two {α β : Type} (a : α) (b : β) : Cell2 α β := unsafeCast (Cell3.mk a b "behind it")
@[noinline] unsafe def late {α β : Type} (a : α) (b : β) : Cell2 α β := unsafeCast (Late.this a b)
@[noinline] unsafe def three {α β γ : Type} (a : α) (b : β) (c : γ) : Cell3 α β γ := unsafeCast (Cell4.mk a b c "behind it")
@[noinline] unsafe def five {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ) (e : ε) : Cell5 α β γ δ ε := unsafeCast (Cell6.mk a b c d e "behind it")

-- The values: each `match` empties the cell, and its result is written there.
@[noinline] def some' (o : Cell1 α) : Option α := match o with | .nothing => none | .mk a => some a
@[noinline] def ok' (o : Cell1 α) : Except String α := match o with | .nothing => .error "" | .mk a => .ok a
@[noinline] def error' (o : Cell1 String) : Except String α := match o with | .nothing => .error "" | .mk a => .error a
@[noinline] def pair (o : Cell2 α β) : α × β := match o with | ⟨a, b⟩ => (a, b)
@[noinline] def cons' (o : Cell2 α (List α)) : List α := match o with | ⟨a, b⟩ => a :: b
@[noinline] def slice (o : Cell3 String Nat Nat) : Substring.Raw := match o with | ⟨s, a, b⟩ => ⟨s, ⟨a⟩, ⟨b⟩⟩
@[noinline] def range (o : Cell3 Nat Nat Nat) : Nat × Nat × Nat := match o with | ⟨a, b, c⟩ => (a, b, c)
@[noinline] def text (o : Cell1 String) : Format := match o with | .nothing => .nil | .mk a => .text a
@[noinline] def nest (o : Cell2 Int Format) : Format := match o with | ⟨a, b⟩ => .nest a b
@[noinline] def append (o : Cell2 Format Format) : Format := match o with | ⟨a, b⟩ => .append a b
@[noinline] def str (o : Cell1 String) : Json := match o with | .nothing => .null | .mk a => .str a
@[noinline] def arr (o : Cell1 (Array Json)) : Json := match o with | .nothing => .null | .mk a => .arr a
@[noinline] def num (o : Cell1 JsonNumber) : Json := match o with | .nothing => .null | .mk a => .num a
@[noinline] def number (o : Cell2 Int Nat) : JsonNumber := match o with | ⟨a, b⟩ => ⟨a, b⟩
@[noinline] def lit (o : Cell1 Nat) : Literal := match o with | .nothing => .strVal "" | .mk a => .natVal a
@[noinline] def node (o : Cell3 SourceInfo Name (Array Syntax)) : Syntax := match o with | ⟨i, k, args⟩ => .node i k args
@[noinline] def atom (o : Cell2 SourceInfo String) : Syntax := match o with | ⟨i, a⟩ => .atom i a
@[noinline] def raw (o : Cell2 Nat (Array (DHashMap.Internal.AssocList String fun _ => Nat))) : DHashMap.Raw String fun _ => Nat := match o with | ⟨a, b⟩ => ⟨a, b⟩
@[noinline] def bucket (o : Cell3 String Nat (DHashMap.Internal.AssocList String fun _ => Nat)) : DHashMap.Internal.AssocList String fun _ => Nat :=
  match o with | ⟨a, b, c⟩ => .cons a b c
@[noinline] def inner (o : Cell5 Nat Nat String (DTreeMap.Internal.Impl Nat fun _ => String) (DTreeMap.Internal.Impl Nat fun _ => String)) : DTreeMap.Internal.Impl Nat fun _ => String :=
  match o with | ⟨a, b, c, d, e⟩ => .inner a b c d e
@[noinline] def entry (o : Cell2 Nat Nat) : PersistentHashMap.Entry Nat Nat (PersistentHashMap.Node Nat Nat) := match o with | ⟨a, b⟩ => .entry a b
@[noinline] def ref (o : Cell1 (PersistentHashMap.Node Nat Nat)) : PersistentHashMap.Entry Nat Nat (PersistentHashMap.Node Nat Nat) := match o with | .nothing => .null | .mk a => .ref a
@[noinline] def entries (o : Cell1 (Array (PersistentHashMap.Entry Nat Nat (PersistentHashMap.Node Nat Nat)))) : PersistentHashMap.Node Nat Nat := match o with | .nothing => .entries #[] | .mk a => .entries a
@[noinline] def collision (o : Cell2 (Array Nat) (Array Nat)) : PersistentHashMap.Node Nat Nat := match o with
  | ⟨a, b⟩ => if h : a.size = b.size then .collision a b h else .entries #[]
@[noinline] def leaf (o : Cell1 (Array Nat)) : PersistentArrayNode Nat := match o with | .nothing => .leaf #[] | .mk a => .leaf a
@[noinline] def branch (o : Cell1 (Array (PersistentArrayNode Nat))) : PersistentArrayNode Nat := match o with | .nothing => .leaf #[] | .mk a => .node a

class Shown (α : Type) where
  shown : α → String
instance [Repr α] : Shown α := ⟨fun a => (repr a).pretty 1000⟩
instance [ToString α] : Shown α := ⟨toString⟩
-- Lean's functions are called as they are, not a copy of theirs for the types here.
@[noinline, nospecialize] def shown [Shown α] (what : String) (a : α) : IO Unit := IO.println s!"{what}: {Shown.shown a}"
@[noinline, nospecialize] def repr' [Repr α] (what : String) (a : α) : IO Unit := IO.println s!"{what}: {(repr a).pretty 200}"
@[noinline, nospecialize] def hash' [Hashable α] [BEq α] (what : String) (a b : α) : IO Unit := IO.println s!"{what}: {hash a == hash b} {a == b} {b == a}"
@[noinline, nospecialize] def compare' [Ord α] (what : String) (a b : α) : IO Unit := IO.println s!"{what}: {repr (compare a b)} {repr (compare b a)} {repr (compare a a)}"
@[noinline, nospecialize] def json [ToJson α] (what : String) (a : α) : IO Unit := IO.println s!"{what}: {(toJson a).compress}"

unsafe def ofPairs : IO Unit := do
  for (what, p) in [("ordinary", (3, "x")), ("longer", pair (two 3 "x")), ("another number", pair (late 3 "x"))] do
    shown what p; repr' what p; hash' what p (3, "x"); json what p
    shown what (p.map (· + 1) (·.length)); shown what p.swap; shown what (Function.uncurry (fun (a : Nat) (b : String) => a + b.length) p)
    shown what [p, p].unzip; shown what #[p].unzip; shown what (([p, (4, "y")] : List (Nat × String)).lookup 3); shown what (HashMap.ofList [p]).toList; shown what (TreeMap.ofList [p]).toList
    shown what ({ p with fst := 9 } : Nat × String)
  for (what, p) in [("ordinary", (3, 4)), ("longer", pair (two 3 4)), ("another number", pair (late 3 4))] do
    shown what (decide (p = (3, 4))); shown what (@compare _ lexOrd p (3, 5)); shown what (p ∈ [(3, 4)] : Bool)
unsafe def ofOptions : IO Unit := do
  for (what, o) in [("ordinary", some "x"), ("longer", some' (one "x"))] do
    shown what o; repr' what o; hash' what o (some "x"); json what o; shown what (o.map (·.length)); shown what (o.getD "y"); shown what o.isSome; shown what o.get!
    shown what (o.bind fun a => some a.length); shown what ([o, none].filterMap id); shown what (o.toList); shown what (o <|> none); shown what (o.filter (·.length > 0))
  for (what, o) in [("ordinary", (.ok 5 : Except String Nat)), ("longer", ok' (one 5)), ("ordinary", .error "no"), ("longer", error' (one "no"))] do
    shown what o; repr' what o; shown what o.toOption; shown what o.toBool; shown what (o.map (· + 1)); shown what (o.mapError (·.length)); shown what (o.tryCatch fun e => .ok e.length)
    shown what (← (IO.ofExcept o).toBaseIO)
unsafe def ofLists : IO Unit := do
  let long := cons' (two 3 (cons' (two 1 (cons' (two 2 [])))))
  for (what, l) in [("ordinary", [3, 1, 2]), ("longer", long)] do
    shown what l; repr' what l; hash' what l [3, 1, 2]; compare' what l [3, 1]; json what l; shown what l.length; shown what l.reverse; shown what (l.map (· * 2)); shown what (l.filter (· != 1))
    shown what (l ++ l); shown what l.toArray; shown what (l.foldl (· * 10 + ·) 0); shown what (l.foldr (· + ·) 0); shown what (l.mergeSort (· ≤ ·)); shown what l.getLast?; shown what (l.zip l); shown what l[1]!
    shown what (l.take 2); shown what (l.drop 1); shown what (l.contains 2); shown what (l.erase 3); shown what (l.eraseDups); shown what l.max?; shown what (l.flatMap fun a => [a, a]); shown what (l.partition (· > 1))
    shown what (l.find? (· < 3)); shown what (l.span (· > 2)); shown what (l.insertIdx 1 7); shown what (l.replace 1 8); shown what (l.intersperse 0); shown what (← l.mapM fun a => return a + 1); shown what l.sum
unsafe def ofTexts : IO Unit := do
  for (what, s) in [("ordinary", (⟨"abc def", ⟨1⟩, ⟨6⟩⟩ : Substring.Raw)), ("longer", slice (three "abc def" 1 6))] do
    shown what s; repr' what s; shown what s.toString; shown what (s.drop 1); shown what (s.takeWhile (· != ' ')); shown what (s.splitOn " "); shown what s.bsize; shown what (s == "bc de".toRawSubstring); shown what s.toNat?
    shown what (s.trim); shown what (s.contains 'd'); shown what (s.get ⟨0⟩); shown what (s.foldl (fun n _ => n + 1) 0); shown what (s.any (· == ' ')); shown what s.toName; shown what (s.extract ⟨1⟩ ⟨3⟩)
  for (what, f) in [("ordinary", Format.nest 2 (.append (.text "a") (.append .line (.text "b")))),
      ("longer", nest (two 2 (append (two (text (one "a")) (append (two .line (text (one "b")))))))) ] do
    shown what f.pretty; shown what (Format.group f).pretty; shown what (f.pretty 1 3 4); shown what (f ++ f); shown what f.isNil; shown what (f.bracket "(" ")")
  for (what, j) in [("ordinary", Json.arr #[.str "a\n", .num ⟨-15, 1⟩, .arr #[]]), ("longer", arr (one #[str (one "a\n"), num (one (number (two (-15) 1))), arr (one #[])]))] do
    shown what j.compress; shown what j.pretty; shown what (j == .arr #[.str "a\n", .num ⟨-15, 1⟩, .arr #[]]); shown what (hash j == hash (Json.arr #[.str "a\n", .num ⟨-15, 1⟩, .arr #[]])); shown what (j.getArr?.map (·.size))
    shown what (j.getArrVal? 0 >>= Json.getStr?); shown what ((j.getArrVal? 1 >>= Json.getNum?).map toString); shown what (fromJson? j : Except String (List Json)).isOk
unsafe def ofMaps : IO Unit := do
  let buckets (f : Array (DHashMap.Internal.AssocList String fun _ => Nat)) := f
  let plain : DHashMap.Raw String fun _ => Nat := ⟨2, buckets #[.cons "a" 1 (.cons "b" 2 .nil)]⟩
  for (what, m) in [("ordinary", plain), ("longer", raw (two 2 #[bucket (three "a" 1 (bucket (three "b" 2 .nil)))]))] do
    let l (m : DHashMap.Raw String fun _ => Nat) := m.fold (fun l k v => (k, v) :: l) []
    shown what (l m); shown what m.size; shown what (m.contains "b"); shown what (DHashMap.Raw.Const.get? m "a"); shown what (l (m.insert "c" 3)); shown what (l (m.insert "b" 3)); shown what (l (m.erase "a")); shown what (l (m.insertIfNew "a" 3))
    shown what (l (m.filter fun _ v => v > 1)); shown what (m.map fun _ v => v + 1).keys; shown what m.isEmpty; shown what m.toArray.size; shown what (m.getKey? "a")
  let tree : DTreeMap.Internal.Impl Nat fun _ => String := .inner 3 2 "b" (.inner 1 1 "a" .leaf .leaf) (.inner 1 3 "c" .leaf .leaf)
  let long := inner (five 3 2 "b" (inner (five 1 1 "a" .leaf .leaf)) (inner (five 1 3 "c" .leaf .leaf)))
  for (what, t) in [("ordinary", tree), ("longer", long)] do
    let m : TreeMap.Raw Nat String := ⟨⟨t⟩⟩
    shown what m.toList; shown what m.size; shown what m[2]?; shown what (m.insert 4 "d").toList; shown what (m.insert 2 "x").toList; shown what (m.erase 2).toList; shown what (m.contains 3); shown what m.minKey?; shown what m.maxKey?
    shown what (m.getEntryGT? 1).isSome; shown what (m.foldl (fun n k v => n + k + v.length) 0); shown what (m.filter fun k _ => k > 1).toList; shown what m.keys; shown what m.values
  let none' : PersistentHashMap.Entry Nat Nat (PersistentHashMap.Node Nat Nat) := .null
  let slots (f : Nat → PersistentHashMap.Entry Nat Nat (PersistentHashMap.Node Nat Nat)) := (Array.range 32).map f
  let plain := PersistentHashMap.Node.entries (slots fun i => if i < 30 then .entry i (i + 1) else if i = 30 then .ref (.entries (slots fun i => if i = 0 then .entry 30 31 else none')) else .ref (.collision #[31, 63] #[1, 2] rfl))
  let long := entries (one (slots fun i => if i < 30 then entry (two i (i + 1)) else if i = 30 then ref (one (entries (one (slots fun i => if i = 0 then entry (two 30 31) else none')))) else ref (one (collision (two #[31, 63] #[1, 2])))))
  for (what, n) in [("ordinary", plain), ("longer", long)] do
    let m : PersistentHashMap Nat Nat := ⟨n⟩
    shown what m.toList; shown what (m.find? 5); shown what (m.contains 30); shown what (m.insert 5 9).toList.length; shown what ((m.insert 5 9).find? 5); shown what (m.erase 5).toList.length; shown what (m.foldl (fun n k v => n + k * v) 0)
    shown what (m.map (· + 1)).toList; shown what (m.findEntry? 7); shown what (m.stats.toString); shown what (m.toArray.size); shown what ((m.erase 31).contains 31); shown what (Id.run <| do let mut n := 0; for (k, v) in m do { n := n + k + v }; return n)
  let plain := PersistentArrayNode.node (.replicate 2 (.leaf (.range 32)))
  let long := branch (one #[leaf (one (.range 32)), leaf (one (.range 32))])
  for (what, n) in [("ordinary", plain), ("longer", long)] do
    let a : PersistentArray Nat := { root := n, tail := #[7, 8], size := 66, tailOff := 64, shift := 5 }
    shown what a.toList; shown what a[40]!; shown what (a.set 40 99)[40]!; shown what (a.push 5).size; shown what (a.modify 3 (· + 100))[3]!; shown what (a.foldl (· + ·) 0); shown what (a.map (· + 1)).toList.length; shown what (a.pop.size)
    shown what (a.anyM (m := Id) (· == 31)); shown what (a ++ a).size; shown what (a.filter (· > 30)).toList; shown what (Id.run <| do let mut n := 0; for x in a do { n := n + x }; return n)
unsafe def ofSyntax : IO Unit := do
  let plain := Syntax.node .none `k #[.atom .none "a", .node .none `null #[.atom .none "b"]]
  let long := node (three .none `k #[atom (two .none "a"), node (three .none `null #[atom (two .none "b")])])
  for (what, s) in [("ordinary", plain), ("longer", long)] do
    shown what s; repr' what s; shown what s.getKind; shown what s.getNumArgs; shown what s[0].getAtomVal; shown what (s.setArg 0 .missing); shown what (s == plain); shown what (s.getArgs.size); shown what s.getHeadInfo.getPos?.isSome; shown what (s.isOfKind `k)
    shown what (s.replaceM (m := Id) fun s => if s.isAtom then some (.atom .none "c") else none); shown what (s.formatStx none).pretty; shown what (s.structEq plain); shown what (s.hasMissing); shown what s.reprint
  for (what, l) in [("ordinary", Literal.natVal 5), ("longer", lit (one 5))] do
    hash' what l (.natVal 5); shown what (Literal.lt l (.natVal 6)); shown what (Expr.lit l == .lit (.natVal 5)); shown what (Expr.lit l).dbgToString; shown what (Expr.lit l).rawNatLit?; shown what l.type.constName!
unsafe def main : IO Unit := do ofPairs; ofOptions; ofLists; ofTexts; ofMaps; ofSyntax
