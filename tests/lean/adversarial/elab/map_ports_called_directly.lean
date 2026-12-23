/-
slean's ports of `Std`'s maps, called as they are and not as the copies a program gets for its own
instances: any buckets and sizes, any trees, and equalities, hashes and orders that are none (spec 002
FR36). JSON objects are such trees too.
-/
import Lean
open Lean Std

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)
abbrev G := StateM UInt64
def rnd (n : Nat) : G Nat := modifyGet fun s => let s := next s; ((s >>> 11).toNat % n, s)
def pick [Inhabited α] (xs : Array α) : G α := return xs[← rnd xs.size]!
def edgy : Array Nat := #[0, 1, 2, 3, 5, 31, 32, 33, 64, 1024, 2 ^ 31, 2 ^ 32, 2 ^ 61, 2 ^ 61 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 65, 2 ^ 128]
def small (n : Nat) : G Nat := do if (← rnd 4) == 0 then pick edgy else rnd n
def many (n : Nat) (g : G α) : G (Array α) := do
  let mut r := #[]
  for _ in [0:← rnd (n + 1)] do r := r.push (← g)
  return r


abbrev AL := DHashMap.Internal.AssocList Nat (fun _ => Nat)
abbrev HR := DHashMap.Raw Nat (fun _ => Nat)
abbrev T := DTreeMap.Internal.Impl Nat (fun _ => Nat)

/-- Equalities, hashes and orders, most of them lies. -/
def beqs : Array (BEq Nat) := #[⟨(· == ·)⟩, ⟨(· == ·)⟩, ⟨fun a b => (a * 3 + b) % 4 == 0⟩, ⟨fun a b => a < b⟩, ⟨fun _ _ => false⟩,
  ⟨fun _ _ => true⟩, ⟨fun a b => a % 3 == b % 3⟩, ⟨fun a b => a != b⟩]
def hashes : Array (Hashable Nat) := #[⟨hash⟩, ⟨fun a => (a % 5).toUInt64⟩, ⟨fun _ => 0⟩, ⟨fun a => a.toUInt64 * 0x100000001⟩, ⟨fun a => (a % 2).toUInt64 - 1⟩]
def ords : Array (Ord Nat) := #[⟨compare⟩, ⟨compare⟩, ⟨fun a b => match (a * 7 + b * 5 + a * b) % 3 with | 0 => .lt | 1 => .eq | _ => .gt⟩,
  ⟨fun _ _ => .lt⟩, ⟨fun _ _ => .gt⟩, ⟨fun a b => compare b a⟩, ⟨fun a b => compare (a % 4) (b % 4)⟩]
def alist (n : Nat) : G AL := do return (← many n (do return (← rnd 9, ← rnd 100))).foldl (fun l (k, v) => .cons k v l) .nil
def hmap : G HR := do
  let n ← pick #[1, 2, 3, 4, 5, 8, 16, 16]
  let mut bs := #[]
  for _ in [0:n] do bs := bs.push (← alist 2)
  let size ← if (← rnd 2) == 0 then pure (bs.foldl (fun n b => n + b.length) 0) else small 20
  return ⟨size, bs⟩
partial def showL : AL → String
  | .nil => "" | .cons k v l => s!" {k}={v}" ++ showL l
def showM (m : HR) : String := s!"\{{m.size}:{String.join (m.buckets.map fun b => "[" ++ showL b ++ "]").toList}}"
partial def tnode (d : Nat) : G T := do
  if d == 0 || (← rnd 4) == 0 then return .leaf
  return .inner (← small 12) (← rnd 12) (← rnd 100) (← tnode (d - 1)) (← tnode (d - 1))
partial def showT : T → String
  | .leaf => "."
  | .inner s k v l r => s!"({showT l} {k}:{s}={v} {showT r})"

/-- The map ports called as they are, not as the copies a program gets for its own instances: any
buckets and sizes, any trees, and equalities, hashes and orders that are none. -/
unsafe def fn0 (α : Type) [Inhabited α] (n : Name) : CoreM α := do ofExcept ((← getEnv).evalConst α (← getOptions) n)
abbrev H1 (α : Type) := Unit → Unit → BEq Nat → Hashable Nat → α
instance : Inhabited (BEq Nat) := ⟨⟨(· == ·)⟩⟩
instance : Inhabited (Hashable Nat) := ⟨⟨hash⟩⟩
instance : Inhabited (Ord Nat) := ⟨⟨compare⟩⟩

unsafe def maps (n : Nat) (seed : UInt64) : CoreM Unit := do
  let ins ← fn0 (H1 (HR → Nat → Nat → HR)) `Std.DHashMap.Internal.Raw₀.insert
  let insNew ← fn0 (H1 (HR → Nat → Nat → HR)) `Std.DHashMap.Internal.Raw₀.insertIfNew
  let has ← fn0 (H1 (HR → Nat → Bool)) `Std.DHashMap.Internal.Raw₀.contains
  let get ← fn0 (H1 (HR → Nat → Option Nat)) `Std.DHashMap.Internal.Raw₀.Const.get?
  let fil ← fn0 (Unit → Unit → (Nat → Nat → Bool) → HR → HR) `Std.DHashMap.Internal.Raw₀.filter
  let go ← fn0 (Unit → Unit → Hashable Nat → Nat → Array AL → Array AL → Array AL) ((Name.num `_private.Std.Data.DHashMap.Internal.Defs 0) ++ `Std.DHashMap.Internal.Raw₀.expand.go)
  let lget ← fn0 (Unit → Unit → BEq Nat → Nat → AL → Option Nat) `Std.DHashMap.Internal.AssocList.get?
  let lgetD ← fn0 (Unit → Unit → BEq Nat → Nat → Nat → AL → Nat) `Std.DHashMap.Internal.AssocList.getD
  let lhas ← fn0 (Unit → Unit → BEq Nat → Nat → AL → Bool) `Std.DHashMap.Internal.AssocList.contains
  let len ← fn0 (Unit → Unit → AL → Nat) `Std.DHashMap.Internal.AssocList.length
  let mcap ← fn0 (H1 (Nat → HR)) `Std.HashMap.emptyWithCapacity
  let mins ← fn0 (H1 (HR → Nat → Nat → HR)) `Std.HashMap.insert
  let mget ← fn0 (H1 (HR → Nat → Option Nat)) `Std.HashMap.get?
  let msize ← fn0 (H1 (HR → Nat)) `Std.HashMap.size
  let mempty ← fn0 (H1 (HR → Bool)) `Std.HashMap.isEmpty
  let mlist ← fn0 (H1 (HR → List (Nat × Nat))) `Std.HashMap.toList
  let mkeys ← fn0 (H1 (HR → List Nat)) `Std.HashMap.keys
  let marr ← fn0 (H1 (HR → Array (Nat × Nat))) `Std.HashMap.toArray
  let mfil ← fn0 (H1 ((Nat → Nat → Bool) → HR → HR)) `Std.HashMap.filter
  let mof ← fn0 (H1 (List (Nat × Nat) → HR)) `Std.HashMap.ofList
  let group ← fn0 (H1 ((Nat → Nat) → Array Nat → DHashMap.Raw Nat (fun _ => Array Nat))) `Array.groupByKey
  let sins ← fn0 (Unit → BEq Nat → Hashable Nat → HR → Nat → HR) `Std.HashSet.insert
  let shas ← fn0 (Unit → BEq Nat → Hashable Nat → HR → Nat → Bool) `Std.HashSet.contains
  let sget ← fn0 (Unit → BEq Nat → Hashable Nat → HR → Nat → Option Nat) `Std.HashSet.get?
  let slist ← fn0 (Unit → BEq Nat → Hashable Nat → HR → List Nat) `Std.HashSet.toList
  let sarr ← fn0 (Unit → BEq Nat → Hashable Nat → HR → Array Nat) `Std.HashSet.toArray
  let sfold ← fn0 (Unit → BEq Nat → Hashable Nat → Unit → (List Nat → Nat → List Nat) → List Nat → HR → List Nat) `Std.HashSet.fold
  let sfil ← fn0 (Unit → BEq Nat → Hashable Nat → (Nat → Bool) → HR → HR) `Std.HashSet.filter
  let sof ← fn0 (Unit → BEq Nat → Hashable Nat → Array Nat → HR) `Std.HashSet.ofArray
  let tins ← fn0 (Unit → Unit → Ord Nat → Nat → Nat → T → Unit → T) `Std.DTreeMap.Internal.Impl.insert
  let tfil ← fn0 (Unit → Unit → Ord Nat → (Nat → Nat → Bool) → T → Unit → T) `Std.DTreeMap.Internal.Impl.filter
  let thas ← fn0 (Unit → Unit → Ord Nat → Nat → T → Bool) `Std.DTreeMap.Internal.Impl.contains
  let tget ← fn0 (Unit → Unit → Ord Nat → T → Nat → Option Nat) `Std.DTreeMap.Internal.Impl.Const.get?
  let tempty ← fn0 (Unit → Unit → (Nat → Nat → Ordering) → T → Bool) `Std.TreeMap.isEmpty
  let tlist ← fn0 (Unit → Unit → (Nat → Nat → Ordering) → T → List (Nat × Nat)) `Std.TreeMap.toList
  let zempty ← fn0 (Unit → (Nat → Nat → Ordering) → T → Bool) `Std.TreeSet.isEmpty
  let zlist ← fn0 (Unit → (Nat → Nat → Ordering) → T → List Nat) `Std.TreeSet.toList
  let u := ()
  let odd : Nat → Nat → Bool := fun k v => (k + v) % 2 == 1
  let mut s := seed
  for i in [0:n] do
    let g : G (List String) := do
      let b ← pick beqs; let h ← pick hashes; let o ← pick ords
      let m ← hmap; let l ← alist 5; let t ← tnode 4
      let k ← rnd 9; let v ← rnd 100
      let xs ← many 14 (rnd 9)
      -- `toArray` reserves as much as the size says
      let m' := if m.size < 1000 then m else { m with size := 7 }
      let ps := (xs.map fun x => (x, x * 7)).toList
      -- a tree in the order's order, balanced: what `insert` and `filter` may be given
      let w := xs.foldl (fun t x => tins u u o x (x * 7) t u) .leaf
      let built := mof u u b h ps
      return [s!"is {showM m} {showL l} {showT t} {xs} at {k}",
        s!"insert {showM (ins u u b h m k v)} {showM (insNew u u b h m k v)} {showM (mins u u b h m k v)}",
        s!"find {has u u b h m k} {get u u b h m k} {mget u u b h m k}",
        s!"filter {showM (fil u u odd m)} {showM (mfil u u b h odd m)}",
        s!"expand {String.join ((go u u h (k / 3) m.buckets (Array.replicate (m.buckets.size * 2) .nil)).map showL).toList}",
        s!"list {lget u u b k l} {lgetD u u b k 5 l} {lhas u u b k l} {len u u l}",
        s!"whole {msize u u b h m} {mempty u u b h m} {mlist u u b h m} {mkeys u u b h m} {marr u u b h m'}",
        s!"built {showM built} {showM (mcap u u b h k)}",
        s!"group {let g := group u u b h (· % 4) xs; (g.size, g.buckets.map fun b => b.toList.map fun e => (e.1, e.2))}",
        s!"set {showM (sins u b h m k)} {shas u b h m k} {sget u b h m k} {slist u b h m} {sarr u b h m'} {sfold u b h u (fun l x => x :: l) [] m} {showM (sfil u b h (· % 2 == 0) m)} {showM (sof u b h xs)}",
        s!"tree {showT w} {showT (tins u u o k v w u)}",
        s!"tree filter {showT (tfil u u o odd w u)}",
        s!"tree find {thas u u o k t} {tget u u o t k} {tempty u u compare t} {tlist u u compare t} {zempty u compare t} {zlist u compare t}"]
    let (ls, s') := g.run s
    s := s'
    for l in ls do IO.println s!"{i} {l}"
#eval maps 60 88172645463325252

-- A JSON object is a `Std.TreeMap.Raw`: one made by hand keeps the sizes Lean keeps.
abbrev JT := DTreeMap.Internal.Impl String (fun _ => Json)
def jnode (s : Nat) (k : String) (l r : JT := .leaf) : JT := .inner s k s l r
partial def showJ : JT → String
  | .leaf => "."
  | .inner s k v l r => s!"({showJ l} {k}:{s}={v.compress} {showJ r})"
def tree : Json → String
  | .obj m => showJ m.inner.inner
  | j => j.compress
def objects : List Json := [
  .obj ⟨⟨jnode 9 "b" (jnode 3 "a")⟩⟩,
  .obj ⟨⟨jnode 9 "b" .leaf (jnode 3 "c")⟩⟩,
  .obj ⟨⟨jnode (2 ^ 64) "d" (jnode 3 "b") (jnode 2 "f")⟩⟩,
  .obj ⟨⟨jnode 2 "d" (jnode (2 ^ 64) "b" (jnode 2 "a") (jnode 3 "c")) (jnode 1 "f")⟩⟩]
#eval show IO Unit from do
  for j in objects do
    for k in ["a", "b", "c", "e", "g"] do
      IO.println s!"{tree j} {k}: {tree (j.setObjVal! k 5)} {(j.getObjVal? k).toOption.map (·.compress)}"
    for j' in objects do
      IO.println s!"  {tree (j.mergeObj j')} {j == j'} {hash j == hash j'} {(toJson j).pretty}"
