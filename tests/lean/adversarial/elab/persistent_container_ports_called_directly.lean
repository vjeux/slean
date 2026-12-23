/-
slean's ports of Lean's persistent maps and arrays and red-black trees, called as they are and not as
the copies a program gets for its own instances (spec 002 FR36): nodes of any length with keys
anywhere, colours and sizes that contradict each other, and equalities, hashes and orders that are none.
(A lookup in a node without the slot is left out: Lean's panic prints a backtrace.)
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


/-- Equalities, hashes and orders, most of them lies. -/
def beqs : Array (BEq Nat) := #[⟨(· == ·)⟩, ⟨(· == ·)⟩, ⟨fun a b => (a * 3 + b) % 4 == 0⟩, ⟨fun a b => a < b⟩, ⟨fun _ _ => false⟩,
  ⟨fun _ _ => true⟩, ⟨fun a b => a % 3 == b % 3⟩, ⟨fun a b => a != b⟩]
def hashes : Array (Hashable Nat) := #[⟨hash⟩, ⟨fun a => (a % 5).toUInt64⟩, ⟨fun _ => 0⟩, ⟨fun a => a.toUInt64 * 0x100000001⟩, ⟨fun a => (a % 2).toUInt64 - 1⟩]
def ords : Array (Ord Nat) := #[⟨compare⟩, ⟨compare⟩, ⟨fun a b => match (a * 7 + b * 5 + a * b) % 3 with | 0 => .lt | 1 => .eq | _ => .gt⟩,
  ⟨fun _ _ => .lt⟩, ⟨fun _ _ => .gt⟩, ⟨fun a b => compare b a⟩, ⟨fun a b => compare (a % 4) (b % 4)⟩]
abbrev PN := PersistentArrayNode Nat
partial def pnode (d : Nat) : G PN := do
  if d == 0 || (← rnd 3) == 0 then return .leaf (← many 4 (rnd 100)) else return .node (← many 3 (pnode (d - 1)))
partial def showPN : PN → String
  | .leaf vs => s!"{vs}"
  | .node cs => "<" ++ " ".intercalate (cs.map showPN).toList ++ ">"
def showP (t : PersistentArray Nat) : String := s!"\{{showPN t.root} {t.tail} size {t.size} shift {t.shift} tailOff {t.tailOff}}"
def parray (shift : USize) (d := 3) : G (PersistentArray Nat) := do
  let tail ← if (← rnd 4) == 0 then pure (Array.range 31) else many 4 (rnd 100)
  return { root := ← pnode d, tail, size := ← small 40, shift, tailOff := ← small 40 }
abbrev HN := PersistentHashMap.Node Nat Nat
partial def hnode (d : Nat) (short := false) : G HN := do
  if d == 0 || (← rnd 4) == 0 then
    let ks ← many 5 (rnd 6)
    return .collision ks (ks.map (· * 10)) (by simp)
  else
    let n ← pick (if short then #[0, 1, 5, 31, 32, 33] else #[32, 32, 32, 33, 40])
    let mut es := #[]
    for _ in [0:n] do
      let r ← rnd 8
      if r == 0 then es := es.push (.entry (← rnd 6) (← rnd 100))
      else if r == 1 then es := es.push (.ref (← hnode (d - 1) short))
      else es := es.push .null
    return .entries es
partial def showH : HN → String
  | .collision ks vs _ => s!"[{ks} {vs}]"
  | .entries es => "(" ++ toString es.size ++ String.join (es.mapIdx fun i e => match e with
      | .null => "" | .entry k v => s!" {i}:{k}={v}" | .ref n => s!" {i}:{showH n}").toList ++ ")"
abbrev RB := RBNode Nat (fun _ => Nat)
instance : Inhabited RB := ⟨.leaf⟩
partial def rbnode (d : Nat) : G RB := do
  if d == 0 || (← rnd 4) == 0 then return .leaf
  return .node (if (← rnd 2) == 0 then .red else .black) (← rbnode (d - 1)) (← rnd 12) (← rnd 100) (← rbnode (d - 1))
partial def showR : RB → String
  | .leaf => "."
  | .node c l k v r => s!"({showR l} {match c with | .red => "r" | .black => "b"}{k}={v} {showR r})"
instance : Inhabited (BEq Nat) := ⟨⟨(· == ·)⟩⟩
instance : Inhabited (Hashable Nat) := ⟨⟨hash⟩⟩
instance : Inhabited (Ord Nat) := ⟨⟨compare⟩⟩
instance {α β} [Inhabited β] : Inhabited (α → β) := ⟨fun _ => default⟩
unsafe def fn0 (α : Type) [Inhabited α] (n : Name) : CoreM α := do ofExcept ((← getEnv).evalConst α (← getOptions) n)
abbrev H1 (α : Type) := Unit → Unit → BEq Nat → Hashable Nat → α
abbrev B1 (α : Type) := Unit → Unit → BEq Nat → α
abbrev C := Nat → Nat → Ordering

unsafe def pmaps (n : Nat) (seed : UInt64) : CoreM Unit := do
  let ins ← fn0 (H1 (HN → USize → USize → Nat → Nat → HN)) `Lean.PersistentHashMap.insertAux
  let insert ← fn0 (H1 (HN → Nat → Nat → HN)) `Lean.PersistentHashMap.insert
  let find ← fn0 (H1 (HN → Nat → Option Nat)) `Lean.PersistentHashMap.find?
  let findE ← fn0 (H1 (HN → Nat → Option (Nat × Nat))) `Lean.PersistentHashMap.findEntry?
  let has ← fn0 (H1 (HN → Nat → Bool)) `Lean.PersistentHashMap.contains
  let erase ← fn0 (H1 (HN → Nat → HN)) `Lean.PersistentHashMap.erase
  let hasAux ← fn0 (B1 (HN → USize → Nat → Bool)) `Lean.PersistentHashMap.containsAux
  let findAux ← fn0 (B1 (HN → USize → Nat → Option Nat)) `Lean.PersistentHashMap.findAux
  let eraseAux ← fn0 (B1 (HN → USize → Nat → HN)) `Lean.PersistentHashMap.eraseAux
  let keyD ← fn0 (B1 (HN → USize → Nat → Nat → Nat)) `Lean.PersistentHashMap.findKeyDAux
  let alter ← fn0 (H1 ((Option Nat → Option Nat) → HN → USize → USize → Nat → HN)) `Lean.PersistentHashMap.alterAux
  let rins ← fn0 (Unit → Unit → C → RB → Nat → Nat → RB) `Lean.RBNode.insert
  let rins1 ← fn0 (Unit → Unit → C → RB → Nat → Nat → RB) `Lean.RBNode.ins
  let rera ← fn0 (Unit → Unit → C → Nat → RB → RB) `Lean.RBNode.erase
  let rdel ← fn0 (Unit → Unit → C → Nat → RB → RB) `Lean.RBNode.del
  let rfind ← fn0 (Unit → C → Unit → RB → Nat → Option Nat) `Lean.RBNode.find
  let rcore ← fn0 (Unit → Unit → C → RB → Nat → Option (Nat × Nat)) `Lean.RBNode.findCore
  let rlow ← fn0 (Unit → Unit → C → RB → Nat → Option (Nat × Nat) → Option (Nat × Nat)) `Lean.RBNode.lowerBound
  let pget ← fn0 (Unit → Nat → PersistentArray Nat → Nat → Nat) `Lean.PersistentArray.get!
  let ppush ← fn0 (Unit → PersistentArray Nat → Nat → PersistentArray Nat) `Lean.PersistentArray.push
  let ppop ← fn0 (Unit → PersistentArray Nat → PersistentArray Nat) `Lean.PersistentArray.pop
  let sort ← fn0 (Unit → Array Nat → (Nat → Nat → Bool) → Nat → Nat → Array Nat) `Array.qsort
  let eqv ← fn0 (Unit → Array Nat → Array Nat → (Nat → Nat → Bool) → Bool) `Array.isEqv
  let mut s := seed
  for i in [0:n] do
    let g : G (List String) := do
      let b ← pick beqs; let h ← pick hashes; let o ← pick ords
      let m ← hnode 3; let m' ← hnode 3 true; let k ← rnd 6; let v ← rnd 100
      let d ← pick #[1, 1, 2, 6, 7, 8]
      let hk := (h.hash k).toUSize
      let t ← rbnode 4; let k' ← rnd 12
      let c : C := o.compare
      let xs ← many 12 (rnd 20); let ys ← many 3 (rnd 3); let zs ← many 3 (rnd 3)
      let u ← parray (USize.ofNat (5 * (← rnd 3))) 2
      let u := { u with tailOff := min u.tailOff 3 }
      let u : PersistentArray Nat := if u.root matches .leaf _ then u else { u with shift := 5, tailOff := 0 }
      return [s!"is {showH m} {showR t} {xs} at {k} {k'} {d}",
        s!"insert {showH (ins () () b h m hk d.toUSize k v)} {showH (insert () () b h m k v)}",
        s!"short {showH m'}: {showH (ins () () b h m' hk d.toUSize k v)} {showH (alter () () b h (fun v => some (v.getD 0 + 1)) m' hk 1 k)}",
        s!"find {find () () b h m k} {findE () () b h m k} {has () () b h m k} {hasAux () () b m hk k} {findAux () () b m hk k} {keyD () () b m hk k 77}",
        s!"erase {showH (erase () () b h m k)} {showH (eraseAux () () b m hk k)}",
        s!"alter {showH (alter () () b h (fun _ => none) m hk 1 k)} {showH (alter () () b h (fun v => some (v.getD 0 + 1)) m hk 1 k)}",
        s!"rb {showR (rins () () c t k' v)} {showR (rins1 () () c t k' v)}",
        s!"rb erase {showR (rera () () c k' t)} {showR (rdel () () c k' t)}",
        s!"rb find {rfind () c () t k'} {rcore () () c t k'} {rlow () () c t k' none}",
        s!"array {showP (ppush () u 5)} {showP (ppop () u)} {if u.tail.isEmpty then 0 else pget () 3 u (u.tailOff + k % u.tail.size)}",
        s!"sort {sort () xs (fun a b => c a b == .lt) 0 (xs.size - 1)} {sort () xs b.beq k k'} {eqv () ys zs b.beq}"]
    let (ls, s') := g.run s
    s := s'
    for l in ls do IO.println s!"{i} {l}"
#eval pmaps 60 88172645463325252
