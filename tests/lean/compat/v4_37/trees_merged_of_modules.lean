import Lean
/-! spec 023 FR40, Lean v4.37.0: the trees that an import merges of its modules' (`DiscrTree.ofModuleRoots`), each as its module has it (`moduleRootsOf`), are
those that the insertion of all entries gives, in the order of the modules: which candidates come first, and the root keys in the order in which each is met
last. Of drawn entries whose root keys are few, so that each comes in several modules and several times in one. -/
open Lean Meta DiscrTree

def heads : Array Key := #[.const `a 1, .const `b 0, .const `c 2, .const `a 2, .lit (.natVal 3), .lit (.strVal "x"), .star, .other, .arrow, .proj `P 0 0, .proj `P 1 0, .fvar ⟨`f⟩ 1]
def tails : Array Key := #[.star, .other, .const `d 0, .lit (.natVal 7), .const `a 1]

structure Rand where (s : Nat)
def Rand.next (r : Rand) (n : Nat) : Nat × Rand :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s >>> 33) % n, ⟨s⟩)

/-- `mods` modules of up to `most` entries each: the keys, and a number of its own for each entry. -/
def drawn (seed mods most : Nat) : Array (Array (Array Key × Nat)) := Id.run do
  let mut r : Rand := ⟨seed⟩
  let mut all := #[]
  let mut n := 0
  for _ in [0:mods] do
    let mut m := #[]
    let (k, r') := r.next (most + 1); r := r'
    for _ in [0:k] do
      let (h, r') := r.next heads.size; r := r'
      let mut ks := #[heads[h]!]
      let (l, r') := r.next 4; r := r'
      for _ in [0:l] do
        let (t, r') := r.next tails.size; r := r'
        ks := ks.push tails[t]!
      -- (one value comes again now and then: an equal one takes the old one's place)
      let (same, r') := r.next 5; r := r'
      m := m.push (ks, if same = 0 then n / 2 else n)
      n := n + 1
    all := all.push m
  return all

instance : ToString Key := ⟨fun k => toString (repr k)⟩
def shown (d : DiscrTree Nat) : String :=
  toString (d.root.toList.map fun (k, _) => toString k) ++ " " ++ toString (d.toArray.map fun (ks, v) => (ks.map toString, v))

def inserted (all : Array (Array (Array Key × Nat))) : DiscrTree Nat :=
  all.foldl (init := {}) fun d m => m.foldl (init := d) fun d (ks, v) => d.insertKeyValue ks v
def merged (all : Array (Array (Array Key × Nat))) : DiscrTree Nat :=
  .ofModuleRoots (all.map fun m => moduleRootsOf m)

#eval show IO Unit from do
  let mut differ := 0
  let mut h : UInt64 := 7
  for seed in [0:300] do
    let all := drawn seed (1 + seed % 9) (1 + seed % 14)
    let (a, b) := (shown (inserted all), shown (merged all))
    if a != b then differ := differ + 1
    for m in all do h := mixHash h (hash (toString ((moduleRootsOf m).map fun (k, _) => toString k)))
    h := mixHash h (hash b)
  IO.println s!"300 drawn, {differ} differ from insertion; {h}"
