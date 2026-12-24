import Lean
/-!
Maps of all of `Lean`'s constants, as large as an import made them until 4.37.0 (since then it makes trees: compat/v4_37/trees_of_constants.lean):
how many buckets, every entry in its place, and each name found by Lean's own code, by the library's functions and by the environment (spec 002 FR40).

The library's functions are asked by their names: a call written out would run a copy that the compiler makes for the types given.
-/
open Lean Std

abbrev Map (β : Type) := HashMap Name β
abbrev Of (β τ : Type) := Unit → Unit → BEq Name → Hashable Name → τ
structure Library (β : Type) where
  get? : Of β (Map β → Name → Option β)
  contains : Of β (Map β → Name → Bool)
  toList : Of β (Map β → List (Name × β))
  filter : Of β ((Name → β → Bool) → Map β → Map β)
  alter : Of β (Map β → Name → (Option β → Option β) → Map β)
  insert : Of β (Map β → Name → β → Map β)
  erase : Of β (Map β → Name → Map β)

unsafe def the {α : Type} (f : Name) : CoreM α := do ofExcept ((← getEnv).evalConst α {} f)
unsafe def library (β : Type) : CoreM (Library β) := return {
  get? := ← the ``HashMap.get?, contains := ← the ``DHashMap.Internal.Raw₀.contains, toList := ← the ``HashMap.toList
  filter := ← the ``HashMap.filter, alter := ← the ``HashMap.alter, insert := ← the ``HashMap.insert, erase := ← the ``HashMap.erase }

def mix (h : UInt64) (n : Name) (v : UInt64) : UInt64 := mixHash (mixHash h (hash n)) v

/-- `m` as it lies there: its size, its buckets, their entries in order. -/
def shape (m : Map β) (show_ : β → UInt64) : Nat × Nat × UInt64 :=
  (m.size, m.inner.1.buckets.size, m.fold (init := 7) fun h n v => mix h n (show_ v))

def kindOf (c : ConstantInfo) : UInt64 := mixHash (hash c.name) (hash c.levelParams.length)

unsafe def all : CoreM Unit := do
  let env ← getEnv
  let entry (m : Map Nat × Map ConstantInfo) (n : Name) : ConstantInfo × Nat → Id (Map Nat × Map ConstantInfo) :=
    fun (c, i) => pure (m.1.insert n i, m.2.insert n c)
  let (mods, consts) := Id.run <| env.constants.map₁.foldlEntriesM entry ({}, {})
  let index : Nat → UInt64 := (·.toUInt64)
  IO.println s!"modules {shape mods index}"
  IO.println s!"constants {shape consts kindOf}"
  let lib ← library Nat
  let ofConsts ← library ConstantInfo
  let (e, h) := (inferInstanceAs (BEq Name), inferInstanceAs (Hashable Name))
  IO.println s!"in a list: {(lib.toList () () e h mods).foldl (fun h (n, i) => mix h n (index i)) 7 == (shape mods index).2.2}"
  -- each name, and as many that aren't there
  let names := mods.fold (init := #[]) fun a n _ => a.push n
  let there : NameMap Nat := mods.fold (init := {}) fun s n i => s.insert n i
  let mut wrong := #[0, 0, 0, 0, 0, 0]
  for n in names do
    for other in [false, true] do
      let n := if other then .num n 7 else n
      let i? := if other then none else there.find? n
      if mods[n]? != i? then wrong := wrong.modify 0 (· + 1)
      if lib.get? () () e h mods n != i? then wrong := wrong.modify 1 (· + 1)
      if lib.contains () () e h mods n != i?.isSome then wrong := wrong.modify 2 (· + 1)
      if (env.getModuleIdxFor? n).map (·.toNat) != i? then wrong := wrong.modify 3 (· + 1)
      if (env.find? n).any (·.name != n) || other && (env.find? n).isSome then wrong := wrong.modify 4 (· + 1)
      if (ofConsts.get? () () e h consts n).map (·.name) != consts[n]?.map (·.name) then wrong := wrong.modify 5 (· + 1)
  IO.println s!"of {2 * names.size} not as it should be: {wrong}"
  -- the maps changed: filtered (which turns each bucket round), entries altered, new, or gone
  let few := ofConsts.filter () () e h (fun n _ => (hash n) % 7 == 0) consts
  IO.println s!"kept {shape few kindOf}, turned back {shape (ofConsts.filter () () e h (fun _ _ => true) few) kindOf}"
  let two := (names.qsort Name.lt).toList.take 2000
  let mods' := two.foldl (fun m n => lib.alter () () e h m n fun _ => some 1) mods
  let mods'' := two.foldl (fun m n => if hash n % 2 == 0 then lib.erase () () e h m n else lib.alter () () e h m n fun _ => none) mods'
  let grown := (names.toList.take 9000).foldl (fun m n => lib.insert () () e h m (.num n 7) 5) mods''
  IO.println s!"altered {shape mods' index}, less {shape mods'' index}, more {shape grown index}"
  -- and the environment's stays as it was
  IO.println s!"{shape mods index}"

run_meta all
