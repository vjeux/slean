import Lean
/-!
spec 023 FR134: what Lean 4.33 and 4.34 write into a module's file for library suggestions: how often its theorems' statements name each constant
(`symbolFrequency`), and which theorems each constant that's rare there triggers (`sineQueNon`), by how often all imported modules' theorems name it.
slean adds these up another way than Lean: the numbers, their order and the tree have to be Lean's.
-/
open Lean

def rare (n : Nat) : Prop := n = n
def rarer (n : Nat) : Prop := rare n
inductive Tree | leaf | node (l r : Tree)
def Tree.size : Tree → Nat | leaf => 1 | node l r => l.size + r.size

theorem all_rare (n : Nat) : rare n := rfl
theorem all_rarer (n : Nat) (_ : List.length [n] = 1) : rarer n := rfl
theorem rare_again (n : Nat) : rare (n + 1) := rfl
theorem rare_twice (n : Nat) (_ : rare n) : rare (n + 2) := rfl
theorem size_pos (t : Tree) : 0 < t.size := by induction t with | leaf => decide | node _ _ h _ => exact Nat.lt_of_lt_of_le h (Nat.le_add_right ..)
theorem size_leaf : Tree.leaf.size = 1 := rfl
theorem of_imported_ones (xs : List Nat) (h : xs.reverse.length = 3) : xs.length = 3 := by simpa using h
theorem only_denied_ones (a b : Prop) (h : a ∧ b) : b ∧ a := ⟨h.2, h.1⟩
theorem no_constant_at_all (a : Prop) (h : a) : a := h
def not_a_theorem : rare 3 := rfl

/-- The counts and the triggers that `env`'s own module would get, in their order, with every number's bits. -/
unsafe def written (env : Environment) : IO Unit := do
  for e in (← persistentEnvExtensionsRef.get) do
    let entries := (e.exportEntriesFn env (e.toEnvExtension.getState env).state).get .private
    if e.name == `symbolFrequency then
      for o in entries do
        let m : NameMap Nat := unsafeCast o
        for (n, k) in m do IO.println s!"{n}: {k}"
    if e.name == `sineQueNon then
      for o in entries do
        let m : NameMap (List (Name × Float)) := unsafeCast o
        for (n, l) in m do IO.println s!"{n}: {l.map fun (d, f) => (d, f, f.toBits)}"

#eval show CoreM Unit from do written (← getEnv)
/-- The tree of all imported modules' counts, node for node: sizes, names and numbers. -/
def nodes : Std.DTreeMap.Internal.Impl Name (fun _ => Nat) → UInt64 → UInt64
  | .leaf, h => mixHash h 7
  | .inner s k v l r, h => nodes r (nodes l (mixHash (mixHash (mixHash h (hash s)) (hash k)) (hash v)))

#eval show CoreM Unit from do
  let all ← LibrarySuggestions.symbolFrequencyMap
  IO.println s!"{all.size} names, {nodes all.inner.inner 0}: Nat {all.getD ``Nat 0}, List.length {all.getD ``List.length 0}, rare {all.getD ``rare 0}"
#eval show CoreM Unit from do written (← getEnv)
