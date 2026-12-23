import Lean
/-! The derived `BEq` and `Hashable` of the instance cache's key: a key against itself, against one that
differs in one field, arrays of every length up to 6, numbers past 64 bits; and the four functions the
compiler specialized for them, asked by name. -/
open Lean Meta

def x (i : Nat) : Expr := mkApp (mkConst `f) (mkNatLit i)
def inst (cls : Name) (i : Nat) : LocalInstance := { className := cls, fvar := .fvar ⟨.num `x i⟩ }
def flags (n : UInt16) : OptionFlags := unsafe unsafeCast n
def key : SynthInstanceCacheKey := {
  localInsts := #[inst `A 1, inst `B 2], type := x 1, synthPendingDepth := 2, maxResultSize := 128,
  optionFlags := OptionFlags.ofOptions {}, tracing := false, isExporting := true, normFVarTypes := #[x 5, x 6] }

def keys : List (String × SynthInstanceCacheKey) :=
  [("the key", key),
   ("another class only", { key with localInsts := #[inst `C 1, inst `B 2] }),
   ("another instance", { key with localInsts := #[inst `A 1, inst `B 3] }),
   ("another first instance", { key with localInsts := #[inst `A 9, inst `B 2] }),
   ("one instance less", { key with localInsts := #[inst `A 1] }),
   ("type", { key with type := x 2 }),
   ("depth", { key with synthPendingDepth := 3 }),
   ("a big depth", { key with synthPendingDepth := 2 ^ 64 + 2 }),
   ("size", { key with maxResultSize := 129 }),
   ("a big size", { key with maxResultSize := 2 ^ 70 + 128 }),
   ("options", { key with optionFlags := OptionFlags.ofOptions (diagnostics.set {} true) }),
   ("tracing", { key with tracing := true }),
   ("exporting", { key with isExporting := false }),
   ("another variable's type", { key with normFVarTypes := #[x 5, x 7] }),
   ("another first variable's type", { key with normFVarTypes := #[x 8, x 6] }),
   ("no variables", { key with normFVarTypes := #[] })]

#eval do
  for (n, k) in keys do
    IO.println s!"{n}: {hash k} {k == key} {key == k} {k == { k with tracing := k.tracing }}"
  for n in [0:7] do
    let ts := (Array.range n).map x
    let is := (Array.range n).map (inst `A)
    let k := { key with localInsts := is, normFVarTypes := ts }
    IO.println s!"{n} of each: {hash k} {k == { k with localInsts := is.map id, normFVarTypes := ts.map id }}"
    for i in [0:n] do
      IO.println s!"  other at {i}: {k == { k with normFVarTypes := ts.set! i (x 100) }} {k == { k with localInsts := is.set! i (inst `A 100) }}"

/-- The library's compiled function for `f`, specialized for the `beq` or `hash` of the key's instance. -/
unsafe def specialized (α : Type) (f : Name) (inst method : String) (last : List String) : CoreM α := do
  let n := ["_at_", "Lean", "Meta", inst, method].foldl .str f
  ofExcept <| (← getEnv).evalConst α {} (last.foldl .str n)

unsafe def callThem : CoreM Unit := do
  let isEqvAux (i : Nat) := specialized (Array NonScalar → Array NonScalar → Nat → Bool)
    ``Array.isEqvAux "instBEqSynthInstanceCacheKey" "beq" [s!"spec_{i}", "_redArg"]
  let fold (i : Nat) := specialized (Array NonScalar → USize → USize → UInt64 → UInt64)
    (mkPrivateNameCore `Init.Data.Array.Basic `Array.foldlMUnsafe.fold) "instHashableSynthInstanceCacheKey" "hash"
    [s!"spec_{i}"]
  for len in [0:6] do
    let ts := (Array.range len).map x
    let is := (Array.range len).map (inst `A)
    -- `spec_0` is for the types of the variables, `spec_1` for the instances
    let pairs : List (Nat × Array NonScalar × Array NonScalar) :=
      [(0, unsafeCast ts, unsafeCast (ts.modify (len / 2) fun _ => x 50)),
       (1, unsafeCast is, unsafeCast (is.modify (len / 2) fun _ => inst `A 50))]
    for (i, a, b) in pairs do
      let eqv ← isEqvAux i
      let hash ← fold i
      let upTo := List.range (len + 1)
      IO.println s!"spec_{i} on {len}: {upTo.map fun k => (eqv a a k, eqv a b k)} \
        {upTo.map fun k => (hash a k.toUSize len.toUSize 7, hash a 0 k.toUSize 5)}"
#eval callThem
