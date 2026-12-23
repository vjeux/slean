import Lean
/-! `realizeValue` with a key type of the program's own: the compiler gives the module a copy of the function
for that type, which reads and fills the map of realized values itself. Each key is realized once, whoever asks, a
key type of the library's keeps working beside it, and the map can be read whole. -/
open Lean Meta Elab Command
structure Key where
  k : Nat
  what : String := ""
  deriving BEq, Hashable, TypeName
structure Val where
  v : Nat
  deriving TypeName
structure Other where
  s : String
  deriving BEq, Hashable, TypeName

/-- `k`'s value for `c`; `runs` counts how often it was computed. -/
def ofKey (runs : IO.Ref Nat) (c : Name) (k : Key) : MetaM Nat := do
  let v : Val ← realizeValue c k do
    runs.modify (· + 1)
    return Val.mk (k.k * 7 + k.what.length)
  return v.v
def ofOther (runs : IO.Ref Nat) (c : Name) (k : Other) : MetaM Nat := do
  let v : Val ← realizeValue c k do
    runs.modify (· + 1)
    return Val.mk k.s.length
  return v.v

/-! For an imported constant, for one of this file, again, and in another command. -/
def here (n : Nat) : Nat := n + 1
run_meta do
  let runs ← IO.mkRef 0
  let vs := #[← ofKey runs ``Nat.add { k := 1 }, ← ofKey runs ``Nat.add { k := 1 },
    ← ofKey runs ``Nat.add { k := 1, what := "other" }, ← ofOther runs ``Nat.add { s := "four" },
    ← ofKey runs ``here { k := 2 }, ← ofKey runs ``here { k := 2 }]
  IO.println s!"{vs}, computed {← runs.get} times"
run_meta do
  let runs ← IO.mkRef 0
  let vs := #[← ofKey runs ``Nat.add { k := 1 }, ← ofOther runs ``Nat.add { s := "four" }, ← ofKey runs ``here { k := 2 },
    ← ofKey runs ``Nat.mul { k := 2 }]
  IO.println s!"{vs}, computed {← runs.get} times"

/-! The library's own uses beside them: `getFunInfo` and `simp` realize by key types of their own. -/
theorem useful (n : Nat) : here n = n + 1 := rfl
run_meta do
  for c in [``Nat.add, ``Nat.succ, ``here] do
    IO.println s!"{c}: {(← getFunInfo (mkConst c)).paramInfo.size}"
example (a b : Nat) (h : a = b) : here (a + 0) = b + 1 := by simp [useful, h]

/-! Sixteen tasks that want the same new keys at once. -/
run_meta do
  let runs ← IO.mkRef 0
  let tasks ← (List.range 16).mapM fun i => do
    let act : MetaM Nat := ofOther runs ``Nat.sub { s := "same" } *> ofKey runs ``Nat.sub { k := 100 + i % 4 }
    BaseIO.asTask (EIO.toBaseIO <| act.run' {} {} |>.run' { fileName := "", fileMap := default } { env := ← getEnv })
  let vs ← tasks.mapM fun t => do
    match t.get with
    | .ok v => return v
    | .error e => throw e
  IO.println s!"{vs}, computed {← runs.get} times"

/-! The map itself, through the private field: the program's keys are in it, and nothing it cannot read. -/
/-- `priv% n` is the private `n` of `Lean.Environment`. -/
elab "priv% " n:ident : term => do
  let p := mkPrivateNameCore `Lean.Environment n.getId
  unless (← getEnv).contains p do throwError "no {p}"
  return mkConst p (← mkFreshLevelMVars (← getConstInfo p).levelParams.length)
unsafe def look : CommandElabM Unit := do
  let env ← getEnv
  let some ctx := (priv% Lean.Environment.importRealizationCtx?) env | throwError "no context"
  let r : IO.Ref (NameMap NonScalar) := (priv% Lean.RealizationContext.realizeMapRef) ctx
  let m ← r.get
  let keys : PersistentHashMap Key (Task Dynamic) := unsafeCast (m.find? ``Key).get!
  let others : PersistentHashMap Other (Task Dynamic) := unsafeCast (m.find? ``Other).get!
  let ks := (keys.toList.map fun (k, _) => (k.k, k.what)).toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  IO.println s!"{ks} {others.toList.map (·.1.s) |>.toArray.qsort (· < ·)}"
  -- whatever else is in it, every entry is a map of the same kind
  for (_, v) in m.toList do
    let v : PersistentHashMap Key (Task Dynamic) := unsafeCast v
    unless v.toList.length ≤ 1000000 do IO.println "?"
#eval look
