import Std
/-! spec 002 FR29: ten library functions that only a user's program calls, and that no other test does: each beside what Lean's own source
says of it. Everything prints what stock Lean prints. -/

/-! ## Tasks that nobody waits for -/

def told {ε : Type} (act : (String → BaseIO Unit) → EIO ε Unit) : IO (List String) := do
  let p ← IO.Promise.new (α := Unit)
  let r ← IO.mkRef ([] : List String)
  match ← (act fun s => do r.modify (s :: ·); p.resolve ()).toBaseIO with
    | .ok () => pure ()
    | .error _ => return ["the call failed"]
  let some () ← IO.wait p.result? | return ["nobody told"]
  r.get

#eval told (ε := Unit) fun say => EIO.chainTask (.pure 7) fun n => do say s!"EIO {n}"
#eval told (ε := Unit) fun say => EIO.chainTask (.spawn fun _ => 7) (prio := .max) fun n => do say s!"EIO, a priority {n}"
#eval told (ε := Unit) fun say => EIO.chainTask (.pure 7) (sync := true) fun n => do say s!"EIO, at once {n}"
#eval told (ε := String) fun say => EIO.chainTask (.pure 7) fun n => do say s!"EIO, and then an error {n}"; throw "no"
#eval told (ε := IO.Error) fun say => IO.chainTask (.pure "a") fun s => do say s!"IO {s}"
#eval told (ε := IO.Error) fun say => IO.chainTask (.spawn fun _ => "a") (prio := .dedicated) fun s => do say s!"IO, a thread of its own {s}"
#eval told (ε := IO.Error) fun say => IO.chainTask (.pure "a") (sync := true) fun s => do say s!"IO, at once {s}"
#eval told (ε := IO.Error) fun say => IO.chainTask (.pure "a") fun s => do say s!"IO, and then an error {s}"; throw (IO.userError "no")
-- What the action throws is told to nobody, and the call itself never fails.
#eval show IO Bool from do
  match ← (EIO.chainTask (.pure 1) (sync := true) fun _ => throw "no").toBaseIO with
  | .ok () => return true
  | .error (e : String) => throw (IO.userError e)

/-! ## The program's generator -/

def three : IO (List Nat) := do
  let mut l := []
  for _ in [0:3] do l := (← IO.rand 0 1000000) :: l
  return l

def seeded (n : Nat) : IO (List Nat) := do IO.setRandSeed n; three

#eval [0, 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 63, 2 ^ 64 + 1, 10 ^ 40].mapM seeded
#eval show IO Bool from return (← seeded 5) == (← seeded 5)

/-! ## An action run where its value is asked for -/

unsafe def run (act : IO α) : String := match unsafeIO act with
  | .ok _ => "ended"
  | .error e => s!"an error: {e}"

unsafe def runs : List String :=
  [run (pure 1), run (α := Nat) (throw (.userError "no")), run (IO.FS.readFile "no such/file"), run (α := Unit) (throw (.unexpectedEof))]
#eval runs
unsafe def value : Nat := match unsafeIO (do let r ← IO.mkRef 3; r.modify (· + 4); r.get) with
  | .ok n => n
  | .error _ => 0
#eval value

/-! ## A type's name -/

unsafe def dynamic (name : Lean.Name) (n : Nat) : Dynamic := let _ : TypeName Nat := .mk Nat name; .mk n
unsafe def asA (α : Type) (name : Lean.Name) (d : Dynamic) : Option α := let _ : TypeName α := .mk α name; d.get? α

#eval [``Nat, `another.name, .anonymous, .num `a 3].map fun name => (dynamic name 5).typeName
#eval [``Nat, `another.name, .anonymous].map fun name => asA Nat name (dynamic ``Nat 5)

/-! ## Values of atoms -/

open Std.Tactic.BVDecide.LRAT.Internal in
def valueName : AssignValue → String
  | .unassigned => "unassigned"
  | .true => "true"
  | .false => "false"

open Std.Tactic.BVDecide.LRAT.Internal in
#eval [AssignValue.ofBool true, .ofBool false, .unassigned].map fun v => (valueName v, v.toOption)
open Std.Tactic.BVDecide.LRAT.Internal in
#eval [AssignValue.unassigned, .true, .false].map (·.ctorIdx)

/-! ## A zone's rules, from a directory of files -/

open Std.Time Std.Time.TimeZone Std.Time.Database

/-- `n` in `k` bytes, the greatest first. -/
def bytes (n : Int) (k : Nat) : List UInt8 :=
  let m := (n % (256 ^ k : Nat)).toNat
  (List.range k).reverse.map fun i => (m / 256 ^ i % 256).toUInt8

/-- A file of version 1 with two zones, and a change from one to the other and back. -/
def aFile : ByteArray := ⟨(
  "TZif".toUTF8.toList ++ [0] ++ List.replicate 15 0
  ++ bytes 0 4 ++ bytes 0 4 ++ bytes 0 4 ++ bytes 2 4 ++ bytes 2 4 ++ bytes 8 4
  ++ bytes 1000000 4 ++ bytes 2000000 4 ++ [1, 0]
  ++ bytes 3600 4 ++ [0, 0] ++ bytes 7200 4 ++ [1, 4]
  ++ "AAA\x00BBB\x00".toUTF8.toList).toArray⟩

def zone (z : LocalTimeType) : String := s!"{z.gmtOffset.second.val} {z.isDst} {z.abbreviation} {z.identifier}"
def rules (r : ZoneRules) : String :=
  s!"{zone r.initialLocalTimeType} | {(r.transitions.toList.map fun t => s!"{t.time.val} {zone t.localTimeType}")}"
def said (act : IO ZoneRules) (dir : System.FilePath) : IO String := do
  try return rules (← act) catch e => return (toString e).replace dir.toString "DIR"

#eval show IO Unit from do
  let dir ← IO.FS.realPath (← IO.FS.createTempDir)
  let zones := dir / "zoneinfo"
  IO.FS.createDirAll (zones / "Area")
  IO.FS.writeBinFile (zones / "Area" / "City") aFile
  IO.FS.writeBinFile (zones / "Short") (aFile.extract 0 60)
  IO.FS.writeBinFile (zones / "Empty") .empty
  let one : TZdb := ⟨#[dir / "nowhere", zones]⟩
  for id in ["Area/City", "Area/Nobody", "Short", "Empty", "Area", ""] do
    IO.println s!"{id}: {← said (one.getZoneRules id) dir}"
  IO.println (← said ((⟨#[]⟩ : TZdb).getZoneRules "Area/City") dir)
  IO.println (← said (Std.Time.Database.getZoneRules one "Area/City") dir)
  IO.FS.removeDirAll dir

-- The zone of the machine that this runs on, by the library and by its definition.
#eval show IO Bool from do
  let db := TZdb.default
  let here ← try pure (rules (← db.getLocalZoneRules)) catch e => pure (toString e)
  let defined ← try pure (rules (← TZdb.localRules (← TZdb.resolveLocalPath (← db.resolveZonesPaths)))) catch e => pure (toString e)
  return here == defined
