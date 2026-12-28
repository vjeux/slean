module
import all Lean.Environment
import all Lean.Util.Path
public import Lean.Environment
open Lean System

/-!
`env_import_walk.lean DIR FILES CASES graphs|circles make|ask` (spec 012 FR2): modules that import each other by chance, and what `importModulesCore` leaves for some imports of
them, by chance as well.

A case is a directory with 2 to 14 modules `M.A0`, `M.A1`, …: each of the module system or not, with an `.ir.sig` and an `.ir` or without, and with up to four imports in any of the
ways that there are, of modules before it (with `circles` of any), or of one that isn't there. `make` writes their files into `DIR` as `lean` does. `ask` says of two imports, each made by eight threads at once, then of each import, and of the next one that goes on from what it left, at
each level, with `loadIRSig` and without, with what's found on the search path and with what `--setup` names (`arts`: files with the ending `FILES`, all of a module's or not all), what `ImportState` has: the names in
their order, each module's flags and the parts of it that somebody may ask for, and the map's keys in the order of its buckets; or the error.
-/

/-- A number below `n`, and the next state. -/
def pick (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  ((z ^^^ (z >>> 31)).toNat % n, s)

abbrev R := StateM UInt64
def below (n : Nat) : R Nat := modifyGet fun s => pick s n
def oneIn (n : Nat) : R Bool := return (← below n) == 0

def name (i : Nat) : Name := `M ++ Name.mkSimple s!"A{i}"

def anImport (of : Nat) (few : Nat) : R Import := do
  return { module := name of, importAll := ← oneIn (few + 1), isExported := !(← oneIn 3), isMeta := ← oneIn (few + 2) }

structure AModule where
  isModule : Bool
  imports : Array Import
  code : Bool

/-- What is made of a case: the modules, and the imports to ask for. -/
def aCase (circles : Bool) : R (Array AModule × Array (Array Import)) := do
  let n := 2 + (← below 13)
  let gone ← oneIn 6
  let system := ← below 3
  let mut mods := #[]
  for i in [0:n] do
    let isModule := system != 0 && !(system == 1 && (← oneIn 4))
    let mut imports := #[]
    for _ in [0:← below 5] do
      let of ← if circles && (← oneIn 4) then below n else if i == 0 then pure n else below i
      if of < n || (gone && (← oneIn 3)) then imports := imports.push (← anImport of 3)
    mods := mods.push { isModule, imports, code := !(← oneIn 5) }
  let mut asks := #[]
  for _ in [0:4] do
    let mut a := #[]
    for _ in [0:1 + (← below 3)] do a := a.push (← anImport (← if ← oneIn 25 then pure n else below n) 2)
    asks := asks.push a
  return (mods, asks)

def data (m : AModule) (part : Nat) : ModuleData :=
  { isModule := m.isModule, imports := m.imports, constNames := #[], constants := #[], extraConstNames := #[.num `part part], entries := #[] }

def flags (b : List Bool) : String := String.ofList (b.map fun b => if b then '1' else '0')

def partsOf (ps : Array (ModuleData × CompactedRegion)) : String :=
  String.join (ps.toList.map fun p => s!"{p.1.extraConstNames}{p.1.isModule}")

/-- What `--setup` names for the modules: all files of a module, or of its data the first, or the first two; and its code's, or not. -/
def named (at_ : FilePath) (ends : String) (mods : Array AModule) : R (NameMap ImportArtifacts) := do
  let mut arts := {}
  for h : i in [0:mods.size] do
    let m := mods[i]
    if ← oneIn 12 then continue
    let file (part : String) := at_ / "M" / s!"A{i}.{if ends == "slean" then ends else part}"
    let data := if m.isModule then #[file "olean", file "olean.server", file "olean.private"] else #[file "olean"]
    let data := data.take (← do if ← oneIn 5 then pure (1 + (← below 2)) else pure 3)
    let code := if m.isModule && m.code then #[file "ir.sig", file "ir"] else #[]
    let code := if ← oneIn 8 then #[] else code
    arts := arts.insert (name i) ⟨#[data, code]⟩
  return arts

/-- What there is after an import: its error, if one, and the state. That's there with an error, too: who catches it goes on from there. -/
def left (dir : String) (said : String) (s : ImportState) (l : OLeanLevel) : String :=
  let of (n : Name) := match s.moduleNameMap[n]? with
    | none => s!"{n} is nowhere"
    | some m =>
      let part (l : OLeanLevel) : String := match m.getData? l with | none => "-" | some d => toString d.extraConstNames
      -- (`getData?` is asked for the server's part in the server alone, and for the private one where all of the module is taken)
      let data : List String := [part .exported] ++ (if l != .exported || m.importAll then [part .server] else []) ++ (if m.importAll then [part .private] else [])
      let phases := match m.irPhases with | .runtime => "runtime" | .comptime => "comptime" | .all => "all"
      s!"{n} {flags [m.importAll, m.isExported, m.isMeta, m.hasData, m.needsIRTrans]} {phases} {data} {partsOf m.irParts}"
  let mods := s.moduleNames.toList.map of
  let buckets := s.moduleNameMap.toList.map fun (n, _) => toString n
  s!"{said.replace (dir ++ "/") ""} | {String.intercalate "; " mods} | {String.intercalate " " buckets}"

public def main (args : List String) : IO Unit := do
  let [dir, ends, cases, how, what] := args | throw <| IO.userError "DIR FILES CASES graphs|circles make|ask"
  for c in List.range cases.toNat! do
    let at_ := FilePath.mk dir / toString c
    let (((mods, asks), arts), _) := (do let x ← aCase (how == "circles"); return (x, ← named at_ ends x.1)).run (UInt64.ofNat (c * 7919))
    if what == "make" then
      IO.FS.createDirAll (at_ / "M")
      for h : i in [0:mods.size] do
        let m := mods[i]
        let olean := at_ / "M" / s!"A{i}.olean"
        if m.isModule then
          saveModuleDataParts (name i) #[(olean, data m 0), (olean.withExtension "olean.server", data m 1), (olean.withExtension "olean.private", data m 2)]
          if m.code then saveModuleDataParts (name i ++ `ir) #[(olean.withExtension "ir.sig", data m 3), (olean.withExtension "ir", data m 4)]
        else saveModuleData olean (name i) (data m 0)
      continue
    searchPathRef.set [at_]
    -- (4.36 and later keep where a package was found; an older one has nothing to forget)
    (by first | exact oleanRootCacheRef.set ([], []) | exact pure () : IO Unit)
    -- (first many at once, while nothing of the modules is built)
    let many ← (List.range 16).mapM fun i => IO.asTask (prio := .dedicated) do
      let (said, s) ← StateRefT'.run (s := {}) do
        try importModulesCore asks[i / 8]! (globalLevel := .private); return "right" catch e => return s!"error {e}"
      return left dir said s .private
    for t in many, i in [0:16] do IO.println s!"{c} at once, {i}: {← IO.ofExcept t.get}"
    for a in asks, k in [0:9] do
      for (level, l) in [("exported", OLeanLevel.exported), ("server", .server), ("private", .private)] do
        for sig in [false, true] do
          for exported in [false, true] do
            for (whose, arts) in [("found", {}), ("named", arts)] do
              let what := s!"{c} {k} {level} {sig} {exported} {whose}"
              let go (a : Array Import) (s : ImportState) : IO (String × ImportState) := StateRefT'.run (s := s) do
                try importModulesCore a (globalLevel := l) (arts := arts) (isExported := exported) (loadIRSig := sig); return "right"
                catch e => return s!"error {e}"
              let (said, s) ← go a {}
              IO.println s!"{what}: {left dir said s l}"
              -- (and on from there, with the next one's)
              let (said, s) ← go asks[(k + 1) % asks.size]! s
              IO.println s!"{what}, on: {left dir said s l}"
