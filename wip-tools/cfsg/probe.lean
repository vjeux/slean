import Lean
open Lean

/-- A line of `/proc/self/status`, in MB. -/
def mb (key : String) : IO Nat := do
  for l in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if l.startsWith (key ++ ":") then
      return (l.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 / 1024
  return 0

/-- `probe MODULE [NAME…]`: stock Lean's kernel on each declaration of the module, or those named: ms, verdict,
the process's memory before it and the most it has had. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← IO.appPath).parent.get!.parent.get!
  let some m := args.head? | throw <| .userError "a module"
  let only := args.tail.map (·.toName)
  let t0 ← IO.monoMsNow
  let env ← importModules #[{ module := m.toName, importAll := true }] {} (trustLevel := 1024) (level := .private)
  let some i := env.getModuleIdx? m.toName | throw <| .userError "no such module"
  let data := env.header.moduleData[i.toNat]!
  IO.println s!"loaded in {(← IO.monoMsNow) - t0} ms, {data.constNames.size} constants"
  (← IO.getStdout).flush
  let kenv := env.toKernelEnv
  for n in data.constNames do
    if !only.isEmpty && !only.contains n then continue
    let some c := kenv.find? n | IO.println s!"{n}: not found"; continue
    let name := `probe ++ n
    let d? : Option Declaration := match c with
      | .thmInfo c => some (.thmDecl { c with name, all := [name] })
      | .defnInfo c => some (.defnDecl { c with name, all := [name] })
      | .opaqueInfo c => some (.opaqueDecl { c with name, all := [name] })
      | _ => none
    let some d := d? | continue
    let rss ← mb "VmRSS"
    let t ← IO.monoNanosNow
    let r := kenv.addDeclCore 0 0 d none
    let v := match r with
      | .ok _ => "accept"
      | .error .deepRecursion => "deep recursion"
      | .error .deterministicTimeout => "timeout"
      | .error .excessiveMemory => "memory"
      | .error _ => "reject"
    let ms := ((← IO.monoNanosNow) - t) / 1000000
    IO.println s!"{ms} ms {n}: {v} (memory {rss} MB before, {← mb "VmHWM"} at most)"
    (← IO.getStdout).flush
