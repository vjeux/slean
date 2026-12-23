-- min-lean: 4.35.0 (stock Lean v4.34.1 ends in `getProcessTitle`, out of memory)
import Std.Internal.UV.System
/-! Every function of `Std.Internal.UV.System` (stock's src/runtime/uv/system.cpp): the process's title, its
directory, its environment with names and values no variable has, users and groups, priorities, sizes of random
bytes, memory. Nothing that differs between two runs on one machine is printed. -/
open Std.Internal.UV.System
def show' {α : Type} (what : String) (f : α → String) (act : IO α) : IO Unit := do
  match ← act.toBaseIO with
  | .ok a => IO.println s!"{what}: {f a}"
  | .error e => IO.println s!"{what}: error {(toString e).quote}"
def unit (_ : Unit) : String := "()"
def main : IO Unit := do
  let top ← IO.currentDir
  show' "title" (fun t => s!"{decide (t.length > 0)}") getProcessTitle
  for t in ["a new title é", "", "".pushn 'x' 5000, "a\x00b", "t"] do
    show' s!"set title of {t.length}" unit (setProcessTitle t)
    show' "title" (fun s => s!"{s.isPrefixOf t}") getProcessTitle
  show' "uptime" (fun t => s!"{decide (t > 0)}") uptime
  show' "pids" (fun (a, b) => s!"{a != b} {decide (a > 0)} {decide (b > 0)}") (do return ((← osGetPid), (← osGetPpid)))
  show' "cpus" (fun a => s!"{a.size} {(a[0]?.map (·.model)).getD ""} {(a.map (·.model)).toList.eraseDups.length} {a.all fun c => c.times.user > 0}") cpuInfo
  show' "cwd" (fun s => s!"{s == toString top}") cwd
  show' "chdir nothing" unit (chdir "nothing")
  show' "chdir NUL" unit (chdir "a\x00b")
  show' "chdir empty" unit (chdir "")
  show' "chdir /" unit (chdir "/")
  show' "cwd" id cwd
  show' "home" id osHomedir
  show' "tmp" id osTmpdir
  for (n, vs) in [("HOME", ["/a home", "", "/", "/x/"]), ("TEMPDIR", ["/d"]), ("TEMP", ["/c/"]), ("TMP", ["/b//"]), ("TMPDIR", ["/a tmp/", "/", "", "a"])] do
    for v in vs do
      osSetenv n v
      show' s!"home, tmp with {n} {v.quote}" (fun (a, b) => s!"{a.quote} {b.quote}") (do return (← osHomedir, ← osTmpdir))
  for n in ["TMPDIR", "TMP", "TEMP", "TEMPDIR", "HOME"] do
    osUnsetenv n
    show' s!"home, tmp without {n}" (fun (a, b) => s!"{a.quote} {b.quote}") (do return (← osHomedir, ← osTmpdir))
  show' "passwd" (fun p => s!"{p.username} {p.uid.map (·.toNat)} {p.gid.map (·.toNat)} {p.shell} {p.homedir}") osGetPasswd
  for g in [0, 1, 99999999, 4294967295, 4294967296, 4294967297] do
    show' s!"group {g}" (fun g => match g with | none => "none" | some g => s!"{g.groupname} {g.gid} {g.members}") (osGetGroup g)
  for n in ["", "=", "A=B", "=A", "A\x00", "NEW", "é"] do
    show' s!"setenv {n.quote}" unit (osSetenv n "v")
    show' s!"getenv {n.quote}" (fun v => s!"{v}") (osGetenv n)
    show' s!"IO.getEnv {n.quote}" (fun v => s!"{v}") (IO.getEnv n)
    show' s!"unsetenv {n.quote}" unit (osUnsetenv n)
    show' s!"getenv {n.quote}" (fun v => s!"{v}") (osGetenv n)
  show' "setenv value NUL" unit (osSetenv "NEW" "a\x00b")
  show' "setenv long" unit (osSetenv "NEW" ("".pushn 'y' 3000))
  show' "getenv long" (fun v => s!"{v.map (·.length)}") (osGetenv "NEW")
  show' "environ" (fun a => s!"{a.any (·.1 == "NEW")} {a.all (·.1 != "")}") osEnviron
  show' "a child" (fun o => o.stdout) (IO.Process.output { cmd := "/bin/sh", args := #["-c", "echo ${#NEW}"] })
  show' "hostname" id osGetHostname
  -- (its own, whatever the suite runs at: anyone may take the lowest)
  show' "setpriority 19" unit (osSetPriority 0 19)
  for p in [0, 1, 999999999, 4294967296, 18446744073709551615] do show' s!"getpriority {p}" (fun p => s!"{p}") (osGetPriority p)
  for p in [(0 : Int64), -100, 20, 100, 2147483648, -2147483649] do
    show' s!"setpriority {p}" unit (osSetPriority 0 p)
    show' "getpriority" (fun p => s!"{p}") (osGetPriority 0)
  show' "uname" (fun u => s!"{u.sysname} {u.release} {u.version} {u.machine}") osUname
  show' "hrtime" (fun (a, b) => s!"{decide (a ≤ b)}") (do return (← hrtime, ← hrtime))
  -- (sizes past what the system gives: `uv_random_sizes`)
  for n in [0, 1, 1000] do
    show' s!"random {n}" id (do
      let p ← random n
      match ← IO.wait p.result! with
      | .ok b => return s!"{b.size}"
      | .error e => return s!"error {e}")
  show' "rusage" (fun r => s!"{r.ixRSS} {r.idRSS} {r.isRSS} {r.nSwap} {r.msgSent} {r.msgRecv} {r.signals} {decide (r.maxRSS > 1000)}") getrusage
  show' "exe" (fun s => s!"{s.startsWith "/"} {decide (s.length > 5)}") exePath
  show' "total memory" (fun m => s!"{m}") totalMemory
  show' "constrained memory" (fun m => s!"{m}") constrainedMemory
  show' "free, available" (fun (a, b) => s!"{decide (a > 0)} {decide (b > 0)}") (do return (← freeMemory, ← availableMemory))
  IO.Process.setCurrentDir top

#eval main
