import Std.Internal.UV
import Std.Net

/-! Sockets, timers, signals and libuv's system calls, one case a run (its first argument): what a
program sees of them differs between Lean versions. The expected output is stock Lean's. -/

open Std.Internal.UV Std.Net
def st (p : IO.Promise α) : BaseIO String := do return if (← IO.hasFinished p.result?) then "done" else "waiting"
def addr (port : UInt16 := 0) : SocketAddress := .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port }
def ex [ToString α] (r : Except IO.Error α) : String := match r with | .ok a => s!"ok {a}" | .error e => s!"error {e}"
def got (p : IO.Promise (Except IO.Error α)) (f : α → String) : IO String := do
  IO.sleep 120
  if !(← IO.hasFinished p.result?) then return "waiting"
  match p.result?.get with
  | some (.ok a) => return f a
  | some (.error e) => return s!"error {e}"
  | none => return "dropped"
def kill (s : String) : IO Unit := do
  let pid ← IO.Process.getPID
  discard <| IO.Process.output { cmd := "kill", args := #["-" ++ s, toString pid] }
  IO.sleep 60
def main (args : List String) : IO Unit := do
  match args.headD "" with
  | "accept-not-listening" => do
    let s ← TCP.Socket.new
    try let p ← s.accept; IO.println (← got p fun _ => "client") catch e => IO.println s!"threw {e}"
  | "accept-twice" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let _ ← s.accept
    try let p ← s.accept; IO.println (← got p fun _ => "client") catch e => IO.println s!"threw {e}"
  | "try-accept-not-listening" => do
    let s ← TCP.Socket.new
    try IO.println (match ← s.tryAccept with | .ok none => "none" | .ok (some _) => "client" | .error e => s!"error {e}") catch e => IO.println s!"threw {e}"
  | "try-accept-none" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    try IO.println (match ← s.tryAccept with | .ok none => "none" | .ok (some _) => "client" | .error e => s!"error {e}") catch e => IO.println s!"threw {e}"
  | "accept-after-two-connects" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let a ← s.getSockName
    let c1 ← TCP.Socket.new; let _ ← c1.connect a
    let c2 ← TCP.Socket.new; let _ ← c2.connect a
    IO.sleep 100
    for i in [0:3] do
      let p ← s.accept
      IO.println s!"{i}: {← got p fun _ => "client"}"
      if i == 1 then pure ()
  | "recv-0" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let c ← TCP.Socket.new; let _ ← c.connect (← s.getSockName)
    let p ← s.accept
    IO.sleep 80
    match p.result?.get with
    | some (.ok x) => do
      try
        let r ← x.recv? 0
        IO.println s!"empty buffer: {← got r fun b => s!"{b.map (·.size)}"}"
        let _ ← c.send #["hi".toUTF8]
        IO.println s!"after data: {← got r fun b => s!"{b.map (·.size)}"}"
      catch e => IO.println s!"threw {e}"
    | _ => IO.println "no client"
  | "recv-parts" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let c ← TCP.Socket.new; let _ ← c.connect (← s.getSockName)
    let p ← s.accept
    IO.sleep 80
    match p.result?.get with
    | some (.ok x) => do
      let _ ← c.send #["hello".toUTF8, "".toUTF8, " world".toUTF8]
      for n in [3, 100, 4] do
        let r ← x.recv? n.toUInt64
        IO.println s!"{n}: {← got r fun b => s!"{b.map String.fromUTF8!}"}"
        if n == 100 then discard <| c.shutdown
      try let r ← x.recv? 5; IO.println s!"after end: {← got r fun b => s!"{b.map (·.size)}"}" catch e => IO.println s!"threw {e}"
    | _ => IO.println "no client"
  | "send-nothing" => do
    let s ← TCP.Socket.new
    try let p ← s.send #[]; IO.println (← got p fun _ => "sent") catch e => IO.println s!"threw {e}"
  | "send-unconnected" => do
    let s ← TCP.Socket.new
    try let p ← s.send #["x".toUTF8]; IO.println (← got p fun _ => "sent") catch e => IO.println s!"threw {e}"
  | "cancel-accept" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let p ← s.accept; s.cancelAccept
    IO.println s!"{← st p}"
    let q ← s.accept; let c ← TCP.Socket.new; let _ ← c.connect (← s.getSockName)
    IO.println s!"{← got q fun _ => "client"}"
  | "listen-twice" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    try s.listen 5; IO.println "ok" catch e => IO.println s!"threw {e}"
  | "signal-between" => do
    let s ← Signal.mk 10 true
    let p ← s.next
    kill "USR1"; IO.println s!"first: {← st p} {p.result?.get}"
    kill "USR1"
    let q ← s.next
    IO.sleep 60; IO.println s!"sent before asking: {← st q}"
    kill "USR1"; IO.println s!"sent after asking: {← st q}"
    s.stop
  | "signal-cancel-repeating" => do
    let s ← Signal.mk 10 true
    let p ← s.next; s.cancel; IO.println s!"cancelled: {← st p}"
    let q ← s.next; kill "USR1"; IO.println s!"next: {← st q}"
  | "signal-cancel-once" => do
    let s ← Signal.mk 10 false
    let p ← s.next; s.cancel; IO.println s!"cancelled: {← st p}"
    let q ← s.next; kill "USR1"; IO.println s!"next: {← st q}"
    let r ← s.next; IO.println s!"after it came: {← st r}"
  | "signal-bad" => do
    try let s ← Signal.mk 99 true; let p ← s.next; IO.println s!"{← st p}" catch e => IO.println s!"threw {e}"
  | "signal-stop" => do
    let s ← Signal.mk 12 true
    let p ← s.next; s.stop; IO.println s!"{← st p}"
    let q ← s.next; IO.println s!"{← st q}"
  | "timer-0-repeating" => do
    let t ← Timer.mk 0 true
    for i in [0:3] do let p ← t.next; IO.sleep 40; IO.println s!"{i}: {← st p}"
  | "timer-repeating" => do
    let t ← Timer.mk 40 true
    for i in [0:3] do let p ← t.next; IO.sleep 10; let a ← st p; IO.sleep 50; IO.println s!"{i}: {a} {← st p}"
    t.cancel; let p ← t.next; IO.println s!"after cancel: {← st p}"; IO.sleep 60; IO.println s!"{← st p}"
    t.stop; let q ← t.next; IO.sleep 60; IO.println s!"after stop: {← st p} {← st q}"
  | "timer-once" => do
    let t ← Timer.mk 40 false
    let p ← t.next; IO.sleep 20; t.reset; IO.sleep 30; IO.println s!"reset: {← st p}"; IO.sleep 30; IO.println s!"{← st p}"
    let q ← t.next; IO.println s!"again: {← st q}"; t.reset; t.stop
    let u ← Timer.mk 40 false
    let r ← u.next; u.cancel; IO.println s!"cancelled: {← st r}"; let v ← u.next; IO.sleep 60; IO.println s!"{← st v}"
    let w ← Timer.mk 40 false; w.stop; let x ← w.next; IO.sleep 60; IO.println s!"stopped first: {← st x}"
  | "udp" => do
    let a ← UDP.Socket.new; a.bind addr
    let b ← UDP.Socket.new; b.bind addr
    let r ← a.recv 100
    try let r2 ← a.recv 100; IO.println s!"second recv: {← st r2}" catch e => IO.println s!"second recv threw {e}"
    let _ ← b.send #["da".toUTF8, "ta".toUTF8] (some (← a.getSockName))
    IO.println (← got r fun (d, from_) => s!"{String.fromUTF8! d} {from_.isSome}")
    let _ ← b.send #["long message".toUTF8] (some (← a.getSockName))
    let r ← a.recv 4; IO.println (← got r fun (d, _) => s!"{d.size}")
    let _ ← b.send #[] (some (← a.getSockName))
    let r ← a.recv 4; IO.println (← got r fun (d, _) => s!"{d.size}")
    try let r ← a.recv 0; let _ ← b.send #["x".toUTF8] (some (← a.getSockName)); IO.println (← got r fun (d, _) => s!"{d.size}") catch e => IO.println s!"recv 0 threw {e}"
  | "keepalive" => do
    let s ← TCP.Socket.new; s.bind addr
    for (e, d) in [((1 : Int8), (5 : UInt32)), (0, 0), (1, 0), (-1, 5), (1, 32768)] do
      try s.keepAlive e d; IO.println s!"{e} {d}: ok" catch x => IO.println s!"{e} {d}: threw {x}"
    s.noDelay; IO.println "nodelay ok"
  | "shutdown-twice" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let c ← TCP.Socket.new; let _ ← c.connect (← s.getSockName)
    IO.sleep 60
    let p ← c.shutdown
    IO.println (← got p fun _ => "shut down")
    try let q ← c.shutdown; IO.println s!"later: {← got q fun _ => "shut down"}" catch e => IO.println s!"later threw {e}"
  | "shutdown-unconnected" => do
    let c ← TCP.Socket.new
    try let q ← c.shutdown; IO.println s!"{← got q fun _ => "shut down"}" catch e => IO.println s!"threw {e}"
    try let q ← c.shutdown; IO.println s!"again: {← got q fun _ => "shut down"}" catch e => IO.println s!"again threw {e}"
  | "signal-bad-twice" => do
    let s ← Signal.mk 99 true
    for i in [0:2] do try let p ← s.next; IO.println s!"{i}: {← st p}" catch e => IO.println s!"{i}: threw {e}"
  | "connect-refused" => do
    let c ← TCP.Socket.new
    try let p ← c.connect (addr 1); IO.println (← got p fun _ => "connected") catch e => IO.println s!"threw {e}"
    try let p ← c.getPeerName; IO.println s!"peer {p.port}" catch e => IO.println s!"peer threw {e}"
  | "bind-taken" => do
    let s ← TCP.Socket.new; s.bind addr; s.listen 5
    let t ← TCP.Socket.new
    try t.bind (← s.getSockName); IO.println "bound" catch e => IO.println s!"threw {e}"
    try t.listen 5; IO.println "listens" catch e => IO.println s!"listen threw {e}"
  | "loop" => do
    let e (w : String) (x : IO String) : IO Unit := do try IO.println s!"{w}: {← x}" catch x => IO.println s!"{w}: threw {x}"
    e "alive" (do return s!"{← Loop.alive}")
    e "configure" (do Loop.configure { accumulateIdleTime := true, blockSigProfSignal := false }; return "done")
    let t ← Timer.mk 50 true
    let p ← t.next
    e "alive with a timer" (do return s!"{← Loop.alive}")
    let _ ← IO.wait p.result!
    t.stop
    IO.sleep 100
    e "alive after it" (do return s!"{← Loop.alive}")
  | "system" => do
    let e (w : String) (x : IO String) : IO Unit := do try IO.println s!"{w}: {← x}" catch x => IO.println s!"{w}: threw {x}"
    e "group" (do return s!"{(← System.osGetGroup 4123456).isSome}")
    e "chdir" (do System.chdir "/no/such"; return "ok")
    e "priority of none" (do return s!"{← System.osGetPriority 4123456}")
    e "set priority" (do System.osSetPriority 0 (-30); return "ok")
    e "getenv" (do return s!"{← System.osGetenv "NOPE_X"}")
    e "setenv" (do System.osSetenv "" "x"; return "ok")
    e "unsetenv" (do System.osUnsetenv ""; return "ok")
  | c => IO.println s!"no case {c}"
