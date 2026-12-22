import Std.Internal.UV
/-! TCP and UDP sockets and name lookups (stock's src/runtime/uv/tcp.cpp, udp.cpp and dns.cpp over libuv), all on
the loopback interface: every operation on a socket that is nothing yet, bound, listening, connected or shut down,
one twice, the sizes and options at the ends of their ranges, more data than the kernel holds, and names that need no
server to look up. -/
open Std.Internal.UV Std.Net
def within (ms : Nat) {α : Type} [Nonempty α] (p : IO.Promise α) : IO (Option α) := do
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) < t0 + ms do
    if ← IO.hasFinished p.result? then return ← IO.wait p.result?
    IO.sleep 1
  if ← IO.hasFinished p.result? then IO.wait p.result? else return none
def addr (a : SocketAddress) (port : Bool := false) : String :=
  let ip := match a.ipAddr with | .v4 a => toString a | .v6 a => toString a
  if port then s!"{ip} {a.port}" else s!"{ip} {decide (a.port > 0)}"
def ask {α : Type} (what : String) (act : IO α) (f : α → String) : IO (Option α) := do
  match ← act.toBaseIO with
  | .ok a => IO.println s!"{what}: {f a}"; return some a
  | .error e => IO.println s!"{what}: error {e}"; return none
def ask' {α : Type} (what : String) (act : IO α) (f : α → String) : IO Unit := discard (ask what act f)
def answer {α : Type} [Nonempty α] (what : String) (act : IO (IO.Promise (Except IO.Error α))) (f : α → String) (ms : Nat := 3000) : IO (Option α) := do
  match ← act.toBaseIO with
  | .error e => IO.println s!"{what}: error {e}"; return none
  | .ok p => match ← within ms p with
    | none => IO.println s!"{what}: nothing"; return none
    | some (.error e) => IO.println s!"{what}: failed: {e}"; return none
    | some (.ok a) => IO.println s!"{what}: {f a}"; return some a
def answer' {α : Type} [Nonempty α] (what : String) (act : IO (IO.Promise (Except IO.Error α))) (f : α → String) (ms : Nat := 3000) : IO Unit := discard (answer what act f ms)
def u (_ : Unit) := "()"
def bytes (o : Option ByteArray) : String := match o with
  | none => "end"
  | some b => if b.size ≤ 40 then s!"{b.size} {b}" else s!"{b.size} {hash b}"
def lo4 (port : UInt16) : SocketAddress := .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port }
def lo6 (port : UInt16) : SocketAddress := .v6 { addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 1, port }
def big (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0 : n] do b := b.push (UInt8.ofNat (i * i + i / 251))
  return b
def tcp (lo : UInt16 → SocketAddress) : IO Unit := do
  let s ← TCP.Socket.new
  -- everything on a socket that is nothing yet
  ask' "name of a new one" s.getSockName addr
  ask' "peer of a new one" s.getPeerName addr
  ask' "noDelay" s.noDelay u
  for (on, d) in [((1 : Int8), (5 : UInt32)), (0, 5), (1, 0), (-1, 100000), (1, 4294967295)] do ask' s!"keepAlive {on} {d}" (s.keepAlive on d) u
  answer' "recv" (s.recv? 10) bytes
  answer' "recv 0" (s.recv? 0) bytes
  answer' "waitReadable" s.waitReadable toString
  ask' "cancelRecv" s.cancelRecv u
  answer' "send" (s.send #["abc".toUTF8]) u
  answer' "send nothing" (s.send #[]) u
  answer' "shutdown" s.shutdown u
  answer' "accept" s.accept (fun _ => "a socket")
  ask' "tryAccept" s.tryAccept (fun r => match r with | .ok (some _) => "some" | .ok none => "none" | .error e => s!"{e}")
  answer' "waitAcceptable" s.waitAcceptable u
  ask' "cancelAccept" s.cancelAccept u
  -- a server
  ask' "bind" (s.bind (lo 0)) u
  ask' "bind again" (s.bind (lo 0)) u
  let some name ← ask "name" s.getSockName addr | return
  ask' "listen" (s.listen 16) u
  ask' "listen again" (s.listen 16) u
  ask' "tryAccept" s.tryAccept (fun r => match r with | .ok (some _) => "some" | .ok none => "none" | .error e => s!"{e}")
  let t ← TCP.Socket.new
  ask' "bind to its address" (t.bind name) u
  ask' "listen there" (t.listen 16) u
  answer' "a closed port" ((← TCP.Socket.new).connect (lo 1)) u
  -- a connection, the accept first
  let p ← s.accept
  answer' "a second accept" s.accept (fun _ => "a socket")
  answer' "a second waitAcceptable" s.waitAcceptable u
  let c ← TCP.Socket.new
  answer' "connect" (c.connect name) u
  answer' "connect again" (c.connect name) u
  let some (.ok d) ← within 3000 p | IO.println "not accepted"; return
  ask' "names" (do return (addr (← c.getSockName), addr (← c.getPeerName), (← c.getPeerName) == name, (← c.getSockName) == (← d.getPeerName), (← d.getSockName) == name)) (fun x => s!"{x}")
  ask' "noDelay" c.noDelay u
  for (on, x) in [((1 : Int8), (5 : UInt32)), (0, 5), (1, 0), (-1, 32767), (1, 32768), (1, 4294967295)] do ask' s!"keepAlive {on} {x}" (c.keepAlive on x) u
  let r ← d.recv? 100
  answer' "a second recv" (d.recv? 100) bytes
  answer' "recv 0" (d.recv? 0) bytes
  answer' "a second waitReadable" d.waitReadable toString
  answer' "send" (c.send #["hello ".toUTF8, ByteArray.empty, "world".toUTF8]) u
  IO.println s!"received: {match ← within 3000 r with | some (.ok b) => bytes b | some (.error e) => s!"{e}" | none => "nothing"}"
  answer' "send" (d.send #["0123456789".toUTF8]) u
  answer' "waitReadable" c.waitReadable toString
  for n in [(1 : UInt64), 3, 100] do answer' s!"recv {n}" (c.recv? n) bytes
  answer' "send empty" (d.send #[ByteArray.empty, ByteArray.empty]) u
  answer' "nothing there" (c.recv? 10) bytes (ms := 30)
  answer' "still waiting" (c.recv? 10) bytes (ms := 30)
  ask' "cancelRecv" c.cancelRecv u
  ask' "cancelRecv" c.cancelRecv u
  -- more than the kernel's buffers hold
  let data := big 8000000
  let p ← c.send #[data, data.extract 0 1000003]
  let mut got := ByteArray.empty
  let mut reads := 0
  while got.size < 9000003 do
    match ← within 3000 (← d.recv? 65536) with
    | some (.ok (some b)) => got := got ++ b; reads := reads + 1
    | some (.ok none) => IO.println "an early end"; break
    | some (.error e) => IO.println s!"{e}"; break
    | none => IO.println "stuck"; break
  IO.println s!"{got.size} {got == data ++ data.extract 0 1000003} {decide (reads ≥ 100)} {(← within 3000 p).isSome}"
  -- the end of one direction, then of the other
  answer' "shutdown" c.shutdown u
  answer' "shutdown again" c.shutdown u
  answer' "send after it" (c.send #["x".toUTF8]) u
  answer' "waitReadable at the end" d.waitReadable toString
  answer' "recv at the end" (d.recv? 10) bytes
  answer' "recv at the end again" (d.recv? 10) bytes
  answer' "the other way" (d.send #["still open".toUTF8]) u
  answer' "recv" (c.recv? 10) bytes
  answer' "shutdown" d.shutdown u
  answer' "recv" (c.recv? 10) bytes
  -- a connection nobody waits for, then one somebody waits for without taking it
  let c ← TCP.Socket.new
  answer' "connect" (c.connect name) u
  IO.sleep 20
  answer' "waitAcceptable" s.waitAcceptable u
  answer' "waitAcceptable" s.waitAcceptable u
  answer' "accept" s.accept (fun _ => "a socket")
  let p ← s.waitAcceptable
  let c2 ← TCP.Socket.new
  answer' "connect" (c2.connect name) u
  IO.println s!"{(← within 3000 p).isSome}"
  ask' "tryAccept" s.tryAccept (fun r => match r with | .ok (some _) => "some" | .ok none => "none" | .error e => s!"{e}")
  ask' "tryAccept" s.tryAccept (fun r => match r with | .ok (some _) => "some" | .ok none => "none" | .error e => s!"{e}")
  let p ← s.accept
  ask' "cancelAccept" s.cancelAccept u
  IO.println s!"{← IO.hasFinished p.result?}"
  -- a socket of the other family
  let o ← TCP.Socket.new
  ask' "bind to the other family" (o.bind (if (lo 0).family == .ipv4 then lo6 0 else lo4 0)) u
  answer' "connect across families" (o.connect name) u
def udp (lo : UInt16 → SocketAddress) : IO Unit := do
  let s ← UDP.Socket.new
  ask' "name of a new one" s.getSockName addr
  ask' "peer of a new one" s.getPeerName addr
  ask' "setBroadcast" (s.setBroadcast true) u
  ask' "setTTL" (s.setTTL 5) u
  ask' "setMulticastTTL" (s.setMulticastTTL 5) u
  ask' "setMulticastLoop" (s.setMulticastLoop true) u
  answer' "send nowhere" (s.send #["x".toUTF8] none) u
  answer' "send nothing" (s.send #[] none) u
  answer' "recv 0" (s.recv 0) (fun _ => "?")
  ask' "bind" (s.bind (lo 0)) u
  ask' "bind again" (s.bind (lo 0)) u
  let some name ← ask "name" s.getSockName addr | return
  let c ← UDP.Socket.new
  let show' := fun ((b, a) : ByteArray × Option SocketAddress) => s!"{bytes (some b)} {a.map addr}"
  let r ← s.recv 100
  answer' "a second recv" (s.recv 100) show'
  answer' "a second waitReadable" s.waitReadable u
  answer' "send" (c.send #["hello ".toUTF8, "world".toUTF8] (some name)) u
  IO.println s!"received: {match ← within 3000 r with | some (.ok b) => show' b | some (.error e) => s!"{e}" | none => "nothing"}"
  answer' "send empty" (c.send #[ByteArray.empty] (some name)) u
  answer' "recv it" (s.recv 100) show'
  answer' "send 11" (c.send #["hello world".toUTF8] (some name)) u
  answer' "waitReadable" s.waitReadable u
  answer' "recv 10 of 11" (s.recv 10) show'
  answer' "send 10" (c.send #["0123456789".toUTF8] (some name)) u
  answer' "recv 10 of 10" (s.recv 10) show'
  answer' "send too much" (c.send #[big 70000] (some name)) u
  answer' "send 60000" (c.send #[big 60000] (some name)) u
  answer' "recv" (s.recv 65536) show'
  answer' "nothing there" (s.recv 10) show' (ms := 30)
  ask' "cancelRecv" s.cancelRecv u
  ask' "cancelRecv" s.cancelRecv u
  -- connected
  ask' "connect" (c.connect name) u
  ask' "connect again" (c.connect name) u
  ask' "peer" (do return (← c.getPeerName) == name) toString
  answer' "send to its peer" (c.send #["to the peer".toUTF8] none) u
  answer' "recv" (s.recv 100) show'
  answer' "send to another" (c.send #["x".toUTF8] (some name)) u
  -- options, their ranges
  for t in [(0 : UInt32), 1, 255, 256, 4294967295] do
    ask' s!"setTTL {t}" (s.setTTL t) u
    ask' s!"setMulticastTTL {t}" (s.setMulticastTTL t) u
  for b in [true, false] do
    ask' s!"setBroadcast {b}" (s.setBroadcast b) u
    ask' s!"setMulticastLoop {b}" (s.setMulticastLoop b) u
  let m4 : IPAddr := .v4 (IPv4Addr.ofParts 224 0 0 251)
  let m6 : IPAddr := .v6 (IPv6Addr.ofParts 0xff02 0 0 0 0 0 0 0xfb)
  let l4 : IPAddr := .v4 (IPv4Addr.ofParts 127 0 0 1)
  let l6 : IPAddr := .v6 (IPv6Addr.ofParts 0 0 0 0 0 0 0 1)
  for (n, a) in [("m4", m4), ("m6", m6), ("l4", l4)] do
    for (k, i) in [("none", none), ("l4", some l4), ("l6", some l6), ("m4", some m4)] do
      for m in [(1 : UInt8), 0, 0, 2] do ask' s!"setMembership {n} {k} {m}" (s.setMembership a i m) u
  for (n, a) in [("l4", l4), ("l6", l6), ("m4", m4)] do ask' s!"setMulticastInterface {n}" (s.setMulticastInterface a) u
  -- two sockets on one address
  let t ← UDP.Socket.new
  ask' "bind to the same address" (t.bind name) u
def dns : IO Unit := do
  let ips (a : Array IPAddr) := s!"{a.map fun | .v4 a => toString a | .v6 a => toString a}"
  for h in ["127.0.0.1", "::1", "localhost", "", "no such host", "a\x00b", "é", "127.1", "0x7f.1", "".pushn 'a' 256, "fe80::1%lo", "FE80::1", "::ffff:1.2.3.4"] do
    for f in [(0 : UInt8), 1, 2, 3] do answer' s!"getAddrInfo {h.quote} {f}" (DNS.getAddrInfo h "" f) ips (ms := 20000)
  for s in ["80", "http", "domain", "no-such-service", "0", "65535", "65536", "-1", "a b", "\x00"] do
    answer' s!"getAddrInfo service {s.quote}" (DNS.getAddrInfo "127.0.0.1" s 1) ips (ms := 20000)
  for a in [lo4 80, lo6 53, lo4 0, lo4 1] do
    answer' s!"getNameInfo {addr a true}" (DNS.getNameInfo a) (fun (h, s) => s!"{h} {s}") (ms := 20000)
def main : IO Unit := do
  IO.println "== TCP, IPv4"; tcp lo4
  IO.println "== TCP, IPv6"; tcp lo6
  IO.println "== UDP, IPv4"; udp lo4
  IO.println "== UDP, IPv6"; udp lo6
  IO.println "== names"; dns

#eval main
