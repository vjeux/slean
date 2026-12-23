-- min-lean: 4.36.0 (`waitAcceptable` is new there; before, a second `accept` while one waits stops stock Lean's event loop)
import Std.Internal.UV
/-! Waiting for a connection without taking it, and a second request while the first one waits (stock's
src/runtime/uv/tcp.cpp and udp.cpp): what `uv_sockets` leaves out, which every version runs. -/
open Std.Internal.UV Std.Net
def within (ms : Nat) {α : Type} [Nonempty α] (p : IO.Promise α) : IO (Option α) := do
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) < t0 + ms do
    if ← IO.hasFinished p.result? then return ← IO.wait p.result?
    IO.sleep 1
  if ← IO.hasFinished p.result? then IO.wait p.result? else return none
def answer {α : Type} [Nonempty α] (what : String) (act : IO (IO.Promise (Except IO.Error α))) (f : α → String) : IO Unit := do
  match ← act.toBaseIO with
  | .error e => IO.println s!"{what}: error {e}"
  | .ok p => match ← within 3000 p with
    | none => IO.println s!"{what}: nothing"
    | some (.error e) => IO.println s!"{what}: failed: {e}"
    | some (.ok a) => IO.println s!"{what}: {f a}"
def u (_ : Unit) := "()"
def taken (s : TCP.Socket) : IO Unit := do
  match ← s.tryAccept.toBaseIO with
  | .ok (.ok a) => IO.println s!"tryAccept: {a.isSome}"
  | .ok (.error e) | .error e => IO.println s!"tryAccept: {e}"
def tcp (at' : SocketAddress) : IO Unit := do
  let s ← TCP.Socket.new
  answer "waitAcceptable of a new one" s.waitAcceptable u
  s.bind at'
  let name ← s.getSockName
  answer "waitAcceptable before listening" s.waitAcceptable u
  s.listen 16
  -- a second request while an accept waits
  let p ← s.accept
  answer "a second accept" s.accept (fun _ => "a socket")
  answer "a second waitAcceptable" s.waitAcceptable u
  let c ← TCP.Socket.new
  answer "connect" (c.connect name) u
  IO.println s!"accepted: {(← within 3000 p).isSome}"
  -- a connection nobody waits for, then one somebody waits for without taking it
  let c ← TCP.Socket.new
  answer "connect" (c.connect name) u
  IO.sleep 20
  answer "waitAcceptable" s.waitAcceptable u
  answer "waitAcceptable" s.waitAcceptable u
  answer "accept" s.accept (fun _ => "a socket")
  let p ← s.waitAcceptable
  answer "accept beside it" s.accept (fun _ => "a socket")
  let c ← TCP.Socket.new
  answer "connect" (c.connect name) u
  IO.println s!"acceptable: {(← within 3000 p).isSome}"
  taken s
  taken s
  let p ← s.waitAcceptable
  s.cancelAccept
  IO.println s!"after a cancel: {← IO.hasFinished p.result?}"
def main : IO Unit := do
  for (ip, name) in [(SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 }, "IPv4"),
      (.v6 { addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 1, port := 0 }, "IPv6")] do
    IO.println s!"== TCP, {name}"
    tcp ip
  IO.println "== UDP"
  answer "recv 0" ((← UDP.Socket.new).recv 0) (fun _ => "?")

#eval main
