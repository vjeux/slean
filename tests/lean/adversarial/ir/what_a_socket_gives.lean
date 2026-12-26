import Std.Internal.UV.UDP
import Std.Net
import Lean.Data.Json
/-! spec 016 FR18: the pair that `UDP.Socket.recv` gives has the number 1, as its runtime makes it, where a pair's is 0. Here it goes
whole to the library's one function for all pairs, not to a copy of it for these types. -/
open Std.Internal.UV Std.Net
@[noinline] def talk : IO (ByteArray × Option SocketAddress) := do
  let a ← UDP.Socket.new
  a.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  let b ← UDP.Socket.new
  let received ← a.recv 100
  let sent ← b.send #["hello".toUTF8] (some (← a.getSockName))
  discard <| IO.ofExcept (← IO.wait sent.result!)
  IO.ofExcept (← IO.wait received.result!)
instance : Repr ByteArray := ⟨fun b _ => s!"{b}"⟩
instance : ToString SocketAddress := ⟨fun _ => "an address"⟩
instance : Repr SocketAddress := ⟨fun _ _ => "an address"⟩
instance : Hashable SocketAddress := ⟨fun _ => 7⟩
instance : BEq SocketAddress := ⟨fun _ _ => true⟩
instance : Lean.ToJson ByteArray := ⟨fun b => Lean.toJson b.size⟩
instance : Lean.ToJson SocketAddress := ⟨fun _ => "an address"⟩
@[noinline, nospecialize] def text {γ} [ToString γ] (x : γ) : String := toString x
@[noinline, nospecialize] def shown {γ} [Repr γ] (x : γ) : String := (repr x).pretty
@[noinline, nospecialize] def hashed {γ} [Hashable γ] (x y : γ) : Bool := hash x == hash y
@[noinline, nospecialize] def equal {γ} [BEq γ] (x y : γ) : Bool := x == y
@[noinline, nospecialize] def json {γ} [Lean.ToJson γ] (x : γ) : String := (Lean.toJson x).compress
def main : IO Unit := do
  let x ← talk
  let y := ("hello".toUTF8, some (.v4 ⟨.ofParts 127 0 0 1, 1⟩))
  IO.println s!"{text x} {text [x]} {text #[x]} {text (some x)}"
  IO.println s!"{shown x} {shown [x]} {shown #[x]} {shown (some x)}"
  IO.println s!"{hashed x y} {hashed [x] [y]} {equal x y} {equal [x] [y]} {equal (x, 1) (y, 2)}"
  IO.println s!"{json x} {json [x]}"
  IO.println s!"{(x.map (·.size) (·.isSome))} {text x.swap} {([x].unzip).1} {text (x.1, x)}"
  let z := { x with fst := "bye".toUTF8 }
  IO.println s!"{text z} {equal z y}"
