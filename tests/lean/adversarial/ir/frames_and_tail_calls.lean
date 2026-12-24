/-!
Adversarial IR test (spec 046 FR10, spec 015 FR25): two functions that call each other in tail position, each making an
object that only a function it calls reads, so that compiled code keeps it in its frame. The tail calls are still jumps, as in
stock Lean's C under a C compiler: 30 million rounds run in constant stack. (perf-kernel's program: up to 1.11.0 slean's
program ended with a stack overflow, where stock prints 77357127.)
-/

structure P where
  x : Nat
  y : Nat

@[noinline] def look (p : @& P) : UInt64 := (p.x * 3 + p.y % 5).toUInt64

@[noinline] def big (p : @& P) (k : UInt64) : UInt64 :=
  let a := look p; let b := look p + k; let c := look p * a; let d := look p + b; let e := look p + c
  let f := look p + d; let g := look p + e; let h := look p + f; let i := look p + g
  a + b + c + d + e + f + g + h + i

mutual
@[noinline] partial def ping (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else
    let r := big ⟨n.toNat % 100, acc.toNat % 100⟩ n
    pong (n - 1) (acc + r % 7) (r * 3) (r + 1)
@[noinline] partial def pong (n acc r s : UInt64) : UInt64 :=
  if n == 0 then acc else
    let t := big ⟨n.toNat % 100, acc.toNat % 100⟩ s
    ping (n - 1) (acc + r % 3 + s % 5 + t % 2)
end

def main : IO Unit := do
  IO.println s!"{ping 1000 0} {ping 30000000 0}"
