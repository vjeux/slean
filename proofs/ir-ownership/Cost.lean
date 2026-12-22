import Main
open Own

/-- Times reading, finding a certificate and checking it, apart. -/
def cost (f : String) : IO Unit := do
  let mut fns : Array (Fn × String) := #[]
  let t0 ← IO.monoNanosNow
  let h ← IO.FS.Handle.mk f .read
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    if let .ok (g, _) := IrOwnership.pFn.run ((l.dropEndWhile (· == '\n')).toString.splitOn " ") then
      if g.stack.isEmpty && g.registers.isNone && g.claims.length == 0 then
        if let some fn := Dump.fn g then fns := fns.push (fn, g.name)
  let t1 ← IO.monoNanosNow
  let mut certs : Array (Fn × List (Nat × St)) := #[]
  let mut slow : Array (Nat × Nat × Nat × String) := #[]
  for (fn, name) in fns do
    let mut n := 0
    let a ← IO.monoNanosNow
    if let .ok c := explore fn then certs := certs.push (fn, c); n := c.length
    let b ← IO.monoNanosNow
    slow := slow.push (b - a, (blocksB fn.body).length, n, name)
  let t2 ← IO.monoNanosNow
  let mut yes := 0
  for (fn, c) in certs do
    if let .ok () := certified fn c then yes := yes + 1
  let t3 ← IO.monoNanosNow
  IO.println s!"{f}: {fns.size} functions; read {(t1 - t0) / 1000000} ms, certificates {(t2 - t1) / 1000000} ms, proved check {(t3 - t2) / 1000000} ms, yes {yes}"
  let s := (slow.qsort fun a b => a.1 > b.1).toList.take 6
  IO.println s!"  slowest certificates (µs, blocks, states): {s.map fun (a, b, n, g) => (a / 1000, b, n, g)}"

def main (as : List String) : IO Unit := as.forM cost
