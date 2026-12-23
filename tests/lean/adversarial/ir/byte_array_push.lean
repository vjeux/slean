-- spec 015 FR53: `ByteArray.push`, which compiled code runs inline when the array is exclusive and
-- has room: in place (an array made with room), grown (an array without), and copied (a shared
-- array, which keeps its bytes).
@[noinline] def pushAll (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut ba := ba
  for i in [0:n] do
    ba := ba.push (i % 251).toUInt8
  return ba

@[noinline] def pushOne (ba : ByteArray) (b : UInt8) : ByteArray := ba.push b

def main : IO Unit := do
  let a := pushAll (ByteArray.emptyWithCapacity 16) 10
  IO.println s!"room: {a.size} {a.toList}"
  let b := pushAll ByteArray.empty 1000
  IO.println s!"grown: {b.size} {b.get! 0} {b.get! 250} {b.get! 251} {b.get! 999}"
  let c := ByteArray.mk #[1, 2, 3]
  let d := pushOne c 4
  IO.println s!"shared: {c.toList} {d.toList}"
  let e := pushOne (pushOne (pushOne ByteArray.empty 255) 0) 128
  IO.println s!"bytes: {e.toList}"

#eval main
