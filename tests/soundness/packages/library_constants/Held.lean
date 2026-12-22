/-! Constants of unboxed types, which the library computes as it is loaded. -/

initialize held : IO.Ref UInt32 ← IO.mkRef 5
def atLoad : UInt32 := unsafe unsafeBaseIO held.get

initialize byte : UInt8 ← return 9
initialize short : UInt16 ← return 300
initialize flag : Bool ← return true
initialize letter : Char ← return 'q'
initialize half : Float ← return 2.5
