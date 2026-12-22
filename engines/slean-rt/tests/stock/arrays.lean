/-! What stock Lean's array functions give, for slean-rt's tests/array_as_stock.rs. -/

def some' (l : List String) : String := "[" ++ ", ".intercalate (l.map fun s => s!"Some({s})") ++ "]"
def list (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

def main : IO Unit := do
  for n in [0, 1, 2, 5, 33] do
    let elems := (List.range n).map (· * 7 % 256)
    let arr := Array.mk elems
    IO.println s!"{n}: array_mk {some' (arr.foldr (fun x l => toString x :: l) [])}"
    IO.println s!"{n}: array_to_list {some' (arr.toList.map toString)}"
    IO.println s!"{n}: mk_array {some' ((Array.replicate n 42).toList.map toString)}"
    let ba := ByteArray.mk (arr.map (·.toUInt8))
    IO.println s!"{n}: byte_array_mk {list ((List.range ba.size).map fun i => toString ba[i]!)}"
    IO.println s!"{n}: byte_array_data {some' (ba.data.toList.map toString)}"
    IO.println s!"{n}: byte_array_hash {hash ba}"
    let fa := FloatArray.mk ((Array.range n).map fun i => i.toFloat * 1.5 - 3.0)
    IO.println s!"{n}: float_array_mk {list ((List.range fa.size).map fun i => toString (fa.get! i).toBits)}"
    IO.println s!"{n}: float_array_data {list (fa.data.toList.map fun x => toString x.toBits)}"
  let arrays : List (List UInt8) := [[], [97], [97, 98], [98], [255], [97, 98, 99]]
  for x in arrays do
    for y in arrays do
      let (a, b) := (ByteArray.mk ⟨x⟩, ByteArray.mk ⟨y⟩)
      let order := match compare a b with | .lt => 0 | .eq => 1 | .gt => 2
      IO.println s!"{list (x.map toString)} {list (y.map toString)}: lt {decide (a < b)} compare {order}"
