-- min-lean: 4.36.0 (before, stock Lean makes the array before it looks at the size, up to 1 TiB of it)
import Std.Internal.UV.System
/-! More random bytes than libuv gives at once (stock's src/runtime/uv/system.cpp): refused, and no array is made for
them. The sizes it gives: `uv_system`. -/
open Std.Internal.UV.System
def main : IO Unit := do
  for n in [2147483648, 4294967296, 1099511627776, 18446744073709551615] do
    try
      let p ← random n
      match ← IO.wait p.result! with
      | .ok a => IO.println s!"random {n}: {a.size} bytes"
      | .error e => IO.println s!"random {n}: failed: {e}"
    catch e => IO.println s!"random {n}: error {e}"

#eval main
