/-!
Adversarial IR test (spec 010 FR1), as a program: `lean_io_prim_handle_is_eof`, which Lean's runtime has until v4.35 and no
declaration of its library names, so that only a program's own `@[extern]` calls it. It's C's `feof`: true from the read that
met the end until the next one, and never after `getLine` or a read of nothing, which forget the end again.
-/

@[extern "lean_io_prim_handle_is_eof"] opaque isEof (h : @& IO.FS.Handle) : BaseIO Bool

def main : IO Unit := do
  let (h, path) ← IO.FS.createTempFile
  h.putStr "one\ntwo\nthree"
  h.flush
  IO.println s!"written: {← isEof h}"
  let h ← IO.FS.Handle.mk path .read
  IO.println s!"opened: {← isEof h}"
  for _ in [0:4] do
    let line ← h.getLine
    IO.println s!"{repr line}: {← isEof h}"
  for sizes in [[13, 13], [14, 1], [100, 100], [5, 100, 1, 1]] do
    h.rewind
    for size in sizes do
      let bytes ← h.read size.toUSize
      IO.println s!"{bytes.size} of {size}: {← isEof h}"
  IO.FS.removeFile path
