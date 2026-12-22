/- opens a file again and again for 14 s: the longest time one took -/
def main' : IO Unit := do
  let mut worst := 0
  let mut at_ := 0
  let t0 ← IO.monoMsNow
  repeat
    let a ← IO.monoMsNow
    if a - t0 > 14000 then break
    IO.FS.writeFile "opened" "x"
    let b ← IO.monoMsNow
    if b - a > worst then
      worst := b - a
      at_ := a - t0
    IO.sleep 5
  IO.FS.writeFile "worst" s!"{worst} ms"
#eval main'
