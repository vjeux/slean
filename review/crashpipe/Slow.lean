/- fills the pipe of a program that reads only after 15 s, and ends with a few bytes still buffered,
the stream still held by a task -/
def main' : IO Unit := do
  let c ← IO.Process.spawn { cmd := "sh", args := #["-c", "sleep 15; cat > got"], stdin := .piped }
  let block := String.ofList (List.replicate 4096 'x')
  for _ in [0:16] do
    c.stdin.putStr block
  c.stdin.flush
  c.stdin.putStr "the last words"
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep 60000
    c.stdin.putStr "too late"
#eval main'
