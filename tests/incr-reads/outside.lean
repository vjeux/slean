-- spec 043 FR3: a command that reaches outside Lean in any way is recorded so, whatever it asked for
-- or did there, and is never reused: elaborated again, it may say something else, and does there
-- again what it did. Each `-- reads:` line says so of the command after it (`outside`), or that it
-- reached nothing outside (`nothing outside`).
import Std.Time
open IO

-- reads: outside
#eval FS.createDirAll "outside/dir"

-- reads: outside
#eval FS.writeFile "outside/file.txt" "one"

-- reads: outside
#eval return (← FS.readFile "outside/file.txt").length

-- reads: outside
#eval show IO Unit from do
  let h ← FS.Handle.mk "outside/file.txt" .append
  h.putStr "two"

-- reads: outside
#eval System.FilePath.pathExists "outside/file.txt"

-- reads: outside
#eval System.FilePath.isDir "outside/dir"

-- reads: outside
#eval return (← System.FilePath.metadata "outside/file.txt").byteSize

-- reads: outside
#eval return (← System.FilePath.readDir "outside").size

-- reads: outside
#eval return (← FS.realPath "outside").fileName

-- reads: outside
#eval FS.rename "outside/file.txt" "outside/dir/file.txt"

-- reads: outside
#eval FS.removeFile "outside/dir/file.txt"

-- reads: outside
#eval FS.removeDirAll "outside"

-- reads: outside
#eval FS.withTempFile fun h _ => h.putStr "x"

-- reads: outside
#eval return (← getEnv "HOME").isSome

-- reads: outside
#eval return (← currentDir).fileName.isSome

-- reads: outside
#eval return (← appPath).fileName.isSome

-- reads: outside
#eval return (← Process.getPID) != 0

-- reads: outside
#eval return (← Process.output { cmd := "true" }).exitCode

-- reads: outside
#eval return (← monoMsNow) != 0

-- reads: outside
#eval return (← monoNanosNow) != 0

-- reads: outside
#eval return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val != 0

-- reads: outside
#eval return (← getRandomBytes 4).size

-- reads: outside
#eval return (← rand 0 9) != 10

-- reads: outside
#eval setRandSeed 5

-- reads: outside
#eval (dbgTrace "outside" fun _ => 1 : Nat)

-- reads: nothing outside
#eval show IO Unit from do
  let r ← mkRef 0
  r.modify (· + 1)
  println s!"{← r.get}"

-- reads: nothing outside
#eval return (← asTask (pure 5)).get.toOption

-- reads: nothing outside
theorem t (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

-- reads: nothing outside
example (xs : List Nat) : (xs ++ []).length = xs.length := by simp

-- reads: nothing outside
#print axioms t

/-! What a command gives an extension for its section alone. -/

-- reads: nothing outside
local notation "of_this_section" => 42

-- reads: nothing outside
local macro_rules | `(of_this_section) => `(43)

-- reads: nothing outside
attribute [local simp] Nat.add_comm
