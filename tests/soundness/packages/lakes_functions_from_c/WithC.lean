module
public import Lean
public import Lake
import all Lake.Build.Run
public section

@[extern "with_c_add"] opaque add (a b : UInt32) : UInt32

/-- As Lake's own function has it, a time in milliseconds. -/
def expected (ms : Nat) : String := s!"{ms / 1000}s"

@[noinline] def past : Nat := 2^70

def times (l : List Nat) : List String := l.map Lake.Monitor.reportJob.formatTime

/-! A function that C code would call, and what calls that. -/
@[export with_c_time] def time (ms : Nat) : String := Lake.Monitor.reportJob.formatTime ms
@[extern "with_c_time"] def timeByC (ms : Nat) : String := Lake.Monitor.reportJob.formatTime ms

/-! What the library's initializer sets, and a function that it keeps. -/
initialize set : String ← pure (Lake.Monitor.reportJob.formatTime past)
initialize kept : IO.Ref (Nat → String) ← IO.mkRef Lake.Monitor.reportJob.formatTime

theorem times_past : times [past] = [expected past] := by simp [times, expected, past, Lake.Monitor.reportJob.formatTime]
theorem timeByC_past : timeByC past = expected past := by simp [timeByC, expected, past, Lake.Monitor.reportJob.formatTime]
