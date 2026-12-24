module
public import Lake
import all Lake.Build.Run
public section

def beside (n : Nat) : Nat := n + 1

/-! Lake's function once more, by the name that it has in C. -/
@[extern "l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime"]
def timeByName (ms : Nat) : String := Lake.Monitor.reportJob.formatTime ms

@[noinline] def long : Nat := 2^70
def should : String := s!"{long / 1000}s"

theorem timeByName_long : timeByName long = should := by simp [timeByName, long, should, Lake.Monitor.reportJob.formatTime]
