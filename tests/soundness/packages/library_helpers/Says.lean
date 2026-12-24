import Takes
import Std.Http.Data.Status
/-! A program that has both: the library's function, and one that calls what `Takes` declares under a name of its strings. -/
def main : IO Unit :=
  IO.println s!"{Std.Http.Status.reasonPhrase .ok} {Takes.fourth}"
