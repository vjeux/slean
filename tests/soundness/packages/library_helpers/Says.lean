import Takes
import Std.Http.Data.Status
/-! A program that has both: the library's function, and the names `Takes` declared. -/
def main : IO Unit :=
  IO.println s!"{Std.Http.Status.reasonPhrase .ok} {Std.Http.Status.reasonPhrase._closed_4}"
