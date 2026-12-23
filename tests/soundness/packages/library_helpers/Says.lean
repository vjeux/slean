import Takes
import Std.Http.Data.Status
/-! A program that has the library's function, and imports a module that declared its helpers' names. -/
def main : IO Unit :=
  IO.println (Std.Http.Status.reasonPhrase .ok)
