import Lean
/-! How a format is put together: a program can take one apart, though its text is the same. Each arm of `formatFnBody` and `formatDecl`, and
`Level.format`. -/
open Lean IR
def parts : Std.Format → String
  | .nil => "nil" | .line => "line" | .align f => s!"align {f}" | .text s => s!"\"{s}\"" | .nest n f => s!"(nest {n} {parts f})"
  | .append a b => s!"({parts a} ++ {parts b})" | .group f _ => s!"(group {parts f})" | .tag n f => s!"(tag {n} {parts f})"
def x (n : Nat) : VarId := ⟨n⟩
def info (n : Name) : CtorInfo := { name := n, cidx := 1, size := 2, usize := 0, ssize := 8 }
def ret : FnBody := .ret (.var (x 1))
def noInfo : DeclInfo := by first | exact {} | exact { maxJp := 0, maxVar := 0 }
def bodies : List FnBody := [
  .vdecl (x 2) .object (.fap `g #[.var (x 1), .erased]) ret, .vdecl (x 2) (.struct none #[.uint8, .object]) (.lit (.str "a\nb")) ret,
  .jdecl ⟨3⟩ #[] ret ret, .jdecl ⟨3⟩ #[{ x := x 1, borrow := true, ty := .tobject }, { x := x 4, borrow := false, ty := .usize }] (.jmp ⟨3⟩ #[]) (.jmp ⟨3⟩ #[.erased]),
  .set (x 1) 0 (.var (x 2)) ret, .uset (x 1) 3 (x 2) ret, .sset (x 1) 3 8 (x 2) .uint32 ret, .setTag (x 1) 4 ret,
  .inc (x 1) 1 true false ret, .inc (x 1) 2 false true ret, .dec (x 1) 1 true false ret, .dec (x 1) 18446744073709551617 true false ret, .del (x 1) ret,
  .case `T (x 1) .object #[], .case `T (x 1) .object #[.default ret], .case `T (x 1) .uint8 #[.ctor (info `a) ret, .ctor (info `b.c) (.del (x 1) .unreachable), .default .unreachable],
  .case .anonymous (x 1) .object #[.default (.case `T (x 2) .object #[.default ret, .default ret])], .unreachable]
#eval for b in bodies do
  IO.println (parts (formatFnBody b))
  IO.println (parts (formatFnBody b 0))
  IO.println (parts (formatFnBodyHead b))
  IO.println s!"{b}"
#eval for d in [Decl.fdecl `f #[{ x := x 1, borrow := false, ty := .object }] .object bodies[15]! noInfo, .fdecl .anonymous #[] .erased ret noInfo, .extern `h #[] .float { entries := [] }] do
  IO.println (parts (formatDecl d))
  IO.println (parts (formatDecl d 18446744073709551616))
#eval IO.println (parts (Log.format #[.step `x #[.fdecl `f #[] .object bodies[15]! noInfo], .message "m", .step `y #[]]))
#eval for l in [Level.max (.param `u) (.succ .zero), .imax (.max (.param `u) (.mvar ⟨`m⟩)) (.succ (.succ (.param `v))), .succ (.max .zero (.param `u)), .zero] do
  IO.println (parts (Level.format l true fun _ => none))
  IO.println (parts (Level.format l false fun m => if m.name == `m then some 3 else none))
/-- The same by a program of its own, whose code is compiled. -/
def main : IO Unit := do
  for b in bodies do IO.println (parts (formatFnBody b))
  for l in [Level.max (.param `u) (.succ .zero), .imax .zero (.param `u)] do IO.println (parts (Level.format l true fun _ => none))
