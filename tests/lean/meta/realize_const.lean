import Lean
open Lean Meta

/-! realizeConst against Lean: a realized auxiliary constant becomes available (and a second
call finds it on the branch), a realization that does not add the constant reports Lean's error,
and equation lemmas realized on demand. -/

def foo := 1

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval show MetaM Unit from do
  realizeConst ``foo `foo.myAux do
    addDecl <| .defnDecl {
      name := `foo.myAux, levelParams := [], type := mkConst ``Nat, value := mkNatLit 42,
      hints := .abbrev, safety := .safe }
  IO.println s!"realized: {(← getEnv).contains `foo.myAux}"
  realizeConst ``foo `foo.myAux (throwError "not run again")
  IO.println "second call ok"

#eval show MetaM Unit from do
  try
    realizeConst ``foo `foo.missing (pure ())
  catch e => IO.println s!"error: {← e.toMessageData.toString}"

#check @fib.eq_3
