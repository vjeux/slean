import Lean
/-! spec 002 FR36: the compiler's pass that counts references asks for code that has no counts yet. Given some that has, by a program that calls
the pass itself, Lean reports `unreachable!` where the pass looks through the code and once more where it rewrites it, and goes on after each. -/
open Lean Compiler LCNF

def declOf (code : Code .impure) : Decl .impure :=
  { name := `f, levelParams := [], type := .const ``Nat [], params := #[], value := .code code, inlineAttr? := none }

def shown : Code .impure → String
  | .jmp f as => s!"a jump to {f.name} with {as.size} arguments"
  | .unreach .. => "unreachable"
  | .inc .. => "inc"
  | .dec .. => "dec"
  | .del .. => "del"
  | .setTag .. => "setTag"
  | .let _ k => "a let, then " ++ shown k
  | _ => "something else"

def say (what : String) (code : Code .impure) : CoreM Unit := CompilerM.run (phase := .impure) do
  try
    let all ← runExplicitRc #[declOf code]
    logInfo m!"{what}: {all.map fun d => match d.value with | .code c => shown c | _ => "no code"}"
  catch e => logInfo m!"{what} throws: {e.toMessageData}"

def none' : Code .impure := .unreach (.const ``Nat [])
#eval say "code without counts" none'
#eval say "inc" (.inc ⟨`x⟩ 3 false true none')
#eval say "del" (.del ⟨`x⟩ none')
#eval say "setTag" (.setTag ⟨`x⟩ 1 none')
#eval say "inc below a let" (.let { fvarId := ⟨`z⟩, binderName := `z, type := .const ``Nat [], value := .erased } (.inc ⟨`x⟩ 3 false true none'))
