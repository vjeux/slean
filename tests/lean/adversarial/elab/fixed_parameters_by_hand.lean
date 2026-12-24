import Lean
open Lean Meta Elab

/-! spec 023 FR109, spec 002 FR35: what is known of a function's fixed parameters, made by hand: numbers that name no parameter, no fixed
one or nothing at all, fewer of one kind than the other says, and numbers past 2^64. Erasing some of them, and the arguments put
back in order. -/

elab "p% " n:ident : term => do mkConstWithFreshMVarLevels (mkPrivateNameCore `Lean.Elab.PreDefinition.FixedParams n.getId)
def numbers : List Nat := [0, 1, 2, 3, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
def x (i : Nat) : Expr := .fvar ⟨.num `x i⟩
def erase (n : Nat) (perms : Array (Array (Option Nat))) (deps : Array (Array (Array Nat))) (count : Nat) (which : Array (Array Nat)) : IO Unit := do
  let (p, kept, gone) := FixedParamPerms.erase { numFixed := n, perms, revDeps := deps } ((Array.range count).map x) which
  IO.println s!"{repr p} {kept} {gone.map (·.name)}"

-- a parameter that is a fixed one of this number, and another function's
#eval numbers.forM fun n => erase 2 #[#[some 0, some n, none], #[some 1, some 0]] #[#[#[], #[], #[]], #[#[], #[]]] 2 #[#[0], #[]]
-- the parameter to erase; then two of them, one after the other, in one function and in two
#eval numbers.forM fun n => erase 2 #[#[some 0, some 1, none]] #[#[#[], #[], #[]]] 2 #[#[n]]
#eval numbers.forM fun n => erase 3 #[#[some 0, some 1, some 2]] #[#[#[], #[], #[]]] 3 #[#[0, n, 1]]
#eval numbers.forM fun n => erase 3 #[#[some 0, some 1, some 2], #[some 2, some 0, some 1]] #[#[#[], #[], #[]], #[#[], #[], #[]]] 3 #[#[0, n], #[1]]
#eval numbers.forM fun n => erase 3 #[#[some 0, some 1, some 2], #[some 2, some 0, some 1]] #[#[#[], #[], #[]], #[#[], #[], #[]]] 3 #[#[0], #[n, 1]]
-- one that depends on what is erased, and too few of these
#eval numbers.forM fun n => erase 3 #[#[some 0, some 1, none, some 2]] #[#[#[1, n], #[], #[], #[]]] 3 #[#[0]]
#eval numbers.forM fun n => erase 3 #[#[some 0, some 1, none, some 2]] #[#[#[n]]] 3 #[#[0, 1]]
#eval erase 3 #[#[some 0, some 1, none, some 2]] #[] 3 #[#[0, 1]]
-- how many there are, how many functions, and what is no variable
#eval numbers.forM fun n => erase n #[#[some 0, some 1, none]] #[#[#[], #[], #[]]] 2 #[#[1]]
#eval erase 2 #[#[some 0, some 1, none]] #[#[#[], #[], #[]]] 2 #[#[1], #[0]]
#eval IO.println s!"{(FixedParamPerms.erase { numFixed := 1, perms := #[#[some 0]], revDeps := #[#[#[]]] } #[.bvar 0] #[#[0]]).2.1}"

#eval numbers.forM fun n => IO.println s!"{FixedParamPerm.buildArgs #[some 0, none, some n] #[10, 20] #[1, 2, 3]} {FixedParamPerm.buildArgs #[some n, none, none] #[10] #[1]} {FixedParamPerm.buildArgs #[none, some n, none] #[10] #[1]}"
#eval numbers.forM fun i => IO.println s!"{numbers.map fun j => (p% Lean.Elab.FixedParamPerm.buildArgs.go) #[some 0, none, some 1] #[10, 20] #[1, 2, 3] i j #[7]}"
#eval numbers.forM fun n => IO.println s!"{FixedParamPerm.pickFixed #[some 0, none, some n] #[1, 2, 3]} {FixedParamPerm.pickFixed #[some n, some 0] #[1, 2]} {FixedParamPerm.pickFixed #[some n, none] #[1]} {FixedParamPerm.pickVarying #[some n, none] #[1, 2, 3]}"
