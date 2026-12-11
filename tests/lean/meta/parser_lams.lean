import Lean
open Lean

/-! Parser.Basic's and Parser.Types' compiled lambdas, now Rust (binary/octal/hex digit tests,
unicode and ASCII symbol alternatives, antiquotation splices, positions after line breaks,
forbidden tokens, quotation suppression, many1Unbox, cache resets), against Lean through the
syntax that exercises them. -/

#eval (0b1011, 0o17, 0xFfA0, 0b0, 0x0, 1_000)

#eval ('\n', '\t', '\\', '\'', '\x41', "a\tb", "multi\
       line")

example : (fun x ↦ x + 1) 1 = (fun x => x + 1) 1 := rfl
example : ∀ x : Nat, x = x := fun _ ↦ rfl
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
example (α : Type) (xs : List α) : xs ++ [] = xs := by simp

syntax "mylist[" term,* "]" : term
macro_rules
  | `(mylist[ $xs,* ]) => `([$xs,*])

#eval mylist[1, 2, 3]

macro "myseq" xs:(ppSpace term:max)* : term => `(#[$[$xs],*])
#eval myseq 1 2 3

open Elab Term in
#eval show TermElabM Unit from do
  let xs ← #[`(1), `(2)].mapM id
  let stx ← `(f $xs*)
  IO.println s!"{stx.raw.getNumArgs} {stx.raw[1].getNumArgs}"

def withLongBody (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 =>
    let y := k
    y + withLongBody k

#eval withLongBody 5

theorem t (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp

#eval s!"interp {1 + 1} and {"nested"}"

set_option pp.all true in
#check (1 : Nat)

open Elab Term in
#eval show TermElabM Unit from do
  let stx ← `(term| if true then 1 else 2)
  IO.println s!"{stx.raw.getKind}"
