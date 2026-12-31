-- lsp-edits: first version
-- `«a.b»` and `a.b` are two constants, and `p.q✝` and `(p.q✝)` two names that are written alike. What's worked out for one of them (`match_1.eq_1`, `said✝`) is another theorem than for the other.
import Lean
def «a.b» (n : Nat) : Nat := match n with | 0 => 1 | n+1 => n
def a.b (n : Nat) : Nat := match n with | 0 => 2 | n+1 => n
theorem x : «a.b» 0 = 1 := by simp [«a.b»]
theorem y : a.b 0 = 2 := by simp [a.b]
theorem x' : «a.b» 0 = 1 ∧ «a.b» 1 = 0 := by simp [«a.b»]
theorem y' : a.b 0 = 2 ∧ a.b 1 = 0 := by simp [a.b]
theorem x'' : «a.b» 0 = 1 ∧ «a.b» 1 = 0 := by simp [«a.b»]
open Lean Meta Elab in
run_cmd Command.liftTermElabM do
  for (n, v) in [(Name.mkStr2 "p" "q✝", 1), (Name.mkStr1 "p.q✝", 2)] do
    addAndCompile (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit v, hints := .abbrev, safety := .safe })
    enableRealizationsForConst n
open Lean Meta Elab in
def says (n : Name) (v : Nat) : MetaM Unit := do
  let r := n ++ Name.mkSimple "said✝"
  realizeConst n r do
    addDecl (.thmDecl { name := r, levelParams := [], type := mkNatEq (mkConst n) (mkNatLit v), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit v) })
open Lean Meta Elab Command in
run_cmd liftTermElabM do withoutModifyingEnv do says (Name.mkStr2 "p" "q✝") 1
open Lean Meta Elab Command in
run_cmd liftTermElabM do withoutModifyingEnv do says (Name.mkStr1 "p.q✝") 2
open Lean Meta Elab Command in
run_cmd liftTermElabM do says (Name.mkStr2 "p" "q✝") 1
open Lean Meta Elab Command in
run_cmd liftTermElabM do says (Name.mkStr1 "p.q✝") 2
theorem z : 1 + 1 = 2 := rfl
theorem last : 2 + 1 = 3 := rfl
-- lsp-edits: next version
import Lean
def «a.b» (n : Nat) : Nat := match n with | 0 => 1 | n+1 => n
def a.b (n : Nat) : Nat := match n with | 0 => 2 | n+1 => n
theorem x : «a.b» 0 = 1 := by simp [«a.b»]
theorem y : a.b 0 = 2 := by simp [a.b]
theorem x' : «a.b» 0 = 1 ∧ «a.b» 1 = 0 := by simp [«a.b»]
theorem y' : a.b 0 = 2 ∧ a.b 1 = 0 := by simp [a.b]
theorem x'' : «a.b» 0 = 1 ∧ «a.b» 1 = 0 := by simp [«a.b»]
open Lean Meta Elab in
run_cmd Command.liftTermElabM do
  for (n, v) in [(Name.mkStr2 "p" "q✝", 1), (Name.mkStr1 "p.q✝", 2)] do
    addAndCompile (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit v, hints := .abbrev, safety := .safe })
    enableRealizationsForConst n
open Lean Meta Elab in
def says (n : Name) (v : Nat) : MetaM Unit := do
  let r := n ++ Name.mkSimple "said✝"
  realizeConst n r do
    addDecl (.thmDecl { name := r, levelParams := [], type := mkNatEq (mkConst n) (mkNatLit v), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit v) })
open Lean Meta Elab Command in
run_cmd liftTermElabM do withoutModifyingEnv do says (Name.mkStr2 "p" "q✝") 1
open Lean Meta Elab Command in
run_cmd liftTermElabM do withoutModifyingEnv do says (Name.mkStr1 "p.q✝") 2
open Lean Meta Elab Command in
run_cmd liftTermElabM do says (Name.mkStr2 "p" "q✝") 1
open Lean Meta Elab Command in
run_cmd liftTermElabM do says (Name.mkStr1 "p.q✝") 2
theorem z : 1 + 1 = 2 := by decide
theorem last : 2 + 1 = 3 := rfl
