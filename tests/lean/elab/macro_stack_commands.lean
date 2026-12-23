import Lean

/-!
spec 023 FR26: tests/lean/elab/macro_stack.lean's commands: `CommandElabM`'s errors, and those of
the declarations it runs in `TermElabM` (whose errors add the macro stack too) and in the layers
above it (`StructElabM`, `syntax`'s: they add nothing), each from inside a macro's expansion.
-/

open Lean Elab Command Term

/-- `c` elaborated as its own expansion. -/
macro "expand " c:command : command => return ⟨mkNullNode #[c]⟩

set_option pp.macroStack true

expand def d1 : Nat := "a"
expand def d2 (n : Nat) : Nat := d2 n + zork
expand inductive I1 where | mk (f : I1 → Nat) : I1
expand inductive I2 : Nat where | mk
expand inductive I3 (n : Nat) : Type where | mk : I3 1
expand inductive I4 | mk | mk
expand inductive I5 (n : Nat) : Type | mk (m) : I5 n
expand coinductive C1 : Prop where | mk
expand structure S1 extends Zork where a : Nat
expand structure S2 extends Nat where a : Nat
expand structure S3 where (a : Nat) (a : Nat)
expand structure S4 where a : Nat := "a"
expand structure S5 (n : Nat) where a (n) : Nat
expand structure S6 extends Prod Nat Nat where fst := "a"
expand structure S7 where private mk :: private a : Nat
expand private structure S8 where private a : Nat
expand class S9 where x : Nat deriving Zork
expand instance : Inhabited Zork := ⟨1⟩
expand instance zork : Nat := 1
expand mutual def m1 : Nat := 1 inductive M2 end
expand example : Nat := (1 : Nat → Nat)
expand variable (zork : Zork)
expand omit [Zork]
expand include zork
expand open Zork
expand open Subtype hiding zork
expand open Subtype renaming zork → succ
expand export Subtype (zork)
expand universe u u
expand end zork
expand attribute [zork] Nat.add
expand attribute [simp] zork
expand attribute [ext] Nat.add
expand attribute [grind] Nat
expand set_option zork true
expand set_option pp.all 1
expand syntax "foo" zork : term
expand syntax "foo" : zork
expand syntax zork "+" : term
expand macro_rules | `(tactic| skip) => `(tactic| skip) | `(term| (1)) => `(1)
expand elab_rules : zork | `(zork 1) => return
expand #print zork
expand #print axioms zork
expand #check_failure 1
expand #synth Zork
expand #reduce zork
expand #eval zork
expand #guard false
expand #guard_expr 1 = 2
expand deriving instance Zork for Nat
expand deriving instance Inhabited for Zork
expand scoped infixl:65 " +++ " => Nat.add
expand infixl:65 " +++ " => zork
expand local instance (priority := 1) : Inhabited Nat := ⟨"a"⟩
expand grind_pattern Nat.add_comm => zork
expand register_grind_attr zork_attr
expand /-- a -/ add_decl_doc zork
expand initialize zork : Nat ← 1
expand run_cmd (throwError "a" : CommandElabM Unit)
expand run_elab (throwError "a" : TermElabM Unit)
expand run_meta (throwError "a" : MetaM Unit)
expand show_panel_widgets [zork]
expand show_panel_widgets [scoped zork]
expand show_panel_widgets [- zork]
