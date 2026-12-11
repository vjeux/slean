import Lean

/-!
spec 002 FR16: the `_auto` syntax constants of IR's LCNF modules are built in Rust
(slean-compiler `lcnf::basic::purity_tac_auto`, `lcnf::phase_ext::exact_decl_name_auto`,
`lcnf::join_points::simp_auto`). Each prints with its whole structure (node kinds, null nodes,
atoms), so the oracle's comparison with Lean catches any difference from what
`declareTacticSyntax` stores.
-/

#eval IO.println (toString Lean.Compiler.LCNF.Arg._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.Alt._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.Alt._auto_19)
#eval IO.println (toString Lean.Compiler.LCNF.LetValue._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.LetValue._auto_25)
#eval IO.println (toString Lean.Compiler.LCNF.CodeDecl._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.CodeDecl._auto_15)
#eval IO.println (toString Lean.Compiler.LCNF.mkDeclExt._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.mkSigDeclExt._auto_1)
#eval IO.println (toString Lean.Compiler.LCNF.extendJoinPointContext._auto_1)
#eval IO.println (repr (Lean.Compiler.LCNF.extendJoinPointContext._auto_1 ==
  Lean.Compiler.LCNF.mkDeclExt._auto_1))
#eval IO.println (repr (Lean.Compiler.LCNF.Alt._auto_3 == Lean.Compiler.LCNF.CodeDecl._auto_13))

-- The scoped `purity_tac` parses from its parser descriptor, `tacticPurity_tac`, built in Rust
-- (slean-compiler `lcnf::basic::tactic_purity_tac`).
open Lean.Compiler.LCNF in
example (pu : Purity) (h : pu = .pure) : pu = .pure := by purity_tac
open Lean.Compiler.LCNF in
example : Purity.impure = Purity.impure := by purity_tac
#eval IO.println "purity_tac parsed"
