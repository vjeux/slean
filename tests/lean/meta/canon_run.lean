import Lean
open Lean Meta Canonicalizer

/-! Canonicalizer.CanonM.run' against Lean: canonicalizing equal-up-to-instances terms to the same
representative across one run, separate runs starting fresh, and the transparency argument. -/

#eval show MetaM Unit from do
  let a ← mkAppM ``HAdd.hAdd #[mkNatLit 1, mkNatLit 2]
  let b ← mkAppM ``HAdd.hAdd #[mkNatLit 1, mkNatLit 2]
  let (ca, cb) ← (do return (← canon a, ← canon b) : CanonM (Expr × Expr)).run'
  IO.println s!"same run, same representative: {ca == cb}, ptr-equal: {ptrEq ca cb}"
  let c1 ← (canon a).run'
  let c2 ← (canon a).run' (transparency := .reducible)
  IO.println s!"{← ppExpr c1} / {← ppExpr c2}"
