-- Number 33 (Dec 22 2026): `Lean.toolchain` is what its definition says, `leanprover/lean4:4.34.1` (a `v` before the
-- number only from v4.36.0 on), so `native_decide` proves no more of it than `simp` does. slean's constant had the `v`.
#eval Lean.toolchain

theorem unfolded (h1 : Lean.version.isRelease = true) (h2 : Lean.version.specialDesc = "") :
    Lean.toolchain =
      String.Internal.append (String.Internal.append Lean.origin ":") Lean.versionStringCore := by
  unfold Lean.toolchain; simp [h1, h2]
theorem isRelease : Lean.version.isRelease = true := by native_decide
theorem noDesc : Lean.version.specialDesc = "" := by native_decide
theorem another : ¬ Lean.toolchain =
    String.Internal.append (String.Internal.append Lean.origin ":") Lean.versionStringCore := by native_decide
theorem no : False := another (unfolded isRelease noDesc)
#print axioms no
