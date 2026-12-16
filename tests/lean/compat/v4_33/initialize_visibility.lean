/-!
spec 036 FR3: before Lean v4.34.1, a visibility modifier on an unnamed `initialize` block draws no
warning (v4.34.1 warns that it has no effect).
-/

private initialize pure ()

#eval (1 : Nat) + 1
