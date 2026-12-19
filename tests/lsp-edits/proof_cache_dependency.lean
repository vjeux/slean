-- spec 017 DEC-8, spec 031 FR88: a theorem served from the proof-term cache under recording
-- reads what the kernel's check of the cached proof can read (run with SLEAN_PROOF_CACHE=<dir>
-- and SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof names `f`, whose body names `h`: the check
-- unfolds both. The first version stores the proof, the second changes `h` (the cached proof
-- then fails its check), the third restores it (the server's run hits, recording), the fourth
-- changes it again: the third version's hit read `h` too, so the edit is not answered without
-- checking `w` again, which fails as in a cold run.
def h (n : Nat) : Nat := n + 1

def f (n : Nat) : Nat := h n

theorem w : (2 : Nat) = 2 := show f 1 = 2 from rfl
-- lsp-edits: next version
-- spec 017 DEC-8, spec 031 FR88: a theorem served from the proof-term cache under recording
-- reads what the kernel's check of the cached proof can read (run with SLEAN_PROOF_CACHE=<dir>
-- and SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof names `f`, whose body names `h`: the check
-- unfolds both. The first version stores the proof, the second changes `h` (the cached proof
-- then fails its check), the third restores it (the server's run hits, recording), the fourth
-- changes it again: the third version's hit read `h` too, so the edit is not answered without
-- checking `w` again, which fails as in a cold run.
def h (n : Nat) : Nat := n + 2

def f (n : Nat) : Nat := h n

theorem w : (2 : Nat) = 2 := show f 1 = 2 from rfl
-- lsp-edits: next version
-- spec 017 DEC-8, spec 031 FR88: a theorem served from the proof-term cache under recording
-- reads what the kernel's check of the cached proof can read (run with SLEAN_PROOF_CACHE=<dir>
-- and SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof names `f`, whose body names `h`: the check
-- unfolds both. The first version stores the proof, the second changes `h` (the cached proof
-- then fails its check), the third restores it (the server's run hits, recording), the fourth
-- changes it again: the third version's hit read `h` too, so the edit is not answered without
-- checking `w` again, which fails as in a cold run.
def h (n : Nat) : Nat := n + 1

def f (n : Nat) : Nat := h n

theorem w : (2 : Nat) = 2 := show f 1 = 2 from rfl
-- lsp-edits: next version
-- spec 017 DEC-8, spec 031 FR88: a theorem served from the proof-term cache under recording
-- reads what the kernel's check of the cached proof can read (run with SLEAN_PROOF_CACHE=<dir>
-- and SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof names `f`, whose body names `h`: the check
-- unfolds both. The first version stores the proof, the second changes `h` (the cached proof
-- then fails its check), the third restores it (the server's run hits, recording), the fourth
-- changes it again: the third version's hit read `h` too, so the edit is not answered without
-- checking `w` again, which fails as in a cold run.
def h (n : Nat) : Nat := n + 2

def f (n : Nat) : Nat := h n

theorem w : (2 : Nat) = 2 := show f 1 = 2 from rfl
