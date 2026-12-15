-- spec 038 DEC-3, spec 030 FR2: a theorem served from the proof-term cache under recording
-- reads what its entry's auxiliary theorems name (run with SLEAN_PROOF_CACHE=<dir> and
-- SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof, `simp only [← d_eq]`, adds an auxiliary lemma (the
-- reversed `d_eq`), which a hit replays. The versions store the proof, change `d`'s body (so
-- `d_eq` fails and is added with `sorry`), restore it, change it again, and restate `d_eq`.
def d (n : Nat) : Nat := n + 1

theorem d_eq (n : Nat) : d n = n + 1 := rfl

theorem w (n : Nat) : n + 1 = d n := by simp only [← d_eq]
-- daemon-check: next version
-- spec 038 DEC-3, spec 030 FR2: a theorem served from the proof-term cache under recording
-- reads what its entry's auxiliary theorems name (run with SLEAN_PROOF_CACHE=<dir> and
-- SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof, `simp only [← d_eq]`, adds an auxiliary lemma (the
-- reversed `d_eq`), which a hit replays. The versions store the proof, change `d`'s body (so
-- `d_eq` fails and is added with `sorry`), restore it, change it again, and restate `d_eq`.
def d (n : Nat) : Nat := n + 2

theorem d_eq (n : Nat) : d n = n + 1 := rfl

theorem w (n : Nat) : n + 1 = d n := by simp only [← d_eq]
-- daemon-check: next version
-- spec 038 DEC-3, spec 030 FR2: a theorem served from the proof-term cache under recording
-- reads what its entry's auxiliary theorems name (run with SLEAN_PROOF_CACHE=<dir> and
-- SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof, `simp only [← d_eq]`, adds an auxiliary lemma (the
-- reversed `d_eq`), which a hit replays. The versions store the proof, change `d`'s body (so
-- `d_eq` fails and is added with `sorry`), restore it, change it again, and restate `d_eq`.
def d (n : Nat) : Nat := n + 1

theorem d_eq (n : Nat) : d n = n + 1 := rfl

theorem w (n : Nat) : n + 1 = d n := by simp only [← d_eq]
-- daemon-check: next version
-- spec 038 DEC-3, spec 030 FR2: a theorem served from the proof-term cache under recording
-- reads what its entry's auxiliary theorems name (run with SLEAN_PROOF_CACHE=<dir> and
-- SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof, `simp only [← d_eq]`, adds an auxiliary lemma (the
-- reversed `d_eq`), which a hit replays. The versions store the proof, change `d`'s body (so
-- `d_eq` fails and is added with `sorry`), restore it, change it again, and restate `d_eq`.
def d (n : Nat) : Nat := n + 2

theorem d_eq (n : Nat) : d n = n + 1 := rfl

theorem w (n : Nat) : n + 1 = d n := by simp only [← d_eq]
-- daemon-check: next version
-- spec 038 DEC-3, spec 030 FR2: a theorem served from the proof-term cache under recording
-- reads what its entry's auxiliary theorems name (run with SLEAN_PROOF_CACHE=<dir> and
-- SLEAN_TUNE=proof-cache-min-ms=0). `w`'s proof, `simp only [← d_eq]`, adds an auxiliary lemma (the
-- reversed `d_eq`), which a hit replays. The versions store the proof, change `d`'s body (so
-- `d_eq` fails and is added with `sorry`), restore it, change it again, and restate `d_eq`.
def d (n : Nat) : Nat := n + 1

theorem d_eq (n : Nat) : d n = 1 + n := rfl

theorem w (n : Nat) : n + 1 = d n := by simp only [← d_eq]
