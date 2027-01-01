-- lsp-edits: module Again
-- spec 043 FR42: commands that run again and say something else, leave a theorem with another proof, or put a lemma into a table or not, each by the proof that's edited. Who asked for that below
-- runs again, too, and the others don't.
import Lean
open Lean Elab Command Meta

/-- All that the file has so far. (It asks for everything, so it runs again each time.) -/
elab "whole_file" : command => do
  let env ← getEnv
  let mut all : Array String := #[]
  let consts := env.constants.map₂.foldl (init := #[]) fun (all : Array (Name × ConstantInfo)) n c => all.push (n, c)
  for (n, c) in consts.qsort (fun a b => a.1.toString < b.1.toString) do
    let value := (c.value? (allowOpaque := true)).map (·.hash) |>.getD 0
    let lines := match declRangeExt.find? (level := .server) env n with
      | some r => s!" {r.range.pos.line}:{r.range.pos.column}-{r.range.endPos.line}:{r.range.endPos.column}, {r.selectionRange.pos.line}"
      | none => ""
    all := all.push s!"{n} {c.type.hash} {value} {env.containsOnBranch n}{lines}"
  for ext in (← persistentEnvExtensionsRef.get) do
    let n := (ext.exportEntriesFn env (ext.getState env)).server.size
    if n > 0 then all := all.push s!"{ext.name}: {n}"
  for d in getMainModuleDoc env do
    all := all.push s!"{d.declarationRange.pos.line}: {d.doc}"
  logInfo ("\n".intercalate all.toList)
/-- (it asks what time it is, so it runs again each time) -/
elab "each_time" : command => discard IO.monoMsNow
/-- It leaves nothing, and says how large a proof is. -/
elab "says_size_of " x:ident : command => do
  let some c := (← getEnv).find? x.getId | throwError "no {x}"
  let size := (c.value? (allowOpaque := true)).map (·.sizeWithoutSharing) |>.getD 0
  logInfo m!"{x}: {size}"
/-- A theorem whose proof goes by how large another one is, and whose statement doesn't. -/
elab "goes_by " x:ident " named " n:ident : command => do
  let some c := (← getEnv).find? x.getId | throwError "no {x}"
  let size := (c.value? (allowOpaque := true)).map (·.sizeWithoutSharing) |>.getD 0
  liftCoreM <| addDecl <| .thmDecl { name := n.getId, levelParams := [], type := mkConst ``True, value := mkApp2 (mkLambda `x .default (mkConst ``Nat) (mkLambda `y .default (mkConst ``True) (.bvar 0))) (mkRawNatLit size) (mkConst ``True.intro) }
/-- A simp lemma or none, by a proof. -/
elab "simp_if_long " x:ident n:ident : command => do
  let some c := (← getEnv).find? x.getId | throwError "no {x}"
  let size := (c.value? (allowOpaque := true)).map (·.sizeWithoutSharing) |>.getD 0
  if size > 200 then elabCommand (← `(attribute [simp] $n))
def says : Linter where
  name := `says
  run := fun stx => do
    let msgs := (← get).messages.toList
    if stx.getKind == ``Parser.Command.declaration then return
    for m in msgs do
      if (← m.data.toString).startsWith "edited" then logInfoAt stx m!"a linter saw: {m.data}"
initialize addLinter says
-- lsp-edits: first version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  simp [h]
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  subst h; rfl
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  rw [h]; rfl
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  simp [h]
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  exact zzz
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  subst h
  rfl
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  (simp [h]
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
-- lsp-edits: next version
import Again
opaque g : Nat → Nat
theorem edited (a b : Nat) (h : a = b) : g (a + 0) = g b := by
  simp [h]
theorem one : 1 = 1 := rfl
says_size_of edited
theorem two : 2 = 2 := rfl
goes_by edited named by_size
theorem three : 3 = 3 := rfl
says_size_of by_size
theorem four : True := by_size
says_size_of four
axiom g_eq (n : Nat) : g n = n
theorem five : g 1 = g 1 := by simp
simp_if_long edited g_eq
theorem six : g 1 = g 1 := by simp
theorem seven : g 1 = 1 := by simp
theorem eight : 8 = 8 := rfl
each_time
theorem nine : 9 = 9 := rfl
#print axioms seven
#print axioms two
whole_file
