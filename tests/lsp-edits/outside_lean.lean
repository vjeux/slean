-- spec 043 FR3: a later command that looks outside Lean, in whatever way, is elaborated again after
-- an edit: here the edited command writes a file in two lengths, then removes it, and the
-- later ones ask for its size, whether it exists and where it is, and move it.
open IO System

def file : IO FilePath :=
  return (← getEnv "TMPDIR").getD "/tmp" / s!"slean-outside-{← Process.getPID}.txt"

#eval do FS.writeFile (← file) "one"

#eval try return (← (← file).metadata).byteSize catch _ => return 0

#eval do (← file).pathExists

#eval return (← FS.realPath ((← file).parent.getD ".")) != ""

#eval do if ← (← file).pathExists then FS.rename (← file) ((← file).withExtension "old")

#eval do (← file).pathExists

#eval try FS.removeFile ((← file).withExtension "old") catch _ => pure ()
-- lsp-edits: next version
-- spec 043 FR3: a later command that looks outside Lean, in whatever way, is elaborated again after
-- an edit: here the edited command writes a file in two lengths, then removes it, and the
-- later ones ask for its size, whether it exists and where it is, and move it.
open IO System

def file : IO FilePath :=
  return (← getEnv "TMPDIR").getD "/tmp" / s!"slean-outside-{← Process.getPID}.txt"

#eval do FS.writeFile (← file) "three"

#eval try return (← (← file).metadata).byteSize catch _ => return 0

#eval do (← file).pathExists

#eval return (← FS.realPath ((← file).parent.getD ".")) != ""

#eval do if ← (← file).pathExists then FS.rename (← file) ((← file).withExtension "old")

#eval do (← file).pathExists

#eval try FS.removeFile ((← file).withExtension "old") catch _ => pure ()
-- lsp-edits: next version
-- spec 043 FR3: a later command that looks outside Lean, in whatever way, is elaborated again after
-- an edit: here the edited command writes a file in two lengths, then removes it, and the
-- later ones ask for its size, whether it exists and where it is, and move it.
open IO System

def file : IO FilePath :=
  return (← getEnv "TMPDIR").getD "/tmp" / s!"slean-outside-{← Process.getPID}.txt"

#eval do if ← (← file).pathExists then FS.removeFile (← file)

#eval try return (← (← file).metadata).byteSize catch _ => return 0

#eval do (← file).pathExists

#eval return (← FS.realPath ((← file).parent.getD ".")) != ""

#eval do if ← (← file).pathExists then FS.rename (← file) ((← file).withExtension "old")

#eval do (← file).pathExists

#eval try FS.removeFile ((← file).withExtension "old") catch _ => pure ()
