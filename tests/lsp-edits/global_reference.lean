-- lsp-edits: module Keep
import Lean
open Lean

/-- An expression one command leaves for others. -/
initialize kept : IO.Ref Expr ← IO.mkRef (mkNatLit 0)

/-- How often a command said so. -/
initialize count : IO.Ref Nat ← IO.mkRef 0
-- lsp-edits: first version
import Keep
-- spec 043 FR19: a global reference holds what commands left there. A later command that reads one is
-- elaborated again when an edited command wrote it, and one that writes one always is, as in stock
-- Lean's server, where the count goes on from one version to the next.
-- lsp-edits: after the same edits
open Lean Elab Command

run_cmd kept.set (mkNatLit 1)

run_cmd logInfo m!"kept: {← kept.get}"

run_cmd count.modify (· + 1)

run_cmd logInfo m!"count: {← count.get}"

#eval IO.stdGenRef.set (mkStdGen 1)

#eval return repr (← IO.stdGenRef.get)

run_cmd logInfo "nothing"
-- lsp-edits: next version
import Keep
-- spec 043 FR19: a global reference holds what commands left there. A later command that reads one is
-- elaborated again when an edited command wrote it, and one that writes one always is, as in stock
-- Lean's server, where the count goes on from one version to the next.
-- lsp-edits: after the same edits
open Lean Elab Command

run_cmd kept.set (mkNatLit 2)

run_cmd logInfo m!"kept: {← kept.get}"

run_cmd count.modify (· + 1)

run_cmd logInfo m!"count: {← count.get}"

#eval IO.stdGenRef.set (mkStdGen 1)

#eval return repr (← IO.stdGenRef.get)

run_cmd logInfo "nothing"
-- lsp-edits: next version
import Keep
-- spec 043 FR19: a global reference holds what commands left there. A later command that reads one is
-- elaborated again when an edited command wrote it, and one that writes one always is, as in stock
-- Lean's server, where the count goes on from one version to the next.
-- lsp-edits: after the same edits
open Lean Elab Command

run_cmd kept.set (mkNatLit 2)

run_cmd logInfo m!"kept: {← kept.get}"

run_cmd count.modify (· + 1)

run_cmd logInfo m!"count: {← count.get}"

#eval IO.stdGenRef.set (mkStdGen 2)

#eval return repr (← IO.stdGenRef.get)

run_cmd logInfo "nothing"
-- lsp-edits: next version
import Keep
-- spec 043 FR19: a global reference holds what commands left there. A later command that reads one is
-- elaborated again when an edited command wrote it, and one that writes one always is, as in stock
-- Lean's server, where the count goes on from one version to the next.
-- lsp-edits: after the same edits
open Lean Elab Command

run_cmd kept.set (mkNatLit 2)

run_cmd logInfo m!"kept, now: {← kept.get}"

run_cmd count.modify (· + 1)

run_cmd logInfo m!"count: {← count.get}"

#eval IO.stdGenRef.set (mkStdGen 2)

#eval return repr (← IO.stdGenRef.get)

run_cmd logInfo "nothing"
