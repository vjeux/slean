import Lean

/-! A mutual block is the reference kernel's: it checks every member's type before any member is
visible (`add_mutual`), so `B`'s type may not name `A`; and only an unsafe definition may name
itself (`partial` may not). The fast kernel checked the members one after another (the kernel
soundness audit, Dec 14). -/

open Lean

run_meta do
  try
    addDecl <| .mutualDefnDecl [{ name := `A, levelParams := [], type := .sort 1, value := .const ``Nat [], hints := .opaque, safety := .unsafe }, { name := `B, levelParams := [], type := .const `A [], value := .lit (.natVal 0), hints := .opaque, safety := .unsafe }]
    logInfo "block accepted"
  catch _ => logInfo "block rejected"
  try
    addDecl <| .defnDecl { name := `loop, levelParams := [], type := .const ``False [], value := .const `loop [], hints := .opaque, safety := .partial }
    logInfo "loop accepted"
  catch _ => logInfo "loop rejected"
