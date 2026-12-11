import Lean
open Lean Elab Term Meta

/-!
spec 001 FR1: the legacy `declare_config_elab_legacy` and `declare_command_config_elab_legacy`
macros expand to the reference's syntax trees, node by node: kinds, atoms, source infos and
identifiers with their macro scopes and pre-resolved names (`mkConfigElaborator`'s quotation, the
`{ : $type }` term at the type's reference, `(← read).recover`, the `mkCIdent`s), with and without
a doc comment; then the declared elaborators run.
-/

def infoS : SourceInfo → String
  | .original _ p _ e => s!"o{p}-{e}"
  | .synthetic p e c => s!"s{p}-{e}{if c then "c" else ""}"
  | .none => "n"

partial def dump (s : Syntax) (out : Array String) : Array String :=
  match s with
  | .missing => out.push "M"
  | .node i k args =>
    let out := out.push s!"N {infoS i} {k} {args.size}"
    args.foldl (fun o a => dump a o) out
  | .atom i v => out.push s!"A {infoS i} {repr v}"
  | .ident i raw n pre =>
    let out := out.push s!"I {infoS i} {repr raw.toString} {repr n} {pre.length}"
    pre.foldl (fun o p => match p with
      | .namespace ns => o.push s!"P ns {ns}"
      | .decl d fs => o.push s!"P decl {d} {fs}") out

run_meta do
  let r ← Lean.Elab.Term.TermElabM.run' (do
    let mkI (s : String) (p : Nat) : Syntax :=
      Syntax.ident (.synthetic ⟨p⟩ ⟨p+1⟩) s.toRawSubstring (Name.mkSimple s) []
    let info : SourceInfo := .synthetic ⟨1000⟩ ⟨1001⟩
    let doc ← `(Parser.Command.docComment| /-- A doc. -/)
    let mk (k : Name) (atom : String) (doc? : Option Syntax) : Syntax :=
      Syntax.node info k #[Syntax.node info nullKind doc?.toArray, Syntax.atom info atom,
        mkI "elabXX" 10, mkI "TypeYY" 20]
    let mut out := #[]
    for (k, a) in [(`Lean.Elab.Tactic.configElab, "declare_config_elab_legacy"),
        (`Lean.Elab.Tactic.commandConfigElab, "declare_command_config_elab_legacy")] do
      for d in [none, some doc.raw] do
        let s := mk k a d
        let some e ← liftMacroM (withRef s <| Macro.expandMacro? s) | throwError "no expansion"
        out := out.push e
    return out : TermElabM _)
  for s in r do
    IO.println "BEGIN"
    for l in dump s #[] do IO.println l

structure LegacyCfg where
  a : Nat := 1
  b : Bool := false

declare_config_elab_legacy elabLegacyCfg LegacyCfg
/-- A command configuration elaborator. -/
declare_command_config_elab_legacy elabLegacyCmdCfg LegacyCfg

open Lean.Parser.Tactic in
elab "legacy_cfg" cfg:optConfig : tactic => do
  let c ← elabLegacyCfg cfg
  logInfo m!"a := {c.a}, b := {c.b}"

example : True := by
  legacy_cfg (a := 5) +b
  trivial
