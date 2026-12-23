/-!
spec 001 FR11 (same panics): the edge paths of ported functions that used to call their compiled
originals (the all-Rust binary has none) panic with the original's message and go on with the
original's `default`, or return the original's result: `Array.zipMasked` running out (no panic
in the compiled code: the entry is skipped), `Json.setObjVal!` on a non-object, `parseTagged`'s
and `parseCtorFields`'s non-string field names (`Name.getString!`, then the lookup of `""`),
`FileMap.ofPosition` at a line start that is not a character boundary (Init's `String.Slice.pos!`),
`Declaration.definitionVal!`, `MetavarContext.getDecl` and the setters that go on with its
default, `getLevelDecl`/`getLevelDepth`, `LocalInstances.erase` over a non-fvar instance,
`instantiateLCtxMVars` on an auxiliary declaration without a full name, `MessageData.ofLazy`
whose value is not a `MessageData`, `getStructureInfo`/`getStructureCtor` on a non-structure,
a second local `registerStructure`, `resolveNamespaceUsingScope?` on a numeric namespace,
`ensureNonAmbiguous []`, and the held-compiled accessors whose fallbacks called their own symbol: Lean.Expr's `*!` accessors on the wrong kind of expression, `ConstantInfo.value!`/`inductiveVal!`, `Level.mvarId!`, `LocalDecl.value`/`setBinderInfo`, `LocalContext.lastDecl`/`getAt?` out of range, `LocalContext.get!` on an unknown variable, `SubExpr.Pos.tail`/`head`/`push` at the root or past 3, and `SplitInfo.resTy`/`altInfos` of a term that is no `ite` (only the all-Rust binary runs their Rust panics from Lean; Rust callers reach them in every build). They run in a child `lean` with
`LEAN_BACKTRACE=0`: a panic's backtrace (the native stack) differs between implementations.
-/

def inner : String := r#"import Lean
open Lean Meta

def showEx : Except String (Array Json) → String
  | .ok a => s!"ok {a.map (·.compress)}"
  | .error e => s!"error {e}"

#eval IO.println (Array.zipMasked #[true, false, true, true, false] #[1] #[10, 20] : Array Nat)
#eval IO.println (Array.zipMasked #[false, false, true] #[1] #[] : Array Nat)
#eval IO.println ((Json.num 1).setObjVal! "a" (Json.str "b")).compress
#eval IO.println ((Json.mkObj [("x", 1)]).setObjVal! "a" (Json.str "b")).compress
#eval IO.println <| showEx <| Json.parseTagged (Json.mkObj [("t", Json.mkObj [("a", 1), ("", 2)])]) "t" 2 (some #[`a, Name.mkNum .anonymous 1])
#eval IO.println <| showEx <| Json.parseTagged (Json.mkObj [("t", Json.mkObj [("a", 1)])]) "t" 2 (some #[Name.mkNum .anonymous 1, `b])
#eval IO.println <| showEx <| Json.parseCtorFields (Json.mkObj [("t", Json.mkObj [("a", 1)])]) "t" 2 (some #[`a, Name.mkNum `x 1, `c])
#eval IO.println <| showEx <| Json.parseCtorFields (Json.mkObj [("t", Json.mkObj [("a", 1), ("", 3)])]) "t" 2 (some #[`a, Name.mkNum `x 1])

def badMap : FileMap := { source := "éa\nb", positions := #[0, ⟨1⟩, ⟨4⟩] }
#eval IO.println (badMap.ofPosition ⟨2, 0⟩).byteIdx
#eval IO.println (badMap.ofPosition ⟨2, 2⟩).byteIdx
#eval IO.println (badMap.ofPosition ⟨9, 1⟩).byteIdx
#eval IO.println (badMap.ofPosition ⟨1, 5⟩).byteIdx

#eval IO.println (Declaration.axiomDecl { name := `x, levelParams := [], type := mkConst `Nat, isUnsafe := false }).definitionVal!.name

def m : MVarId := ⟨`m⟩
#eval IO.println (({} : MetavarContext).getDecl m).userName
#eval IO.println ((({} : MetavarContext).setMVarKind m .syntheticOpaque).findDecl? m |>.map (·.kind.isSyntheticOpaque))
#eval do
  let mctx := ({} : MetavarContext).setMVarUserName m `foo
  IO.println s!"{(mctx.findDecl? m).map fun (d : MetavarDecl) => d.userName} {(mctx.userNames.find? `foo).map fun (v : MVarId) => v.name}"
#eval IO.println ((({} : MetavarContext).setMVarUserNameTemporarily m `bar).findDecl? m |>.map (·.userName))
#eval IO.println ((({} : MetavarContext).setMVarType m (mkConst `T)).findDecl? m |>.map (·.type))
#eval IO.println (({} : MetavarContext).getLevelDepth ⟨`u⟩)
#eval IO.println (({} : MetavarContext).getLevelDecl ⟨`u⟩).depth

def insts : LocalInstances := #[{ className := `C, fvar := mkConst `c }, { className := `D, fvar := mkFVar ⟨`x⟩ }]
#eval IO.println ((insts.erase ⟨`x⟩).map (·.className))
#eval IO.println ((insts.erase ⟨.anonymous⟩).map (·.className))
#eval IO.println ((insts.erase ⟨`y⟩).map (·.className))

#eval show MetaM Unit from do
  let lctx := ({} : LocalContext).mkLocalDecl ⟨`f⟩ `f (mkConst `Nat) .default .auxDecl
  let lctx := lctx.mkLocalDecl ⟨`g⟩ `g (mkConst `Nat)
  let lctx' ← instantiateLCtxMVars lctx
  IO.println (lctx'.foldl (fun (n : Nat) _ => n + 1) 0)

structure Foo where x : Nat
unsafe instance : TypeName Foo := .mk _ ``Foo
unsafe def lazyBad : MessageData :=
  m!"a" ++ .ofLazy (fun _ => pure (Dynamic.mk (Foo.mk 5))) (fun _ => false) ++ m!"b"
#eval show IO Unit from do IO.println (← (unsafe lazyBad).format)

#eval show CoreM Unit from do
  let env ← getEnv
  IO.println (getStructureInfo env `Nat).structName
  IO.println (getStructureCtor env `Nat).name
  IO.println (getStructureCtor env `Nat.add).name
  IO.println (getStructureCtor env `Prod).name
  let env' := registerStructure env { structName := `Foo, fields := #[] }
  IO.println ((getStructureInfo? env' `Foo).map (·.fieldNames))
  IO.println (ResolveName.resolveNamespaceUsingScope? env `Lean (Name.mkNum `Lean 1))
  IO.println (← ensureNonAmbiguous (m := CoreM) Syntax.missing [])
  IO.println (mkConst `x).fvarId!.name

#eval show IO Unit from do
  let e := mkConst `x
  IO.println e.appFn!
  IO.println e.appArg!
  IO.println e.appFn!'
  IO.println e.appArg!'
  IO.println e.sortLevel!
  IO.println e.bvarIdx!
  IO.println e.mvarId!.name
  IO.println e.bindingName!
  IO.println e.bindingDomain!
  IO.println e.bindingBody!
  IO.println (repr e.bindingInfo!)
  IO.println e.letName!
  IO.println e.letType!
  IO.println e.letValue!
  IO.println e.letBody!
  IO.println e.letNondep!
  IO.println e.mdataExpr!
  IO.println e.projExpr!
  IO.println e.projIdx!
  IO.println <| match e.litValue! with
    | .natVal k => s!"nat {k}"
    | .strVal s => s!"str {s}"
  let n := mkNatLit 1
  IO.println n.constName!
  IO.println n.constLevels!

def ax : ConstantInfo := .axiomInfo { name := `ax, levelParams := [], type := mkConst `Nat, isUnsafe := false }
def thm : ConstantInfo := .thmInfo { name := `thm, levelParams := [], type := mkConst `True, value := mkConst `True.intro, all := [`thm] }
def opq : ConstantInfo := .opaqueInfo { name := `opq, levelParams := [], type := mkConst `Nat, value := mkNatLit 0, isUnsafe := false, all := [`opq] }
def cd : LocalDecl := .cdecl 0 ⟨`a⟩ `a (mkConst `Nat) .default .default
def ld : LocalDecl := .ldecl 1 ⟨`b⟩ `b (mkConst `Nat) (mkNatLit 1) true .default
#eval show IO Unit from do
  IO.println (ax.value!)
  IO.println (thm.value!)
  IO.println (opq.value!)
  IO.println (thm.value! (allowOpaque := true))
  IO.println (ax.inductiveVal!.name)
  IO.println (Level.zero.mvarId!.name)
  IO.println (cd.value)
  IO.println (ld.value)
  IO.println (ld.value (allowNondep := true))
  IO.println (ld.setBinderInfo .implicit).userName
  IO.println ((({} : LocalContext).lastDecl).map (·.userName))
  let lctx := ({} : LocalContext).mkLocalDecl ⟨`c⟩ `c (mkConst `Nat)
  IO.println ((lctx.getAt? 0).map (·.userName))
  IO.println ((lctx.getAt? 3).map (·.userName))
  IO.println ((lctx.lastDecl).map (·.userName))

-- An unknown variable: `LocalContext.get!`, and what reads the context through it.
#eval show MetaM Unit from do
  let lctx := ({} : LocalContext).mkLocalDecl ⟨`c⟩ `c (mkConst `Nat)
  IO.println s!"{(lctx.get! ⟨`c⟩).userName} {(lctx.get! ⟨`d⟩).userName} {(lctx.get! ⟨`d⟩).type}"
  IO.println (lctx.getFVar! (.fvar ⟨`d⟩)).userName
  IO.println (lctx.getFVar! (mkConst `c)).userName
  let renamed := lctx.setUserName ⟨`d⟩ `e
  IO.println s!"{renamed.contains ⟨`d⟩} {(renamed.get! ⟨`c⟩).userName} {renamed.decls.size}"

-- `default : Expr` and `default : SubExpr.Pos` after a panic.
#eval IO.println s!"{SubExpr.Pos.root.tail.asNat} {SubExpr.Pos.root.head} {(SubExpr.Pos.root.push 4).asNat} {(SubExpr.Pos.root.push 3).tail.asNat}"
open Lean.Elab.Tactic.Do in
#eval IO.println s!"{(SplitInfo.ite (mkConst `x)).resTy} {(SplitInfo.cond (mkConst `x)).altInfos.map (·.2)}"
"#

#eval show IO Unit from do
  IO.FS.writeFile "delegation_panics_child.lean" inner
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["delegation_panics_child.lean"]
    env := #[("LEAN_BACKTRACE", "0")]
  }
  IO.print out.stderr
  IO.print out.stdout
  IO.println s!"exit code {out.exitCode}"
