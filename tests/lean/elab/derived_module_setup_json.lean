import Lean
/-!
spec 002 FR17: `ModuleSetup`'s derived JSON over its hand-written field instances (lean-types'
bases): `NameMap.toJson`/`fromJson?`, `LeanOptions`, `LeanOptionValue`, `ImportArtifacts`,
`Plugin.fromJson?`.
-/
open Lean

def opts : LeanOptions :=
  ⟨((∅ : NameMap LeanOptionValue).insert `pp.all (.ofBool true)).insert `maxHeartbeats (.ofNat 5)
    |>.insert `weak.x (.ofString "s")⟩

def setup : ModuleSetup :=
  { name := `Foo.Bar, package? := some "pkg", isModule := true,
    imports? := some #[{ module := `Init }],
    importArts := (∅ : NameMap ImportArtifacts).insert `Init ⟨#[#["a.olean"], #["a.ir"]]⟩,
    dynlibs := #["lib.so"], plugins := #[{ path := "p.so", initFn? := some "init" }],
    options := opts }

#eval (toJson setup).compress
#eval match fromJson? (α := ModuleSetup) (toJson setup) with
  | .ok s => (toJson s).compress
  | .error e => e

/-- A setup object with `field` set to the JSON `v`, read back. -/
def parseWith (field v : String) : String :=
  let base := [("name", "\"M\""), ("isModule", "false"), ("dynlibs", "[]"), ("importArts", "{}"),
    ("plugins", "[]"), ("options", "{}")]
  let kvs := (base.filter (·.1 != field)) ++ [(field, v)]
  let s := "{" ++ ", ".intercalate (kvs.map fun (k, v) => s!"\"{k}\": {v}") ++ "}"
  match Json.parse s with
  | .ok j => match fromJson? (α := ModuleSetup) j with
    | .ok s => (toJson s).compress
    | .error e => e
  | .error e => e

#eval parseWith "plugins" "[\"x.so\", {\"path\": \"y.so\", \"initFn\": null}]"
#eval parseWith "plugins" "[3]"
#eval parseWith "plugins" "[{\"path\": 1, \"initFn\": null}]"
#eval parseWith "options" "{\"a\": 1, \"b\": \"t\", \"c\": false}"
#eval parseWith "options" "{\"a\": 1.5}"
#eval parseWith "options" "{\"a\": -1}"
#eval parseWith "options" "{\"a\": null}"
#eval parseWith "options" "[]"
#eval parseWith "importArts" "3"
#eval parseWith "importArts" "{\"[anonymous]\": [[\"x\"]], \"A.B\": [[\"y\"], []]}"
#eval parseWith "importArts" "{\"\": [[\"x\"]]}"
#eval parseWith "importArts" "{\"A\": [\"x\"]}"
