import Lake
import Lake.Load.Toml
/-!
spec 021 FR16: Lake's Reservoir JSON codecs (`RegistrySrc.toJson`/`fromJson?`,
`RegistryPkg.fromJson?`, `RegistryVer.fromJson?`), the TOML decoders `PathPatDescr.decodeToml`
(with the string patterns it holds) and `decodeRoots`, and `PackageEntry.ofV6` (through a 0.6.0
manifest), their results and error messages as Lean's compiled code has them.
-/
open Lean Lake Toml System

def json (s : String) : Json :=
  match Json.parse s with
  | .ok j => j
  | .error e => panic! e

def showSrc : RegistrySrc → String
  | .git data url gh db sd => s!"git {url} {gh} {db} {sd.map (·.toString)} ({data.size} keys)"
  | .other data => s!"other ({data.size} keys)"

def srcCase (s : String) : String :=
  match RegistrySrc.fromJson? (json s) with
  | .ok src => s!"{showSrc src} -> {src.toJson.compress}"
  | .error e => s!"error: {e}"

#eval srcCase "{\"gitUrl\": \"https://x/y.git\", \"host\": \"github\", \"repoUrl\": \"https://github.com/x/y\", \"defaultBranch\": \"main\", \"subDir\": \"sub\"}"
#eval srcCase "{\"gitUrl\": \"https://x/y.git\", \"host\": \"gitlab\", \"repoUrl\": \"https://gitlab.com/x/y\"}"
#eval srcCase "{\"gitUrl\": \"https://x/y.git\", \"defaultBranch\": null}"
#eval srcCase "{\"type\": \"tarball\", \"url\": \"https://x/y.tgz\"}"
#eval srcCase "{\"gitUrl\": null}"
#eval srcCase "[1, 2]"
#eval srcCase "{\"gitUrl\": 3}"
#eval srcCase "{\"gitUrl\": \"u\", \"host\": false}"
#eval srcCase "{\"gitUrl\": \"u\", \"host\": \"github\", \"repoUrl\": 1}"
#eval srcCase "{\"gitUrl\": \"u\", \"subDir\": 2}"

def pkgCase (s : String) : String :=
  match RegistryPkg.fromJson? (json s) with
  | .ok pkg =>
    s!"{pkg.name} {pkg.fullName} [{", ".intercalate (pkg.sources.map showSrc).toList}] {pkg.data.compress}"
  | .error e => s!"error: {e}"

#eval pkgCase "{\"name\": \"y\", \"fullName\": \"x/y\", \"sources\": [{\"gitUrl\": \"https://x/y.git\", \"host\": \"github\", \"repoUrl\": \"r\"}, {\"k\": 1}]}"
#eval pkgCase "{\"name\": \"y\", \"fullName\": \"x/y\"}"
#eval pkgCase "{\"name\": \"y\", \"fullName\": \"x/y\", \"sources\": null}"
#eval pkgCase "{\"fullName\": \"x/y\"}"
#eval pkgCase "{\"name\": \"y\", \"fullName\": 7}"
#eval pkgCase "{\"name\": \"y\", \"fullName\": \"x/y\", \"sources\": {\"a\": 1}}"
#eval pkgCase "{\"name\": \"y\", \"fullName\": \"x/y\", \"sources\": [{\"gitUrl\": 1}]}"
#eval pkgCase "\"pkg\""

def verCase (s : String) : String :=
  match RegistryVer.fromJson? (json s) with
  | .ok v => s!"{v.version} {v.revision}"
  | .error e => s!"error: {e}"

#eval verCase "{\"version\": \"1.2.3\", \"revision\": \"abc\"}"
#eval verCase "{\"version\": \"0.1.0-rc1\", \"revision\": \"def\", \"extra\": true}"
#eval verCase "{\"version\": \"1.x\", \"revision\": \"abc\"}"
#eval verCase "{\"version\": 1, \"revision\": \"abc\"}"
#eval verCase "{\"version\": \"1.2.3\"}"
#eval verCase "{\"revision\": \"abc\"}"
#eval verCase "null"

def parseToml (s : String) : IO Table := do
  match ← (loadToml (Parser.mkInputContext s "<test>")).toBaseIO with
  | .ok t => pure t
  | .error _ => throw <| IO.userError "TOML parse failed"

def showErrs (es : Array DecodeError) : String :=
  ", ".intercalate (es.map (·.msg)).toList

def pathCase (s : String) : IO Unit := do
  let t ← parseToml s
  let some v := t.find? `p | IO.println "no p"
  match (PathPatDescr.decodeToml v).run #[] with
  | .ok d es =>
    let paths : List FilePath := ["a/b.lean", "a/c.olean", "README.md", "src/Main.lean", "x"]
    IO.println s!"ok {paths.map (d.matches ·)} [{showErrs es}]"
  | .error _ es => IO.println s!"error [{showErrs es}]"

#eval pathCase "p = {path = [\"a/b.lean\", \"x\"]}"
#eval pathCase "p = {extension = {startsWith = \"le\"}}"
#eval pathCase "p = {fileName = \"*\"}"
#eval pathCase "p = {fileName = {not = {endsWith = \".md\"}}}"
#eval pathCase "p = {path = {any = [{startsWith = \"src\"}, [\"x\"]]}}"
#eval pathCase "p = {path = {all = [{startsWith = \"a\"}, {endsWith = \"lean\"}]}}"
#eval pathCase "p = {extension = {preset = \"lean\"}}"
#eval pathCase "p = {extension = \"lean\"}"
#eval pathCase "p = {path = 3}"
#eval pathCase "p = {other = 1}"
#eval pathCase "p = \"a\""
#eval pathCase "p = {path = {any = [1, {startsWith = 2}]}}"
#eval pathCase "p = {path = {not = {preset = \"x.y\"}}}"

def rootsCase (s : String) : IO Unit := do
  let t ← parseToml s
  let some v := t.find? `roots | IO.println "no roots"
  let cfg : LeanLibConfig `Foo := { srcDir := "." }
  match (decodeRoots t v cfg).run #[] with
  | .ok cfg es =>
    IO.println s!"{cfg.roots} {cfg.globs.map (·.toString)} [{showErrs es}]"

#eval rootsCase "roots = [\"A\", \"B.C\"]"
#eval rootsCase "roots = [\"A\"]\nglobs = [\"G\"]"
#eval rootsCase "roots = [\"A\", 2]"
#eval rootsCase "roots = \"A\""

def manifestCase (s : String) : String :=
  match Manifest.parse s with
  | .ok m =>
    let showEntry (e : PackageEntry) :=
      let src := match e.src with
        | .path dir copy => s!"path {dir} {copy}"
        | .git url rev inputRev? subDir? => s!"git {url} {rev} {inputRev?} {subDir?.map (fun (p : FilePath) => p.toString)}"
      s!"{e.name} '{e.scope}' {e.inherited} {e.configFile} {e.manifestFile?.map (fun (p : FilePath) => p.toString)} {src}"
    s!"{m.name} [{"; ".intercalate (m.packages.map showEntry).toList}]"
  | .error e => s!"error: {e}"

#eval manifestCase "{\"version\": 6, \"packagesDir\": \".lake/packages\", \"packages\": [{\"git\": {\"url\": \"https://x/y.git\", \"subDir?\": \"sub\", \"rev\": \"abc\", \"opts\": {}, \"name\": \"y\", \"inputRev?\": \"main\", \"inherited\": false}}, {\"path\": {\"opts\": {}, \"name\": \"bar\", \"inherited\": true, \"dir\": \"./bar\"}}]}"
#eval manifestCase "{\"version\": \"0.6.0\", \"packages\": [{\"git\": {\"url\": \"u\", \"subDir?\": null, \"rev\": \"r\", \"opts\": {}, \"name\": \"z\", \"inputRev?\": null, \"inherited\": true}}]}"
