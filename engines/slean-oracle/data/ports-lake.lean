/-!
What the functions of Lake are called with, beside what `ports.lean` has for all (spec 040 FR126): packages, libraries, programs, modules and a
workspace, as no file of a project has to exist for them, and what a function generic over a monad asks of Lake's own classes.
-/
namespace Calls.Lakes
open _root_.Lake

def config1 : PackageConfig (.num `pkg 0) `pkg := ∅
def config2 : PackageConfig (.num `«a-b».c 1) `«a-b».c := {
  buildDir := "..", srcDir := "s/./t", leanLibDir := "/abs", nativeLibDir := "é", binDir := "", irDir := "../x"
  platformIndependent := some true, precompileModules := true, moreLeanArgs := #["-DmaxRecDepth=5", ""], moreLinkArgs := #["-lm"]
  leanOptions := #[⟨`pp.all, true⟩, ⟨`maxRecDepth, (18446744073709551616 : Nat)⟩, ⟨`a.b, "c"⟩], buildType := .debug }
def pkg1 : Package := {
  wsIdx := 0, baseName := `pkg, origName := `pkg, dir := "/w", relDir := ".", config := config1, configFile := "/w/lakefile.toml"
  relConfigFile := "lakefile.toml", relManifestFile := "lake-manifest.json", scope := "", remoteUrl := "" }
def pkg2 : Package := {
  wsIdx := 1, baseName := `«a-b».c, origName := `«a-b».c, dir := "", relDir := "", config := config2, configFile := "x", relConfigFile := ""
  relManifestFile := "", scope := "leanprover", remoteUrl := "https://github.com/a/b.git", depIdxs := #[0] }
def lib1 : LeanLib := { pkg := pkg1, name := `Foo, config := {} }
def lib2 : LeanLib := {
  pkg := pkg2, name := `Foo.Bar
  config := {
    srcDir := "../q", roots := #[`Foo, `Foo.Bar, .anonymous, .num `Foo.«a.b» 1], globs := #[.one `Foo, .submodules `Foo.Bar, .andSubmodules `B]
    libName := "é", libPrefixOnWindows := true, defaultFacets := #[], extraDepTargets := #[`x], precompileModules := true
    moreLeanArgs := #["-DmaxRecDepth=6"], buildType := .release } }
def exe1 : LeanExe := { pkg := pkg1, name := `main, config := {} }
def exe2 : LeanExe := {
  pkg := pkg2, name := `a.b
  config := { srcDir := "/x", root := `Main.«é/», exeName := "", supportInterpreter := true, moreLinkArgs := #["", "-O3"] } }
def loaded : LoadedLakeConfig := {
  config := ∅, defaultCacheService := .reservoirService "https://r", defaultCacheUploadService? := none, cacheServices := {} }
def workspace : Workspace := {
  lakeEnv := default, lakeConfig := loaded, lakeCache := ⟨"/c"⟩, packages := #[pkg1, pkg2], size_packages_pos := by decide
  packages_wsIdx := by intro i h; match i, h with | 0, _ => rfl | 1, _ => rfl
  depIdxs_packages := by simp [pkg1, pkg2] }
instance : Nonempty JobQueue := inferInstanceAs (Nonempty (IO.Ref _))
-- (4.35 has a field more)
def build (_ : Unit) : BuildContext := by first
  | exact {
    opaqueWs := workspace, oldMode := true, trustHash := false, verbosity := .verbose, leanTrace := .nil "é", leanIncludeDirs := #[]
    registeredJobs := Log.io mkJobQueue }
  | exact {
    opaqueWs := workspace, oldMode := true, trustHash := false, verbosity := .verbose, leanTrace := .nil "é", registeredJobs := Log.io mkJobQueue }

/-- Types and their values, as `handMade` has them. -/
def values : List (String × List String) := [
  ("Lake.Package", ["Calls.Lakes.pkg1", "Calls.Lakes.pkg2"]),
  ("Lake.LeanLib", ["Calls.Lakes.lib1", "Calls.Lakes.lib2"]),
  ("Lake.LeanExe", ["Calls.Lakes.exe1", "Calls.Lakes.exe2"]),
  ("Lake.Module", ["{ lib := Calls.Lakes.lib1, name := `Foo.A }", "{ lib := Calls.Lakes.lib2, name := `Foo.Bar.«a.b» }",
    "{ lib := Calls.Lakes.lib2, name := .num (.str .anonymous \"é/x\") 5 }",
    "{ lib := Calls.Lakes.lib1, name := .anonymous }"]),
  ("Lake.Workspace", ["Calls.Lakes.workspace"])]

instance : MonadReaderOf Lake.Env Log := ⟨⟨"lakeEnv", some default⟩⟩
instance : MonadWorkspace Log := ⟨⟨"ws", some workspace⟩⟩
instance : _root_.Lake.MonadLog Log := ⟨fun e => ⟨s!"log[{e.level}: {e.message}]", some ()⟩⟩
instance [Calls.Log.Later] : MonadReaderOf BuildContext Log := ⟨⟨"build", some (build ())⟩⟩
def log (l : LogLevel) (s : String) : _root_.Lake.Log := .push .empty { level := l, message := s }
instance : MonadStateOf _root_.Lake.Log Log where
  get := ⟨"getLog", some (log .warning "é")⟩
  set s := ⟨s!"setLog[{s}]", some ()⟩
  modifyGet f := let (a, s) := f (log .error "∀"); ⟨s!"modifyLog[{s}]", some a⟩
instance : MonadStateOf ArgList Log where
  get := ⟨"args", some ["-abc", "--long=é", "x", "--", ""]⟩
  set s := ⟨s!"Args[{s}]", some ()⟩
  modifyGet f := let (a, s) := f ["--o v", "-é", "y"]; ⟨s!"ARGS[{s}]", some a⟩
instance : MonadCycleOf Nat Log where
  getCallStack := ⟨"stack", some [3, 4]⟩
  withCallStack s x := ⟨s!"Stack{s}({x.asked})", x.value⟩
  throwCycle c := ⟨s!"cycle{c}", none⟩
instance : MonadExceptOf _root_.Lake.Log.Pos Log := Log.excepts "tp" ⟨1⟩
instance : MonadDStore Nat (fun _ => Nat) Log := ⟨fun k => ⟨s!"fetch{k}", some (if k % 2 == 0 then some (k + 1) else none)⟩, fun k v => ⟨s!"store{k},{v}", some ()⟩⟩
instance : MixTrace Nat := ⟨fun a b => 10 * a + b⟩
instance : NilTrace Nat := ⟨3⟩
instance : MonadExit Log := ⟨fun n => ⟨s!"exit{n}", none⟩⟩
end Calls.Lakes

run_cmd Calls.run Calls.Lakes.values
