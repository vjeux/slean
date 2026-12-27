//! Step 169 (spec 035 FR33): programs that import `Lean` and have a `lean_initialize` of their own, so that a start initializes the runtime and
//! what they import, and not all of Lean. Stock Lean's linker takes the program's then. Each has to say with slean what it says with stock
//! Lean: also one that reads modules, which slean's own setup is needed for, and one that calls code that only Lean's compiler makes.

use super::write;
use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::Command;

/// What the project does that has shown this (`cristianoc/TScert`), and the same with a definition that gives way to another.
const RUNTIME_ALONE: [(&str, &str); 2] = [
    ("strong", "void lean_initialize(void)"),
    ("weak", "__attribute__((weak)) void lean_initialize(void)"),
];

/// How many of Lean's builtin attributes are registered says whether all of Lean was initialized. Both read modules: the files, of which slean's
/// toolchain has none, and their extensions' entries, of which slean's import leaves some for later.
const READS: &str = "\
import Lean
open Lean
def count (d : ModuleData) : Nat := d.entries.foldl (fun n (_, es) => n + es.size) 0
def main (args : List String) : IO Unit := do
  let lib : System.FilePath := args.head!
  let core := modToFilePath lib `Init.Core \"olean\"
  IO.println s!\"attributes: {(← getBuiltinAttributeNames).length}, a module's file: {← core.pathExists}\"
  let (d, _) ← readModuleData core
  IO.println s!\"read: {d.constNames.size} constants, {count d} entries\"
  searchPathRef.set [lib]
  let env ← importModules #[{module := `Init.Core}] {}
  IO.println s!\"imported: {env.header.moduleData.foldl (fun n d => n + count d) 0} entries\"
";

/// A program of the module system, whose modules initialize what others need of them as it runs, and no more.
const JSON: &str = "\
module
import Lean.Data.Json
import Lean.Util.SCC
open Lean
def parts : List (List Nat) := SCC.scc [1, 2, 3] fun n => if n = 1 then [2] else if n = 2 then [1] else []
public def main (args : List String) : IO Unit := do
  let j := Json.mkObj [(\"args\", toJson args.tail), (\"parts\", toJson parts)]
  IO.println <| match Json.parse j.compress with
    | .ok j => j.pretty
    | .error e => e
";

/// Its C reads a constant that slean's library lacks: before anything is initialized, and as the program runs.
const LACKS: &str = "\
import Lean.Server.FileWorker.InlayHints
@[extern \"is_there\"] opaque isThere : Unit → UInt32
def early : UInt32 := isThere ()
def main : IO Unit := IO.println s!\"{early} {isThere ()}\"
";
const LACKS_C: &str = "\
extern void *l_Lean_Server_FileWorker_instTypeNameInlayHintState;
static unsigned at_first;
__attribute__((constructor)) static void loaded(void) { at_first = !!l_Lean_Server_FileWorker_instTypeNameInlayHintState; }
unsigned is_there(void *u) { return 10 * at_first + !!l_Lean_Server_FileWorker_instTypeNameInlayHintState; }
";

/// `lean_main` is the name that `lean`'s own `main` calls, which a program may have for something else.
const MAIN: &str = "\
import Lean.Data.Json
@[export lean_main] def entry (n : UInt32) : UInt32 := n + 1
@[extern \"lean_main\"] opaque viaC (n : UInt32) : UInt32
def main (args : List String) : IO Unit := IO.println s!\"{viaC args.length.toUInt32} {(Lean.toJson args.tail).compress}\"
";

/// The programs: a name, its root module and its C file.
fn programs() -> Vec<(String, &'static str, String)> {
    let mut all = Vec::new();
    for (how, define) in RUNTIME_ALONE {
        let own = format!(
            "void lean_initialize_runtime_module(void);\n{define} {{ lean_initialize_runtime_module(); }}\n"
        );
        all.push((format!("reads_{how}"), READS, own.clone()));
        all.push((format!("json_{how}"), JSON, own.clone()));
        all.push((format!("lacks_{how}"), LACKS, own + LACKS_C));
    }
    all.push(("main_of_its_own".into(), MAIN, String::new()));
    all
}

/// What each program says that `lake` builds in `ws`, whose toolchain's modules are in `lib`.
fn said(ws: &Path, lake: &Path, lib: &Path, env: &[(&str, &str)]) -> Result<Vec<String>, String> {
    let mut lakefile = String::from("name = \"own\"\n");
    for (name, root, c) in programs() {
        lakefile += &format!(
            "[[lean_exe]]\nname = \"{name}\"\nroot = \"Root_{name}\"\nmoreLinkArgs = [\"{name}.c\"]\n"
        );
        write(&ws.join(format!("Root_{name}.lean")), root)?;
        write(&ws.join(format!("{name}.c")), &c)?;
    }
    write(&ws.join("lakefile.toml"), &lakefile)?;
    let run = |mut c: Command| {
        let ran = c.current_dir(ws).output();
        let ran = ran.map_err(|e| format!("{c:?}: {e}"))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok::<_, String>((ran.status, said))
    };
    let mut all = Vec::new();
    for (name, ..) in programs() {
        let mut build = users_command(lake);
        build.args(["build", &name]).envs(env.iter().copied());
        let (status, said) = run(build)?;
        if !status.success() {
            all.push(format!("{name}: the build fails:\n{said}"));
            continue;
        }
        let mut program = users_command(ws.join(".lake/build/bin").join(&name));
        program.arg(lib).arg("another");
        let (status, said) = run(program)?;
        all.push(format!("{name}: {status}\n{said}"));
    }
    Ok(all)
}

/// How such programs differ from stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let of = |root: &str| Path::new(root).join("lib/lean");
    let stock_lib = of(&crate::util::lean_sysroot()?.display().to_string());
    let stock = said(
        &scratch.join("stock"),
        &super::reference_lake()?,
        &stock_lib,
        &[],
    )?;
    let slean = said(&scratch.join("slean"), lake, &of(sysroot.1), &[sysroot])?;
    if let Some(fails) = stock
        .iter()
        .find(|said| !said.contains(": exit status: 0\n"))
    {
        return Err(format!("stock Lean: {fails}"));
    }
    let differ = stock.iter().zip(&slean).filter(|(a, b)| a != b);
    Ok(differ
        .map(|(a, b)| format!("{b}\nstock Lean:\n{a}"))
        .collect())
}
