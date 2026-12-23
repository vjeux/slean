//! Step 118 (spec 031 FR130): the Lean that `lake build` builds with is the one Lake is installed with,
//! whatever `LEAN_SYSROOT` says, or under `LAKE_OVERRIDE_LEAN` the one that is asked for; and everything in
//! slean goes by it. Two builds each, slean's and stock Lake's.

use std::path::Path;
use std::process::Command;

/// A library of the workspace has C of its own, so that `lean` loads it as one, and calls nothing but its own
/// functions; loading it needs the initializers of what it imports, which slean makes of its toolchain's library.
const LAKEFILE: &str = "import Lake
open Lake DSL System
package w
target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / \"c.c\"
  buildO (pkg.buildDir / \"c.o\") src #[] #[\"-fPIC\"] \"cc\"
extern_lib libc pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"c\") #[← c.o.fetch]
lean_lib Native where precompileModules := true
lean_lib Uses
@[default_target] lean_lib Plain
";

const FILES: [(&str, &str); 6] = [
    ("lakefile.lean", LAKEFILE),
    ("c.c", "unsigned next(unsigned x) { return x + 1; }\n"),
    (
        "Native.lean",
        "import Std.Data.HashMap\n@[extern \"next\"] opaque next (x : UInt32) : UInt32\n\
         def look (n : Nat) : Option Nat := (Std.HashMap.ofList [(1, 2)])[n]?\n",
    ),
    ("Uses.lean", "import Native\n#eval (next 4, look 1)\n"),
    ("Plain/Of.lean", "def three : Nat := 3\n"),
    (
        "Plain.lean",
        "import Plain.Of\n#eval (three, Lean.versionString)\n",
    ),
];

/// What `lake build targets` with the variables `vars` does in the workspace `ws`: its exit code, what the
/// modules print, and how many it built.
fn build(
    ws: &Path,
    lake: &Path,
    targets: &[&str],
    vars: &[(&str, &str)],
) -> Result<(i32, Vec<String>, usize), String> {
    let o = Command::new(lake)
        .arg("build")
        .args(targets)
        .current_dir(ws)
        .env_remove("LEAN_SYSROOT")
        .env_remove("SLEAN_PACK")
        // (each build builds, whatever another one put into Lake's artifact cache)
        .env("LAKE_ARTIFACT_CACHE", "false")
        .envs(vars.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
    let lines = || text.iter().flat_map(|t| t.lines());
    // (what the modules print, and whatever is no line of Lake's own)
    let lakes = [
        "✔ ",
        "ℹ ",
        "Build completed",
        "info: w: ",
        "info: toolchain ",
    ];
    let said = lines().filter(|l| lakes.iter().all(|own| !l.starts_with(own)));
    // (in whatever order: neither module waits for the other)
    let mut said: Vec<String> = said.map(str::to_string).collect();
    said.sort();
    Ok((
        o.status.code().unwrap_or(-1),
        said,
        lines().filter(|l| l.contains("] Built ")).count(),
    ))
}

/// The files with the extension `ext` under `dir`.
fn files(dir: &Path, ext: &str) -> usize {
    let entries = std::fs::read_dir(dir).into_iter().flatten().flatten();
    entries
        .map(|e| match e.path() {
            p if p.is_dir() => files(&p, ext),
            p => usize::from(p.extension().is_some_and(|x| x == ext)),
        })
        .sum()
}

/// See the module's words: what's wrong.
pub(super) fn wrong(scratch: &Path, lake: &Path) -> Result<Vec<String>, String> {
    let stock = super::reference_lake()?;
    let home = stock.parent().and_then(Path::parent);
    let home = home.ok_or("no stock Lean")?.display().to_string();
    let lean = stock.with_file_name(if cfg!(windows) { "lean.exe" } else { "lean" });
    let lean = lean.display().to_string();
    let missing = scratch.join("none").display().to_string();
    let over = ("LAKE_OVERRIDE_LEAN", "true");
    let all: &[&str] = &["Uses", "Plain"];
    // (what is set; what is built: a library built for another Lean than Lake's own is stock Lake's affair)
    let cases = [
        (vec![("LEAN_SYSROOT", home.as_str())], all, true),
        (vec![("LEAN_SYSROOT", missing.as_str())], all, true),
        (
            vec![over, ("LEAN_SYSROOT", home.as_str())],
            &["Plain"],
            false,
        ),
        (vec![over, ("LEAN", lean.as_str())], &["Plain"], false),
    ];
    let mut wrong = Vec::new();
    for (vars, targets, own) in cases {
        let mut right = None;
        for (side, lake, pack) in [
            ("stock", stock.as_path(), None),
            ("slean", lake, None),
            ("slean", lake, Some(("SLEAN_PACK", "0"))),
        ] {
            let ws = scratch.join("ws");
            let _ = std::fs::remove_dir_all(&ws);
            super::write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            for (file, text) in FILES {
                super::write(&ws.join(file), text)?;
            }
            let vars: Vec<_> = vars.iter().copied().chain(pack).collect();
            let first = build(&ws, lake, targets, &vars)?;
            let again = build(&ws, lake, targets, &vars)?;
            if side == "stock" {
                // (3 modules, or 5 with the library and what it is linked of)
                if first.0 != 0 || first.2 < 2 || again.2 != 0 {
                    return Err(format!("stock Lake, {vars:?}: {first:?}, again {again:?}"));
                }
                right = Some((first.0, first.1, again));
                continue;
            }
            // Packs with slean's own `lean` alone, and then no `.olean` file beside them.
            let packs = own && pack.is_none();
            let lib = ws.join(".lake/build/lib");
            let kept = (files(&lib, "slean") > 0, files(&lib, "olean") > 0);
            if kept != (packs, !packs) {
                wrong.push(format!(
                    "{vars:?}: `.slean` files: {}, `.olean` files: {}",
                    kept.0, kept.1
                ));
            }
            let got = Some((first.0, first.1, again));
            if got != right {
                wrong.push(format!("{vars:?}: {got:?}; stock Lake: {right:?}"));
            }
        }
    }
    Ok(wrong)
}
