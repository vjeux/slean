//! Step 115 (spec 017 FR73): a module that a slean with another number wrote is built again, whatever Lake's
//! records say of it, and nothing reads it until then. One that this slean or stock Lean wrote stays.
//!
//! The other slean has the value of a constant wrong: its module is put in the place of the right one, with
//! the right one's records, so that only the number tells. With this slean's number the same module stays,
//! which shows that nothing else would.

use super::{Outcome, write};
use slean_pack::{format::MADE_AT, lake_traces};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The words stock Lean has for an `.olean` file that another version wrote.
const REFUSED: &str = "incompatible header";

/// Who wrote what is put in place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum By {
    Us,
    Another,
    /// Stock Lean, or a slean from before there was a number, which nothing tells apart.
    Unsaid,
}

/// A workspace, and what runs in it.
struct Side<'a> {
    ws: PathBuf,
    lake: &'a Path,
    sysroot: Option<(&'a str, &'a str)>,
    /// Modules kept as `.slean` files, not `.olean` files.
    pack: bool,
}

impl Side<'_> {
    fn run(&self, args: &[&str]) -> Result<Outcome, String> {
        let mut c = Command::new(self.lake);
        c.args(args)
            .current_dir(&self.ws)
            .env("SLEAN_CDN", "0")
            .env("XDG_CACHE_HOME", self.ws.join("cache"))
            .env_remove("SLEAN_PACK")
            .env_remove("LAKE_ARTIFACT_CACHE")
            .envs(self.sysroot);
        if !self.pack {
            c.env("SLEAN_PACK", "0");
        }
        let o = c
            .output()
            .map_err(|e| format!("{}: {e}", self.lake.display()))?;
        Ok(Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        })
    }

    /// The modules that `lake build` with `args` builds, by name; an error when it fails.
    fn built(&self, args: &[&str]) -> Result<Vec<String>, String> {
        let o = self.run(&[&["build"], args].concat())?;
        if o.code != 0 {
            return Err(format!(
                "lake build {args:?}: {}\n{}{}",
                o.code, o.out, o.err
            ));
        }
        let mut names: Vec<String> = o
            .out
            .lines()
            .filter_map(|l| l.split_once("] Built ")?.1.split([' ', ':']).next())
            .map(str::to_string)
            .collect();
        names.sort();
        Ok(names)
    }

    /// What `lean` says of a file that imports the module.
    fn read(&self) -> Result<String, String> {
        let o = self.run(&["env", "lean", "Probe.lean"])?;
        let refused = (o.code != 0 && o.out.contains(REFUSED)) || o.err.contains(REFUSED);
        Ok(if refused {
            REFUSED.to_string()
        } else {
            format!("{}{}", o.out.trim(), o.err.trim())
        })
    }

    fn source(&self, value: u32) -> Result<(), String> {
        write(
            &self.ws.join("W/A.lean"),
            &format!("def u : Nat := {value}\n"),
        )
    }

    fn module(&self, name: &str) -> PathBuf {
        let ext = if self.pack { "slean" } else { "olean" };
        self.ws
            .join(".lake/build/lib/lean/W")
            .join(format!("{name}.{ext}"))
    }

    fn made(ws: PathBuf, lake: &Path, pack: bool) -> Result<(), String> {
        let _ = (lake, pack);
        let _ = std::fs::remove_dir_all(&ws);
        write(&ws.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        write(&ws.join("lakefile.lean"), &lakefile(3))?;
        write(&ws.join("W/B.lean"), "import W.A\ndef v : Nat := u + 1\n")?;
        write(&ws.join("W.lean"), "import W.B\n")?;
        write(&ws.join("Probe.lean"), "import W\n#eval u\n")
    }
}

/// The workspace's configuration, whose script prints `value`.
fn lakefile(value: u32) -> String {
    format!(
        "import Lake\nopen Lake DSL\npackage w\n@[default_target] lean_lib W\ndef number := {value}\nscript value do\n  IO.println number\n  return 0\n"
    )
}

fn failed(p: &Path) -> impl Fn(std::io::Error) -> String {
    let p = p.display().to_string();
    move |e| format!("{p}: {e}")
}

fn copy(from: &Path, to: &Path) -> Result<(), String> {
    // (a new file: the one there may be mapped)
    let _ = std::fs::remove_file(to);
    std::fs::copy(from, to).map(drop).map_err(failed(from))
}

/// Makes the pack at `file` one that a slean with another number made.
fn as_another_s(file: &Path) -> Result<(), String> {
    let mut b = std::fs::read(file).map_err(failed(file))?;
    b[MADE_AT] ^= 1;
    let _ = std::fs::remove_file(file);
    std::fs::write(file, b).map_err(failed(file))
}

/// Has the trace at `file`, of a module or a configuration that slean wrote, say who did.
fn trace_says(file: &Path, by: By) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(failed(file))?;
    let ours = slean_base::made::trace_start();
    let rest = text
        .strip_prefix(ours)
        .ok_or_else(|| format!("{}: without slean's number: {text}", file.display()))?;
    let text = match by {
        By::Us => return Ok(()),
        By::Another => format!("{}{rest}", ours.replace(&slean_base::made::hex(), "0123")),
        By::Unsaid => format!("{{{rest}"),
    };
    std::fs::write(file, text).map_err(failed(file))
}

/// The other slean's module `W.A`, with the value 2 where the source says 3, in the place of the right one.
fn put_module(side: &Side<'_>, kept: &Path, by: By) -> Result<(), String> {
    let module = side.module("A");
    if side.pack {
        let records = lake_traces::read_pack(&module)
            .ok_or_else(|| format!("{}: no records", module.display()))?;
        copy(kept, &module)?;
        lake_traces::fill_pack(&module, &records)?;
        if by == By::Another {
            as_another_s(&module)?;
        }
        Ok(())
    } else {
        copy(kept, &module)?;
        trace_says(&module.with_extension("trace"), by)
    }
}

/// A module of the other slean's in a workspace that keeps modules as `.slean` files (`pack`) or not.
fn modules(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    pack: bool,
) -> Result<Vec<String>, String> {
    let ws = scratch.join(if pack { "slean-files" } else { "olean-files" });
    Side::made(ws.clone(), lake, pack)?;
    let side = Side {
        ws,
        lake,
        sysroot: Some(sysroot),
        pack,
    };
    let what = if pack { ".slean files" } else { ".olean files" };
    let kept = side.ws.join("kept");
    side.source(2)?;
    side.built(&[])?;
    copy(&side.module("A"), &kept)?;
    side.source(3)?;
    side.built(&[])?;
    let mut wrong = Vec::new();
    let mut must = |case: &str, got: String, want: &str| {
        if got != want {
            wrong.push(format!("{what}, {case}: {got}, not {want}"));
        }
    };
    let built = |args: &[&str]| side.built(args).map(|b| b.join(" "));
    must("the right module", side.read()?, "3");
    // Nothing but the number tells.
    put_module(&side, &kept, By::Us)?;
    // (what imports it may be built again: a `.slean` holds the hashes of its parts)
    let again = built(&[])?;
    must("this slean's, built", again.replace("W W.B", ""), "");
    must("this slean's, read", side.read()?, "2");
    // (an `.olean` file has no place for the number: only Lake knows)
    let read = if pack { REFUSED } else { "2" };
    for args in [&[][..], &["--old"], &["W.A"]] {
        // The right one's records again.
        side.source(4)?;
        side.built(&[])?;
        side.source(3)?;
        side.built(&[])?;
        put_module(&side, &kept, By::Another)?;
        let case = format!("another slean's, `lake build {}`", args.join(" "));
        must(&format!("{case}: before"), side.read()?, read);
        let o = side.run(&[&["build", "--no-build"], args].concat())?;
        must(&format!("{case}: --no-build"), o.code.to_string(), "3");
        must(&case, built(args)?, "W.A");
        must(&format!("{case}: read"), side.read()?, "3");
        must(&format!("{case}: again"), built(args)?, "");
    }
    if pack {
        for name in ["A", "B"] {
            as_another_s(&side.module(name))?;
        }
        must("two modules", built(&[])?, "W.A W.B");
        must("two modules, read", side.read()?, "3");
    } else {
        // Stock Lean's, or 1.9.0's: it stays.
        put_module(&side, &kept, By::Unsaid)?;
        must("one that nobody signed", built(&[])?, "");
    }
    Ok(wrong)
}

/// The configuration of a workspace, elaborated by the other slean from a file that says 2 where the one there
/// says 3.
fn configurations(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let ws = scratch.join("configuration");
    Side::made(ws.clone(), lake, true)?;
    let side = Side {
        ws,
        lake,
        sysroot: Some(sysroot),
        pack: true,
    };
    side.source(3)?;
    // (`0`: the workspace's first package)
    let config = side.ws.join(".lake/config/0");
    let (olean, trace) = (
        config.join("lakefile.olean"),
        config.join("lakefile.olean.trace"),
    );
    let kept = side.ws.join("kept");
    let value = || {
        side.run(&["script", "run", "value"])
            .map(|o| o.out.trim().to_string())
    };
    write(&side.ws.join("lakefile.lean"), &lakefile(2))?;
    value()?;
    copy(&olean, &kept)?;
    write(&side.ws.join("lakefile.lean"), &lakefile(3))?;
    let mut wrong = Vec::new();
    for (by, want) in [(By::Us, "2"), (By::Another, "3"), (By::Unsaid, "3")] {
        // (elaborated again, whatever was put there before)
        std::fs::remove_file(&trace).map_err(failed(&trace))?;
        if value()? != "3" {
            wrong.push(format!("the configuration, {by:?}: not the file's"));
        }
        copy(&kept, &olean)?;
        trace_says(&trace, by)?;
        let got = value()?;
        if got != want {
            wrong.push(format!("the configuration, {by:?}: {got}, not {want}"));
        }
    }
    Ok(wrong)
}

/// A workspace that stock Lake built is built for slean's too, and slean's builds go on from it.
fn stock_s(scratch: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let stock = super::reference_lake()?;
    let mut wrong = Vec::new();
    for pack in [true, false] {
        let ws = scratch.join(if pack {
            "stock-then-slean"
        } else {
            "stock-then-olean"
        });
        Side::made(ws.clone(), lake, pack)?;
        let first = Side {
            ws: ws.clone(),
            lake: &stock,
            sysroot: None,
            pack: false,
        };
        first.source(3)?;
        first.built(&[])?;
        let side = Side {
            ws,
            lake,
            sysroot: Some(sysroot),
            pack,
        };
        let mut must = |case: &str, got: String, want: &str| {
            if got != want {
                wrong.push(format!(
                    "after stock Lake (packs: {pack}), {case}: {got}, not {want}"
                ));
            }
        };
        must("built", side.built(&[])?.join(" "), "");
        write(
            &side.ws.join("W/B.lean"),
            "import W.A\ndef v : Nat := u + 2\n",
        )?;
        must("an edit", side.built(&[])?.join(" "), "W W.B");
        must("read", side.read()?, "3");
    }
    Ok(wrong)
}

/// The code of a module that `leanir` compiles after the module (`compiler.postponeCompile`), in files of its
/// own beside the module's: the other slean's stays when the module comes out the same, unless its own
/// trace says whose it is.
fn code_apart(scratch: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for pack in [true, false] {
        let ws = scratch.join(if pack { "code-slean" } else { "code-olean" });
        write(&ws.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\n[leanOptions]\nexperimental.module = true\ncompiler.postponeCompile = true\n[[lean_lib]]\nname = \"W\"\n",
        )?;
        let side = Side {
            ws,
            lake,
            sysroot: Some(sysroot),
            pack,
        };
        // (the types say nothing of the value)
        let build = |value: u32| -> Result<String, String> {
            write(
                &side.ws.join("W/A.lean"),
                &format!("module\n\npublic def u (n : Nat) : Nat := n + {value}\n"),
            )?;
            side.built(&["W.A:c"])?;
            let c = side.ws.join(".lake/build/ir/W/A.c");
            std::fs::read_to_string(&c).map_err(failed(&c))
        };
        let lib = side.ws.join(".lake/build/lib/lean/W");
        let files = [
            lib.join("A.ir"),
            lib.join("A.ir.sig"),
            side.ws.join(".lake/build/ir/W/A.c"),
        ];
        let kept = side.ws.join("kept");
        std::fs::create_dir_all(&kept).map_err(failed(&kept))?;
        let theirs = build(2)?;
        for (i, f) in files.iter().enumerate() {
            copy(f, &kept.join(i.to_string()))?;
        }
        let right = build(3)?;
        for by in [By::Us, By::Another] {
            for (i, f) in files.iter().enumerate() {
                copy(&kept.join(i.to_string()), f)?;
            }
            // (a `.slean` holds the trace of its module's code too)
            match (pack, by) {
                (true, By::Another) => as_another_s(&side.module("A"))?,
                (true, _) => {}
                (false, _) => trace_says(&lib.join("A.ir.trace"), by)?,
            }
            let c = build(3)?;
            let want = if by == By::Us { &theirs } else { &right };
            if theirs == right || c != *want {
                wrong.push(format!(
                    "code apart from its module (packs: {pack}), {by:?}: not the C expected:\n{c}"
                ));
            }
        }
    }
    Ok(wrong)
}

/// See the module's words: what's wrong.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = modules(scratch, lake, sysroot, true)?;
    wrong.extend(modules(scratch, lake, sysroot, false)?);
    wrong.extend(code_apart(scratch, lake, sysroot)?);
    wrong.extend(configurations(scratch, lake, sysroot)?);
    wrong.extend(stock_s(scratch, lake, sysroot)?);
    Ok(wrong)
}
