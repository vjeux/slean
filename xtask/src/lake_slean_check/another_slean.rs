//! Step 115 (spec 017 FR73): a module that a slean with another number wrote is built again, whatever Lake's
//! records say of it, and nothing reads it until then. One that this slean or stock Lean wrote stays.
//!
//! The other slean has the value of a constant wrong: its module is put in the place of the right one, with
//! the right one's records, so that only the number tells. With this slean's number the same module stays,
//! which shows that nothing else would.

use super::{Outcome, write};
use slean_pack::form::layout::KIND_AT;
use slean_pack::format::Profile;
use slean_pack::lake_traces;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The words stock Lean has for an `.olean` file that another version wrote.
const REFUSED: &str = "incompatible header";

/// Who wrote what is put in place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum By {
    Us,
    Another,
    /// A slean from before there was a number: the command that Lake logs in the trace sets a variable of its
    /// own.
    Older,
    /// One of the first, whose command has the toolchain's directory alone to tell.
    First,
    Stock,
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
            // (Lake's cache is where the line above puts it, whatever the caller has set: with `ELAN_HOME` it's in elan's directory, and
            // what another run saved there was restored where this step wants it built)
            .env_remove("LAKE_CACHE_DIR")
            .env_remove("ELAN_HOME")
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
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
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
    let at = slean_pack::raw::MADE_AT;
    b[at] ^= 1;
    let _ = std::fs::remove_file(file);
    std::fs::write(file, b).map_err(failed(file))
}

/// `text`, a trace's, whose logged command ran the `lean` or `leanir` of elan's toolchain `name`.
fn ran_by(text: &str, name: &str) -> Option<String> {
    let programs = ["/bin/lean ", "/bin/leanir "];
    let at = programs.iter().find_map(|p| text.find(p))?;
    let start = text[..at].rfind(' ')? + 1;
    let (before, after) = (&text[..start], &text[at..]);
    Some(format!("{before}/h/.elan/toolchains/{name}{after}"))
}

/// Has the trace at `file`, of a module or a configuration that slean wrote, say who did.
fn trace_says(file: &Path, by: By) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(failed(file))?;
    let ours = slean_base::made::trace_start();
    let rest = text
        .strip_prefix(ours)
        .ok_or_else(|| format!("{}: without slean's number: {text}", file.display()))?;
    let unnumbered = format!("{{{rest}");
    let lean = slean_base::lean_release::VERSION;
    let (stock, slean) = (
        format!("leanprover--lean4---v{lean}"),
        format!("vjeux--slean---v{lean}-slean.1.5.0"),
    );
    let text = match by {
        By::Us => return Ok(()),
        By::Another => Some(format!(
            "{}{rest}",
            ours.replace(&slean_base::made::hex(), "0123")
        )),
        By::Older => ran_by(&unnumbered, &stock)
            .filter(|t| t.contains(" LEAN_PATH="))
            .map(|t| t.replacen(" LEAN_PATH=", " SLEAN_INTERNAL_X=1 LEAN_PATH=", 1)),
        By::First => ran_by(&unnumbered, &slean),
        // (a configuration's logs no command)
        By::Stock => ran_by(&unnumbered, &stock).or_else(|| Some(unnumbered.clone())),
    };
    let text = text.ok_or_else(|| format!("{}: no command: {unnumbered}", file.display()))?;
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
    // (what imports it may be built again: a `.slean` holds the hashes of its parts; and not what asked it for nothing that's another, spec 043 FR34)
    let again = built(&[])?;
    must(
        "this slean's, built",
        again.replace("W ", "").replace("W.B", ""),
        "",
    );
    must("this slean's, read", side.read()?, "2");
    let mut cases = vec![
        (By::Another, &[][..]),
        (By::Another, &["--old"]),
        (By::Another, &["W.A"]),
    ];
    if !pack {
        for by in [By::Older, By::First] {
            cases.extend([(by, &[][..]), (by, &["--old"])]);
        }
    }
    for (by, args) in cases {
        // The right one's records again.
        side.source(4)?;
        side.built(&[])?;
        side.source(3)?;
        side.built(&[])?;
        put_module(&side, &kept, by)?;
        let case = format!("{by:?} slean's, `lake build {}`", args.join(" "));
        // (an `.olean` file has no place for the number, but its trace does)
        must(&format!("{case}: before"), side.read()?, REFUSED);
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
        put_module(&side, &kept, By::Stock)?;
        must("stock Lean's", built(&[])?, "");
    }
    // This slean's module, whose trace has what those of the first sleans had: it prints it.
    write(
        &side.ws.join("W/A.lean"),
        "def u : Nat := 3\n#eval \"\\n SLEAN_INTERNAL_X=1 /slean/bin/lean \"\n",
    )?;
    built(&[])?;
    must("one that prints a command, again", built(&[])?, "");
    Ok(wrong)
}

/// The modules of a package in one file, as `lake build` left those of a large one until 1.9.0: it stays while nothing is
/// built and when a build fails, and goes with the first that builds a module and ends well.
fn whole_package(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let ws = scratch.join("whole-package");
    Side::made(ws.clone(), lake, true)?;
    let side = Side {
        ws,
        lake,
        sysroot: Some(sysroot),
        pack: true,
    };
    side.source(3)?;
    side.built(&[])?;
    // (a module's file whose head says that it's a package's: nobody reads further)
    let old = side.ws.join(".lake/build/lib/lean/W.package.slean");
    let mut b = std::fs::read(side.module("A")).map_err(failed(&old))?;
    b[KIND_AT] = Profile::Package as u8;
    std::fs::write(&old, b).map_err(failed(&old))?;
    as_another_s(&old)?;
    let mut wrong = Vec::new();
    for (source, ends, stays) in [
        ("def u : Nat := 3\n", 0, true),
        ("def u : Nat := \"\"\n", 1, true),
        ("def u : Nat := 4\n", 0, false),
    ] {
        write(&side.ws.join("W/A.lean"), source)?;
        let o = side.run(&["build"])?;
        if o.code != ends || old.is_file() != stays {
            let there = old.is_file();
            wrong.push(format!(
                "a package in one file, after {source:?}: exit {}, not {ends}; there: {there}, not {stays}",
                o.code
            ));
        }
    }
    Ok(wrong)
}

/// The configuration of a workspace, elaborated by the other slean from a file that says 2 where the one there
/// says 3. And by stock Lake.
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
    let (held, trace) = (
        config.join("lakefile.slean"),
        config.join("lakefile.olean.trace"),
    );
    let kept = side.ws.join("kept");
    let value = || {
        side.run(&["script", "run", "value"])
            .map(|o| o.out.trim().to_string())
    };
    write(&side.ws.join("lakefile.lean"), &lakefile(2))?;
    value()?;
    copy(&held, &kept)?;
    write(&side.ws.join("lakefile.lean"), &lakefile(3))?;
    let mut wrong = Vec::new();
    // (stock Lean's, too: an older slean's elaboration says nothing of whose it is)
    for (by, want) in [(By::Us, "2"), (By::Another, "3"), (By::Stock, "3")] {
        // (elaborated again, whatever was put there before)
        std::fs::remove_file(&trace).map_err(failed(&trace))?;
        if value()? != "3" {
            wrong.push(format!("the configuration, {by:?}: not the file's"));
        }
        copy(&kept, &held)?;
        trace_says(&trace, by)?;
        let got = value()?;
        if got != want {
            wrong.push(format!("the configuration, {by:?}: {got}, not {want}"));
        }
    }
    // (spec 017 FR76) The two Lakes in one directory, and `.olean` files asked for: what the file says each
    // time, whichever of the two forms is there. slean leaves one of them.
    let stock = super::reference_lake()?;
    let with = |lake, sysroot| Side {
        ws: side.ws.clone(),
        lake,
        sysroot,
        pack: false,
    };
    let (stock, olean) = (with(&stock, None), with(lake, Some(sysroot)));
    for (step, (by, value, forms)) in [
        (&stock, 3, "olean slean"),
        (&stock, 4, "olean slean"),
        (&side, 4, "slean"),
        (&olean, 4, "slean"),
        (&olean, 5, "olean"),
        (&side, 5, "olean"),
    ]
    .into_iter()
    .enumerate()
    {
        write(&side.ws.join("lakefile.lean"), &lakefile(value))?;
        let got = by.run(&["script", "run", "value"])?;
        let mut kept = vec!["olean", "slean"];
        kept.retain(|x| config.join("lakefile").with_extension(x).is_file());
        if got.out.trim() != value.to_string() || kept.join(" ") != forms {
            wrong.push(format!(
                "the configuration, step {step}: {}{}, not {value}, in {kept:?}, not {forms}",
                got.out, got.err
            ));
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
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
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
        for by in [By::Us, By::Another, By::Older, By::First] {
            for (i, f) in files.iter().enumerate() {
                copy(&kept.join(i.to_string()), f)?;
            }
            // (a `.slean` holds the trace of its module's code too)
            match (pack, by) {
                (true, By::Another) => as_another_s(&side.module("A"))?,
                (true, By::Older | By::First) => continue,
                (true, _) => {}
                (false, _) => {
                    // (up to v4.34 `leanir` runs in the module's own job, under the module's trace)
                    let (own, module) = (lib.join("A.ir.trace"), lib.join("A.trace"));
                    trace_says(if own.exists() { &own } else { &module }, by)?
                }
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

/// The other slean's module in Lake's artifact cache, under the name of Lake's own entry: a slean from before
/// there was a number kept a file of its own beside each such entry. Stock Lake's are taken.
fn cache_entries(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let ws = scratch.join("artifact-cache");
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &ws.join("lakefile.toml"),
        "name = \"w\"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n[[lean_lib]]\nname = \"W\"\n",
    )?;
    write(&ws.join("Probe.lean"), "import W.A\n#eval u\n")?;
    let side = Side {
        ws,
        lake,
        sysroot: Some(sysroot),
        pack: false,
    };
    let outputs = side.ws.join("cache/lake/outputs/w");
    let mut known = Vec::new();
    // The entry of the module that says `value`, under this slean's name for it.
    let mut entry = |value: u32| -> Result<PathBuf, String> {
        side.source(value)?;
        side.built(&["W.A"])?;
        let all = std::fs::read_dir(&outputs).map_err(failed(&outputs))?;
        let all = all.flatten().map(|e| e.path());
        let new: Vec<PathBuf> = all.filter(|p| !known.contains(p)).collect();
        known.extend(new.iter().cloned());
        match &new[..] {
            [one] => Ok(one.clone()),
            _ => Err(format!("{}: new entries {new:?}", outputs.display())),
        }
    };
    let (theirs, right) = (entry(2)?, entry(3)?);
    let name = right.file_name().unwrap_or_default().to_string_lossy();
    let (hash, _) = name
        .split_once(".slean-")
        .ok_or_else(|| format!("{name}: not an entry of slean's"))?;
    let lakes = outputs.join(format!("{hash}.json"));
    let mut wrong = Vec::new();
    for (theirs_too, built, read) in [(false, "", "2"), (true, "W.A", "3")] {
        copy(&theirs, &lakes)?;
        let _ = std::fs::remove_file(&right);
        if theirs_too {
            write(
                &outputs.join(format!("{hash}.json.slean-reads")),
                "{\"reads\":[]}\n",
            )?;
        }
        let build = side.ws.join(".lake/build");
        std::fs::remove_dir_all(&build).map_err(failed(&build))?;
        let got = (side.built(&["W.A"])?.join(" "), side.read()?);
        if got != (built.to_string(), read.to_string()) {
            wrong.push(format!(
                "an entry under Lake's name (an older slean's: {theirs_too}): built and read {got:?}"
            ));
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
    wrong.extend(whole_package(scratch, lake, sysroot)?);
    wrong.extend(modules(scratch, lake, sysroot, false)?);
    wrong.extend(code_apart(scratch, lake, sysroot)?);
    wrong.extend(cache_entries(scratch, lake, sysroot)?);
    wrong.extend(configurations(scratch, lake, sysroot)?);
    wrong.extend(stock_s(scratch, lake, sysroot)?);
    Ok(wrong)
}
