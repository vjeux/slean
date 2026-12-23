//! Step 121 (spec 031 FR132): the archive that slean's Lake makes of a module (`:ltar`, what `lake cache put` uploads
//! and `lake cache stage` hands on) is one that stock Lake takes, and it says which slean built the module.

use super::write;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Whose Lake runs, and how slean's keeps modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lake {
    Stock,
    Packs,
    NoPacks,
}

/// Who an archive says built its module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum By {
    Us,
    Another,
    Nobody,
}

struct Lakes<'a> {
    scratch: &'a Path,
    stock: PathBuf,
    slean: &'a Path,
    sysroot: (&'a str, &'a str),
}

fn failed(p: &Path) -> impl Fn(std::io::Error) -> String {
    let p = p.display().to_string();
    move |e| format!("{p}: {e}")
}

impl Lakes<'_> {
    /// A workspace whose module `A.B` has the value `b`, which `A` prints with one more; `restore` whether what is
    /// in the artifact cache goes to the build directory too.
    fn workspace(&self, name: &str, b: u32, restore: bool) -> Result<PathBuf, String> {
        let ws = self.scratch.join(name);
        let _ = std::fs::remove_dir_all(&ws);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("lakefile.toml"),
            &format!(
                "name = \"w\"\ndefaultTargets = [\"A\"]\nrestoreAllArtifacts = {restore}\n\n[[lean_lib]]\nname = \"A\"\n"
            ),
        )?;
        write(&ws.join("A/B.lean"), &format!("def b : Nat := {b}\n"))?;
        write(&ws.join("A.lean"), "import A.B\n#eval b + 1\n")?;
        Ok(ws)
    }

    /// `lake args` in `ws`, whose artifact cache is its own: what it says; an error when it fails.
    fn run(&self, who: Lake, ws: &Path, args: &[&str]) -> Result<String, String> {
        let stock = who == Lake::Stock;
        let mut c = Command::new(if stock { &self.stock } else { self.slean });
        c.args(args)
            .current_dir(ws)
            .env("SLEAN_CDN", "0")
            .env("LAKE_ARTIFACT_CACHE", "true")
            .env("LAKE_CACHE_DIR", ws.join("cache"))
            .env_remove("LEAN_SYSROOT")
            .env_remove("SLEAN_PACK")
            .envs((!stock).then_some(self.sysroot))
            .envs((who == Lake::NoPacks).then_some(("SLEAN_PACK", "0")));
        let o = c.output().map_err(failed(ws))?;
        let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
        match o.status.success() {
            true => Ok(text.concat()),
            false => Err(format!(
                "{who:?}, lake {args:?}: {}\n{}",
                o.status,
                text.concat()
            )),
        }
    }

    /// Builds a workspace and puts its archives and the list of them into the directory it returns.
    fn staged(&self, who: Lake) -> Result<PathBuf, String> {
        let ws = self.workspace(&format!("made-{who:?}"), 41, false)?;
        let staged = ws.join("staged");
        self.run(who, &ws, &["build", "-o", "outputs.jsonl"])?;
        let to = staged.display().to_string();
        self.run(who, &ws, &["cache", "stage", "outputs.jsonl", &to])?;
        Ok(staged)
    }

    /// A build of the same sources elsewhere, given those archives: what Lake does with each module and what `A`
    /// says.
    fn taken(&self, who: Lake, staged: &Path, restore: bool) -> Result<Vec<String>, String> {
        let ws = self.workspace("taken", 41, restore)?;
        let from = staged.display().to_string();
        self.run(who, &ws, &["cache", "unstage", &from])?;
        let said = self.run(who, &ws, &["build"])?;
        let of_modules = |l: &&str| {
            ["Unpacked ", "Built ", "Replayed ", ".lean:"]
                .iter()
                .any(|w| l.contains(w))
        };
        // (without how long it took)
        let said = said.lines().filter(of_modules);
        Ok(said
            .map(|l| l.split(" (").next().unwrap_or(l).to_string())
            .collect())
    }

    fn leantar(&self, dir: &Path, args: &[&str], input: &str) -> Result<(), String> {
        let exe = self.slean.with_file_name("leantar");
        let mut child = Command::new(&exe)
            .args(args)
            .current_dir(dir)
            .stdin(Stdio::piped())
            .spawn()
            .map_err(failed(&exe))?;
        child
            .stdin
            .take()
            .ok_or("no stdin")?
            .write_all(input.as_bytes())
            .map_err(failed(&exe))?;
        match child.wait().map_err(failed(&exe))? {
            s if s.success() => Ok(()),
            s => Err(format!("leantar {args:?}: {s}")),
        }
    }

    /// The archive of a module `A.B` with another value, as `by` built it.
    fn forged(&self, by: By) -> Result<PathBuf, String> {
        let ws = self.workspace(&format!("forged-{by:?}"), 99, false)?;
        self.run(Lake::NoPacks, &ws, &["build", "+A.B:ltar"])?;
        let of = ws.join(".lake/build/ir/A/B.ltar").display().to_string();
        let input = format!("[{{\"file\": {of:?}, \"hash\": \"0123456789abcdef\"}}]");
        self.leantar(&ws, &["-C", ".", "-C", ".", "-x", "-j", "-"], &input)?;
        let trace = ws.join("B.trace");
        let text = std::fs::read_to_string(&trace).map_err(failed(&trace))?;
        let ours = format!("\"slean\":\"{}\"", slean_base::made::hex());
        if text.matches(&ours).count() != 1 {
            return Err(format!(
                "the archive doesn't say who built its module: {text}"
            ));
        }
        let another = format!("\"slean\":\"{}\"", "0123456789abcdef".repeat(2));
        let text = match by {
            By::Us => text,
            By::Another => text.replace(&ours, &another),
            // (a property that nothing knows)
            By::Nobody => text.replace(&ours, "\"other\":\"\""),
        };
        write(&trace, &text)?;
        let args = "-s -C . -C . B.ltar B.trace -i 0 B.olean -i 0 B.ilean -i 1 B.c";
        self.leantar(&ws, &args.split(' ').collect::<Vec<_>>(), "")?;
        Ok(ws.join("B.ltar"))
    }
}

/// What is wrong with archives that slean's Lake makes or takes.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let lakes = Lakes {
        scratch,
        stock: super::reference_lake()?,
        slean: lake,
        sysroot,
    };
    let mut wrong = Vec::new();
    // Every Lake takes what every other one made, as stock Lake takes its own.
    let whose = [Lake::Stock, Lake::Packs, Lake::NoPacks];
    let [stocks, packs, no_packs] = whose.map(|who| lakes.staged(who));
    let (stocks, packs, no_packs) = (stocks?, packs?, no_packs?);
    let right = lakes.taken(Lake::Stock, &stocks, true)?;
    if right.iter().filter(|l| l.contains("Unpacked ")).count() != 2
        || right.last().is_none_or(|l| l != "info: A.lean:2:0: 42")
    {
        return Err(format!("stock Lake takes its own archives: {right:?}"));
    }
    for (maker, staged) in whose.iter().zip([&stocks, &packs, &no_packs]) {
        for (taker, restore) in whose.into_iter().flat_map(|w| [(w, true), (w, false)]) {
            let got = lakes.taken(taker, staged, restore);
            if got.as_ref() != Ok(&right) {
                wrong.push(format!(
                    "{taker:?} takes what {maker:?} made (restoreAllArtifacts {restore}): {got:?}; stock \
                     Lake its own: {right:?}"
                ));
            }
        }
    }
    // Another module in the place of `A.B`'s archive: it is taken for the module, but for one that a slean with
    // another number built.
    let mut archives = std::fs::read_dir(&no_packs)
        .map_err(failed(&no_packs))?
        .flatten();
    let of_b = archives
        .find(|e| {
            let bytes = std::fs::read(e.path()).unwrap_or_default();
            e.path().extension().is_some_and(|x| x == "ltar")
                && bytes.windows(8).any(|w| w == b"B.trace\0")
        })
        .ok_or("no archive of `A.B`")?;
    for by in [By::Us, By::Another, By::Nobody] {
        let forged = match lakes.forged(by) {
            Ok(archive) => archive,
            Err(e) => {
                wrong.push(e);
                break;
            }
        };
        std::fs::copy(&forged, of_b.path()).map_err(failed(&forged))?;
        for taker in whose {
            let own = taker != Lake::Stock;
            let value = if own && by == By::Another { 42 } else { 100 };
            let got = lakes.taken(taker, &no_packs, false)?;
            let says = format!("info: A.lean:2:0: {value}");
            if got.last() != Some(&says) {
                wrong.push(format!(
                    "{taker:?} takes an archive by {by:?}, whose value is 100: {got:?}, not {says:?}"
                ));
            }
            // (built again, it has an archive of its own)
            if own && by == By::Another {
                let ws = lakes.scratch.join("taken");
                lakes.run(taker, &ws, &["build", "+A.B:ltar"])?;
                let its = ws.join(".lake/build/ir/A/B.ltar");
                let read = |p: &Path| std::fs::read(p).map_err(failed(p));
                if read(&its)? == read(&forged)? {
                    wrong.push(format!(
                        "{taker:?}: the module built again keeps the other's archive"
                    ));
                }
            }
        }
    }
    Ok(wrong)
}
