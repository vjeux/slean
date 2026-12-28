//! Step 18 (spec 035 FR53): `lake update` where Mathlib's post-update hook downloads its `.olean` files. A dependency called `mathlib`, which requires another
//! one, `kit`, has a hook that says what it finds in the variable by which a user switches its download off, and what a program that it starts finds there; so
//! has a third dependency, which the channel doesn't have. Where the channel has `mathlib` for the revisions that the manifest pins then, `lake update` brings
//! all of the object, and the hook alone is told; in every other case nobody is told anything, and `lake update` says what stock Lake's says.

use super::{Channel, Fault, File, Server, Setting, published, staged_files, toolchain_of};
use crate::lake_cdn_check::{Outcome, command_in, git, run_in, same, write};
use std::path::{Path, PathBuf};
use std::time::Duration;

const VARIABLE: &str = "MATHLIB_NO_CACHE_ON_UPDATE";

/// Where the pack is in the directory of the package `name` of a workspace that has it from the channel.
pub(super) fn pack(ws: &Path, name: &str) -> PathBuf {
    let lib = ws.join(format!(".lake/packages/{name}/.lake/build/lib/lean"));
    lib.join("cdn.package.slean")
}

/// A dependency: its repository and its commit.
pub(super) struct Package {
    pub(super) at: PathBuf,
    pub(super) rev: String,
}

impl Package {
    /// One that has a module and a hook, and requires `below`.
    pub(super) fn new(
        dir: &Path,
        name: &str,
        module: &str,
        below: Option<&Package>,
    ) -> Result<Package, String> {
        let at = dir.join(name);
        let require = below.map_or(String::new(), |p| {
            format!(
                "require kit from git \"{}\" @ \"{}\"\n\n",
                p.at.display(),
                p.rev
            )
        });
        let hook = format!(
            "import Lake\nopen Lake DSL\n\npackage {name}\n\n{require}@[default_target]\nlean_lib {module}\n\npost_update _pkg do\n  \
             let said := (← IO.getEnv \"{VARIABLE}\").getD \"nothing\"\n  \
             let child ← IO.Process.run {{ cmd := \"sh\", args := #[\"-c\", \"printf %s \\\"${{{VARIABLE}:-nothing}}\\\"\"] }}\n  \
             logInfo s!\"{name} is told {{said}}, its child {{child}}\"\n"
        );
        write(&at.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&at.join(".gitignore"), "/.lake\n/lake-manifest.json\n")?;
        write(&at.join("lakefile.lean"), &hook)?;
        let import = below.map_or("", |_| "import Kit\n");
        let source = format!("{import}def {module}.name : String := \"{name}\"\n");
        write(&at.join(format!("{module}.lean")), &source)?;
        git(&at, &["init", "-q", "."])?;
        git(&at, &["add", "-A"])?;
        git(&at, &["commit", "-q", "-m", name])?;
        let rev = git(&at, &["rev-parse", "HEAD"])?;
        Ok(Package { at, rev })
    }

    /// It, with a further commit in which each of `files` has the text that `change` makes of the one it had, if any.
    pub(super) fn changed(
        self,
        files: &[&str],
        change: impl Fn(&str, String) -> String,
    ) -> Result<Package, String> {
        for file in files {
            let at = self.at.join(file);
            let before = std::fs::read_to_string(&at).unwrap_or_default();
            write(&at, &change(file, before))?;
        }
        git(&self.at, &["add", "-A"])?;
        git(&self.at, &["commit", "-q", "-m", "changed"])?;
        let rev = git(&self.at, &["rev-parse", "HEAD"])?;
        Ok(Package { rev, ..self })
    }

    /// Puts the object of its repository into the mirror; the channel's directory there.
    pub(super) fn publish(
        &self,
        project: &str,
        toolchain: &Path,
        dir: &Path,
        s: &Setting<'_>,
    ) -> Result<PathBuf, String> {
        let up = run_in(&self.at, s.reference, &["update"], &[])?;
        if up.code != 0 {
            return Err(format!("lake update: {}{}", up.out, up.err));
        }
        let project = format!("{project}@{}", self.rev);
        let (object, lake_files) =
            crate::cdn::build_project(&self.at, toolchain, &project, &dir.join("out"))?;
        published(&dir.join("mirror"), &project, &object, &lake_files)
    }
}

/// The dependencies, and where the workspaces are made.
pub(super) struct Repositories {
    pub(super) dir: PathBuf,
    pub(super) mathlib: Package,
    pub(super) other: Package,
}

impl Repositories {
    /// Has the workspace `ws` require `mathlib` at the revision `rev`.
    pub(super) fn require(&self, ws: &Path, rev: &str) -> Result<(), String> {
        let mut text =
            "name = \"user\"\ndefaultTargets = [\"User\"]\n\n[[lean_lib]]\nname = \"User\"\n"
                .to_string();
        for (name, package, rev) in [
            ("mathlib", &self.mathlib, rev),
            ("other", &self.other, &self.other.rev),
        ] {
            let from = package.at.display();
            text +=
                &format!("\n[[require]]\nname = \"{name}\"\ngit = \"{from}\"\nrev = \"{rev}\"\n");
        }
        write(&ws.join("lakefile.toml"), &text)
    }

    /// A workspace that requires both, without a manifest.
    pub(super) fn workspace(&self, name: &str) -> Result<PathBuf, String> {
        let ws = self.dir.join(name);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("User.lean"),
            "import Mathlib\nimport Other\n#eval Mathlib.name ++ Other.name\n",
        )?;
        self.require(&ws, &self.mathlib.rev)?;
        Ok(ws)
    }
}

/// What a `lake` runs with: slean's, a channel, a cache.
pub(super) struct Lake<'a> {
    pub(super) program: &'a Path,
    pub(super) env: Vec<(&'static str, String)>,
}

impl Lake<'_> {
    /// With `more` in the place of what it has.
    fn with(&self, more: &[(&'static str, &str)]) -> Vec<(&'static str, String)> {
        let kept = self
            .env
            .iter()
            .filter(|(name, _)| !more.iter().any(|(n, _)| n == name));
        let more = more.iter().map(|(n, v)| (*n, v.to_string()));
        kept.cloned().chain(more).collect()
    }

    pub(super) fn run_as(
        &self,
        ws: &Path,
        args: &[&str],
        more: &[(&'static str, &str)],
    ) -> Result<Outcome, String> {
        let env = self.with(more);
        let env: Vec<(&str, &str)> = env.iter().map(|(n, v)| (*n, v.as_str())).collect();
        run_in(ws, self.program, args, &env)
    }

    pub(super) fn run(&self, ws: &Path, args: &[&str]) -> Result<Outcome, String> {
        self.run_as(ws, args, &[])
    }
}

/// Whether both hooks ran, and say what they're told: the one of `mathlib` `told`, everybody else `rest`.
fn says(o: &Outcome, told: &str, rest: &str) -> bool {
    let said = [
        format!("mathlib is told {told}, its child {rest}"),
        format!("other is told {rest}, its child {rest}"),
    ];
    let has = |line: &String| o.out.contains(line) || o.err.contains(line);
    o.code == 0 && said.iter().all(has)
}

/// What the hooks say where they run as in stock Lake.
const NOTHING: &str = "nothing";

/// What went wrong with the command that it names, each with what the program said.
pub(super) struct Wrong(pub(super) &'static str, pub(super) Vec<String>);

impl Wrong {
    pub(super) fn unless(&mut self, right: bool, what: &str, o: &Outcome) {
        if !right {
            let command = self.0;
            self.1.push(format!(
                "`{command}`, {what}: exit {}\n{}{}",
                o.code, o.out, o.err
            ));
        }
    }
}

/// See the module's words: what's wrong.
pub(in crate::lake_cdn_check) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    let dir = s.scratch.join("downloads").join("hook");
    let kit = Package::new(&dir, "kit", "Kit", None)?;
    let its = Repositories {
        mathlib: Package::new(&dir, "mathlib", "Mathlib", Some(&kit))?,
        other: Package::new(&dir, "other", "Other", None)?,
        dir: dir.clone(),
    };
    let toolchain = PathBuf::from(toolchain_of(s.lake)?);
    // (an object of both, and one of `kit` alone)
    its.mathlib.publish("mathlib", &toolchain, &dir, s)?;
    let channel = Channel {
        now: kit.publish("kit", &toolchain, &dir, s)?,
        old: s.channel.old.clone(),
        swapped: s.channel.swapped.clone(),
    };
    // (a revision that the channel doesn't have)
    write(
        &its.mathlib.at.join("Mathlib.lean"),
        "import Kit\ndef Mathlib.name : String := \"mathlib, later\"\n",
    )?;
    git(&its.mathlib.at, &["commit", "-q", "-a", "-m", "later"])?;
    let later = git(&its.mathlib.at, &["rev-parse", "HEAD"])?;

    let mut wrong = Wrong("lake update", vec![]);
    let lake = |url: &str, cache: &str| Lake {
        program: s.lake,
        env: vec![
            ("SLEAN_CDN", url.to_string()),
            ("XDG_CACHE_HOME", dir.join(cache).display().to_string()),
            ("LEAN_SYSROOT", toolchain.display().to_string()),
        ],
    };
    let server = Server::start(&channel, None, Duration::ZERO)?;
    from_the_channel(
        &its,
        &later,
        &server,
        &lake(&server.url(), "cache"),
        s,
        &mut wrong,
    )?;
    as_stock_lake(&its, &server, &lake(&server.url(), "cache"), s, &mut wrong)?;
    // Downloads that come wrong, always: the hook runs, and nothing of the object is there or left. One that's cut goes on from there.
    let faults = [
        Fault::Status(404),
        Fault::OneByte,
        Fault::Half,
        Fault::Dropped,
        Fault::Cut,
    ];
    for (k, fault) in faults.into_iter().enumerate() {
        let server = Server::start(
            &channel,
            Some((File::Object, fault, usize::MAX)),
            Duration::ZERO,
        )?;
        let ws = its.workspace(&format!("faulty-{k}"))?;
        let o = lake(&server.url(), &format!("faulty-{k}-cache")).run(&ws, &["update"])?;
        let comes = fault == Fault::Cut;
        let is_as_it_should_be = |name| pack(&ws, name).exists() == comes;
        let right = says(&o, if comes { "1" } else { NOTHING }, NOTHING)
            && ["mathlib", "kit"].into_iter().all(is_as_it_should_be)
            && staged_files(&ws).is_empty();
        wrong.unless(right, &format!("the download {fault:?}"), &o);
    }
    let slow = Server::start(&channel, None, Duration::from_millis(50))?;
    two_at_once(
        &its,
        &slow,
        &lake(&slow.url(), "together-cache"),
        &mut wrong,
    )?;
    Ok(wrong.1)
}

/// Where the channel has it.
fn from_the_channel(
    its: &Repositories,
    later: &str,
    server: &Server,
    lake: &Lake<'_>,
    s: &Setting<'_>,
    wrong: &mut Wrong,
) -> Result<(), String> {
    let objects = || -> u64 {
        let sent = server.sent().into_iter();
        sent.filter(|(name, _)| name != "index.json")
            .map(|(_, n)| n)
            .sum()
    };
    let told = |o: &Outcome| says(o, "1", NOTHING);
    let as_stock = |o: &Outcome| says(o, NOTHING, NOTHING);
    let has = |ws: &Path| {
        ["mathlib", "kit"]
            .iter()
            .all(|name| pack(ws, name).is_file())
    };
    // It comes once, and the build after it has nothing to fetch.
    let ws = its.workspace("from-channel")?;
    let o = lake.run(&ws, &["update"])?;
    let sent = objects();
    wrong.unless(
        told(&o) && has(&ws) && sent > 0,
        "which the channel has",
        &o,
    );
    let built = lake.run(&ws, &["build"])?;
    let right = built.code == 0
        && built.out.contains("mathlibother")
        && built.out.contains("Built Other")
        && !built.out.contains("Built Mathlib")
        && !built.out.contains("Built Kit");
    wrong.unless(right && objects() == sent, "the build after it", &built);
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(told(&o), "again", &o);
    // The manifest pins something else than the pack that's there, of which the channel has `kit` alone; and then the same again.
    its.require(&ws, later)?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(as_stock(&o), "to a revision that the channel hasn't", &o);
    its.require(&ws, &its.mathlib.rev)?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(told(&o), "back to the one that's there", &o);
    // One of the packages gone: it comes again.
    let kit = ws.join(".lake/packages/kit/.lake");
    std::fs::remove_dir_all(&kit).map_err(|e| format!("{}: {e}", kit.display()))?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(told(&o) && has(&ws), "with one of its packages gone", &o);
    wrong.unless(objects() == sent, "the object fetched again", &o);

    // What somebody has built beside the pack is read in its place. A module of Mathlib's, edited and built, and the file then as it was.
    let source = ws.join(".lake/packages/mathlib/Mathlib.lean");
    let text =
        std::fs::read_to_string(&source).map_err(|e| format!("{}: {e}", source.display()))?;
    write(&source, &text.replace("\"mathlib\"", "\"mine\""))?;
    let built = lake.run(&ws, &["build"])?;
    wrong.unless(
        built.code == 0 && built.out.contains("mineother"),
        "an edit built",
        &built,
    );
    write(&source, &text)?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(as_stock(&o), "with a module of its own beside the pack", &o);
    // The `.olean` files of another revision, which stock Lake built.
    let ws = its.workspace("beside")?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(told(&o) && has(&ws), "a second workspace", &o);
    its.require(&ws, later)?;
    for args in [["update"], ["build"]] {
        let o = run_in(&ws, s.reference, &args, &[])?;
        wrong.unless(o.code == 0, "stock Lake's own, at another revision", &o);
    }
    its.require(&ws, &its.mathlib.rev)?;
    let o = lake.run(&ws, &["update"])?;
    wrong.unless(
        as_stock(&o) && has(&ws),
        "with another revision's `.olean` files beside the pack",
        &o,
    );

    // An install that ends in its middle, since `kit` has no place for it: whatever is there of Mathlib by then.
    let ws = its.workspace("in-its-middle")?;
    let o = lake.run(&ws, &["update", "--no-cdn"])?;
    wrong.unless(as_stock(&o), "--no-cdn", &o);
    write(&ws.join(".lake/packages/kit/.lake/build"), "a file\n")?;
    let o = lake.run(&ws, &["update"])?;
    let right = as_stock(&o) && pack(&ws, "mathlib").is_file() && staged_files(&ws).is_empty();
    wrong.unless(right, "an install that ends in its middle", &o);
    Ok(())
}

/// Where nothing is asked of the channel.
fn as_stock_lake(
    its: &Repositories,
    server: &Server,
    lake: &Lake<'_>,
    s: &Setting<'_>,
    wrong: &mut Wrong,
) -> Result<(), String> {
    let stock = its.workspace("stock")?;
    let theirs = run_in(&stock, s.reference, &["update"], &[])?;
    wrong.unless(says(&theirs, NOTHING, NOTHING), "stock Lake's", &theirs);
    let nowhere = format!("file://{}/nowhere", its.dir.display());
    let cases: [(&str, &[&str], &[(&'static str, &str)], &str); 7] = [
        ("SLEAN_CDN=0", &["update"], &[("SLEAN_CDN", "0")], NOTHING),
        ("--no-cdn", &["update", "--no-cdn"], &[], NOTHING),
        (
            "a channel that isn't there",
            &["update"],
            &[("SLEAN_CDN", &nowhere)],
            NOTHING,
        ),
        ("SLEAN_PACK=0", &["update"], &[("SLEAN_PACK", "0")], NOTHING),
        ("--olean", &["update", "--olean"], &[], NOTHING),
        ("the user says 0", &["update"], &[(VARIABLE, "0")], "0"),
        ("the user says 1", &["update"], &[(VARIABLE, "1")], "1"),
    ];
    let asked = server.sent();
    for (k, (what, args, env, told)) in cases.into_iter().enumerate() {
        let ws = its.workspace(&format!("as-stock-{k}"))?;
        let o = lake.run_as(&ws, args, env)?;
        let is_same = told != NOTHING || same(&o, &ws, &theirs, &stock);
        let is_asked = server.sent() != asked || pack(&ws, "mathlib").exists();
        wrong.unless(says(&o, told, told) && is_same && !is_asked, what, &o);
    }
    // One that has the packages' `.olean` files keeps these, and its hook.
    let built = run_in(&stock, s.reference, &["build"], &[])?;
    wrong.unless(built.code == 0, "stock Lake's build", &built);
    let o = lake.run(&stock, &["update"])?;
    let right = says(&o, NOTHING, NOTHING) && !pack(&stock, "mathlib").exists();
    wrong.unless(right, "with `.olean` files there", &o);
    Ok(())
}

/// Two of them in one workspace, the second begun while the first one waits for the channel.
fn two_at_once(
    its: &Repositories,
    server: &Server,
    lake: &Lake<'_>,
    wrong: &mut Wrong,
) -> Result<(), String> {
    let ws = its.workspace("together")?;
    let env = lake.with(&[]);
    let env: Vec<(&str, &str)> = env.iter().map(|(n, v)| (*n, v.as_str())).collect();
    let mut first = command_in(&ws, lake.program, &["update"], &env);
    let first = first
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    let mut first = first
        .spawn()
        .map_err(|e| format!("{}: {e}", lake.program.display()))?;
    while server.sent().is_empty() && first.try_wait().map_err(|e| e.to_string())?.is_none() {
        std::thread::sleep(Duration::from_millis(5));
    }
    let second = lake.run(&ws, &["update"])?;
    let first = first.wait_with_output().map_err(|e| e.to_string())?;
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    let first = Outcome {
        code: first.status.code().unwrap_or(-1),
        out: text(&first.stdout),
        err: text(&first.stderr),
    };
    for o in [&first, &second] {
        let right =
            says(o, "1", NOTHING) && pack(&ws, "mathlib").is_file() && staged_files(&ws).is_empty();
        wrong.unless(right, "one of two at once", o);
    }
    let built = lake.run(&ws, &["build"])?;
    let right = built.code == 0
        && built.out.contains("mathlibother")
        && !built.out.contains("Built Mathlib");
    wrong.unless(right, "the build after two at once", &built);
    Ok(())
}
