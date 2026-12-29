//! Step 20 (spec 031 FR145): what `lake` makes of the name of one of slean's releases, `vjeux/slean:v4.36.0-slean.1.28.0`, in a project's `lean-toolchain` or a
//! package's, or as the toolchain it was started with. It's what stock Lake makes of its Lean's: in `lake new`, in `lake update`, and where a server is asked for
//! what was built with it. And whoever runs `lake update` with slean goes on with slean, where that moves the project on to another Lean. elan is a stand-in here,
//! which says what it's asked and what's set for a directory.

use super::update_hook::{Package, Wrong};
use super::{Setting, toolchain_of};
use crate::lake_cdn_check::{Outcome, git, run_in, same, write};
use crate::util::walk;
use slean_base::lean_release::{TAG, TOOLCHAIN, VERSION};
use slean_base::releases::{LEANS, MANIFEST, Release, as_its_lean, official};
use std::io::{Read as _, Write as _};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// The stand-in for elan: it names what's set for a directory, and says what else it's asked.
const ELAN: &str = "#!/bin/sh
case \"$1 $2\" in
'override list') cat \"$ELAN_HOME/overrides\" ;;
*) echo \"elan $* (ELAN_TOOLCHAIN: ${ELAN_TOOLCHAIN-none})\"; exit 7 ;;
esac
";

/// The number of the slean that's tried as a release.
const NUMBER: &str = "9.8.7";

/// The tag of the dependency whose `lean-toolchain` names slean.
const BY_SLEAN: &str = "next-by-slean";

fn slean(lean: &str, number: &str) -> String {
    Release { lean, number }.toolchain()
}

/// The text with each of slean's toolchains called as its Lean's.
fn as_official(text: &str) -> String {
    let start = format!("{}:", slean_base::releases::REPO);
    let mut parts = text.split(&start);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let of_a_name = |c: char| c.is_ascii_alphanumeric() || c == '.' || c == '-';
        let end = part.find(|c| !of_a_name(c)).unwrap_or(part.len());
        out += &as_its_lean(&format!("{start}{}", &part[..end]));
        out += &part[end..];
    }
    out
}

/// `of` once more at `at`, its files by links.
fn linked(of: &Path, at: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(at)?;
    for entry in std::fs::read_dir(of)? {
        let entry = entry?;
        let (from, to) = (entry.path(), at.join(entry.file_name()));
        match entry.file_type()?.is_dir() {
            true => linked(&from, &to)?,
            false => {
                std::fs::hard_link(&from, &to).or_else(|_| std::fs::copy(&from, &to).map(drop))?
            }
        }
    }
    Ok(())
}

/// The `lake` of a second toolchain at `at`, with the files of `of`, that says of itself which release it is.
fn as_a_release(of: &Path, at: &Path) -> Result<PathBuf, String> {
    linked(of, at).map_err(|e| format!("{}: {e}", at.display()))?;
    let lean = VERSION;
    let number = NUMBER;
    let tag = Release { lean, number }.tag();
    write(&at.join(MANIFEST), &format!("{{\"tag\": \"{tag}\"}}\n"))?;
    Ok(at.join("bin/lake"))
}

/// What all of it is tried with.
struct Tried<'a> {
    dir: PathBuf,
    /// slean's `lake`, as this checkout has it, which has no number.
    lake: &'a Path,
    /// The same as a release.
    release: PathBuf,
    stock: &'a Path,
    elan: String,
}

/// A case of `lake update`.
struct Case<'a> {
    what: &'a str,
    /// Whether it's the release that runs.
    release: bool,
    /// What the project's `lean-toolchain` says.
    named: Option<&'a str>,
    /// What elan started the command with.
    started_as: Option<&'a str>,
    /// Whether that's by an override of the project's directory.
    by_override: bool,
    /// The dependency's tag.
    dep: &'a str,
    /// What the file says then.
    file: &'a str,
    /// The toolchain that elan is to start `lake` with; where there's none, `lake` goes on by itself.
    runs: Option<&'a str>,
    /// What slean says that stock Lake doesn't.
    says: &'a [String],
}

impl Tried<'_> {
    /// `program` in `ws`, with the stand-in for elan and `more`, started as by elan with `started_as`.
    fn run(
        &self,
        program: &Path,
        ws: &Path,
        args: &[&str],
        started_as: Option<&str>,
        more: &[(&str, &str)],
    ) -> Result<Outcome, String> {
        let home = self.dir.join("elan").display().to_string();
        let sysroot = toolchain_of(program)?;
        let above = self.dir.display().to_string();
        let mut env = vec![
            ("ELAN", self.elan.as_str()),
            ("ELAN_HOME", home.as_str()),
            ("LEAN_SYSROOT", sysroot.as_str()),
            ("SLEAN_CDN", "0"),
            // (a new project gets a repository of its own, as it isn't in this checkout's)
            ("GIT_CEILING_DIRECTORIES", above.as_str()),
        ];
        env.extend(started_as.map(|name| ("ELAN_TOOLCHAIN", name)));
        env.extend(more);
        run_in(ws, program, args, &env)
    }

    /// The workspace of a [`Case`] for one of the two, and what `lake update` does there.
    fn update(&self, case: &Case<'_>, k: usize, stock: bool) -> Result<(PathBuf, Outcome), String> {
        let ws = self.dir.join(format!(
            "update-{k}-{}",
            if stock { "stock" } else { "slean" }
        ));
        let name = |name: Option<&str>| {
            let name = name.map(str::to_string);
            name.map(|name| if stock { as_official(&name) } else { name })
        };
        let dep = self.dir.join("dep");
        let lakefile = format!(
            "name = \"user\"\n\n[[lean_lib]]\nname = \"User\"\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"{}\"\n",
            dep.display(),
            case.dep
        );
        write(&ws.join("lakefile.toml"), &lakefile)?;
        if let Some(named) = name(case.named) {
            write(&ws.join("lean-toolchain"), &format!("{named}\n"))?;
        }
        let started_as = name(case.started_as);
        let overrides = self.dir.join("elan/overrides");
        let line = match &started_as {
            Some(name) if case.by_override => format!("{:<40}\t{name:<20}\n", ws.display()),
            _ => "no overrides\n".to_string(),
        };
        write(&overrides, &line)?;
        let program = match (stock, case.release) {
            (true, _) => self.stock,
            (_, true) => &self.release,
            _ => self.lake,
        };
        let o = self.run(program, &ws, &["update"], started_as.as_deref(), &[])?;
        Ok((ws, o))
    }

    /// Tries `case`, the `k`th.
    fn wrong(&self, case: &Case<'_>, k: usize, wrong: &mut Wrong) -> Result<(), String> {
        let (ws, mut ours) = self.update(case, k, false)?;
        let read =
            |ws: &Path, file: &str| std::fs::read_to_string(ws.join(file)).unwrap_or_default();
        let file = read(&ws, "lean-toolchain");
        let mut right = file.trim_end() == case.file;
        // (each line that's slean's own once, and nothing else that isn't stock Lake's)
        for line in case.says {
            let line = format!("{line}\n");
            right &= ours.err.matches(&line).count() == 1;
            ours.err = ours.err.replace(&line, "");
        }
        match case.runs {
            Some(runs) => {
                let asked =
                    format!("elan run --install {runs} lake update (ELAN_TOOLCHAIN: none)\n");
                right &= ours.code == 7 && ours.out == asked;
                let named = Outcome {
                    code: ours.code,
                    out: as_official(&ours.out),
                    err: as_official(&ours.err),
                };
                // (stock Lake doesn't know what a dependency means that names slean)
                if case.dep != BY_SLEAN {
                    let (stock_ws, theirs) = self.update(case, k, true)?;
                    right &= same(&named, &ws, &theirs, &stock_ws);
                }
            }
            None => right &= ours.code == 0 && read(&ws, "lake-manifest.json").contains("\"dep\""),
        }
        wrong.unless(
            right,
            &format!("{}, after which `lean-toolchain` says {file:?}", case.what),
            &ours,
        );
        Ok(())
    }
}

/// See the module's words: what's wrong.
pub(in crate::lake_cdn_check) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    let dir = s.scratch.join("downloads").join("own-names");
    let elan = dir.join("elan/bin/elan");
    std::fs::create_dir_all(dir.join("elan/bin")).map_err(|e| format!("{}: {e}", dir.display()))?;
    slean_test_env::script(&elan, ELAN);
    let toolchain = PathBuf::from(toolchain_of(s.lake)?);
    let tried = Tried {
        release: as_a_release(&toolchain, &dir.join("release"))?,
        lake: s.lake,
        stock: s.reference,
        elan: elan.display().to_string(),
        dir,
    };
    let mut all = Vec::new();
    all.extend(updates(&tried)?);
    all.extend(new_projects(&tried)?);
    Ok(all)
}

/// `lake update` where the project's Lean is `old`, or stands in no file, and its dependency's `next`, this one, or one that slean has no release for.
fn updates(tried: &Tried<'_>) -> Result<Vec<String>, String> {
    let mut leans = LEANS.into_iter().filter(|lean| *lean != VERSION);
    let (Some(first), Some(next)) = (leans.next(), leans.next()) else {
        return Err("slean has releases for less than three versions of Lean".to_string());
    };
    // (the project's Lean is older than this one, which it goes on to in two of the cases; below the first Lean that slean has releases for: Lean's own before it)
    let old = match LEANS[0] == VERSION {
        true => "4.32.0",
        false => first,
    };
    let dep = tried.dir.join("dep");
    write(
        &dep.join("lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&dep.join("Dep.lean"), "def dep := 1\n")?;
    git(&dep, &["init", "-q", "."])?;
    for (tag, name) in [
        ("old", official(old)),
        ("next", official(next)),
        (BY_SLEAN, slean(next, "3.4.5")),
        ("this", TOOLCHAIN.to_string()),
        ("later", official("4.99.0")),
    ] {
        write(&dep.join("lean-toolchain"), &format!("{name}\n"))?;
        git(&dep, &["add", "-A"])?;
        git(&dep, &["commit", "-q", "-m", tag])?;
        git(&dep, &["tag", tag])?;
    }
    let (old_1, old_own) = (slean(old, "1.2.3"), slean(old, NUMBER));
    let (next_1, next_own) = (slean(next, "1.2.3"), slean(next, NUMBER));
    let this_own = slean(VERSION, NUMBER);
    let (old, next) = (official(old), official(next));
    let (this, later) = (TOOLCHAIN, official("4.99.0"));
    let no_slean = format!(
        "info: slean {NUMBER} isn't made for Lean 4.99.0: this project goes on with official Lean; https://github.com/vjeux/slean/releases has newer ones"
    );
    let by_override = |instead: &str| {
        format!(
            "warning: this directory's override is still `{old_own}`, which isn't made for the project's Lean any more; `elan override {instead}`"
        )
    };
    let by_command = format!(
        "warning: `{old_own}`, which this command was started with, isn't made for the project's Lean any more; `{next_own}` is"
    );
    let case = Case {
        what: "",
        release: true,
        named: None,
        started_as: None,
        by_override: false,
        dep: "next",
        file: "",
        runs: None,
        says: &[],
    };
    let cases = [
        Case {
            what: "slean's name for the Lean of the dependency",
            named: Some(&old_1),
            started_as: Some(&old_1),
            dep: "old",
            file: &old_1,
            ..case
        },
        Case {
            what: "slean's name, and a later Lean",
            named: Some(&old_1),
            started_as: Some(&old_1),
            file: &next_own,
            runs: Some(&next_own),
            ..case
        },
        Case {
            what: "slean's name, and a later Lean, by a build without a number",
            release: false,
            named: Some(&old_1),
            started_as: Some(&old_1),
            file: &next_1,
            runs: Some(&next_1),
            ..case
        },
        Case {
            what: "official Lean's name, by an override",
            named: Some(&old),
            started_as: Some(&old_own),
            by_override: true,
            file: &next,
            runs: Some(&next_own),
            says: &[by_override(&format!("set {next_own}"))],
            ..case
        },
        Case {
            what: "official Lean's name, by `elan run`",
            named: Some(&old),
            started_as: Some(&old_own),
            file: &next,
            runs: Some(&next_own),
            says: &[by_command.clone()],
            ..case
        },
        Case {
            what: "a dependency with slean's name",
            named: Some(&old),
            started_as: Some(&old_own),
            dep: BY_SLEAN,
            file: &next,
            runs: Some(&next_own),
            says: &[by_command],
            ..case
        },
        Case {
            what: "no file, and slean without elan's name",
            file: &next,
            runs: Some(&next_own),
            ..case
        },
        Case {
            what: "slean's name, and a Lean that it has no release for",
            named: Some(&old_own),
            started_as: Some(&old_own),
            dep: "later",
            file: &later,
            runs: Some(&later),
            says: &[no_slean.clone()],
            ..case
        },
        Case {
            what: "official Lean's name, by an override, and a Lean that slean has no release for",
            named: Some(&old),
            started_as: Some(&old_own),
            by_override: true,
            dep: "later",
            file: &later,
            runs: Some(&later),
            says: &[no_slean, by_override("unset")],
            ..case
        },
        Case {
            what: "slean's name, and the Lean of the slean that runs",
            named: Some(&old_1),
            started_as: Some(&this_own),
            dep: "this",
            file: &this_own,
            ..case
        },
        Case {
            what: "official Lean's name, and the Lean of the slean that runs",
            named: Some(&old),
            started_as: Some(&this_own),
            dep: "this",
            file: this,
            ..case
        },
        Case {
            what: "official Lean's name, by a build without a number",
            release: false,
            named: Some(&old),
            started_as: Some(&old),
            file: &next,
            runs: Some(&next),
            ..case
        },
    ];
    let mut wrong = Wrong("lake update", vec![]);
    for (k, case) in cases.iter().enumerate() {
        tried.wrong(case, k, &mut wrong)?;
    }
    Ok(wrong.1)
}

/// `lake new NAME math` and `lake init`, started with slean's name, beside stock Lake started with its own. Mathlib has the Lean's tag, and a later state that this
/// Lean can't read. And then what a server is asked for from there.
fn new_projects(tried: &Tried<'_>) -> Result<Vec<String>, String> {
    let dir = tried.dir.join("new");
    let mathlib = Package::new(&dir, "mathlib", "Mathlib", None)?;
    git(&mathlib.at, &["tag", TAG])?;
    let mathlib = mathlib.changed(&["lakefile.lean"], |_, _| "later syntax".to_string())?;
    let says = format!(
        "{{\"data\": {{\"name\": \"mathlib\", \"fullName\": \"leanprover-community/mathlib\", \"sources\": [{{\"type\": \"git\", \"gitUrl\": \"{}\", \"host\": \"github\", \"repoUrl\": \"https://github.com/leanprover-community/mathlib4\", \"defaultBranch\": \"master\"}}]}}}}",
        mathlib.at.display()
    );
    write(
        &dir.join("api/packages/leanprover-community/mathlib"),
        &says,
    )?;
    let api = format!("file://{}", dir.join("api").display());
    let mut wrong = Wrong("lake new", vec![]);
    let name = slean(VERSION, NUMBER);
    let sides = [
        ("slean", &*tried.release, &*name),
        ("stock", tried.stock, TOOLCHAIN),
    ];
    let templates: [&[&str]; 3] = [
        &["new", "up", "math"],
        &["new", "up", "math-lax.lean"],
        &["init", "up", "math.toml"],
    ];
    for (k, args) in templates.into_iter().enumerate() {
        let mut done = Vec::new();
        for (side, program, started_as) in sides {
            let at = dir.join(format!("{side}-{k}"));
            std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
            let api = [("RESERVOIR_API_URL", api.as_str())];
            let o = tried.run(program, &at, args, Some(started_as), &api)?;
            let own = at.join(if args[0] == "new" { "up" } else { "." });
            let mut files = Vec::new();
            walk(&own, &mut files);
            let named = files.iter().filter_map(|file| {
                let name = file.strip_prefix(&own).ok()?.display().to_string();
                let text = std::fs::read_to_string(file).ok()?;
                let is_its = !name.starts_with(".git/") && !name.starts_with(".lake/");
                is_its.then_some((name, text))
            });
            let named: std::collections::BTreeMap<String, String> = named.collect();
            done.push((at, o, named));
        }
        let [(ours_at, ours, files), (theirs_at, theirs, stocks)] = &done[..] else {
            return Err("two of them ran".to_string());
        };
        let config = ["lakefile.toml", "lakefile.lean"];
        let config = config.iter().find_map(|file| files.get(*file));
        let as_stock = files
            .iter()
            .map(|(name, text)| (name.clone(), as_official(text)));
        let right = ours.code == 0
            && same(ours, ours_at, theirs, theirs_at)
            && files.get("lean-toolchain") == Some(&format!("{name}\n"))
            && config.is_some_and(|text| text.contains(&format!("\"{TAG}\"")))
            && as_stock.eq(stocks.clone());
        wrong.unless(right, &args.join(" "), ours);
        if !right {
            wrong.unless(false, "stock Lake's", theirs);
        }
    }
    // What was built with it, by others: Reservoir has it by official Lean's name, and so has any other service.
    let mut asked = Vec::new();
    for (side, program, started_as) in sides {
        let ws = dir.join(format!("{side}-0/up"));
        let server = Asked::start()?;
        let (api, config) = (server.url("api"), ws.join("services.toml"));
        write(
            &config,
            &format!(
                "[[cache.service]]\nname = \"mine\"\nkind = \"s3\"\nartifactEndpoint = \"{}\"\nrevisionEndpoint = \"{}\"\n",
                server.url("a"),
                server.url("r")
            ),
        )?;
        let (config, cache) = (
            config.display().to_string(),
            ws.join("cache").display().to_string(),
        );
        let env = [
            ("RESERVOIR_API_URL", api.as_str()),
            ("LAKE_CONFIG", config.as_str()),
            ("LAKE_CACHE_DIR", cache.as_str()),
            ("LAKE_CACHE_KEY", "mine:secret"),
            ("LAKE_ARTIFACT_CACHE", "true"),
        ];
        write(
            &ws.join("Up/Basic.lean"),
            "import Mathlib\n#eval Mathlib.name\n",
        )?;
        for args in [
            &["init", "-q", "."][..],
            &["add", "-A"],
            &["commit", "-q", "-m", "one"],
        ] {
            git(&ws, args)?;
        }
        let commands: [&[&str]; 4] = [
            &["build", "-o", "outputs.jsonl"],
            &["cache", "get"],
            &["cache", "get", "--service=mine", "--repo=me/up"],
            &[
                "cache",
                "put",
                "outputs.jsonl",
                "--service=mine",
                "--repo=me/up",
            ],
        ];
        let mut of_each = Vec::new();
        for args in commands {
            let o = tried.run(program, &ws, args, Some(started_as), &env)?;
            let by_name = |path: &String| path.contains("lean4") || path.contains("slean");
            let mut paths: Vec<String> = server.taken().into_iter().filter(by_name).collect();
            paths.sort();
            paths.dedup();
            of_each.push((args, paths, o));
        }
        asked.push(of_each);
    }
    let [ours, stocks] = &asked[..] else {
        return Err("two of them ran".to_string());
    };
    for ((args, paths, o), (_, theirs, their_o)) in ours.iter().zip(stocks) {
        // (the root package's own revision is another one: its files have another name for the toolchain)
        let of = |paths: &[String]| -> Vec<String> {
            let hex = |c: char| c.is_ascii_hexdigit();
            let known = |path: &String| {
                let parts = path.split(|c: char| !hex(c));
                let long = parts.filter(|part| part.len() == 40);
                long.fold(path.clone(), |path, rev| path.replace(rev, "<revision>"))
            };
            paths.iter().map(known).collect()
        };
        if theirs.is_empty() || of(paths) != of(theirs) {
            wrong.unless(
                false,
                &format!(
                    "then `lake {}`, which asks for {paths:?}, stock Lake for {theirs:?}",
                    args.join(" ")
                ),
                o,
            );
            wrong.unless(false, "stock Lake's", their_o);
        }
    }
    Ok(wrong.1)
}

/// A server on this machine that has nothing, takes everything, and knows what it was asked for.
struct Asked {
    port: u16,
    paths: Arc<Mutex<Vec<String>>>,
}

impl Asked {
    fn start() -> Result<Asked, String> {
        let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| format!("a server: {e}"))?;
        let port = listener.local_addr().map_err(|e| e.to_string())?.port();
        let paths = Arc::new(Mutex::new(Vec::new()));
        let asked = paths.clone();
        slean_base::thread::spawn(move || {
            for connection in listener.incoming().flatten() {
                let asked = asked.clone();
                slean_base::thread::spawn(move || drop(answer(connection, &asked)));
            }
        });
        Ok(Asked { port, paths })
    }

    fn url(&self, at: &str) -> String {
        format!("http://127.0.0.1:{}/{at}", self.port)
    }

    /// What it was asked for since the last time.
    fn taken(&self) -> Vec<String> {
        std::mem::take(&mut self.paths.lock().unwrap())
    }
}

/// Notes what's asked on `connection`, and answers: `200` to what's put there, `404` to every question.
fn answer(mut connection: std::net::TcpStream, asked: &Mutex<Vec<String>>) -> std::io::Result<()> {
    let mut got = Vec::new();
    let mut buffer = [0u8; 4096];
    let head = loop {
        let n = connection.read(&mut buffer)?;
        got.extend_from_slice(&buffer[..n]);
        if let Some(end) = got.windows(4).position(|w| w == b"\r\n\r\n") {
            break end + 4;
        }
        if n == 0 {
            return Ok(());
        }
    };
    let text = String::from_utf8_lossy(&got[..head]).to_ascii_lowercase();
    if text.contains("expect: 100-continue") {
        connection.write_all(b"HTTP/1.1 100 Continue\r\n\r\n")?;
    }
    let length = text
        .lines()
        .find_map(|l| l.strip_prefix("content-length: "));
    let length = length.and_then(|n| n.trim().parse::<usize>().ok());
    let mut left = (head + length.unwrap_or(0)).saturating_sub(got.len());
    while left > 0 {
        let n = connection.read(&mut buffer)?;
        if n == 0 {
            return Ok(());
        }
        left = left.saturating_sub(n);
    }
    let head = String::from_utf8_lossy(&got[..head]).into_owned();
    let mut words = head.split_whitespace();
    let (method, path) = (words.next().unwrap_or(""), words.next().unwrap_or(""));
    asked.lock().unwrap().push(path.to_string());
    let status = match method {
        "PUT" | "POST" => "200 OK",
        _ => "404 Not Found",
    };
    write!(
        connection,
        "HTTP/1.1 {status}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
    )
}
