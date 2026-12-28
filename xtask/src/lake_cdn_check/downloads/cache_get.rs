//! Step 19 (spec 035 FR55): `lake exe cache get`. A dependency called `mathlib` has a program `cache` that begins as Mathlib's does: where the project's
//! `lean-toolchain` isn't Mathlib's, letter for letter, it says so and ends with 1; else it brings the files that the check has for it. Where the channel has `mathlib`
//! for the revisions of the manifest, slean has that brought instead, and the program isn't even built. In every other case it runs and ends as with stock Lake, and in a
//! project whose file names slean, where it can't work, the user is told before how it does.

use super::update_hook::{Lake, Package, Repositories, Wrong, pack};
use super::{Channel, Fault, File, Server, Setting, staged_files, toolchain_of};
use crate::lake_cdn_check::{Outcome, copy_tree, git, run_in, same, write};
use slean_base::lean_release::TOOLCHAIN;
use slean_base::releases::Release;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Mathlib's program, as far as it matters here.
const PROGRAM: &str = "partial def copy (source target : System.FilePath) : IO Unit := do
  if ← source.isDir then
    IO.FS.createDirAll target
    for entry in ← source.readDir do
      copy entry.path (target / entry.fileName)
  else
    IO.FS.writeBinFile target (← IO.FS.readBinFile source)

def main (args : List String) : IO UInt32 := do
  let own ← IO.FS.readFile \"lean-toolchain\"
  let mathlibs ← IO.FS.readFile \".lake/packages/mathlib/lean-toolchain\"
  if own != mathlibs then
    IO.println \"Dependency Mathlib uses a different lean-toolchain\"
    return 1
  if let some files ← IO.getEnv \"CACHED_FILES\" then
    copy files \".lake/packages\"
  IO.println s!\"the program does {args}\"
  return 0
";

/// What the program says where it can't work.
const DIFFERS: &str = "Dependency Mathlib uses a different lean-toolchain";

/// The packages of the channel's object.
const ITS: [&str; 2] = ["mathlib", "kit"];

const GET: &[&str] = &["exe", "cache", "get"];

/// What a project's `lean-toolchain` names.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Named {
    Slean,
    Official,
}

const BOTH: [Named; 2] = [Named::Slean, Named::Official];

/// The toolchain of a release of slean's for this Lean.
fn slean() -> String {
    let lean = slean_base::lean_release::VERSION;
    let number = "9.8.7";
    Release { lean, number }.toolchain()
}

impl Named {
    fn file(self) -> String {
        match self {
            Named::Slean => format!("{}\n", slean()),
            Named::Official => crate::util::TOOLCHAIN_FILE.to_string(),
        }
    }

    /// Whether slean had it brought, says that alone, and built nothing for it.
    fn has(self, o: &Outcome, when: &str) -> bool {
        let or = match self {
            Named::Slean => "",
            Named::Official => {
                " (`SLEAN_CDN=0 lake exe cache get` brings Lean's own `.olean` files)"
            }
        };
        says_alone(o, &format!("Mathlib is here {when}, from slean's CDN{or}"))
    }

    /// Whether the program ran as `lake exe cache` with `args` does with stock Lake. Where the file names slean, the user is told before, in one line that begins with
    /// `why`, how it works.
    fn as_the_program(self, o: &Outcome, args: &str, why: &str) -> bool {
        let how = format!(
            "Mathlib's own program works with `{TOOLCHAIN}` in `lean-toolchain` and `ELAN_TOOLCHAIN={}`",
            slean()
        );
        let mut lines = o.err.lines().filter(|line| line.contains(&how));
        let line = lines.next().and_then(|line| line.strip_prefix("warning: "));
        match self {
            Named::Official => {
                line.is_none() && o.code == 0 && o.out.contains(&format!("the program does {args}"))
            }
            Named::Slean => {
                let is_it = line.is_some_and(|line| line.starts_with(why) && line.ends_with(&how));
                is_it && lines.next().is_none() && o.code == 1 && o.out.contains(DIFFERS)
            }
        }
    }
}

fn says_alone(o: &Outcome, line: &str) -> bool {
    o.code == 0 && o.out == format!("slean: {line}\n") && o.err.is_empty()
}

/// How many of the object's packages have their pack in `ws`.
fn packs(ws: &Path) -> usize {
    ITS.iter().filter(|name| pack(ws, name).is_file()).count()
}

/// Whether a build of `ws` went by what's there of the object's packages, and compiled none of it.
fn by_what_is_there(built: &Outcome) -> bool {
    built.code == 0
        && built.out.contains("mathlibother")
        && !built.out.contains("Built Mathlib")
        && !built.out.contains("Built Kit")
}

/// What the check tries it with.
struct Tried<'a> {
    its: Repositories,
    s: &'a Setting<'a>,
    toolchain: PathBuf,
    wrong: Wrong,
}

impl<'a> Tried<'a> {
    fn lake(&self, url: &str, cache: &str) -> Lake<'a> {
        let cache = self.its.dir.join(cache);
        Lake {
            program: self.s.lake,
            env: vec![
                ("SLEAN_CDN", url.to_string()),
                ("XDG_CACHE_HOME", cache.display().to_string()),
                ("LEAN_SYSROOT", self.toolchain.display().to_string()),
            ],
        }
    }

    /// A project whose file names `named`, with its dependencies cloned and nothing built.
    fn project(&self, name: &str, named: Named, lake: &Lake<'_>) -> Result<PathBuf, String> {
        let ws = self.its.workspace(&format!("{name}-{named:?}"))?;
        write(&ws.join("lean-toolchain"), &named.file())?;
        let up = lake.run_as(&ws, &["update"], &[("SLEAN_CDN", "0")])?;
        match up.code {
            0 => Ok(ws),
            _ => Err(format!("lake update: {}{}", up.out, up.err)),
        }
    }

    fn unless(&mut self, right: bool, what: &str, named: Named, o: &Outcome) {
        let what = format!("{what}, in a project of {named:?}'s");
        self.wrong.unless(right, &what, o);
    }
}

/// See the module's words: what's wrong.
pub(in crate::lake_cdn_check) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    let dir = s.scratch.join("downloads").join("cache-get");
    let kit = Package::new(&dir, "kit", "Kit", None)?;
    let mathlib = Package::new(&dir, "mathlib", "Mathlib", Some(&kit))?;
    let files = ["Cache/Main.lean", "lakefile.lean"];
    let mathlib = mathlib.changed(&files, |file, before| match file {
        "lakefile.lean" => format!("{before}\nlean_exe cache where\n  root := `Cache.Main\n"),
        _ => PROGRAM.to_string(),
    })?;
    let toolchain = PathBuf::from(toolchain_of(s.lake)?);
    let channel = Channel {
        now: mathlib.publish("mathlib", &toolchain, &dir, s)?,
        old: s.channel.old.clone(),
        swapped: s.channel.swapped.clone(),
    };
    let its = Repositories {
        mathlib,
        other: Package::new(&dir, "other", "Other", None)?,
        dir,
    };
    let mut tried = Tried {
        its,
        s,
        toolchain,
        wrong: Wrong("lake exe cache get", vec![]),
    };
    let server = Server::start(&channel, None, Duration::ZERO)?;
    let lake = tried.lake(&server.url(), "cache");
    for named in BOTH {
        from_the_channel(&mut tried, named, &server, &lake)?;
        by_the_program(&mut tried, named, &lake)?;
    }
    beside_stock_lake(&mut tried, &lake)?;
    // Downloads that come wrong, always. One that's cut goes on from there.
    let faults = [
        Fault::Status(404),
        Fault::OneByte,
        Fault::Half,
        Fault::Dropped,
        Fault::Cut,
    ];
    for (k, fault) in faults.into_iter().enumerate() {
        for named in BOTH {
            let wrong_file = Some((File::Object, fault, usize::MAX));
            let server = Server::start(&channel, wrong_file, Duration::ZERO)?;
            let lake = tried.lake(&server.url(), &format!("faulty-{k}-{named:?}-cache"));
            let ws = tried.project(&format!("faulty-{k}"), named, &lake)?;
            let o = lake.run(&ws, GET)?;
            let right = match fault {
                Fault::Cut => named.has(&o, "now") && packs(&ws) == 2,
                // ("cannot be reached", or "can't be used" with what came)
                _ => {
                    let why = format!("{} can", server.url());
                    named.as_the_program(&o, "[get]", &why) && packs(&ws) == 0
                }
            };
            let right = right && staged_files(&ws).is_empty();
            tried.unless(right, &format!("the download {fault:?}"), named, &o);
        }
    }
    Ok(tried.wrong.1)
}

/// Where the channel has it.
fn from_the_channel(
    tried: &mut Tried<'_>,
    named: Named,
    server: &Server,
    lake: &Lake<'_>,
) -> Result<(), String> {
    let objects = || -> u64 {
        let sent = server.sent().into_iter();
        let sent = sent.filter(|(name, _)| name != "index.json");
        sent.map(|(_, n)| n).sum()
    };
    let commands: [&[&str]; 4] = [
        GET,
        &["exec", "cache", "get"],
        &["exe", "mathlib/cache", "get"],
        &["exe", "@mathlib/cache", "get"],
    ];
    for (k, command) in commands.into_iter().enumerate() {
        let what = command.join(" ");
        let ws = tried.project(&format!("from-channel-{k}"), named, lake)?;
        let o = lake.run(&ws, command)?;
        let right = named.has(&o, "now") && packs(&ws) == 2;
        tried.unless(right, &what, named, &o);
        let sent = objects();
        let o = lake.run(&ws, command)?;
        tried.unless(
            named.has(&o, "already"),
            &format!("{what}, again"),
            named,
            &o,
        );
        let built = lake.run(&ws, &["build"])?;
        let right = by_what_is_there(&built) && objects() == sent;
        tried.unless(right, &format!("the build after {what}"), named, &built);
        // One of the packages gone: it comes again.
        let kit = ws.join(".lake/packages/kit/.lake");
        std::fs::remove_dir_all(&kit).map_err(|e| format!("{}: {e}", kit.display()))?;
        let o = lake.run(&ws, command)?;
        let right = named.has(&o, "now") && packs(&ws) == 2;
        tried.unless(right, "one package gone", named, &o);
    }
    Ok(())
}

/// Where the program itself runs.
fn by_the_program(tried: &mut Tried<'_>, named: Named, lake: &Lake<'_>) -> Result<(), String> {
    let nowhere = format!("file://{}/nowhere", tried.its.dir.display());
    let no_channel = format!("{nowhere} can't be used: ");
    let off = "slean's CDN is switched off; ";
    let own = "Mathlib's own program works";
    let cases: [(&str, &[&str], &[(&'static str, &str)], &str); 6] = [
        ("SLEAN_CDN=0", GET, &[("SLEAN_CDN", "0")], off),
        ("--no-cdn", &["--no-cdn", "exe", "cache", "get"], &[], off),
        (
            "a channel that isn't there",
            GET,
            &[("SLEAN_CDN", &nowhere)],
            &no_channel,
        ),
        (
            "a module's name",
            &["exe", "cache", "get", "Mathlib"],
            &[],
            own,
        ),
        ("get!", &["exe", "cache", "get!"], &[], own),
        ("get-", &["exe", "cache", "get-"], &[], own),
    ];
    for (k, (what, args, env, why)) in cases.into_iter().enumerate() {
        let ws = tried.project(&format!("program-{k}"), named, lake)?;
        let o = lake.run_as(&ws, args, env)?;
        let asked = args.iter().skip_while(|arg| **arg != "cache").skip(1);
        let asked = format!("[{}]", asked.copied().collect::<Vec<_>>().join(", "));
        let right = named.as_the_program(&o, &asked, why) && packs(&ws) == 0;
        tried.unless(right, what, named, &o);
    }
    // A revision that the channel doesn't have.
    let ws = tried.project("later", named, lake)?;
    let clone = ws.join(".lake/packages/mathlib");
    let manifest = ws.join("lake-manifest.json");
    let text = std::fs::read_to_string(&manifest).map_err(|e| e.to_string())?;
    git(&clone, &["commit", "-q", "--allow-empty", "-m", "later"])?;
    let later = git(&clone, &["rev-parse", "HEAD"])?;
    write(&manifest, &text.replace(&tried.its.mathlib.rev, &later))?;
    let o = lake.run(&ws, GET)?;
    let why = "slean's CDN has no Mathlib for this revision; ";
    let right = named.as_the_program(&o, "[get]", why) && packs(&ws) == 0;
    tried.unless(right, "a revision that the channel hasn't", named, &o);
    // Another command of the program's: nobody says anything.
    let ws = tried.project("lookup", named, lake)?;
    let o = lake.run(&ws, &["exe", "cache", "lookup"])?;
    let code = i32::from(named == Named::Slean);
    let right = o.code == code && !o.err.contains(own) && packs(&ws) == 0;
    tried.unless(right, "another command of the program's", named, &o);
    // A build that's to have `.olean` files: the program's, or where that can't work the channel's.
    let ws = tried.project("olean", named, lake)?;
    let olean = [("SLEAN_PACK", "0")];
    let o = lake.run_as(&ws, GET, &olean)?;
    let file = ws.join(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean");
    let right = match named {
        Named::Slean => named.has(&o, "now") && file.is_file(),
        Named::Official => named.as_the_program(&o, "[get]", "") && !file.exists(),
    };
    tried.unless(right && packs(&ws) == 0, "SLEAN_PACK=0", named, &o);
    // What stock Lake built: the program brings what's missing or old of it, or where that can't work, it stays.
    let ws = tried.project("stock-built", named, lake)?;
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    let o = run_in(&ws, tried.s.reference, &["build"], &[])?;
    tried.unless(o.code == 0, "stock Lake's build", named, &o);
    write(&ws.join("lean-toolchain"), &named.file())?;
    let o = lake.run(&ws, GET)?;
    let left = "here before, built or downloaded, and left as they are: mathlib, kit (`lake clean mathlib kit`, then this command, has them from slean's CDN)";
    let right = match named {
        Named::Slean => says_alone(&o, left),
        Named::Official => named.as_the_program(&o, "[get]", ""),
    };
    tried.unless(
        right && packs(&ws) == 0,
        "with what stock Lake built",
        named,
        &o,
    );
    let o = lake.run(&ws, &["clean", "mathlib", "kit"])?;
    tried.unless(o.code == 0, "`lake clean`", named, &o);
    let o = lake.run(&ws, GET)?;
    let right = named.has(&o, "now") && packs(&ws) == 2;
    tried.unless(right, "after `lake clean`", named, &o);
    // Mathlib's own directory.
    let own = tried.its.dir.join(format!("own-{named:?}"));
    let mut done = Vec::new();
    for (name, program) in [("slean", tried.s.lake), ("stock", tried.s.reference)] {
        let ws = own.join(name);
        copy_tree(&tried.its.mathlib.at, &ws)?;
        write(&ws.join("lean-toolchain"), &named.file())?;
        let env: &[(&str, &str)] = &[("SLEAN_CDN", "0")];
        let o = run_in(&ws, program, GET, env)?;
        done.push((ws, o));
    }
    let [(ours_at, ours), (theirs_at, theirs)] = &done[..] else {
        return Err("two of them ran".to_string());
    };
    let right = same(ours, ours_at, theirs, theirs_at) && ours.code != 0;
    tried.unless(right, "in Mathlib's own directory", named, ours);
    Ok(())
}

/// Two people, or one with two Leans, in one project: slean's command, then official Lake's, whose files lie beside the pack, and each one's build.
fn beside_stock_lake(tried: &mut Tried<'_>, lake: &Lake<'_>) -> Result<(), String> {
    let named = Named::Official;
    // (what stock Lake makes of the packages is what Mathlib's cache has)
    let made = tried.project("made", named, lake)?;
    let o = run_in(&made, tried.s.reference, &["build"], &[])?;
    tried.unless(o.code == 0, "stock Lake's build", named, &o);
    let cached = tried.its.dir.join("cached");
    for name in ITS {
        let build = format!("{name}/.lake/build");
        copy_tree(
            &made.join(".lake/packages").join(&build),
            &cached.join(&build),
        )?;
    }
    let cached = cached.display().to_string();
    let files = [("CACHED_FILES", cached.as_str())];
    let ws = tried.project("both-leans", named, lake)?;
    let o = lake.run(&ws, GET)?;
    tried.unless(
        named.has(&o, "now"),
        "slean's, before stock Lake's",
        named,
        &o,
    );
    let o = run_in(&ws, tried.s.reference, GET, &files)?;
    let right = named.as_the_program(&o, "[get]", "") && packs(&ws) == 2;
    tried.unless(right, "stock Lake's, after slean's", named, &o);
    for (what, program) in [
        ("stock Lake's build then", tried.s.reference),
        ("slean's build then", tried.s.lake),
    ] {
        let o = match program == lake.program {
            true => lake.run(&ws, &["build"])?,
            false => run_in(&ws, program, &["build"], &[])?,
        };
        tried.unless(by_what_is_there(&o), what, named, &o);
        // (so that the other one builds it, too)
        let own = ws.join(".lake/build");
        std::fs::remove_dir_all(&own).map_err(|e| format!("{}: {e}", own.display()))?;
    }
    let o = lake.run_as(&ws, GET, &files)?;
    let right = named.as_the_program(&o, "[get]", "");
    tried.unless(right, "slean's, with stock Lake's files there", named, &o);
    Ok(())
}
