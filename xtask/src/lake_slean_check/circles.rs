//! Step 134 (spec 031 FR103): targets that need one another where no call stack of one thread shows it. Stock Lake makes a job
//! that another thread is making itself, so each such build ends: with the circle, or with the targets made. slean makes a
//! job once and waits for whoever makes it, but for a job that waits for the one who asks.

use super::{Outcome, comparable, reference_lake, write};
use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::Stdio;
use std::time::{Duration, Instant};

/// What each workspace's `lakefile.lean` begins with. `after` is a job that takes some time; what follows it runs in a job of
/// its own.
const COMMON: &str = "\
import Lake
open Lake DSL
package circles

def get (pkg : Package) (n : Lean.Name) : FetchM (Job Unit) := do
  let some t := pkg.findTargetDecl? n | error s!\"no {n}\"
  let j ← (pkg.target t.name).fetch
  return j.map fun _ => ()

def after (ms : UInt32) : FetchM (Job Unit) := Job.async do IO.sleep ms
";

/// Each: what it is, its targets, those to build, and on how many threads.
const CIRCLES: [(&str, &str, &[&str], &str); 6] = [
    (
        "two jobs begin the making of `p` and of `q`, each of which asks for the other",
        "
target p pkg : Unit := do IO.sleep 200; get pkg `q
target q pkg : Unit := do IO.sleep 200; get pkg `p
target ps pkg : Unit := do (← after 0).bindM fun _ => get pkg `p
target qs pkg : Unit := do (← after 0).bindM fun _ => get pkg `q
",
        &["ps", "qs"],
        "8",
    ),
    (
        "the making of `p` awaits a job that asks for `p`",
        "
target p pkg : Unit := do
  discard <| (← get pkg `q).await
  return .pure ()
target q pkg : Unit := do (← after 300).bindM fun _ => get pkg `p
",
        &["q", "p"],
        "8",
    ),
    (
        "the same by way of a third",
        "
target p pkg : Unit := do
  discard <| (← get pkg `q).await
  return .pure ()
target q pkg : Unit := do (← after 300).bindM fun _ => get pkg `r
target r pkg : Unit := do let j ← get pkg `p; return j
",
        &["q", "p"],
        "8",
    ),
    (
        "the making of `p` awaits a job in what the job of `o`, done long ago, gives, and that one asks for `p`",
        "
target o pkg : Job Unit := do
  return .pure (← (← after 300).bindM fun _ => get pkg `p)
target p : Unit := do
  discard <| (← (← o.fetch).await).await
  return .pure ()
",
        &["o", "p"],
        "8",
    ),
    (
        "one thread, seven targets in a circle",
        "
target a pkg : Unit := get pkg `b
target b pkg : Unit := get pkg `c
target c pkg : Unit := get pkg `d
target d pkg : Unit := get pkg `e
target e pkg : Unit := get pkg `f
target f pkg : Unit := get pkg `g
target g pkg : Unit := get pkg `a
",
        &["d"],
        "8",
    ),
    (
        "more jobs ask for `k` than there are workers, and its making awaits a job of its own",
        "
target k : Unit := do
  let h ← IO.FS.Handle.mk \"made.log\" .append
  h.putStrLn \"k\"
  discard <| (← after 100).await
  return .pure ()
target many pkg : Unit := do
  let mut j : Job Unit := .pure ()
  for _ in [0:100] do
    j := j.mix (← (← after 1).bindM fun _ => get pkg `k)
  return j
",
        &["many"],
        "2",
    ),
];

/// What a build may take: these are done within a second.
const LONG: Duration = Duration::from_secs(60);

/// `lake build` with `args` in `ws`, what it says going to a file; an error, and its end, when it takes too long.
fn build(ws: &Path, lake: &Path, args: &[&str], env: &[(&str, &str)]) -> Result<Outcome, String> {
    let at = |e: std::io::Error| format!("{}: {e}", ws.display());
    let said = ws.with_extension("said");
    let file = std::fs::File::create(&said).map_err(at)?;
    let mut child = users_command(lake)
        .args(args)
        .current_dir(ws)
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .stdin(Stdio::null())
        .stdout(file.try_clone().map_err(at)?)
        .stderr(file)
        .spawn()
        .map_err(at)?;
    let from = Instant::now();
    let code = loop {
        if let Some(s) = child.try_wait().map_err(at)? {
            break s.code().unwrap_or(-1);
        }
        if from.elapsed() > LONG {
            child.kill().and_then(|()| child.wait()).map_err(at)?;
            return Err(format!("doesn't end within {} s", LONG.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let out = std::fs::read_to_string(&said).map_err(at)?;
    let err = String::new();
    Ok(Outcome { code, out, err })
}

/// What is wrong: each workspace built by stock Lake and by `lake`, whose toolchain `sysroot` names, five times. How many jobs there are isn't
/// compared: Lake counts them as they come, and says the count that it has as a job ends (stock Lake's own `[_/4]` of the third is another
/// number in three runs of 24); and of the last one's it makes `k` for whoever asks while it's being made, where ours makes it once.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (i, (what, targets, build_these, threads)) in CIRCLES.into_iter().enumerate() {
        let args = [&["build"], build_these].concat();
        let said = |side: &str, lake: &Path, root: &[_]| -> Result<(i32, Vec<String>), String> {
            let ws = scratch.join(format!("{side}/{i}/w"));
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            write(&ws.join("lakefile.lean"), &format!("{COMMON}{targets}"))?;
            let env = [root, &[("LEAN_NUM_THREADS", threads)]].concat();
            let made = ws.join("made.log");
            let _ = std::fs::remove_file(&made);
            let o = build(&ws, lake, &args, &env)?;
            let times = std::fs::read_to_string(&made).map_or(0, |s| s.lines().count());
            if side == "slean" && times > 1 {
                return Err(format!("makes `k` {times} times"));
            }
            let (code, lines) = comparable(&o, &ws);
            let says = |l: &String| !l.starts_with("info: ") && !l.contains(" jobs).");
            let uncounted = |l: String| match l.split_once(" [_/") {
                Some((before, l)) => format!("{before}{}", l.split_once(']').map_or(l, |l| l.1)),
                None => l,
            };
            // (in order without the counts, by which two of these lines would stand in either order)
            let mut lines: Vec<String> = lines.into_iter().filter(says).map(uncounted).collect();
            lines.sort();
            Ok((code, lines))
        };
        let stock = said("stock", &reference_lake()?, &[])?;
        for _ in 0..5 {
            match said("slean", lake, &[sysroot]) {
                Ok(slean) if slean == stock => {}
                Ok(slean) => wrong.push(format!("{what}: slean {slean:#?}\nstock Lake {stock:#?}")),
                Err(e) => {
                    wrong.push(format!("{what}: slean's build {e}"));
                    break;
                }
            }
        }
    }
    Ok(wrong)
}
