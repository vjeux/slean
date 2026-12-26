//! spec 010 FR105: `cargo xtask parallel-places --own-pieces`: what a piece of work costs a thread that has pieces of its own, while no
//! thread is idle. Whoever hands out work may let the ones without any pay for finding some; one that has its own should get on with it,
//! whatever the others do: the processor time of a piece stays what it is in a loop, with one thread and with all.

use std::path::Path;
use std::process::Command;
use std::time::Instant;

/// How long a piece is, about, and how many turns of [`piece`]'s loop and how many bytes to hash that is.
const PIECES: [(&str, u64, usize); 3] = [
    ("1 us", 1_300, 5_000),
    ("10 us", 13_000, 50_000),
    ("100 us", 130_000, 500_000),
];

/// How long each thread works, about, in microseconds.
const EACH: usize = 40_000;

/// How long all of a program's in Lean work together at least: the time of its start has to be small beside it.
const ALL: usize = 400_000;

/// A way in which a thread comes to its next piece.
struct Way {
    name: &'static str,
    what: &'static str,
    run: Kind,
}

enum Kind {
    /// In this process: so many threads, each with so many pieces.
    Here(fn(usize, usize, &(dyn Fn() + Sync))),
    /// By a program in Lean, whose first argument this is.
    Lean(&'static str),
}

/// The first is what the others are held against. (A design for how work is handed out gets a line here.)
const WAYS: &[Way] = &[
    Way {
        name: "a loop",
        what: "nothing is handed out: each thread has its pieces in a loop",
        run: Kind::Here(in_loops),
    },
    Way {
        name: "par_for",
        what: "slean_base::concurrency::par_for: one index that every thread counts up",
        run: Kind::Here(|threads, pieces, piece| {
            slean_base::concurrency::par_for(threads * pieces, |_| piece())
        }),
    },
    Way {
        name: "join",
        what: "slean_base::concurrency::join: each thread cuts its own work in halves down to a piece, and offers one half",
        run: Kind::Here(|threads, pieces, piece| {
            slean_base::concurrency::par_for(threads, |_| halves(pieces, piece))
        }),
    },
    Way {
        name: "Lean, a loop",
        what: "a program in Lean with as many tasks as threads, each with its pieces in a loop",
        run: Kind::Lean("loop"),
    },
    Way {
        name: "Lean, a chain",
        what: "the same, but each piece is a task that goes on where the one before it ends (`Task.map`), and each thread has a chain",
        run: Kind::Lean("chain"),
    },
    Way {
        name: "Lean, a crowd",
        what: "the same, but each thread spawns a task for each of its pieces, and `main` waits for them all",
        run: Kind::Lean("crowd"),
    },
];

/// A piece: so many turns that nobody else's memory has a part in.
fn piece(turns: u64) {
    let mut x = 1u64;
    for _ in 0..turns {
        x = std::hint::black_box(x.wrapping_mul(31).wrapping_add(7));
    }
}

fn in_loops(threads: usize, pieces: usize, piece: &(dyn Fn() + Sync)) {
    slean_base::sync::scope(|s| {
        for _ in 0..threads {
            s.spawn(move || (0..pieces).for_each(|_| piece()));
        }
    });
}

fn halves(pieces: usize, piece: &(dyn Fn() + Sync)) {
    match pieces {
        0 => {}
        1 => piece(),
        n => {
            let (left, right) = (n / 2, n - n / 2);
            slean_base::concurrency::join(|| halves(left, piece), || halves(right, piece));
        }
    }
}

/// The program in Lean: the way, the threads, the pieces for each, and the bytes that a piece hashes. Its last line is how many nanoseconds the
/// pieces took by the clock.
pub const LEAN: &str =
    "@[noinline] def piece (s : String) (i : Nat) : UInt64 := hash s + i.toUInt64
partial def inLoop (s : String) (n : Nat) (sum : UInt64) : UInt64 :=
  if n == 0 then sum else inLoop s (n - 1) (sum + piece s n)
def chain (s : String) (n : Nat) : Task UInt64 := Id.run do
  let mut last := Task.pure 0
  for i in [0:n] do last := last.map (· + piece s i)
  return last
def crowd (s : String) (n : Nat) : List (Task UInt64) := (List.range n).map fun i => Task.spawn fun _ => piece s i
def whole (tasks : List (Task UInt64)) : UInt64 := tasks.foldl (fun sum t => sum + t.get) 0
def main (args : List String) : IO Unit := do
  let [way, threads, pieces, bytes] := args | throw (.userError \"the way, threads, pieces, bytes\")
  let [threads, pieces, bytes] := [threads, pieces, bytes].map String.toNat! | return
  let texts := (List.range threads).map fun i => \"\".pushn (Char.ofNat (97 + i % 26)) bytes
  let began ← IO.monoNanosNow
  let hands := texts.map fun s => Task.spawn fun _ =>
    if way == \"loop\" then [Task.pure (inLoop s pieces 0)] else if way == \"chain\" then [chain s pieces] else crowd s pieces
  IO.println s!\"{hands.foldl (fun sum t => sum + whole t.get) 0}\"
  IO.println s!\"{(← IO.monoNanosNow) - began}\"
";

/// The seconds of processor time that this process (or, `of_children`, those that it waited for) has taken.
#[cfg(unix)]
fn taken(of_children: bool) -> f64 {
    use nix::sys::resource::{UsageWho, getrusage};
    let who = match of_children {
        true => UsageWho::RUSAGE_CHILDREN,
        false => UsageWho::RUSAGE_SELF,
    };
    let secs = |t: nix::sys::time::TimeVal| t.tv_sec() as f64 + t.tv_usec() as f64 / 1e6;
    getrusage(who).map_or(f64::NAN, |u| secs(u.user_time()) + secs(u.system_time()))
}

#[cfg(not(unix))]
fn taken(_: bool) -> f64 {
    f64::NAN
}

/// One measurement in a process of its own (`--own-pieces-here WAY THREADS PIECES TURNS`), whose threads nothing before it has set:
/// prints the seconds of processor time and those of the clock.
pub fn here(args: &[String]) -> Result<(), String> {
    let number = |i: usize| (args.get(i).and_then(|a| a.parse().ok())).ok_or("a number is missing");
    let way = args.first().and_then(|n| WAYS.iter().find(|w| w.name == n));
    let Some(Way {
        run: Kind::Here(run),
        ..
    }) = way
    else {
        return Err("no such way in this process".into());
    };
    let (threads, pieces, turns) = (number(1)?, number(2)?, number(3)?);
    slean_base::concurrency::set_budget(threads);
    let (before, began) = (taken(false), Instant::now());
    run(threads, pieces, &|| piece(turns as u64));
    let clock = began.elapsed().as_secs_f64();
    println!("{} {clock}", taken(false) - before);
    Ok(())
}

/// The seconds of processor time that `command` takes, a program of [`LEAN`], and those of the clock that it says its pieces took.
fn timed(mut command: Command) -> Result<(f64, f64), String> {
    let before = taken(true);
    let out = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    let said = String::from_utf8_lossy(&out.stdout);
    let clock = said.lines().next_back().and_then(|l| l.parse::<f64>().ok());
    match out.status.success() {
        true => Ok((taken(true) - before, clock.unwrap_or(f64::NAN) / 1e9)),
        false => Err(format!(
            "{command:?}: {}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )),
    }
}

/// What a piece costs, by `way` with `threads` threads, in microseconds of processor time, the least of `runs`; and how many threads were at work
/// in that one: the processor time by the clock's. `lean`: the program of [`LEAN`] as each side made it.
fn cost(
    way: &Way,
    lean: &Path,
    threads: usize,
    (turns, bytes): (u64, usize),
    pieces: usize,
    runs: usize,
) -> Result<(f64, f64), String> {
    let mut least = (f64::INFINITY, 0.0);
    for _ in 0..runs {
        let (secs, clock) = match way.run {
            Kind::Here(_) => {
                let own = std::env::current_exe().map_err(|e| e.to_string())?;
                let mut c = Command::new(own);
                let numbers = [threads, pieces, turns as usize].map(|n| n.to_string());
                c.args(["parallel-places", "--own-pieces-here", way.name])
                    .args(numbers);
                let out = c.output().map_err(|e| format!("{c:?}: {e}"))?;
                let said = String::from_utf8_lossy(&out.stdout);
                let numbers = said.trim().split_once(' ');
                let numbers = numbers.and_then(|(s, c)| Some((s.parse().ok()?, c.parse().ok()?)));
                numbers.ok_or_else(|| format!("{c:?}: {}", String::from_utf8_lossy(&out.stderr)))?
            }
            Kind::Lean(how) => {
                let run = |pieces: usize| {
                    let mut c = Command::new(lean);
                    c.arg(how)
                        .args([threads, pieces, bytes].map(|n| n.to_string()));
                    c.env("LEAN_NUM_THREADS", threads.to_string());
                    timed(c)
                };
                // (its start, and the texts that the pieces read)
                let (start, all) = (run(0)?, run(pieces)?);
                (all.0 - start.0, all.1)
            }
        };
        if secs < least.0 {
            least = (secs, secs / clock.max(f64::MIN_POSITIVE));
        }
    }
    Ok((least.0 * 1e6 / (threads * pieces) as f64, least.1))
}

/// The table: for each length of a piece and each number of threads what a piece costs by each way, and how much of that isn't the piece's
/// own. `programs`: the sides that have a Lean, with the program that each made of [`LEAN`].
pub fn table(
    threads: &[usize],
    runs: usize,
    programs: &[(&str, std::path::PathBuf)],
) -> Result<(), String> {
    for way in WAYS {
        println!("{}: {}", way.name, way.what);
    }
    println!(
        "(with fewer threads at work than the loop's, a piece takes less processor time: two share a core)"
    );
    println!("piece\tway\tthreads\tprocessor us a piece\tover the loop's us\tthreads at work");
    for (name, turns, bytes) in PIECES {
        let us: usize = name.split(' ').next().and_then(|n| n.parse().ok()).unwrap();
        // (what a loop costs with that many threads is the measure of the others: two threads share a processor's core)
        let mut by_loop = std::collections::BTreeMap::new();
        for way in WAYS {
            let sides = match way.run {
                Kind::Here(_) => vec![("", std::path::PathBuf::new())],
                Kind::Lean(_) => programs.iter().map(|(s, p)| (*s, p.clone())).collect(),
            };
            for (side, program) in sides {
                for &n in threads {
                    // (a task may take many times as long as its piece)
                    let pieces = match way.run {
                        Kind::Here(_) => EACH / us,
                        Kind::Lean("loop") => (EACH / us).max(ALL / us / n),
                        Kind::Lean(_) => (EACH / 10 / us).max(ALL / us / n),
                    };
                    let (us, work) = cost(way, &program, n, (turns, bytes), pieces, runs)?;
                    let own = matches!(way.run, Kind::Lean(_));
                    let loops = *by_loop.entry((own, side, n)).or_insert(us);
                    let who = [way.name, side].join(" ");
                    let (who, over) = (who.trim(), us - loops);
                    println!("{name}\t{who}\t{n}\t{us:.2}\t{over:+.2}\t{work:.1}");
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    /// spec 010 FR105: every way in this process runs each piece once.
    #[test]
    fn every_way_runs_every_piece() {
        for way in WAYS {
            let Kind::Here(run) = way.run else {
                continue;
            };
            for (threads, pieces) in [(1, 1), (3, 100), (8, 7)] {
                let ran = AtomicUsize::new(0);
                run(threads, pieces, &|| {
                    ran.fetch_add(1, Relaxed);
                });
                let (got, want) = (ran.load(Relaxed), threads * pieces);
                assert_eq!(got, want, "{}: {threads} threads", way.name);
            }
        }
    }
}
