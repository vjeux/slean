//! `cargo xtask damage-check`: stored files damaged, cut short, taken for one another or not writable, and
//! what `lean` and `lake` make of them (spec 040 FR107).
//!
//! What's wrong goes by what SECURITY.md says:
//! - **A file whose checksums tell that it was changed** (a `.slean`, Lean's library, a snapshot) is refused with an error, or the answer is the right one, where nobody read
//!   the place. Lake makes it again. Anything else is wrong.
//! - **One that was changed on purpose, its checksums too, and any `.olean` file,** which has none, can crash `lean` or be read as if it were right: nobody asks what the entries of
//!   an extension are. The check counts these runs, says what each kind ends with, and how many stock Lean ends so, too, with the same file.
//! - **A hang is wrong with any file, and so is a panic in what reads a file** ([`READERS`]): there all that a file says is asked (spec 017 FR51).
//!
//! Every group runs to its end; the last lines are the list of what is wrong.
//!
//! The group `single` changes one place of a module's file at a time (a bit, a byte, or a word of eight: a pointer to the
//! next word, all ones), at places spread over the whole file. Half of the changes of a `.slean` file are of one whose pieces aren't packed, and sealed again (its checksums
//! made right), so that what reads its rows is asked too; the files of a module of the module system get 300 changes each, before each kind
//! of import of it.

use crate::util::{self, Args};
use slean_base::random::Random;
use slean_pack::form::changed::{Apart, sealed_again};
use slean_pack::form::layout;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  damage-check --toolchain DIR --stock DIR [--out DIR] [--seed N] [--jobs N] [--only GROUP]
      Module files (.slean, and .olean with its parts), the core's pack, Lake's own files and snapshots,
      each damaged, cut and swapped; and a toolchain in a directory that can't be written, without a home.
      Groups: slean, olean, parts (the files of modules in the module system), core, lake, snapshot, read-only,
      single (a module's .slean and .olean files, one bit, byte or word changed at each of 1,000 places, half of the
      .slean ones sealed again, and a module system's files at 300 places each).
      Wrong is what crashes, hangs or answers otherwise with a file whose checksums tell that it was changed. A crash by one
      whose checksums were made right again, or by an .olean file, is counted and named; not a hang, nor a panic in what
      reads a file.
";

/// How many single changes the group `single` makes to each file of a plain module, and to each of a module of the module
/// system, which has five files and four kinds of import.
const SINGLE_CHANGES: usize = 1000;
const SINGLE_PART_CHANGES: usize = 300;

/// How many of the first bytes of the file `bytes` say what the others are: an `.olean`'s header and its root, or a `.slean` file's head and its front, or as much of that as a module's has.
fn head_of(bytes: &[u8], olean: bool) -> usize {
    const FRONT: usize = 1600;
    let front = bytes.get(layout::FRONT_LENGTH_AT..layout::FRONT_LENGTH_AT + 4);
    let front = front.map_or(0, |b| {
        u32::from_le_bytes(b.try_into().expect("4 bytes")) as usize
    });
    match olean {
        true => 104,
        false => layout::HEAD + front.min(FRONT),
    }
}

/// Whether the changed `.slean` file `bytes` tells that it isn't what somebody wrote: its checksums weren't made right again.
fn tells(bytes: &[u8]) -> bool {
    let pack = slean_pack::raw::Pack::of_bytes(bytes.to_vec());
    !pack.is_ok_and(|pack| pack.is_what_it_says())
}

/// How long one command may take: more is a hang.
const LIMIT: Duration = Duration::from_secs(60);

const A: &str = "/-- A structure. -/\nstructure Point where\n  x : Nat\n  y : Nat := 3\n  deriving Repr\n\n@[simp] theorem Point.eta' (p : Point) : Point.mk p.x p.y = p := rfl\n\ninductive Tree (α : Type) where\n  | leaf : Tree α\n  | node : Tree α → α → Tree α → Tree α\n\ndef Tree.size {α : Type} : Tree α → Nat\n  | .leaf => 0\n  | .node l _ r => l.size + 1 + r.size\n\ninstance : Inhabited Point := ⟨⟨1, 2⟩⟩\n\nmacro \"my_rfl\" : tactic => `(tactic| rfl)\n\ndef big : Nat := 2 ^ 200 + 12345678901234567890123456789\n\ndef greeting : String := \"héllo ∀ x, wörld\"\n\ntheorem size_leaf {α : Type} : (Tree.leaf : Tree α).size = 0 := by my_rfl\n";
const B: &str = "/-- Another module, that imports nothing. -/\ndef other : Nat := 7\n\ntheorem other_x : other = 7 := rfl\n";
const USE: &str = "import A\n#eval (default : Point)\n#eval big\n#eval greeting\n#eval (Tree.node .leaf 3 .leaf).size\nexample (p : Point) : Point.mk p.x p.y = p := by simp\nexample : (Tree.leaf : Tree Nat).size = 0 := by my_rfl\n#print axioms size_leaf\n#check @Tree.rec\n";

/// What a group damages: the files of the module `a`, or `b`'s put in their place; and the files that import it.
struct Modules {
    a: &'static str,
    b: &'static str,
    uses: &'static [&'static str],
}

const PLAIN: Modules = Modules {
    a: A,
    b: B,
    uses: &[USE],
};

/// Modules of the module system, which have their data in three files and their code in two, imported in each way: every
/// one opens all that it loads something of, whatever it reads there (spec 017 FR65).
const PARTS: Modules = Modules {
    a: "module\n\n/-- A structure. -/\npublic structure Point where\n  x : Nat\n  y : Nat := 3\n\npublic def Point.sum (p : Point) : Nat := p.x + p.y\n\n@[expose] public def two : Nat := 2\n\ntheorem hidden (p : Point) : p.sum = p.x + p.y := rfl\n\npublic theorem two_eq : two = 2 := rfl\n\npublic meta def atCompile (n : Nat) : Nat := n + 3\n\ndef own : String := \"héllo\"\n",
    b: "module\n\n/-- Another module. -/\npublic def other : Nat := 7\n\ntheorem other_x : other = 7 := rfl\n",
    uses: &[
        "module\nimport A\n#check @Point.sum\nexample : two = 2 := rfl\n#print axioms two_eq\n",
        "module\nmeta import A\n#eval atCompile 4\n",
        "module\nimport all A\n#print own\nexample (p : Point) : p.sum = p.x + p.y := hidden p\n",
        "import A\n#eval Point.sum ⟨1, 2⟩\n#print axioms two_eq\n",
    ],
};

/// What a command did.
#[derive(Clone, Debug, PartialEq, Eq)]
enum End {
    /// Its exit code and output.
    Exit(i32, String),
    Signal(i32, String),
    Hang,
}

/// Whose sources read a module's file. A panic there is wrong whatever the file says.
const READERS: [&str; 6] = [
    "engines/slean-pack/",
    "engines/slean-pages/",
    "engines/slean-term/",
    "engines/slean-olean/",
    "engines/slean-olean-abi/",
    "ports/slean-lean/src/env/pack_read",
];

impl End {
    /// How it crashed, if it did: by a signal, with a panic's message in the place of an error, or never.
    fn crash(&self) -> Option<String> {
        let said = |t: &str| t.lines().rev().take(3).collect::<Vec<_>>().join(" / ");
        self.gave_up().or_else(|| match self {
            End::Hang => Some(format!("no end after {} s", LIMIT.as_secs())),
            End::Signal(s, t) => Some(format!("ended by signal {s}: {}", said(t))),
            End::Exit(c, t) if *c > 100 => Some(format!("exit {c}: {}", said(t))),
            End::Exit(..) => None,
        })
    }

    /// Whether what reads a module's file panicked ([`READERS`]).
    fn is_a_readers(&self) -> bool {
        let why = self.gave_up().unwrap_or_default().replace('\\', "/");
        let at = why.split_once("panicked at ").map_or("", |(_, at)| at);
        READERS.iter().any(|source| at.starts_with(source))
    }

    /// Its exit code; for a signal its number, below 0.
    fn code(&self) -> i32 {
        match self {
            End::Exit(c, _) => *c,
            End::Signal(s, _) => -s,
            End::Hang => -1000,
        }
    }

    /// The message of a command that gave up with one (an abort, a panic) instead of an error.
    fn gave_up(&self) -> Option<String> {
        let (End::Signal(6, t) | End::Exit(_, t)) = self else {
            return None;
        };
        let words = [
            "panicked at",
            "terminate called",
            "terminating due to uncaught exception",
            "cannot unwind to its handler",
        ];
        let mut lines = t.lines();
        let at = lines.find(|l| words.iter().any(|w| l.contains(w)))?;
        Some(format!("{at} {}", lines.next().unwrap_or_default()))
    }
}

fn run(program: &Path, args: &[&str], dir: &Path, env: &[(&str, &str)]) -> End {
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let log = std::env::temp_dir().join(format!("slean-damage-{}-{n}.log", std::process::id()));
    let failed = |e: std::io::Error| End::Exit(127, format!("{}: {e}", program.display()));
    let out = match std::fs::File::create(&log) {
        Ok(f) => f,
        Err(e) => return failed(e),
    };
    let err = match out.try_clone() {
        Ok(f) => f,
        Err(e) => return failed(e),
    };
    let bin = program.parent().unwrap_or(Path::new(""));
    let mut c = Command::new(program);
    c.args(args)
        .current_dir(dir)
        .env_clear()
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("LAKE_NO_CACHE", "true")
        // (many run at once)
        .env("LEAN_NUM_THREADS", "4")
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(err);
    let mut child = match util::own_process_group(&mut c).spawn() {
        Ok(c) => c,
        Err(e) => return failed(e),
    };
    let end = Instant::now() + LIMIT;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) if Instant::now() < end => std::thread::sleep(Duration::from_millis(5)),
            _ => {
                util::kill_process_group(&mut child);
                let _ = child.wait();
                break None;
            }
        }
    };
    let text = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).into_owned();
    let _ = std::fs::remove_file(&log);
    let Some(status) = status else {
        return End::Hang;
    };
    #[cfg(unix)]
    if let Some(s) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return End::Signal(s, text);
    }
    End::Exit(status.code().unwrap_or(-1), text)
}

/// One way to spoil a file.
#[derive(Clone, Debug)]
enum Harm {
    /// The byte at a place, with these bits changed.
    Byte(usize, u8),
    /// Its first bytes alone.
    Cut(usize),
    /// Zeros from a place on, this many.
    Zeros(usize, usize),
    /// Bytes added at its end.
    More(usize),
    /// The byte at a place made this one.
    Set(usize, u8),
    /// The byte at a place one more or one less.
    Add(usize, i8),
    /// The eight bytes from a place on (a multiple of 8), taken as a little-endian word: a pointer to the next word, or
    /// all ones.
    Word(usize, Word),
}

/// What a [`Harm::Word`] makes of a word.
#[derive(Clone, Copy, Debug)]
enum Word {
    /// Eight more: a pointer to the next word.
    Next,
    Ones,
}

impl Harm {
    fn to(&self, bytes: &[u8]) -> Vec<u8> {
        let mut b = bytes.to_vec();
        match *self {
            Harm::Byte(at, bits) => b[at] ^= bits,
            Harm::Cut(n) => b.truncate(n),
            Harm::Zeros(at, n) => {
                let end = (at + n).min(b.len());
                b[at..end].fill(0);
            }
            Harm::More(n) => b.extend(std::iter::repeat_n(0xa5, n)),
            Harm::Set(at, v) => b[at] = v,
            Harm::Add(at, d) => b[at] = b[at].wrapping_add_signed(d),
            Harm::Word(at, w) => {
                if let Some(word) = b.get_mut(at..at + 8) {
                    let mut v = [0u8; 8];
                    v.copy_from_slice(word);
                    let new = match w {
                        Word::Next => u64::from_le_bytes(v).wrapping_add(8),
                        Word::Ones => u64::MAX,
                    };
                    word.copy_from_slice(&new.to_le_bytes());
                }
            }
        }
        b
    }
}

/// The group `single`'s changes to a file of `len` bytes: `n` of them, one place each, the places of every other one spread
/// evenly over the file and of the others where the numbers say. One that leaves the file as it was is none: the caller
/// drops it.
fn single_changes(len: usize, n: usize, numbers: &mut Random) -> Vec<Harm> {
    let half = (n / 2).max(1);
    (0..n)
        .filter(|_| len > 0)
        .map(|k| {
            let at = if k % 2 == 0 {
                (k / 2) * len / half
            } else {
                numbers.below(len)
            };
            let at = at.min(len - 1);
            let word = (at / 8 * 8).min(len.saturating_sub(8));
            match k % 7 {
                0 => Harm::Byte(at, 1 << numbers.below(8u8)),
                1 => Harm::Set(at, 0),
                2 => Harm::Set(at, 0xff),
                3 => Harm::Add(at, 1),
                4 => Harm::Add(at, -1),
                5 => Harm::Word(word, Word::Next),
                _ => Harm::Word(word, Word::Ones),
            }
        })
        .collect()
}

/// The harms done to a file of `len` bytes whose first `head` say what the others are.
fn harms(len: usize, head: usize, some: usize, numbers: &mut Random) -> Vec<Harm> {
    let head = head.min(len);
    let mut out = Vec::new();
    for at in 0..head {
        out.push(Harm::Byte(at, 0xff));
        out.push(Harm::Byte(at, 1 << numbers.below(8)));
    }
    for _ in 0..some {
        if len > head {
            let at = head + numbers.below(len - head);
            out.push(Harm::Byte(at, *numbers.pick(&[1, 0x80, 0xff, 4])));
        }
    }
    for n in [
        0, 1, 7, 8, 13, 16, 48, 79, 80, 87, 88, 96, 103, 104, 127, 128, 129, 191, 192,
    ] {
        out.push(Harm::Cut(n.min(len)));
    }
    for k in 1..40 {
        out.push(Harm::Cut(len * k / 40));
    }
    out.push(Harm::Cut(len.saturating_sub(1)));
    let blocks = len.div_ceil(4096);
    for k in 0..blocks.min(24) {
        out.push(Harm::Zeros(k * blocks / blocks.min(24) * 4096, 4096));
    }
    out.push(Harm::More(1));
    out.push(Harm::More(4096));
    out
}

/// A command that a file was given to.
struct Ran {
    /// What was done to the file.
    what: String,
    /// Whether the file tells that itself: its checksums weren't made right again, and it has some.
    is_told: bool,
    end: End,
    /// How stock Lean ends with the same file, where it reads such files.
    stock: Option<End>,
}

#[derive(Default)]
struct Report {
    wrong: Vec<String>,
    /// How many runs crashed that may, and how many of them stock Lean ends so, too.
    crashed: [usize; 2],
}

impl Report {
    /// How the commands of `group` ended; `right` is what they say with the undamaged file.
    fn group(&mut self, group: &str, right: &str, all: Vec<Ran>) {
        let (n, mut refused, mut same, mut crashed) = (all.len(), 0, 0, [0; 2]);
        let mut others: Vec<String> = Vec::new();
        let mut kinds: std::collections::BTreeMap<String, usize> = Default::default();
        for Ran {
            what,
            is_told,
            end,
            stock,
        } in all
        {
            if let Some(why) = end.crash() {
                if is_told || end == End::Hang || end.is_a_readers() {
                    self.wrong.push(format!("{group}: {what}: {why}"));
                    continue;
                }
                let as_stock = stock.is_some_and(|stock| stock.code() == end.code());
                crashed = [crashed[0] + 1, crashed[1] + usize::from(as_stock)];
                let kind: Vec<&str> = why
                    .split(|c: char| c.is_ascii_digit())
                    .filter(|s| !s.is_empty())
                    .collect();
                *kinds
                    .entry(kind.join("N").chars().take(220).collect())
                    .or_default() += 1;
                continue;
            }
            let End::Exit(0, ours) = end else {
                refused += 1;
                continue;
            };
            if ours == right {
                same += 1;
                continue;
            }
            let mut lines = ours.lines().chain([""]).zip(right.lines().chain([""]));
            let (says, was) = lines.find(|(a, b)| a != b).unwrap_or_default();
            let theirs = match &stock {
                None => String::new(),
                Some(End::Exit(0, theirs)) if *theirs == ours => ", as stock Lean".to_string(),
                Some(stock) => format!("; stock Lean ends with {}", stock.code()),
            };
            let why = format!("{what}: {says} for {was}{theirs}");
            match is_told {
                true => self.wrong.push(format!("{group}: another answer: {why}")),
                false => others.push(why),
            }
        }
        println!(
            "{group}: {n} runs: {refused} refused with an error, {same} as undamaged, {} with another answer, {} crashed, {} of them as stock Lean",
            others.len(),
            crashed[0],
            crashed[1]
        );
        for what in &others {
            println!("  another answer: {what}");
        }
        for (why, n) in &kinds {
            println!("  {n} × {why}");
        }
        for (all, its) in self.crashed.iter_mut().zip(crashed) {
            *all += its;
        }
    }
}

/// The byte of `file` at `at` made what `new` says of it: what it was. An error leaves it as it is.
fn change(file: &Path, at: u64, new: impl FnOnce(u8) -> u8) -> std::io::Result<u8> {
    use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
    let mut file = std::fs::File::options().read(true).write(true).open(file)?;
    let mut byte = [0u8];
    file.seek(SeekFrom::Start(at))?;
    file.read_exact(&mut byte)?;
    file.seek(SeekFrom::Start(at))?;
    file.write_all(&[new(byte[0])])?;
    Ok(byte[0])
}

fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

struct Check {
    toolchain: PathBuf,
    stock: PathBuf,
    out: PathBuf,
    seed: u64,
    jobs: usize,
}

const NO_PACK: [(&str, &str); 1] = [("SLEAN_PACK", "0")];

impl Check {
    fn lean(&self) -> PathBuf {
        self.toolchain.join("bin/lean")
    }

    /// The modules `A` and `B` compiled into `dir`, as `.slean` files or as `.olean` files: `A`'s files.
    fn compiled(&self, dir: &Path, olean: bool, of: &Modules) -> Result<Vec<PathBuf>, String> {
        let _ = std::fs::remove_dir_all(dir);
        for (m, text) in [("A", of.a), ("B", of.b)] {
            write(&dir.join(format!("{m}.lean")), text.as_bytes())?;
            let to = format!("{m}.{}", if olean { "olean" } else { "slean" });
            let file = format!("{m}.lean");
            let path = dir.display().to_string();
            let mut env = vec![("LEAN_PATH", path.as_str())];
            env.extend(NO_PACK.iter().filter(|_| olean).copied());
            let r = run(&self.lean(), &["-o", &to, &file], dir, &env);
            if !matches!(r, End::Exit(0, _)) {
                return Err(format!("lean -o {to}: {r:?}"));
            }
        }
        let suffixes = [
            ".slean",
            ".olean",
            ".olean.server",
            ".olean.private",
            ".ir.sig",
            ".ir",
        ];
        let files = suffixes.iter().map(|s| dir.join(format!("A{s}")));
        Ok(files.filter(|p| p.is_file()).collect())
    }

    /// The files of the module `A` of `of` damaged in every way, and `B`'s put in their place, before each of the files that
    /// import `A`.
    ///
    /// `single`: each file changed in one place at a time, so many times ([`single_changes`]), half of the changes of a
    /// `.slean` in one whose pieces aren't packed ([`Apart::file`]) and sealed again ([`sealed_again`]).
    fn module(
        &self,
        group: &str,
        olean: bool,
        of: &Modules,
        single: Option<usize>,
        report: &mut Report,
    ) -> Result<(), String> {
        let base = self.out.join(group);
        let files = self.compiled(&base, olean, of)?;
        let path = base.display().to_string();
        let stock = self.stock.join("bin/lean");
        let read_by = |lean: &Path, file: &str, path: &str| {
            let env = [("LEAN_PATH", path)];
            run(lean, &[file], &base, &env)
        };
        let mut uses = Vec::new();
        for (i, text) in of.uses.iter().enumerate() {
            let file = format!("Use{i}.lean");
            write(&base.join(&file), text.as_bytes())?;
            match read_by(&self.lean(), &file, &path) {
                End::Exit(0, right) => uses.push((file, right)),
                r => return Err(format!("{group}: the undamaged module is refused: {r:?}")),
            }
        }
        let mut numbers = Random::new(self.seed);
        // (the file, what's done to it, what it is then, and whether it tells)
        let mut jobs: Vec<(PathBuf, String, Vec<u8>, bool)> = Vec::new();
        for f in &files {
            let bytes = std::fs::read(f).map_err(|e| e.to_string())?;
            let head = head_of(&bytes, olean);
            let name = f
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            let some = 500 / of.uses.len();
            let changes = match single {
                Some(n) => single_changes(bytes.len(), n, &mut numbers),
                None => harms(bytes.len(), head, some, &mut numbers),
            };
            // (what's changed is a row then, and not a byte of a packed piece, which nobody unpacks)
            let open = Apart::of(&bytes).filter(|_| single.is_some());
            let open = open.map(|apart| apart.file());
            let of_open = match (single, &open) {
                (Some(n), Some(open)) => single_changes(open.len(), n, &mut numbers),
                _ => Vec::new(),
            };
            for (k, h) in changes.into_iter().enumerate() {
                let (mut changed, mut what) = (h.to(&bytes), format!("{name} {h:?}"));
                // (the place goes by whether `k` is even, and the kind of change by `k % 7`: both kinds of place and every
                // kind of change are sealed again as often as not)
                if let (Some(open), Some(h)) =
                    (open.as_ref().filter(|_| k % 4 >= 2), of_open.get(k))
                {
                    changed = sealed_again(h.to(open));
                    what = format!("{name}, nothing packed, {h:?}, sealed again");
                }
                if changed != bytes {
                    let is_told = !olean && tells(&changed);
                    jobs.push((f.clone(), what, changed, is_told));
                }
            }
            let other = f.with_file_name(name.replacen('A', "B", 1));
            if let (None, Ok(b)) = (single, std::fs::read(&other)) {
                jobs.push((f.clone(), format!("{name} is another module's"), b, !olean));
            }
        }
        let indexed: Vec<_> = jobs.iter().enumerate().collect();
        let ends = util::par_map(&indexed, self.jobs, |(i, (file, what, bytes, is_told))| {
            let dir = base.join(format!("run-{i}"));
            let made = std::fs::create_dir_all(&dir).map_err(|e| e.to_string());
            let made = made.and_then(|()| {
                for f in &files {
                    let to = dir.join(f.file_name().unwrap_or_default());
                    if f == file {
                        write(&to, bytes)?;
                    } else {
                        std::fs::copy(f, &to).map_err(|e| e.to_string())?;
                    }
                }
                Ok(())
            });
            let path = dir.display().to_string();
            let ends: Vec<_> = uses
                .iter()
                .map(|(use_it, _)| {
                    let end = match &made {
                        Ok(()) => read_by(&self.lean(), use_it, &path),
                        Err(e) => End::Exit(126, e.clone()),
                    };
                    Ran {
                        what: what.clone(),
                        is_told: *is_told,
                        end,
                        stock: olean.then(|| read_by(&stock, use_it, &path)),
                    }
                })
                .collect();
            let _ = std::fs::remove_dir_all(&dir);
            ends
        });
        let mut ends = ends;
        for (i, (_, right)) in uses.iter().enumerate().rev() {
            let of_it = ends.iter_mut().filter_map(Vec::pop).collect();
            let how = of.uses[i].lines().find(|l| l.contains("import"));
            let what = match uses.len() {
                1 => group.to_string(),
                _ => format!("{group}, {}", how.unwrap_or_default()),
            };
            report.group(&what, right, of_it);
        }
        Ok(())
    }

    /// A copy of the toolchain at `to`: its own files, its big ones sharing their blocks where they can.
    fn toolchain_at(&self, to: &Path) -> Result<(), String> {
        let _ = std::fs::remove_dir_all(to);
        crate::corpus::prepare::cow_copy(&self.toolchain, to)
    }

    /// The core's pack, damaged in a copy of the toolchain.
    fn core(&self, report: &mut Report) -> Result<(), String> {
        let mut numbers = Random::new(self.seed ^ 7);
        let base = self.out.join("core");
        std::fs::create_dir_all(&base).map_err(|e| e.to_string())?;
        write(
            &base.join("Use.lean"),
            b"import Lean\n#eval 1 + 1\n#check Nat.add_comm\n",
        )?;
        write(
            &base.join("Plain.lean"),
            b"#eval (1 + 1 : Nat)\nexample : 2 + 2 = 4 := rfl\n",
        )?;
        let copies: Vec<PathBuf> = (0..self.jobs.min(12))
            .map(|i| base.join(format!("tc-{i}")))
            .collect();
        for c in &copies {
            self.toolchain_at(c)?;
            let core = c.join("lib/lean/core.slean");
            let mut p = std::fs::metadata(&core)
                .map_err(|e| e.to_string())?
                .permissions();
            #[cfg(unix)]
            std::os::unix::fs::PermissionsExt::set_mode(&mut p, 0o644);
            #[cfg(not(unix))]
            p.set_readonly(false);
            std::fs::set_permissions(&core, p).map_err(|e| e.to_string())?;
        }
        let first = copies.first().ok_or("no copy")?;
        let len = std::fs::metadata(first.join("lib/lean/core.slean"))
            .map_err(|e| e.to_string())?
            .len();
        let right = match run(&first.join("bin/lean"), &["Plain.lean"], &base, &[]) {
            End::Exit(0, t) => t,
            r => return Err(format!("core: the undamaged toolchain fails: {r:?}")),
        };
        let core = std::fs::File::open(first.join("lib/lean/core.slean"));
        let mut head = [0; layout::HEAD];
        let read = core.and_then(|mut core| std::io::Read::read_exact(&mut core, &mut head));
        read.map_err(|e| e.to_string())?;
        let mut places: Vec<(u64, u8)> = (0..head_of(&head, false) as u64)
            .step_by(3)
            .map(|at| (at, 0xff))
            .collect();
        for _ in 0..500 {
            places.push((numbers.below(len), *numbers.pick(&[1, 0x80, 0xff, 4])));
        }
        let turn = std::sync::Mutex::new(copies.clone());
        let ends = util::par_map(&places, copies.len(), |&(at, bits)| {
            let tc = turn
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .pop()
                .expect("a copy for each job");
            let core = tc.join("lib/lean/core.slean");
            let made = change(&core, at, |b| b ^ bits);
            let ends = ["Plain.lean", "Use.lean"].map(|f| Ran {
                what: format!("core.slean at {at} by {bits:#x}, {f}"),
                is_told: true,
                end: run(&tc.join("bin/lean"), &[f], &base, &[]),
                stock: None,
            });
            // (the copy is the next one's too: nothing is put back where nothing was changed)
            let back = made.and_then(|was| change(&core, at, |_| was));
            turn.lock().unwrap_or_else(|e| e.into_inner()).push(tc);
            match back {
                Ok(_) => ends.into(),
                Err(e) => vec![Ran {
                    what: format!("core.slean at {at}"),
                    is_told: true,
                    end: End::Exit(126, e.to_string()),
                    stock: None,
                }],
            }
        });
        // (`import Lean`'s answer has other lines: told apart by its file)
        let (plain, whole): (Vec<_>, Vec<_>) = ends
            .into_iter()
            .flatten()
            .partition(|ran| ran.what.ends_with("Plain.lean"));
        report.group("core", &right, plain);
        let right = match run(&first.join("bin/lean"), &["Use.lean"], &base, &[]) {
            End::Exit(0, t) => t,
            r => return Err(format!("core: import Lean fails: {r:?}")),
        };
        report.group("core, import Lean", &right, whole);
        for c in &copies {
            let _ = std::fs::remove_dir_all(c);
        }
        Ok(())
    }

    /// Lake's own files, damaged the same way in a build of slean's and in one of stock Lake's: the same
    /// exit code, and the program right after it.
    fn lake(&self, report: &mut Report) -> Result<(), String> {
        let base = self.out.join("lake");
        let _ = std::fs::remove_dir_all(&base);
        let sides = [
            ("stock", self.stock.join("bin/lake"), &[][..]),
            ("slean", self.toolchain.join("bin/lake"), &[][..]),
            ("slean-olean", self.toolchain.join("bin/lake"), &NO_PACK[..]),
        ];
        for (side, lake, env) in &sides {
            let ws = base.join(side);
            write(&ws.join("lakefile.toml"), b"name = \"w\"\ndefaultTargets = [\"A\", \"B\", \"main\"]\n\n[[lean_lib]]\nname = \"A\"\n\n[[lean_lib]]\nname = \"B\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n")?;
            write(&ws.join("A.lean"), A.as_bytes())?;
            write(&ws.join("B.lean"), B.as_bytes())?;
            write(
                &ws.join("Main.lean"),
                b"import A\nimport B\ndef main : IO Unit := do\n  IO.println s!\"{repr ({ x := other } : Point)} {big}\"\n",
            )?;
            let r = run(lake, &["build"], &ws, env);
            if !matches!(r, End::Exit(0, _)) {
                return Err(format!("lake: {side}'s build: {r:?}"));
            }
        }
        // (a file only one side has is that side's alone)
        let mut files: Vec<PathBuf> = Vec::new();
        for (side, ..) in &sides {
            let ws = base.join(side);
            let mut all = Vec::new();
            util::walk(&ws, &mut all);
            for f in all {
                let rel = f
                    .strip_prefix(&ws)
                    .map(Path::to_path_buf)
                    .map_err(|e| e.to_string())?;
                let s = rel.to_string_lossy();
                if (s.starts_with(".lake") || s == "lake-manifest.json")
                    && !s.contains("run-")
                    && !files.contains(&rel)
                {
                    files.push(rel);
                }
            }
        }
        files.sort();
        let harm = |k: usize, b: &[u8]| -> (&'static str, Option<Vec<u8>>) {
            match k {
                0 => ("empty", Some(Vec::new())),
                1 => ("cut in half", Some(b[..b.len() / 2].to_vec())),
                2 => ("zeros", Some(vec![0; b.len()])),
                3 => ("a byte changed", Some(Harm::Byte(b.len() / 3, 1).to(b))),
                4 => ("text", Some(b"{\"not\": [what, it was\n".to_vec())),
                _ => ("gone", None),
            }
        };
        let jobs: Vec<(PathBuf, usize)> = files
            .iter()
            .flat_map(|f| (0..6).map(move |k| (f.clone(), k)))
            .collect();
        let indexed: Vec<(usize, &(PathBuf, usize))> = jobs.iter().enumerate().collect();
        let all = util::par_map(&indexed, self.jobs.div_ceil(4), |(i, (file, k))| {
            let mut out: Vec<(String, String, End, End)> = Vec::new();
            for (side, lake, env) in &sides {
                let from = base.join(side);
                let Ok(bytes) = std::fs::read(from.join(file)) else {
                    continue;
                };
                if bytes.is_empty() {
                    continue;
                }
                let ws = base.join(format!("run-{i}-{side}"));
                let _ = std::fs::remove_dir_all(&ws);
                let (how, harmed) = harm(*k, &bytes);
                let made = util::copy_tree(&from, &ws).and_then(|()| match harmed {
                    Some(b) => write(&ws.join(file), &b),
                    None => std::fs::remove_file(ws.join(file)).map_err(|e| e.to_string()),
                });
                let what = format!("{} {how}", file.display());
                let (build, program) = match made {
                    Ok(()) => (
                        run(lake, &["build"], &ws, env),
                        run(lake, &["exe", "main"], &ws, env),
                    ),
                    Err(e) => (End::Exit(126, e.clone()), End::Exit(126, e)),
                };
                let _ = std::fs::remove_dir_all(&ws);
                out.push((side.to_string(), what, build, program));
            }
            out
        });
        let good = |e: &End| matches!(e, End::Exit(0, t) if t.contains("x := 7"));
        let mut n = 0;
        for sides in &all {
            let stock = sides.iter().find(|s| s.0 == "stock");
            for (side, what, build, program) in sides.iter().filter(|s| s.0 != "stock") {
                n += 1;
                // (what stock Lake's ends with is right: it runs a program cut in half too, and which bytes
                // of a program matter is each linker's affair)
                let program_changed =
                    what.contains("/bin/main") && what.ends_with("a byte changed");
                let (right, theirs) = match stock {
                    // (a right program is right where stock Lake leaves a broken one, too)
                    Some((_, _, b, p)) => (
                        b.code() == build.code() && (program_changed || good(program) || !good(p)),
                        format!("stock's {}, {}", b.code(), good(p)),
                    ),
                    None => (
                        build.crash().is_none() && good(program),
                        "stock Lake has no such file".to_string(),
                    ),
                };
                let why = (!right).then(|| {
                    let errors: Vec<&str> = match build {
                        End::Exit(_, t) => t.lines().filter(|l| l.contains("rror")).collect(),
                        _ => Vec::new(),
                    };
                    let (c, g) = (build.code(), good(program));
                    let errors = errors[..errors.len().min(2)].join(" / ");
                    format!("build {c}, right program {g}; {theirs}: {errors}")
                });
                if let Some(why) = why {
                    report.wrong.push(format!("lake: {side}: {what}: {why}"));
                }
            }
        }
        println!("lake: {} files, {n} builds", files.len());
        Ok(())
    }

    /// A snapshot of `lean --incr-save`, damaged: the run ends with an error, unless the harm is none.
    fn snapshot(&self, report: &mut Report) -> Result<(), String> {
        let base = self.out.join("snapshot");
        let _ = std::fs::remove_dir_all(&base);
        write(&base.join("S.lean"), A.as_bytes())?;
        write(&base.join("home/keep"), b"")?;
        let home = base.join("home").display().to_string();
        let env = [("HOME", home.as_str())];
        let r = run(&self.lean(), &["--incr-save=S.incr", "S.lean"], &base, &env);
        let End::Exit(0, right) = r else {
            return Err(format!("snapshot: --incr-save: {r:?}"));
        };
        let mut files = Vec::new();
        for e in std::fs::read_dir(&base)
            .map_err(|e| e.to_string())?
            .flatten()
        {
            if e.file_name().to_string_lossy().starts_with("S.incr") {
                files.push(e.path());
            }
        }
        files.sort();
        let mut numbers = Random::new(self.seed ^ 11);
        let mut jobs = Vec::new();
        for f in &files {
            let bytes = std::fs::read(f).map_err(|e| e.to_string())?;
            for h in harms(bytes.len(), 120, 60, &mut numbers) {
                jobs.push((f.clone(), h));
            }
        }
        let indexed: Vec<(usize, &(PathBuf, Harm))> = jobs.iter().enumerate().collect();
        let ends = util::par_map(&indexed, self.jobs, |(i, (file, h))| {
            let dir = base.join(format!("run-{i}"));
            let mut made = write(&dir.join("S.lean"), A.as_bytes());
            for f in &files {
                let to = dir.join(f.file_name().unwrap_or_default());
                made = made.and_then(|()| {
                    let bytes = std::fs::read(f).map_err(|e| e.to_string())?;
                    write(&to, &if f == file { h.to(&bytes) } else { bytes })
                });
            }
            let end = match made {
                Ok(()) => run(&self.lean(), &["--incr-load=S.incr", "S.lean"], &dir, &env),
                Err(e) => End::Exit(126, e),
            };
            let _ = std::fs::remove_dir_all(&dir);
            let name = file.file_name().unwrap_or_default().to_string_lossy();
            Ran {
                what: format!("{name} {h:?}"),
                is_told: true,
                end,
                stock: None,
            }
        });
        // (spec 043 FR8: a damaged region is an error, always: its seal tells every change. The list of modules is one where
        // it can't be read, or names a file that isn't there)
        for Ran { what, end, .. } in &ends {
            let words = ["failed to ", "Tried to read file 'S.incr.deps'"];
            let is_wrong = match end {
                End::Exit(0, said) => *said == right && !what.starts_with("S.incr.deps "),
                End::Exit(1..=100, said) => !words.iter().any(|w| said.starts_with(w)),
                // (a crash, or another answer: [`Report::group`])
                _ => false,
            };
            if is_wrong {
                report.wrong.push(format!("snapshot: {what}: {end:?}"));
            }
        }
        report.group("snapshot", &right, ends);
        Ok(())
    }

    /// A toolchain that can't be written, with and without a home and a place for temporary files.
    fn read_only(&self, report: &mut Report) -> Result<(), String> {
        let base = self.out.join("read-only");
        let _ = Command::new("chmod")
            .args(["-R", "u+w"])
            .arg(&base)
            .status();
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).map_err(|e| e.to_string())?;
        let tc = base.join("tc");
        self.toolchain_at(&tc)?;
        write(
            &base.join("Use.lean"),
            b"import Lean\n#eval 1 + 1\n#check Nat.add_comm\n",
        )?;
        write(&base.join("home/keep"), b"")?;
        write(&base.join("closed/keep"), b"")?;
        let mode = |m: &str, p: &Path| Command::new("chmod").args(["-R", m]).arg(p).status();
        let _ = mode("a-w", &tc);
        let _ = mode("a-w", &base.join("closed"));
        let right = match run(&self.lean(), &["Use.lean"], &base, &[]) {
            End::Exit(0, t) => t,
            r => return Err(format!("read-only: the toolchain itself fails: {r:?}")),
        };
        // (what the language server finds of Lean's own library, whose modules aren't open)
        let symbols = |lean: &Path, env: &[(&str, &str)]| {
            crate::ide_smoke::symbols(lean, "Nat.add_comm", &base, env, LIMIT)
        };
        let known = symbols(&self.stock.join("bin/lean"), &[])?;
        if known.is_empty() {
            return Err("read-only: stock Lean's server finds no Nat.add_comm".to_string());
        }
        let home = base.join("home").display().to_string();
        let closed = base.join("closed").display().to_string();
        let none = "/nonexistent/home".to_string();
        let mut ends = Vec::new();
        for (what, env) in [
            ("a home", vec![("HOME", home.as_str())]),
            (
                "a home that can't be written",
                vec![("HOME", closed.as_str())],
            ),
            ("no home", vec![("HOME", none.as_str())]),
            ("no variable HOME", vec![]),
            (
                "no place at all",
                vec![("HOME", none.as_str()), ("TMPDIR", closed.as_str())],
            ),
        ] {
            for turn in 1..=2 {
                let lean = tc.join("bin/lean");
                ends.push(Ran {
                    what: format!("lean, {what}, run {turn}"),
                    is_told: true,
                    end: run(&lean, &["Use.lean"], &base, &env),
                    stock: None,
                });
            }
            let found = symbols(&tc.join("bin/lean"), &env);
            if found.as_ref() != Ok(&known) {
                report.wrong.push(format!(
                    "read-only: workspace/symbol, {what}: {found:?}, not {known:?}"
                ));
            }
            let ws = base.join("ws");
            let _ = std::fs::remove_dir_all(&ws);
            write(&ws.join("lakefile.toml"), b"name = \"w\"\ndefaultTargets = [\"main\"]\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n")?;
            write(
                &ws.join("Main.lean"),
                b"def main : IO Unit := IO.println \"it runs\"\n",
            )?;
            let lake = tc.join("bin/lake");
            let r = run(&lake, &["exe", "main"], &ws, &env);
            let ok = matches!(&r, End::Exit(0, t) if t.contains("it runs"));
            if !ok {
                report
                    .wrong
                    .push(format!("read-only: lake exe, {what}: {r:?}"));
            }
        }
        // (and where it can be written)
        let _ = mode("u+w", &tc);
        let found = symbols(&tc.join("bin/lean"), &[("HOME", none.as_str())]);
        if found.as_ref() != Ok(&known) {
            report.wrong.push(format!(
                "read-only: workspace/symbol, writable again: {found:?}, not {known:?}"
            ));
        }
        for Ran { what, end, .. } in &ends {
            if matches!(end, End::Exit(1..=100, _)) {
                report.wrong.push(format!("read-only: {what}: {end:?}"));
            }
        }
        report.group("read-only", &right, ends);
        let _ = mode("u+w", &base);
        let _ = std::fs::remove_dir_all(&base);
        Ok(())
    }
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let names = ["toolchain", "stock", "out", "seed", "jobs", "only"];
    let args = Args::parse(args, &names)?;
    args.check(&names)?;
    let dir = |name: &str| -> Result<PathBuf, String> {
        let d = PathBuf::from(args.value(name).ok_or(USAGE)?);
        d.canonicalize()
            .map_err(|e| format!("{}: {e}", d.display()))
    };
    let out = args.value("out").map_or_else(
        || std::env::temp_dir().join(format!("slean-damage-{}", std::process::id())),
        PathBuf::from,
    );
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let number = |name: &str, otherwise: usize| -> Result<usize, String> {
        args.value(name)
            .map_or(Ok(otherwise), |v| v.parse().map_err(|_| USAGE.to_string()))
    };
    let check = Check {
        toolchain: dir("toolchain")?,
        stock: dir("stock")?,
        out: out.canonicalize().map_err(|e| e.to_string())?,
        seed: number("seed", 1)? as u64,
        jobs: number("jobs", 32)?,
    };
    let mut report = Report::default();
    type Group = fn(&Check, &mut Report) -> Result<(), String>;
    let groups: [(&str, Group); 8] = [
        ("slean", |c, r| c.module("slean", false, &PLAIN, None, r)),
        ("olean", |c, r| c.module("olean", true, &PLAIN, None, r)),
        ("parts", |c, r| c.module("parts", true, &PARTS, None, r)),
        ("single", |c, r| {
            let (n, parts) = (Some(SINGLE_CHANGES), Some(SINGLE_PART_CHANGES));
            c.module("single .slean", false, &PLAIN, n, r)?;
            c.module("single .olean", true, &PLAIN, n, r)?;
            c.module(
                "single, the module system's .slean",
                false,
                &PARTS,
                parts,
                r,
            )?;
            c.module("single, the module system's parts", true, &PARTS, parts, r)
        }),
        ("core", Check::core),
        ("lake", Check::lake),
        ("snapshot", Check::snapshot),
        ("read-only", Check::read_only),
    ];
    let names = groups.map(|(name, _)| name);
    if let Some(other) = args
        .value("only")
        .and_then(|o| o.split(',').find(|g| !names.contains(g)))
    {
        return Err(format!("--only {other}: there are {}", names.join(", ")));
    }
    for (name, group) in groups {
        if args
            .value("only")
            .is_some_and(|o| !o.split(',').any(|g| g == name))
        {
            continue;
        }
        if let Err(e) = group(&check, &mut report) {
            report.wrong.push(format!("{name}: the check itself: {e}"));
        }
    }
    let [crashed, as_stock] = report.crashed;
    println!(
        "\n{crashed} runs crashed with a file whose checksums somebody had made right again, or an .olean file, {as_stock} of them as stock Lean (SECURITY.md says that such a file can)"
    );
    println!("damage-check: {} wrong", report.wrong.len());
    for w in &report.wrong {
        let short: String = w.chars().take(600).collect();
        println!("- {}", short.replace('\n', " | "));
    }
    match report.wrong.len() {
        0 => Ok(()),
        n => Err(format!("damage-check: {n} wrong")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How many runs are wrong, and how many crashed that may, if one ends so: with a file that tells what was done to it, and with one that doesn't.
    fn counts(end: End, stock: Option<End>) -> [(usize, [usize; 2]); 2] {
        [true, false].map(|is_told| {
            let mut r = Report::default();
            let ran = Ran {
                what: "a file".into(),
                is_told,
                end: end.clone(),
                stock: stock.clone(),
            };
            r.group("test", "right", vec![ran]);
            (r.wrong.len(), r.crashed)
        })
    }

    /// spec 040 FR107: with a file whose checksums tell that it was changed, an error and the right answer are all that's right. One whose checksums were made right again, or an `.olean` file,
    /// can crash `lean` or be read as if it were right (SECURITY.md): that's counted. A hang is wrong with any file, and so is a panic in what reads a file.
    #[test]
    fn what_a_changed_file_may_do() {
        let exit = |code, text: &str| End::Exit(code, text.to_string());
        let crash = || End::Signal(11, String::new());
        let panics = |at: &str| {
            let said =
                format!("slean: Rust panic in thread '<unnamed>': panicked at {at}:1:1:\nwhy");
            End::Signal(6, said)
        };
        let (right, wrong) = ((0, [0, 0]), (1, [0, 0]));
        for end in [exit(1, "error: no such file"), exit(0, "right")] {
            assert_eq!(counts(end.clone(), None), [right; 2]);
            assert_eq!(counts(end, Some(crash())), [right; 2]);
        }
        assert_eq!(counts(exit(0, "other"), None), [wrong, right]);
        for end in [
            crash(),
            panics("engines/lean-obj/src/obj.rs"),
            exit(139, ""),
        ] {
            assert_eq!(counts(end.clone(), None), [wrong, (0, [1, 0])]);
            assert_eq!(counts(end.clone(), Some(end)), [wrong, (0, [1, 1])]);
        }
        assert_eq!(counts(End::Hang, Some(End::Hang)), [wrong; 2]);
        for reader in READERS {
            assert_eq!(
                counts(panics(&format!("{reader}src/a.rs")), None),
                [wrong; 2]
            );
        }
        assert_eq!(
            counts(panics("engines\\slean-pack\\src\\raw.rs"), None),
            [wrong; 2]
        );
    }

    /// The sources that [`READERS`] names are there: a panic says where it was by such a name.
    #[test]
    fn the_readers_sources_are_there() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        for reader in READERS {
            let its = root.join(reader);
            assert!(
                its.is_dir() || its.with_extension("rs").is_file(),
                "{reader}"
            );
        }
    }

    /// spec 040 FR107, the group `single`: each change is of one place (one byte, or one aligned word of eight), the places
    /// spread over the whole file, and the same changes for a seed.
    #[test]
    fn each_single_change_is_of_one_place() {
        let file: Vec<u8> = (0..9000u32).map(|i| (i % 251) as u8 + 1).collect();
        let made = |seed| single_changes(file.len(), 1000, &mut Random::new(seed));
        let all = made(1);
        assert_eq!(all.len(), 1000);
        let mut last_half = false;
        for h in &all {
            let changed = h.to(&file);
            assert_eq!(changed.len(), file.len(), "{h:?}");
            let at: Vec<usize> = (0..file.len()).filter(|&i| changed[i] != file[i]).collect();
            assert!(!at.is_empty(), "{h:?}");
            assert!(
                at[at.len() - 1] - at[0] < 8
                    && (at[0] / 8 == at[at.len() - 1] / 8 || at.len() == 1),
                "{h:?}"
            );
            last_half |= at[0] >= file.len() * 3 / 4;
        }
        assert!(last_half, "no change in the file's last quarter");
        let text = |seed| format!("{:?}", made(seed));
        assert_eq!(text(1), text(1));
        assert_ne!(text(1), text(2));
    }

    /// spec 040 FR107, the group `single`: half of its changes of a `.slean` file change a row of it, and no check of the file's bytes is in the way. (Until Dec 29, 2026 `sealed_again` knew the raw form
    /// alone: each of them was refused at the door, whatever it changed.)
    #[test]
    fn a_changed_file_sealed_again_is_read() {
        let name = [slean_base::names::Part::Str("M")].into_iter().collect();
        let c = slean_pack::c_text::section(&(0..=255).cycle().take(9000).collect::<Vec<u8>>());
        let file = slean_pack::adapter::empty_module(&name, vec![c]);
        let open = Apart::of(&file).expect("a file").file();
        assert!(open.len() > file.len(), "its text isn't packed");
        let read =
            |b: Vec<u8>| slean_pack::raw::Pack::of_bytes(b).is_ok_and(|p| p.is_what_it_says());
        assert!(read(open.clone()));
        let head = head_of(&open, false);
        let pieces = head..open.len();
        assert!(pieces.len() > 9000);
        for at in pieces.step_by(700) {
            let changed = Harm::Byte(at, 1).to(&open);
            assert!(!read(changed.clone()), "{at}");
            assert!(read(sealed_again(changed)), "{at}");
        }
    }

    /// spec 040 FR107, the group `single`: a pack changed in a piece and sealed again is what it says again, and one whose head no longer
    /// reads is left as it is.
    #[test]
    fn a_changed_pack_sealed_again_is_what_it_says() {
        let c: Vec<u8> = (0..300u32).map(|i| (i % 7) as u8).collect();
        let c = slean_pack::c_text::section(&c);
        let pack = slean_pack::adapter::empty_module(&slean_base::name!("M").into(), vec![c]);
        let whole = |b: &[u8]| {
            slean_pack::raw::Pack::of_bytes(b.to_vec()).is_ok_and(|p| p.is_what_it_says())
        };
        assert!(whole(&pack));
        let at = pack.len() - 100;
        let changed = Harm::Set(at, pack[at] ^ 0xff).to(&pack);
        assert!(!whole(&changed));
        assert!(whole(&sealed_again(changed.clone())));
        let broken = Harm::Set(0, b'X').to(&changed);
        assert_eq!(sealed_again(broken.clone()), broken);
    }

    /// spec 040 FR107: every harm but a cut at the file's end makes another file, the same one for a seed.
    #[test]
    fn each_harm_changes_the_file() {
        let file: Vec<u8> = (0..9000u32).map(|i| (i % 251) as u8 + 1).collect();
        let made = |seed| harms(file.len(), 104, 50, &mut Random::new(seed));
        let all = made(1);
        assert!(all.len() > 300);
        for h in &all {
            assert_ne!(h.to(&file), file, "{h:?}");
        }
        let text = |seed| format!("{:?}", made(seed));
        assert_eq!(text(1), text(1));
        assert_ne!(text(1), text(2));
    }
}
