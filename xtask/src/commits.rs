//! What a commit must have, and must not, before anybody else sees it: asked by `pre-push` of its author's commits, and once
//! more by `land` of what goes to GitHub. (vjeux, Dec 21, on the names in old commit messages: "Yeah leave there but fix them
//! going forward".)

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::git::run as git;

/// What is wrong with the commits `base..tip`, all of it: a difference from stock Lean that nobody approved (spec 004
/// FR80), a limit of `perf/` raised without a cause (spec 040 FR130), a bug's fix without a `Sweep:` line (spec 006 FR14), one of the kernel's that doesn't say whether it fixes
/// soundness (spec 035 FR35), a file that a build left (spec 004 FR83), a name that the public repository must not have
/// (FR72). A machine without a list of those can't look for them, and says so: `land` has to have one. The messages of what `main` has already, for
/// commits on a Lean version's branch, were asked for when it landed there, and nobody can change one any more ([`new_ones`]).
pub(crate) fn check(dir: &Path, base: &str, tip: &str, main: Option<&str>) -> Result<(), String> {
    let mut wrong: Vec<String> = Vec::new();
    let format = ["--no-merges", "--format=%h%x1f%B%x1e"];
    let log = new_ones(dir, base, tip, main, &format)?;
    let mut commits = Vec::new();
    let mut of_the_kernel = Vec::new();
    for (sha, message) in log
        .split('\x1e')
        .filter_map(|c| c.trim().split_once('\x1f'))
    {
        let files = asked(
            dir,
            &["diff-tree", "--no-commit-id", "--name-only", "-r", sha],
        )?;
        let documentation = !files.trim().is_empty() && files.lines().all(is_doc_path);
        if touches_kernel(&files) {
            of_the_kernel.push((sha.to_string(), message.to_string()));
        }
        commits.push((sha.to_string(), message.to_string(), documentation));
    }
    let missing = missing_sweep_commits(&commits);
    if !missing.is_empty() {
        wrong.push(format!(
            "a bug's fix without a `Sweep: <the other places looked at>` line in its message (spec 006 FR14):\n  {}",
            missing.join("\n  ")
        ));
    }
    let unread: Vec<String> = commits
        .iter()
        .filter_map(|(sha, message, _)| Some((sha, unreadable_fix(message)?)))
        .map(|(sha, line)| format!("{sha}: {line}"))
        .collect();
    if !unread.is_empty() {
        wrong.push(format!(
            "a `Soundness-Fix:` line that names no fix: its first word is `none`, an issue (`#12`) or a key of letters, digits and `-`, without \
             a sign behind it, and what else there's to say stands in a sentence before (spec 035 FR35):\n  {}",
            unread.join("\n  ")
        ));
    }
    let missing = missing_soundness_commits(&of_the_kernel);
    if !missing.is_empty() {
        wrong.push(format!(
            "a bug's fix in the kernel without a `Soundness-Fix: #<issue>` or `Soundness-Fix: none` line in its message (spec 035 FR35):\n  {}",
            missing.join("\n  ")
        ));
    }
    match refused_terms() {
        Ok(_) => wrong.extend(refuse(dir, base, tip, &[]).err()),
        Err(why) => {
            eprintln!(
                "NOT CHECKED for names that the public repository must not have: {why}. `land` looks for them."
            );
            wrong.extend(but_for_the_names(dir, base, tip, &[])?);
        }
    }
    all_of(wrong)
}

/// An error with everything that's `wrong`.
fn all_of(wrong: Vec<String>) -> Result<(), String> {
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// What the commits `base..tip` must not have, whatever names are refused: a difference that nobody approved, a limit raised without a cause,
/// a file that a build left, a merge's marks. `approved`: [`unapproved`]'s.
fn but_for_the_names(
    dir: &Path,
    base: &str,
    tip: &str,
    approved: &[String],
) -> Result<Vec<String>, String> {
    let mut wrong: Vec<String> = unapproved(dir, base, tip, approved).into_iter().collect();
    wrong.extend(crate::limits::raised_without_a_word(dir, base, tip));
    wrong.extend(outputs(dir, base, tip)?);
    wrong.extend(marks(dir, base, tip)?);
    Ok(wrong)
}

/// spec 004 FR83: what is wrong with the lines that the commits `base..tip` add, when a merge left its marks there: `<<<<<<<`, `|||||||` or `>>>>>>>` and
/// what stood on that side. (Dec 28: they stood in the comments of three proofs, where neither Lean nor any check said anything; two readers saw them.)
/// Each commit's, as for [`outputs`]; a test that writes such a line on purpose has it in a string, behind something else.
pub(crate) fn marks(dir: &Path, base: &str, tip: &str) -> Result<Option<String>, String> {
    let range = format!("{base}..{tip}");
    let args = [
        "log",
        "--cc",
        "-U0",
        "--no-ext-diff",
        "--no-color",
        "--format=%x1e%H%x1f%P%x1f",
        &range,
    ];
    let log = asked(dir, &args)?;
    let mut found = Vec::new();
    for record in log.split('\x1e') {
        let mut parts = record.splitn(3, '\x1f');
        let (Some(commit), Some(parents), Some(diff)) = (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        // (each line of a diff against n parents begins with n signs, `+` where that parent hasn't got it)
        let new = "+".repeat(parents.split_whitespace().count().max(1));
        let (mut file, mut within) = ("", false);
        for l in diff.lines() {
            if l.starts_with("diff ") {
                within = false;
            } else if let Some(f) = l.strip_prefix("+++ b/").filter(|_| !within) {
                file = f;
            } else if l.starts_with("@@") {
                within = true;
            } else if within && l.strip_prefix(&new[..]).is_some_and(is_mark) {
                found.push(format!("{file} in {}: {}", &commit[..12], &l[new.len()..]));
            }
        }
    }
    Ok((!found.is_empty()).then(|| {
        format!(
            "the marks of a merge are in what the commits add (spec 004 FR83): take both sides together, and the marks out:\n  {}",
            found.join("\n  ")
        )
    }))
}

/// Whether `l` is one of the marks that a merge leaves around two versions of a text, but for `=======`, which a heading's line can be: seven of one sign, or
/// more where the two sides' common base was itself a merge of several (two more for each).
fn is_mark(l: &str) -> bool {
    let is_run = |sign: char| {
        let rest = l.trim_start_matches(sign);
        l.len() - rest.len() >= 7 && rest.starts_with(' ')
    };
    ['<', '|', '>'].into_iter().any(is_run)
}

/// Refuses the commits `base..tip` when they add a refused name, by its places, a file that a build left, or a difference
/// that nobody approved, or raise a limit without a cause, and when this machine has no list of the names. `approved`: [`unapproved`]'s.
pub(crate) fn refuse(dir: &Path, base: &str, tip: &str, approved: &[String]) -> Result<(), String> {
    let terms = refused_terms()?;
    let mut wrong = but_for_the_names(dir, base, tip, approved)?;
    let at = range_deny_hits(dir, base, tip, &[], &terms)?;
    if !at.is_empty() {
        wrong.push(format!(
            "the commits hold names that the public repository must not have (spec 004 FR72; edit the line, or the message, a cherry-picked one's too), at:\n  {}",
            at.join("\n  ")
        ));
    }
    all_of(wrong)
}

/// spec 004 FR83: what is wrong with the files the commits `base..tip` add, when a build or a test's run
/// left them: a module's outputs, a compiler's, or what a test wrote beside itself (`<test>_dir/`).
/// A `.c` file is one when its module lies beside it. The ones the readers of such files are tested with
/// are the exception (a crate's `tests/`).
pub(crate) fn outputs(dir: &Path, base: &str, tip: &str) -> Result<Option<String>, String> {
    let range = format!("{base}..{tip}");
    // Each commit's: a file that a later one takes out is pushed too. Of a merge (`-c`) what none of its parents has.
    let git = |args: &[&str]| crate::git::out(dir, args);
    let changed = git(&["log", "-c", "--name-status", "--format=", &range])?;
    let added = |l: &&str| {
        l.split('\t')
            .next()
            .is_some_and(|s| s.bytes().all(|b| b == b'A'))
    };
    let added = changed.lines().filter(|l| !l.is_empty()).filter(added);
    let added: Vec<&str> = added
        .filter_map(|l| l.split_once('\t'))
        .map(|(_, f)| f)
        .collect();
    let tree = git(&["ls-tree", "-r", "--name-only", "-z", tip])?;
    let tree: std::collections::HashSet<&str> = tree.split('\0').collect();
    let compiled = |f: &str| {
        f.strip_suffix(".c")
            .is_some_and(|stem| tree.contains(format!("{stem}.lean").as_str()))
    };
    let left: Vec<&str> = added
        .into_iter()
        .filter(|f| is_output(f) || compiled(f))
        .collect();
    Ok(match left[..] {
        [] => None,
        [first, ..] => Some(format!(
            "{} added file(s) are what a build or a test's run left, {first} the first (spec 004 FR83): take them out of the commit",
            left.len()
        )),
    })
}

fn is_output(file: &str) -> bool {
    const ENDS: [&str; 17] = [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ilean",
        ".ir",
        ".ir.sig",
        ".slean",
        ".o",
        ".so",
        ".a",
        ".export",
        ".trace",
        ".hash",
        ".setup.json",
        ".seal",
        ".packs",
        ".snapshot",
    ];
    let mut parts = file.split('/');
    let of_a_crate = matches!(parts.next(), Some("engines" | "ports" | "crates"))
        && parts.nth(1) == Some("tests");
    let beside_a_test =
        file.starts_with("tests/lean/") && file.rsplit('/').skip(1).any(|d| d.ends_with("_dir"));
    !of_a_crate && (beside_a_test || ENDS.iter().any(|e| file.ends_with(e)))
}

/// Whole words (case-insensitive) that mark a commit as a bug fix requiring a `Sweep:` line
/// naming the audited sibling sites (spec 006 FR14).
const BUG_FIX_WORDS: &[&str] = &[
    "fix",
    "fixes",
    "fixed",
    "fixing",
    "bug",
    "bugs",
    "regression",
    "regressions",
    "crash",
    "crashes",
    "crashed",
    "crashing",
    "leak",
    "leaks",
    "leaked",
    "leaking",
    "panic",
    "panics",
    "panicked",
    "panicking",
    "deadlock",
    "deadlocks",
    "deadlocked",
    "deadlocking",
];

/// Whether commit message `msg` names a bug fix (spec 006 FR14): matches any word of
/// [`BUG_FIX_WORDS`] as a whole ASCII-alphanumeric word (so `prefix`/`suffix`/`fixture` do not
/// trigger `fix`).
fn is_bug_fix_message(msg: &str) -> bool {
    msg.split(|c: char| !c.is_ascii_alphanumeric())
        .any(|w| !w.is_empty() && BUG_FIX_WORDS.contains(&w.to_ascii_lowercase().as_str()))
}

/// spec 004 FR79: the commits `base..tip` that nobody has read by what their message says (`Read by <who>`), which `land`
/// refuses; of documentation alone, and of a merge, it needn't say so. `told`: those of which a reader has told whoever lands, by the commit
/// ([`Words::told`]). `main`: as for [`words`].
pub(crate) fn unread(
    dir: &Path,
    base: &str,
    tip: &str,
    told: &[String],
    main: Option<&str>,
) -> Result<Option<String>, String> {
    let format = "--format=%x1e%H%x1f%B%x1f";
    let log = new_ones(
        dir,
        base,
        tip,
        main,
        &["--no-merges", format, "--name-only"],
    )?;
    let unread = log.split('\x1e').filter_map(|record| {
        let mut parts = record.splitn(3, '\x1f');
        let (commit, message, files) = (parts.next()?, parts.next()?, parts.next()?);
        let mut files = files.lines().filter(|f| !f.is_empty());
        if files.all(is_doc_path) || told.iter().any(|t| t == commit) {
            return None;
        }
        // (by the same rule as who has to have said so: one in brackets or between backquotes is no reader of it)
        match readers(message) {
            Ok(named) => named.is_empty().then_some(Ok(&commit[..12])),
            Err(e) => Some(Err(format!("{}: {e}", &commit[..12]))),
        }
    });
    let unread: Vec<&str> = unread.collect::<Result<_, _>>()?;
    Ok((!unread.is_empty()).then(|| {
        format!(
            "{} says of no reader (`Read by <who>` in its message, spec 004 FR79)",
            unread.join(", ")
        )
    }))
}

/// `git log` with `args` of the commits that `land` asks about: those of `base..tip`, and on a Lean version's branch, where `main` is given, none that
/// `main` has. Those were asked when they landed there, and no message of theirs can change any more, whatever a rule of today says of it.
fn new_ones(
    dir: &Path,
    base: &str,
    tip: &str,
    main: Option<&str>,
    args: &[&str],
) -> Result<String, String> {
    let range = [
        Some(format!("{base}..{tip}")),
        main.map(|m| format!("^{m}")),
    ];
    let range = range.iter().flatten().map(String::as_str);
    let all = std::iter::once("log").chain(args.iter().copied());
    asked(dir, &all.chain(range).collect::<Vec<_>>())
}

/// Who approves a difference from stock Lean.
const APPROVERS: [&str; 2] = ["coordinator", "vjeux"];

/// Who reads commits and approves differences: whoever else a message names is unknown, and the commit doesn't land until they stand here.
const READERS: [&str; 26] = [
    "adversarial-tests",
    "alloc-proof",
    "big-division",
    "big-gcd",
    "big-numbers",
    "big-products",
    "compat-sweeps",
    "coordinator",
    "elaborator core",
    "frontend",
    "IR",
    "kernel-perf",
    "md-block",
    "olean/db",
    "oracle",
    "perf-corpus-lake",
    "perf-daemon",
    "perf-db",
    "perf-elab-kernel",
    "perf-jit",
    "perf-kernel",
    "perf-meta",
    "perf-snapshot",
    "runtime",
    "soundness-redteam",
    "tactics",
];

/// Who has read a commit by its `message`: each of [`READERS`] in a paragraph from its `Read by ` on, but for what stands in brackets, between
/// backquotes or in a sentence that begins with `Not`, and for `the runtime`, which is slean's. An error where such a paragraph begins with
/// nobody's name, or says `by` before one that looks like a reader's and isn't there. (A rule that ended a name at a comma or a colon lost
/// one of two readers in 6 of 466 messages.) Where no paragraph names one so, whom [`read_otherwise`] finds.
fn readers(message: &str) -> Result<Vec<&'static str>, String> {
    let (mut text, mut depth, mut quoted) = (String::new(), 0, false);
    for paragraph in message.split("\n\n") {
        (depth, quoted) = (0, false);
        for c in paragraph.chars() {
            match c {
                '`' => quoted = !quoted,
                _ if quoted => {}
                '(' => depth += 1,
                ')' => depth -= 1,
                _ if depth > 0 => {}
                '\n' => text.push(' '),
                c => text.push(c),
            }
        }
        text.push('\n');
    }
    let _ = (depth, quoted);
    let in_word = |c: char| c.is_alphanumeric() || c == '-' || c == '/';
    let at = |text: &str, i: usize, name: &str| {
        text[i..].starts_with(name)
            && !text[..i].ends_with(in_word)
            && !text[i + name.len()..].starts_with(in_word)
    };
    let mut readers = vec![];
    for paragraph in text.lines() {
        let Some((_, said)) = paragraph.split_once("Read by ") else {
            continue;
        };
        let said: Vec<&str> = said
            .split(". ")
            .filter(|s| !s.starts_with("Not "))
            .collect();
        let said = said.join(". ");
        let first = said.strip_prefix("the ").unwrap_or(&said);
        if !READERS.iter().any(|r| at(first, 0, r)) {
            let first: String = first.chars().take(40).collect();
            return Err(format!(
                "`Read by {first}` begins with nobody of `READERS` (xtask/src/commits.rs)"
            ));
        }
        for behind in said.split("by ").skip(1) {
            let word = behind.split(|c| !in_word(c)).next().unwrap_or_default();
            if word.contains(['-', '/']) && !READERS.contains(&word) {
                return Err(format!(
                    "`by {word}`: nobody of `READERS` (xtask/src/commits.rs)"
                ));
            }
        }
        readers.extend(READERS.iter().filter(|r| {
            let mut places = said.match_indices(**r).map(|(i, _)| i);
            places.any(|i| at(&said, i, r) && (**r != "runtime" || !said[..i].ends_with("the ")))
        }));
    }
    Ok(match readers.is_empty() {
        true => read_otherwise(message),
        false => readers,
    })
}

/// Whom `message` names as its readers in other words than `Read by X`: in brackets or between backquotes, in other letters, as `Reader: X` or
/// `Read on main by X and Y`. In one sentence of the message as it stands: `read`, whatever comes, `by` and one of [`READERS`]. Whoever reads it takes
/// it for that one's word, so it has to be. (Dec 27: three of 482 commits of version branches said it so, and named nobody for this check.
/// Who hasn't read it, by `not read`, isn't named; what somebody "has read" nobody finds here.)
fn read_otherwise(message: &str) -> Vec<&'static str> {
    let mut found = vec![];
    for sentence in sentences(message) {
        let words = words_of(&sentence);
        let named = |i: usize| reader_at(&words, i);
        // where the names of `read ... by the X, Y and Z` begin
        let begin = |i: usize| {
            let begin = i + usize::from(words.get(i).is_some_and(|w| w == "the"));
            named(begin).map(|_| begin)
        };
        let isnt = |i: usize| i > 0 && (words[i - 1] == "not" || words[i - 1].ends_with("n't"));
        let from = (0..words.len())
            .filter(|i| !isnt(*i))
            .find_map(|i| match &words[i][..] {
                "reader" | "readers" | "read-by" | "reviewed-by" => begin(i + 1),
                "read" | "reviewed" => {
                    let mut by = (i + 1..words.len()).filter(|j| words[*j] == "by");
                    by.find_map(|j| begin(j + 1))
                }
                _ => None,
            });
        found.extend(
            from.into_iter()
                .flat_map(|i| (i..words.len()).filter_map(named)),
        );
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The sentences of `message`, each on one line.
fn sentences(message: &str) -> Vec<String> {
    let message = message.replace('\r', "");
    let of = message.split("\n\n").flat_map(|p| p.split(". "));
    let of = of.flat_map(|s| s.split(".\n"));
    of.map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// The words of `sentence`, in small letters.
fn words_of(sentence: &str) -> Vec<String> {
    let in_word = |c: char| c.is_alphanumeric() || ['-', '/', '\'', '_'].contains(&c);
    let small = sentence.to_lowercase();
    let words = small.split(|c| !in_word(c)).filter(|w| !w.is_empty());
    words.map(String::from).collect()
}

/// Which of [`READERS`] stands at `words`' place `i`.
fn reader_at(words: &[String], i: usize) -> Option<&'static str> {
    let is_there = |r: &&&str| {
        let name = words_of(r);
        words.get(i..).is_some_and(|w| w.starts_with(&name))
    };
    READERS.iter().find(is_there).copied()
}

/// spec 004 FR79, FR80: what the commits `base..tip` say of a reader or an approver who hasn't said so themselves. `words` is what they told
/// whoever lands: a line each, the commit, who, and when and where, with tabs between. A word is for its commit, and for one with the very
/// same change ([`change`]): another message or another commit below it asks nobody again. (Dec 26 and 27, 2026: commits landed with
/// `Read by X` by an author who thought that X had, or would.)
///
/// Where they land on a Lean version's branch, `main` is where `main`'s head is. No commit that it has is asked ([`new_ones`]), and a word for a
/// commit there counts for the one here that adds and takes out the same lines ([`lines_alone`]), whatever stands around them: it's the change that
/// was read, and that it's right among this version's lines is what its own checks say. [`Words::notes`] has those, so that whoever lands sees them.
///
/// There, a commit whose message names no reader has one all the same where one told whoever lands of it, by its hash or that of one with the very
/// same change: that's more than a name in a message, which its author wrote ([`Words::told`]; a release's archives carry the hash by then, and a
/// name put into the message would change it). A word for `main`'s with other lines around isn't enough for such a one, nor one for a commit that
/// changes another of several places with the same lines ([`places`]), and the word of who approved
/// its difference is no reader's. Whose the commit is nobody can tell from it: all of them have one author, so whoever lands is told who read it.
///
/// And there an approver's own word is enough for a difference, too, a merge's as well, whatever the message says of it ([`Words::approved`]): of the
/// very commit, by one of [`APPROVERS`], and one that says so, `approved` first ([`is_approval`]), as the coordinator reads commits, too.
pub(crate) fn words(
    dir: &Path,
    base: &str,
    tip: &str,
    words: &str,
    main: Option<&str>,
) -> Result<Words, String> {
    let mut said: Vec<(&str, &str, &str)> = vec![];
    for l in words
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
    {
        match l.split('\t').collect::<Vec<_>>()[..] {
            [commit, who, when, ..] if is_hash(commit) && !when.trim().is_empty() => {
                said.push((commit, who, when))
            }
            _ => return Err(format!("no word (`<commit>\t<who>\t<when, where>`): {l}")),
        }
    }
    // (a commit that this clone hasn't got has no change to compare, and a branch whose name looks like a hash is none)
    let own = |c: &str| {
        let commit = format!("{c}^{{commit}}");
        let found = asked(dir, &["rev-parse", "-q", "--verify", &commit]).ok()?;
        found.starts_with(c).then_some(())
    };
    let changes = said
        .iter()
        .map(|(c, ..)| own(c).and_then(|()| change(dir, c).ok()));
    let changes: Vec<Option<String>> = changes.collect();
    let on_main = |c: &str| {
        let is_there = |main| asked(dir, &["merge-base", "--is-ancestor", c, main]).is_ok();
        main.is_some_and(is_there)
    };
    type Said<'a> = (&'a (&'a str, &'a str, &'a str), &'a Option<String>);
    let lines = |c: &str| {
        (own(c).is_some() && on_main(c))
            .then(|| lines_alone(dir, c).ok())
            .flatten()
    };
    let mains: Vec<Option<String>> = said.iter().map(|(c, ..)| lines(c)).collect();
    let mut all = Words::default();
    let message_of = |commit: &str| asked(dir, &["log", "-1", "--format=%B", commit]);
    let approvers = |message: &str| -> Vec<String> {
        let said = message.lines().filter_map(|l| l.strip_prefix(APPROVED));
        let who = said.filter_map(|l| l.split([',', ':']).next());
        who.map(|who| who.trim().to_string()).collect()
    };
    if main.is_some() {
        for commit in new_ones(dir, base, tip, main, &["--format=%H"])?.lines() {
            let mut of_it = said.iter().filter(|(c, ..)| commit.starts_with(c));
            let Some((_, who, when)) =
                of_it.find(|(_, who, when)| APPROVERS.contains(who) && is_approval(when))
            else {
                continue;
            };
            all.approved.push(commit.to_string());
            if !approvers(&message_of(commit)?).iter().any(|a| a == who) {
                all.notes.push(format!(
                    "{}: `{who}` told of its difference: {when}",
                    &commit[..12]
                ));
            }
        }
    }
    for commit in new_ones(dir, base, tip, main, &["--no-merges", "--format=%H"])?.lines() {
        let message = message_of(commit)?;
        let (own, own_lines) = (change(dir, commit)?, lines_alone(dir, commit)?);
        let approved = approvers(&message);
        let named = readers(&message).map_err(|e| format!("{}: {e}", &commit[..12]))?;
        let short = &commit[..12];
        let is_theirs =
            |((c, ..), theirs): &Said| commit.starts_with(c) || theirs.as_ref() == Some(&own);
        if named.is_empty() && main.is_some() {
            let reads = |((_, who, when), _): &Said| {
                READERS.contains(who) && !approved.iter().any(|a| a == who) && !is_approval(when)
            };
            // (its own hash says which change it is; another's says so with the place that it changes)
            let its = places(dir, commit)?;
            let is_there =
                |c: &str| commit.starts_with(c) || places(dir, c).is_ok_and(|theirs| theirs == its);
            let mut of_it = said.iter().zip(&changes).filter(is_theirs).filter(reads);
            if let Some(((_, who, when), _)) = of_it.find(|s| is_there(s.0.0)) {
                all.told.push(commit.to_string());
                all.notes.push(format!(
                    "{short} names no reader; `{who}` told of it: {when}"
                ));
                // (what its message says of one of them in other words, that they haven't read it, too, is for whoever lands to see)
                let of_one = |s: &String| {
                    let words = words_of(s);
                    (0..words.len()).any(|i| reader_at(&words, i).is_some())
                };
                let naming = sentences(&message).into_iter().filter(of_one);
                (all.notes).extend(naming.map(|s| format!("{short} says: {s}")));
            }
        }
        let named = named.into_iter().map(|r| (r.to_string(), "read it"));
        let is_told = all.approved.iter().any(|c| c == commit);
        let approved = approved.into_iter().filter(|_| !is_told);
        let approved = approved.map(|a| (a, "approved its difference"));
        for (who, what) in named.chain(approved) {
            let by = |s: &Said| s.0.1 == who;
            if said.iter().zip(&changes).any(|s| by(&s) && is_theirs(&s)) {
                continue;
            }
            let is_mains = |s: &Said| s.1.as_ref() == Some(&own_lines);
            match said.iter().zip(&mains).find(|s| by(s) && is_mains(s)) {
                Some(((of, ..), _)) => all.notes.push(format!(
                    "{short}: `{who}` {what} as `main`'s {of}, with other lines around the same ones"
                )),
                None => all.lacking.push(format!(
                    "{short} says that `{who}` {what}, and there's no word of theirs"
                )),
            }
        }
    }
    Ok(all)
}

/// What the readers and approvers of some commits have said themselves ([`words`]).
#[derive(Default)]
pub(crate) struct Words {
    /// Who hasn't, though a message says so of them.
    pub lacking: Vec<String>,
    /// What whoever lands is told of: whose word is one for `main`'s commit, and who read a commit whose message doesn't say so.
    pub notes: Vec<String>,
    /// The commits for a Lean version's branch that name nobody, and that somebody has read by their own word.
    pub told: Vec<String>,
    /// Those whose difference one of [`APPROVERS`] has approved by their own word.
    pub approved: Vec<String>,
}

/// Whether a word that somebody told whoever lands is an approval, by how it begins.
fn is_approval(when: &str) -> bool {
    let rest = when.trim_start().strip_prefix("approved");
    rest.is_some_and(|rest| !rest.starts_with(|c: char| c.is_alphanumeric()))
}

/// Whether `c` is a commit's hash, or its beginning: what `git show` takes besides is a branch, which has another commit tomorrow.
fn is_hash(c: &str) -> bool {
    let digits = |b: u8| matches!(b, b'0'..=b'9' | b'a'..=b'f');
    (8..=40).contains(&c.len()) && c.bytes().all(digits)
}

/// What `commit` changes, whatever its message says and wherever it stands: its patch without the files' hashes and the numbers of the lines, but
/// with what git says of the place (the function): two places of a file can have the same lines around. White space counts: in a Lean file it can
/// be all that a test is about.
fn change(dir: &Path, commit: &str) -> Result<String, String> {
    patch(dir, commit, &[], true)
}

/// Which of the places that it fits each piece of `commit`'s patch changes: the how many-th, and of how many. A piece fits where the lines that it stands
/// on are, those that it takes out and those around them. (Two conditions of one function can be the same with the lines around them, and then one
/// patch, the function's name in it, says which of them is changed by the lines' numbers alone, which are others on each branch.)
fn places(dir: &Path, commit: &str) -> Result<Vec<(usize, usize)>, String> {
    // (each file by git's hash of what it was: a name can have a space or a letter that git writes otherwise, and what stands before it, `a/`, is the
    // user's to set)
    let show = ["show", "--format=", "--no-renames", "--full-index", commit];
    let patch = asked(dir, &show)?;
    let mut found = vec![];
    let mut before: Vec<String> = vec![];
    // the line at which the piece that's read begins, and those that it stands on
    let mut piece: Option<(usize, Vec<&str>)> = None;
    // (at `\n` alone: a line may end in `\r`)
    for l in patch.split('\n').chain(["diff --git "]) {
        let begins = l.strip_prefix("@@ -");
        if begins.is_none() && !l.starts_with("diff --git ") {
            match (&mut piece, l.strip_prefix("index ")) {
                (Some((_, on)), _) => on.extend(l.strip_prefix([' ', '-'])),
                (None, Some(hashes)) => {
                    let was = hashes.split("..").next().unwrap_or_default();
                    // (all zeros: a new file)
                    before = match was.trim_matches('0').is_empty() {
                        true => vec![],
                        false => {
                            let file = asked(dir, &["cat-file", "blob", was])?;
                            file.split('\n').map(str::to_string).collect()
                        }
                    };
                }
                (None, None) => {}
            }
            continue;
        }
        if let Some((at, on)) = piece.take().filter(|(_, on)| !on.is_empty()) {
            let fits = (0..(before.len() + 1).saturating_sub(on.len()))
                .filter(|i| before[*i..].iter().zip(&on).all(|(is, was)| is == was));
            let fits: Vec<usize> = fits.collect();
            let which = fits.iter().position(|i| i + 1 == at);
            let which =
                which.ok_or_else(|| format!("{commit}: a piece of its patch fits nowhere"))?;
            found.push((which, fits.len()));
        }
        piece = begins.map(|l| {
            let at = l.split([',', ' ']).next().and_then(|n| n.parse().ok());
            (at.unwrap_or_default(), vec![])
        });
    }
    Ok(found)
}

/// The lines that `commit` adds and takes out, file by file and in their order, without those around them and without their place.
fn lines_alone(dir: &Path, commit: &str) -> Result<String, String> {
    patch(dir, commit, &["-U0"], false)
}

/// `commit`'s patch by git's options `with`, without the files' hashes and the numbers of the lines, and `placed` with the place of each.
fn patch(dir: &Path, commit: &str, with: &[&str], placed: bool) -> Result<String, String> {
    // (whole, of a file that's no text, too)
    let show = [&["show", "--format=", "--binary"], with, &[commit]].concat();
    let patch = asked(dir, &show)?;
    // (a line of a file has a sign or a space before it, and may end in `\r`)
    let place = |l: &str| {
        l[3..]
            .split_once(" @@")
            .map_or(String::new(), |(_, p)| p.to_string())
    };
    let lines = patch.split('\n').map(|l| match l.starts_with("@@ ") {
        true if placed => format!("@@{}", place(l)),
        true => "@@".to_string(),
        false => l.to_string(),
    });
    let of = lines.filter(|l| !l.starts_with("index "));
    let of = of.collect::<Vec<_>>().join("\n");
    match of.is_empty() {
        true => Err(format!("{commit} changes no file")),
        false => Ok(of),
    }
}

/// Whether commit message `msg` carries a non-empty `Sweep:` line (spec 006 FR14).
fn has_sweep_line(msg: &str) -> bool {
    msg.lines().any(|l| {
        l.trim_start()
            .strip_prefix("Sweep:")
            .is_some_and(|rest| !rest.trim().is_empty())
    })
}

/// Returns a formatted diagnostic for each non-documentation bug-fix commit in `commits`
/// `(short_sha, message, is_doc_only)` that lacks a non-empty `Sweep:` line (spec 006 FR14).
fn missing_sweep_commits(commits: &[(String, String, bool)]) -> Vec<String> {
    commits
        .iter()
        .filter(|(_, msg, doc_only)| !doc_only && is_bug_fix_message(msg) && !has_sweep_line(msg))
        .map(|(sha, msg, _)| {
            let subject = msg.lines().next().unwrap_or("").trim();
            format!("{sha}: {}", slean_oracle::slean::truncate(subject, 100))
        })
        .collect()
}

/// spec 035 FR35: the directories whose bug fixes say whether they fix soundness.
const SOUNDNESS_DIRS: [&str; 2] = ["engines/slean-kernel/", "ports/slean-kernel-lean/"];

/// Whether a commit changing `files` (one path per line) changes the kernel crates (spec 035
/// FR35).
fn touches_kernel(files: &str) -> bool {
    files
        .lines()
        .any(|f| SOUNDNESS_DIRS.iter().any(|d| f.starts_with(d)))
}

/// Returns a diagnostic for each bug-fix commit of the kernel crates in `commits` `(short_sha,
/// message)` whose message has no `Soundness-Fix:` line (spec 035 FR35: `Soundness-Fix: #N`, the
/// issue it fixes, or `Soundness-Fix: none`), which the release gate reads to keep every soundness
/// fix on every released version.
fn missing_soundness_commits(commits: &[(String, String)]) -> Vec<String> {
    commits
        .iter()
        .filter(|(_, msg)| {
            is_bug_fix_message(msg)
                && !msg.lines().any(|l| {
                    l.trim_start()
                        .strip_prefix(crate::release_gate::TRAILER)
                        .is_some_and(|rest| !rest.trim().is_empty())
                })
        })
        .map(|(sha, msg)| {
            let subject = msg.lines().next().unwrap_or("").trim();
            format!("{sha}: {}", slean_oracle::slean::truncate(subject, 100))
        })
        .collect()
}

/// The line of `message` that says of a soundness fix which one it is ([`crate::release_gate::TRAILER`]) by a word that nobody can look for:
/// a release asks each version for the fix of that name (spec 035 FR35). (Dec 26: "none: a definition is refused, …" had a release ask for
/// the fix `none:`, when its archives were ready.)
fn unreadable_fix(message: &str) -> Option<&str> {
    let is_named = |word: &str| {
        let of_a_key = |c: char| c.is_ascii_alphanumeric() || "-_.'".contains(c);
        let number = word
            .strip_prefix('#')
            .is_some_and(|n| n.parse::<u32>().is_ok());
        let ends = |c: char| c.is_ascii_alphanumeric();
        number || word.starts_with(ends) && word.ends_with(ends) && word.chars().all(of_a_key)
    };
    let of = |line: &str| {
        let what = line.trim().strip_prefix(crate::release_gate::TRAILER)?;
        let mut words = what.split_whitespace().map(str::to_string);
        Some((words.next().unwrap_or_default(), words.next().is_none()))
    };
    message.lines().find(|line| {
        of(line).is_some_and(|(first, alone)| {
            // (a sentence begins with a word, too: what has others behind it is `none`, a number, or a key of two parts or more)
            let is_key = first == crate::release_gate::NO_FIX || first.contains(['#', '-']);
            !is_named(&first) || !(alone || is_key)
        })
    })
}

/// spec 004 FR32, FR72: this machine's list of refused terms: the file `SLEAN_DENY_TERMS` names, else
/// `~/.config/slean/deny-terms.txt`. It is private: what it refuses is itself no public matter.
pub fn deny_terms_path() -> PathBuf {
    match std::env::var_os("SLEAN_DENY_TERMS") {
        Some(file) => PathBuf::from(file),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
            .join(".config/slean/deny-terms.txt"),
    }
}

/// The term a test build refuses, in place of the machine's list.
pub(crate) const TEST_TERM: &str = "zorbled";

/// spec 004 FR72: the terms the commits of a push are checked for. `Err` when this machine has no list
/// of them: what goes straight to GitHub is not pushed unchecked.
pub(crate) fn refused_terms() -> Result<Vec<String>, String> {
    if cfg!(test) {
        return Ok(vec![TEST_TERM.to_string()]);
    }
    terms_of(&deny_terms_path())
}

/// The terms of the list at `path`, which must have some.
fn terms_of(path: &Path) -> Result<Vec<String>, String> {
    let terms = deny_terms(path);
    if terms.is_empty() {
        return Err(format!(
            "no list of refused names at {} (SLEAN_DENY_TERMS names another file, spec 004 FR72)",
            path.display()
        ));
    }
    Ok(terms)
}

/// spec 004 FR32: the terms of a deny-rules file: its non-empty lines not starting with `#`,
/// trimmed and lowercased (matching ignores case); none when there is no such file.
pub fn deny_terms(path: &Path) -> Vec<String> {
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_lowercase)
        .collect()
}

/// What git answers in `dir`: an error when it fails, not an empty answer. What a check asks of commits
/// it goes through this: a range git cannot read holds what nobody looked at.
fn asked(dir: &Path, args: &[&str]) -> Result<String, String> {
    match git(dir, args)? {
        (true, out) => Ok(out),
        (false, out) => Err(format!("git {}: {}", args.join(" "), out.trim())),
    }
}

/// How far apart the parts of a rule may stand, in bytes.
const APART: usize = 80;

/// Whether `text` goes on with `parts` in their order, each within [`APART`] of the end of the one before it, with no full stop and no `|`
/// between them: at any of the places where a part stands, not at the first alone.
fn in_reach(text: &str, parts: &[&str]) -> bool {
    let [part, others @ ..] = parts else {
        return true;
    };
    let near = text.match_indices(part).take_while(|(at, _)| {
        *at <= APART && !text.as_bytes()[..*at].iter().any(|b| b".|".contains(b))
    });
    near.into_iter()
        .any(|(at, _)| in_reach(&text[at + part.len()..], others))
}

/// spec 004 FR32: which of the lines `lines`, that follow each other, match a rule of `terms`: each that holds one; and of a rule
/// in parts (`a .. b`), the line in which its first part stands, where each other part comes within [`APART`] of the one before it with
/// no full stop and no `|` between them, on whatever line it is (a sentence goes over several lines of a comment or a message).
fn matching(terms: &[String], lines: &[&str]) -> BTreeSet<usize> {
    let lines: Vec<String> = lines.iter().map(|l| l.to_lowercase()).collect();
    let (mut text, mut begins) = (String::new(), Vec::new());
    for l in &lines {
        begins.push(text.len());
        // (without what makes it a comment's line, or a list's)
        text.push_str(l.trim_start_matches([' ', '\t', '/', '!', '#', '*', '-', '>']));
        text.push(' ');
    }
    let mut found = BTreeSet::new();
    for term in terms {
        let parts: Vec<&str> = term.split(" .. ").collect();
        let [first, others @ ..] = &parts[..] else {
            continue;
        };
        if others.is_empty() {
            let holds = lines.iter().enumerate().filter(|(_, l)| l.contains(first));
            found.extend(holds.map(|(i, _)| i));
            continue;
        }
        for (at, _) in text.match_indices(first) {
            if in_reach(&text[at + first.len()..], others) {
                found.insert(begins.partition_point(|b| *b <= at) - 1);
            }
        }
    }
    found
}

/// spec 004 FR32: the places where a submission matches a local deny rule: an added line of
/// `diff` (`git diff -U0`) as `file:line`, an added or changed file name (`names`, one per line),
/// the branch names and a commit message line. Places only: never the rule, nor a name that
/// holds it (a file whose name matches is named by its position among `names`).
pub fn deny_hits(
    terms: &[String],
    diff: &str,
    names: &str,
    branches: &[&str],
    messages: &str,
) -> Vec<String> {
    if terms.is_empty() {
        return vec![];
    }
    let hit = |s: &str| !matching(terms, &[s]).is_empty();
    let names: Vec<&str> = names.lines().filter(|n| !n.is_empty()).collect();
    let shown = |f: &str| -> String {
        if hit(f) {
            match names.iter().position(|n| *n == f) {
                Some(k) => format!("changed file #{}", k + 1),
                None => "a changed file".to_string(),
            }
        } else {
            f.to_string()
        }
    };
    let mut out = vec![];
    let (mut file, mut line) = (String::new(), 0usize);
    // The added lines that follow each other, and where the first of them is.
    let mut added: Vec<&str> = Vec::new();
    // (Behind a file's first `@@` a line that begins so is one of the file's.)
    let mut header = true;
    for l in diff.lines().chain(["diff --git "]) {
        if !header && let Some(l) = l.strip_prefix('+') {
            added.push(l);
            continue;
        }
        for at in matching(terms, &added) {
            out.push(format!("{}:{}", shown(&file), line + at));
        }
        line += added.len();
        added.clear();
        if l.starts_with("diff --git ") {
            header = true;
        } else if header && let Some(f) = l.strip_prefix("+++ ") {
            file = f.strip_prefix("b/").unwrap_or(f).to_string();
        } else if let Some(h) = l.strip_prefix("@@ ") {
            header = false;
            line = h
                .split_whitespace()
                .find_map(|p| p.strip_prefix('+'))
                .and_then(|p| p.split(',').next())
                .and_then(|n| n.parse().ok())
                .unwrap_or(0);
        } else if l.starts_with(' ') {
            line += 1;
        }
    }
    for (k, n) in names.iter().enumerate() {
        if hit(n) {
            out.push(format!("the name of changed file #{}", k + 1));
        }
    }
    if branches.iter().any(|b| hit(b)) {
        out.push("the branch name".to_string());
    }
    let messages: Vec<&str> = messages.lines().collect();
    for at in matching(terms, &messages) {
        out.push(format!("a commit message (line {} of the log)", at + 1));
    }
    out
}

/// spec 004 FR32: where the commits `base..tip` match this machine's deny rules (none without
/// rules).
pub(crate) fn range_deny_hits(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
) -> Result<Vec<String>, String> {
    range_deny_hits_with(
        dir,
        base,
        tip,
        branches,
        terms,
        crate::lean_src::STDLIB_DIGEST,
    )
}

/// [`range_deny_hits`] with `terms`, and with `stdlib/` taken for Lean's own sources when its tree at
/// `tip` has the digest `stdlib_digest`: then its files' lines and names are not checked (spec 036
/// FR7: they are upstream's public text byte for byte, which may hold a word a rule names; the
/// coordinator, Dec 15 2026, approving it). A tree with any other byte is checked like any file.
fn range_deny_hits_with(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
    stdlib_digest: &str,
) -> Result<Vec<String>, String> {
    if terms.is_empty() {
        return Ok(vec![]);
    }
    let mut hits = range_hits(dir, base, tip, branches, terms, stdlib_digest)?;
    if !hits.is_empty() {
        return Ok(hits);
    }
    // What one commit adds and a later one takes out is not in the range's diff, but is pushed. (A merge is looked at by
    // what it changes in its first parent.)
    let range = format!("{base}..{tip}");
    let commits = asked(dir, &["log", "--format=%H", &range])?;
    let commits: Vec<&str> = commits.lines().filter(|c| !c.is_empty()).collect();
    if commits.len() > 1 {
        for c in commits {
            let of = range_hits(dir, &format!("{c}^"), c, &[], terms, stdlib_digest)?;
            let of = of
                .into_iter()
                .map(|h| format!("{h} in {}", &c[..c.len().min(9)]));
            hits.extend(of);
        }
    }
    Ok(hits)
}

/// The places where `base..tip` matches a rule, by what it changes from the one to the other.
fn range_hits(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
    stdlib_digest: &str,
) -> Result<Vec<String>, String> {
    let range = format!("{base}..{tip}");
    let diff = asked(dir, &["diff", "-U0", "--no-color", &range])?;
    let names = asked(dir, &["diff", "--name-only", "--diff-filter=AMRC", &range])?;
    let messages = asked(dir, &["log", "--format=%B", &range])?;
    let prefix = format!("{}/", crate::lean_src::STDLIB);
    let vendored = names.lines().any(|n| n.starts_with(&prefix));
    let (diff, names) = if vendored && vendored_is_upstream(dir, tip, stdlib_digest) {
        let names: Vec<&str> = names.lines().filter(|n| !n.starts_with(&prefix)).collect();
        (without_files_under(&diff, &prefix), names.join("\n"))
    } else {
        (diff, names)
    };
    let mut hits = deny_hits(terms, &diff, &names, branches, &messages);
    // A commit's people are as public as its text, and a new clone takes the machine's own address.
    let people = asked(dir, &["log", "--format=%an <%ae> %cn <%ce>", &range])?.to_lowercase();
    if terms.iter().any(|t| people.contains(t)) {
        let how = "set `git config user.email`, then `git commit --amend --reset-author`";
        hits.push(format!("a commit's author or committer ({how})"));
    }
    // A diff shows nothing of a binary file (an `.olean` holds the paths of the machine that made it).
    let changes = asked(dir, &["diff", "--numstat", "--diff-filter=AMRC", &range])?;
    for file in changes.lines().filter_map(|l| l.strip_prefix("-\t-\t")) {
        let bytes = Command::new("git")
            .args(["cat-file", "blob", &format!("{tip}:{file}")])
            .current_dir(dir)
            .output()
            .map_err(|e| format!("git cat-file: {e}"))?;
        if !bytes.status.success() {
            return Err(format!(
                "git cat-file: {}",
                String::from_utf8_lossy(&bytes.stderr).trim()
            ));
        }
        let text = String::from_utf8_lossy(&bytes.stdout).to_lowercase();
        if terms.iter().any(|t| text.contains(t)) {
            let n = names.lines().position(|f| f == file).map_or(0, |n| n + 1);
            hits.push(format!("changed file #{n}, a binary one"));
        }
    }
    Ok(hits)
}

/// Whether the commit `rev`'s `stdlib/` is the tree whose digest is `digest` (spec 036 FR7).
fn vendored_is_upstream(dir: &Path, rev: &str, digest: &str) -> bool {
    crate::lean_src::files_at(dir, rev, crate::lean_src::STDLIB)
        .is_ok_and(|f| !f.is_empty() && crate::lean_src::tree_digest(f) == digest)
}

/// `diff` (`git diff -U0`) without the sections of the files whose new path starts with `prefix`.
fn without_files_under(diff: &str, prefix: &str) -> String {
    let mut out = String::new();
    let mut skip = false;
    for l in diff.lines() {
        if let Some(paths) = l.strip_prefix("diff --git ") {
            skip = paths
                .rsplit(" b/")
                .next()
                .is_some_and(|new| new.starts_with(prefix));
        }
        if !skip {
            out.push_str(l);
            out.push('\n');
        }
    }
    out
}

/// The line of a commit message that says who approved what it adds to DIFFERENCES.md, and when.
const APPROVED: &str = "Difference-Approved: ";

/// spec 004 FR80: what is wrong when a commit of `base..tip` adds a line to DIFFERENCES.md and its
/// message does not say that the difference is approved ([`APPROVED`]); taking lines out needs no word. A merge adds the
/// lines that none of its parents has, two versions of one line put together among them. `told`: the commits whose approver has told whoever lands
/// of them ([`Words::approved`]).
pub(crate) fn unapproved(dir: &Path, base: &str, tip: &str, told: &[String]) -> Option<String> {
    let range = format!("{base}..{tip}");
    let args = [
        "log",
        "--cc",
        "--format=%x1e%H%x1f%P%x1f%B%x1f",
        &range,
        "--",
        "DIFFERENCES.md",
    ];
    let log = match asked(dir, &args) {
        Ok(log) => log,
        Err(e) => return Some(e),
    };
    let without: Vec<&str> = log
        .split('\x1e')
        .filter_map(|record| {
            let mut parts = record.splitn(4, '\x1f');
            let (commit, parents) = (parts.next()?, parts.next()?.split_whitespace().count());
            let (message, diff) = (parts.next()?, parts.next()?);
            // Each line of a diff against n parents begins with n signs, `+` where that parent hasn't got it.
            let new = "+".repeat(parents.max(1));
            let mut hunks = diff.lines().skip_while(|l| !l.starts_with("@@"));
            let adds = hunks.any(|l| l.starts_with(&new));
            let word = |l: &str| {
                l.strip_prefix(APPROVED)
                    .is_some_and(|w| !w.trim().is_empty())
            };
            let is_told = told.iter().any(|t| t == commit);
            (adds && !is_told && !message.lines().any(word)).then_some(&commit[..12])
        })
        .collect();
    (!without.is_empty()).then(|| {
        format!(
            "{} adds to DIFFERENCES.md without a `{APPROVED}<who, when>` line in its message (spec 004 FR80)",
            without.join(", ")
        )
    })
}

/// A path of documentation (spec 004 FR1): a Markdown file, but for one that a test
/// or a check may read, SAFETY.md's table of the crates, DIFFERENCES.md's sections and Lean's own files, whose digest is known; and what the pages show
/// (`assets/`: the logo and the release's image; `site/`: the website), from which nothing is built. A gate's numbers
/// (`perf/startup-gate.txt`) and a check's lists (`specs/*/*.tsv`) are no documentation.
pub fn is_doc_path(p: &str) -> bool {
    let p = p.trim();
    let read = p.starts_with("tests/") || p.contains("/tests/");
    let read = read || ["SAFETY.md", "DIFFERENCES.md"].contains(&p);
    let vendored = p.split('/').next() == Some(crate::lean_src::STDLIB);
    let shown = p.starts_with("assets/") || p.starts_with("site/");
    shown || p.ends_with(".md") && !read && !vendored
}

#[cfg(test)]
pub(crate) mod tests {
    use super::{TEST_TERM, check, refuse};
    use crate::land::land;
    use std::path::{Path, PathBuf};

    pub(crate) fn git(dir: &Path, args: &[&str]) -> String {
        crate::git::out(dir, args).unwrap().trim().to_string()
    }

    /// A clone, with one commit on main and lean-4.0.0, of a bare origin of its own.
    pub(crate) struct Repo(PathBuf);

    impl Repo {
        pub(crate) fn new(name: &str) -> Repo {
            let d = std::env::temp_dir().join(format!("slean-names-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            git(&d, &["init", "-q", "--bare", "-b", "main", "origin.git"]);
            git(&d, &["init", "-q", "-b", "main", "w"]);
            let r = Repo(d);
            let w = r.dir();
            // (nobody's key is asked for, whatever whoever runs the tests signs)
            for (k, v) in [
                ("user.name", "t"),
                ("user.email", "t@example.com"),
                ("commit.gpgSign", "false"),
                ("tag.gpgSign", "false"),
            ] {
                git(&w, &["config", k, v]);
            }
            let origin = r.0.join("origin.git");
            git(&w, &["remote", "add", "origin", origin.to_str().unwrap()]);
            r.commit("a.txt", "a clean line\n", "a clean message");
            git(&w, &["push", "-q", "origin", "main", "main:lean-4.0.0"]);
            git(&w, &["fetch", "-q", "origin"]);
            r
        }

        pub(crate) fn dir(&self) -> PathBuf {
            self.0.join("w")
        }

        /// One that somebody has read.
        pub(crate) fn commit(&self, file: &str, text: &str, message: &str) {
            self.commit_as(file, text, &format!("{message}\n\nRead by oracle."));
        }

        pub(crate) fn commit_as(&self, file: &str, text: &str, message: &str) {
            let at = self.dir().join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
            git(&self.dir(), &["add", "."]);
            git(&self.dir(), &["commit", "-q", "-m", message]);
        }

        pub(crate) fn at(&self, branch: &str) -> String {
            git(&self.0.join("origin.git"), &["rev-parse", branch])
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR72: a commit whose message names a machine is refused by its author's `pre-push` and by `land`, on main and
    /// on a version's branch, and nothing reaches origin; the same commit with a clean message passes each (positive control).
    #[test]
    fn a_message_naming_a_machine_is_refused_on_every_path() {
        let r = Repo::new("paths");
        let w = r.dir();
        let (main, version) = (r.at("main"), r.at("lean-4.0.0"));
        r.commit(
            "b.txt",
            "b\n",
            &format!("faster\n\nTimed on {}7.", TEST_TERM.to_uppercase()),
        );
        let named = |e: String| {
            assert!(
                e.contains("a commit message") && !e.to_lowercase().contains(TEST_TERM),
                "{e}"
            )
        };
        named(check(&w, "origin/main", "HEAD", None).unwrap_err());
        named(land(&w, "main", &[], &[]).unwrap_err());
        named(land(&w, "lean-4.0.0", &[], &[]).unwrap_err());
        assert_eq!((r.at("main"), r.at("lean-4.0.0")), (main, version));

        let clean = "faster\n\nTimed on a quiet machine. Read by oracle.";
        git(&w, &["commit", "-q", "--amend", "-m", clean]);
        let tip = git(&w, &["rev-parse", "HEAD"]);
        check(&w, "origin/main", "HEAD", None).unwrap();
        assert_eq!(land(&w, "lean-4.0.0", &[], &[]).as_ref(), Ok(&tip));
        assert_eq!(land(&w, "main", &[], &[]).as_ref(), Ok(&tip));
        assert_eq!((r.at("main"), r.at("lean-4.0.0")), (tip.clone(), tip));
    }

    /// spec 004 FR72: what git cannot read is refused, not taken for clean, and a binary file is looked
    /// into: one that holds a name is refused by its place, another is not (positive control).
    #[test]
    fn an_unreadable_range_and_a_name_in_a_binary_file_are_refused() {
        let r = Repo::new("bytes");
        let w = r.dir();
        r.commit("c.txt", "c\n", "a commit");
        assert!(refuse(&w, "HEAD~1", "HEAD", &[]).is_ok());
        let gone = "0123456789012345678901234567890123456789";
        for (base, tip) in [(gone, "HEAD"), ("HEAD~1", gone)] {
            let e = refuse(&w, base, tip, &[]).unwrap_err();
            assert!(e.starts_with("git "), "{e}");
            assert!(e.contains("nvalid revision range"), "{e}");
        }
        std::fs::write(w.join("a.bin"), b"bytes\0\xff/srv/quiet/A.lean").unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "a build's file"]);
        assert!(refuse(&w, "HEAD~1", "HEAD", &[]).is_ok());
        let mut bytes = b"bytes\0\xff/srv/".to_vec();
        bytes.extend(TEST_TERM.to_uppercase().bytes());
        std::fs::write(w.join("b.bin"), bytes).unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "another"]);
        let e = refuse(&w, "HEAD~1", "HEAD", &[]).unwrap_err();
        assert!(e.contains("changed file #1, a binary one"), "{e}");
    }

    /// spec 004 FR83: a commit that adds what a build or a test's run left is refused, naming the first
    /// file; a test, its expected output and a reader's own input are not (positive controls).
    #[test]
    fn a_builds_files_are_refused() {
        let r = Repo::new("outputs");
        let w = r.dir();
        let adds = |file: &str| {
            let at = w.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, "x\n").unwrap();
            git(&w, &["add", "-f", file]);
            git(&w, &["commit", "-q", "-m", "one more file"]);
            let pushed = refuse(&w, "HEAD~1", "HEAD", &[]);
            let own = check(&w, "HEAD~1", "HEAD", None);
            assert_eq!(pushed.is_err(), own.is_err(), "{file}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            pushed.map_err(|e| assert!(e.contains(file), "{e}"))
        };
        for left in [
            "tests/lean/elab/A.olean",
            "tests/lean/elab/A.olean.private",
            "tests/lean/elab/A.ir.sig",
            "tests/lean/meta/simp_steps_dir/Steps.lean",
            "tests/lean/elab/A.snapshot",
            "tests/lean/elab/ℕ.olean",
            "engines/slean-olean/src/A.olean",
        ] {
            assert!(adds(left).is_err(), "{left}");
        }
        for kept in [
            "tests/lean/elab/a.lean",
            "tests/lean/elab/a.lean.expected",
            "engines/slean-olean/tests/data/b.olean",
            "tests/soundness/packages/p/native.c",
        ] {
            assert!(adds(kept).is_ok(), "{kept}");
        }
        // A module's C, beside it.
        std::fs::create_dir_all(w.join("tests/lsp-edits")).unwrap();
        r.commit("tests/lsp-edits/a.lean", "x\n", "a module");
        assert!(adds("tests/lsp-edits/a.c").is_err());
    }

    /// spec 004 FR83: a commit that has a merge's marks in a file is refused, by its author's `pre-push` and by `land`, in a comment as well, and a merge
    /// that leaves its own; a line that only looks like the one between the two sides isn't one (positive control), and one that takes them out is right.
    #[test]
    fn the_marks_of_a_merge_are_refused() {
        let r = Repo::new("marks");
        let w = r.dir();
        let both = || {
            [
                check(&w, "HEAD~1", "HEAD", None),
                refuse(&w, "HEAD~1", "HEAD", &[]),
            ]
        };
        r.commit("a.md", "A heading\n=======\n<<<< and >>>>\n", "a page");
        assert_eq!(both(), [Ok(()), Ok(())]);
        let sides = [
            "<<<<<<< HEAD",
            "| a |",
            "=======",
            "| b |",
            ">>>>>>> 0123456 (another)",
        ];
        let text = |lines: &[&str]| format!("/-!\n{}\n-/\n", lines.join("\n"));
        r.commit("A.lean", &text(&sides), "a table");
        for said in both() {
            let said = said.unwrap_err();
            assert!(
                said.contains("A.lean in ")
                    && said.contains("<<<<<<< HEAD")
                    && said.contains(">>>>>>> 0123456"),
                "{said}"
            );
        }
        for inner in ["<<<<<<<<< Temporary merge branch 1", "||||||||| 0123456"] {
            r.commit("A.lean", &text(&["| a |", inner]), "one left inside");
            assert!(both().iter().all(|said| said.is_err()), "{inner}");
        }
        r.commit("A.lean", &text(&["| a |", "| b |"]), "without them");
        assert_eq!(both(), [Ok(()), Ok(())]);
        // a merge's own
        let base = git(&w, &["rev-parse", "HEAD"]);
        r.commit("b.txt", "ours\n", "ours");
        git(&w, &["checkout", "-q", "-B", "theirs", &base]);
        r.commit("b.txt", "theirs\n", "theirs");
        git(&w, &["checkout", "-q", "main"]);
        assert!(crate::git::out(&w, &["merge", "-q", "theirs"]).is_err());
        git(&w, &["add", "."]);
        git(&w, &["commit", "-q", "-m", "a merge"]);
        let said = refuse(&w, &base, "HEAD", &[]).unwrap_err();
        assert!(said.contains("b.txt in "), "{said}");
    }

    /// spec 004 FR72, FR83: every commit of a range is looked at, not its two ends: what one adds and a
    /// later one takes out would be in the history all the same (positive control: with neither).
    #[test]
    fn what_a_later_commit_takes_out_is_refused_too() {
        let r = Repo::new("history");
        let w = r.dir();
        r.commit("c.txt", "c\n", "one");
        r.commit("d.txt", "d\n", "two");
        assert!(refuse(&w, "HEAD~2", "HEAD", &[]).is_ok());
        r.commit("c.txt", &format!("on {TEST_TERM}\n"), "three");
        r.commit("c.txt", "c\n", "four");
        let e = refuse(&w, "HEAD~4", "HEAD", &[]).unwrap_err();
        assert!(e.contains("c.txt:1 in "), "{e}");
        assert!(refuse(&w, "HEAD~4", "HEAD~2", &[]).is_ok());
        git(&w, &["reset", "-q", "--hard", "HEAD~2"]);
        r.commit("A.olean", "x\n", "three");
        git(&w, &["rm", "-q", "A.olean"]);
        git(&w, &["commit", "-q", "-m", "four"]);
        let e = refuse(&w, "HEAD~4", "HEAD", &[]).unwrap_err();
        assert!(e.contains("A.olean"), "{e}");
    }

    /// spec 004 FR79, FR80, FR83: `land` asks for the approval too; and of a merge both ask what it adds itself, a file and a
    /// line of DIFFERENCES.md, one made of the two sides' among them. What its parents have needs nothing more (positive
    /// controls).
    #[test]
    fn a_merges_own_changes_are_looked_at() {
        let r = Repo::new("merge");
        let w = r.dir();
        let both = |base: &str| [check(&w, base, "HEAD", None), refuse(&w, base, "HEAD", &[])];
        r.commit(
            "DIFFERENCES.md",
            "one\ntwo\n",
            "first\n\nDifference-Approved: t, today",
        );
        let base = git(&w, &["rev-parse", "HEAD"]);
        r.commit("DIFFERENCES.md", "one\ntwo\nthree\n", "three differ");
        for said in both(&base) {
            assert!(
                said.unwrap_err()
                    .contains("without a `Difference-Approved: ")
            );
        }
        assert!(
            land(&w, "main", &[], &[])
                .unwrap_err()
                .contains("Difference-Approved")
        );
        git(&w, &["reset", "-q", "--hard", &base]);
        // Two sides, each with a line of its own that somebody approved.
        let side = |name: &str, text: &str| {
            git(&w, &["checkout", "-q", "-B", name, &base]);
            r.commit(
                "DIFFERENCES.md",
                text,
                "it differs\n\nDifference-Approved: t, today",
            );
        };
        side("theirs", "one\ntwo\ntheirs\n");
        side("ours", "ours\none\ntwo\n");
        git(&w, &["merge", "-q", "--no-edit", "theirs"]);
        assert_eq!(both(&base), [Ok(()), Ok(())]);
        let again = |file: &str, text: &str, message: &str| {
            std::fs::write(w.join(file), text).unwrap();
            git(&w, &["add", "-f", file]);
            git(&w, &["commit", "-q", "--amend", "-m", message]);
        };
        let merged = "ours\none\ntwo\ntheirs\n";
        again(
            "DIFFERENCES.md",
            &format!("{merged}of the merge\n"),
            "a merge",
        );
        for said in both(&base) {
            assert!(said.unwrap_err().contains("Difference-Approved"));
        }
        again("DIFFERENCES.md", merged, "a merge");
        again("A.olean", "x\n", "a merge");
        for said in both(&base) {
            assert!(said.unwrap_err().contains("A.olean"));
        }
        // One line of both sides, put together by hand.
        side("theirs", "one\ntwo and theirs\n");
        side("ours", "one\ntwo and ours\n");
        assert!(crate::git::out(&w, &["merge", "-q", "theirs"]).is_err());
        std::fs::write(w.join("DIFFERENCES.md"), "one\ntwo, theirs and ours\n").unwrap();
        git(&w, &["add", "."]);
        git(&w, &["commit", "-q", "-m", "a merge"]);
        assert!(refuse(&w, &base, "HEAD", &[]).is_err());
        git(
            &w,
            &[
                "commit",
                "-q",
                "--amend",
                "-m",
                "a merge\n\nDifference-Approved: t, today",
            ],
        );
        assert_eq!(both(&base), [Ok(()), Ok(())]);
    }

    /// spec 004 FR80, spec 006 FR14: `pre-push` asks a version's commits for what their messages lack, and not once more those that `main` has.
    #[test]
    fn what_main_has_is_not_asked_again_beside_a_version() {
        let r = Repo::new("mains-messages");
        let w = r.dir();
        let base = git(&w, &["rev-parse", "HEAD"]);
        r.commit("c.txt", "c\n", "fix a crash");
        let main = git(&w, &["rev-parse", "HEAD"]);
        let asked = |main| check(&w, &base, "HEAD", main);
        assert!(asked(None).unwrap_err().contains("without a `Sweep:"));
        assert_eq!(asked(Some(&main)), Ok(()));
        r.commit("d.txt", "d\n", "fix another crash");
        let own = asked(Some(&main)).unwrap_err();
        assert!(
            own.contains("another crash") && !own.contains("fix a crash"),
            "{own}"
        );
    }

    /// spec 004 FR80: a commit that adds a line to DIFFERENCES.md names who approved it and when, or
    /// waits; one that only takes lines out, and one that leaves the file alone, need no word.
    #[test]
    fn a_new_difference_needs_approval() {
        let dir = std::env::temp_dir().join(format!("slean-differences-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let git = |args: &[&str]| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            let args = [&who[..], args].concat();
            let (ok, out) = super::git(&dir, &args).unwrap();
            assert!(ok, "{args:?}: {out}");
        };
        let commit = |file: &str, text: &str, message: &str| {
            std::fs::write(dir.join(file), text).unwrap();
            git(&["add", "-A"]);
            git(&["commit", "-q", "-m", message]);
        };
        let last = || super::unapproved(&dir, "HEAD~1", "HEAD", &[]);
        git(&["init", "-q", "."]);
        commit("DIFFERENCES.md", "one\n", "first");
        commit("DIFFERENCES.md", "one\ntwo\n", "two differ");
        assert!(last().is_some_and(|w| w.contains("Difference-Approved")));
        commit(
            "DIFFERENCES.md",
            "one\ntwo\n3\n",
            "3\n\nDifference-Approved: \n",
        );
        assert!(last().is_some());
        commit(
            "DIFFERENCES.md",
            "one\ntwo\n3\n4\n",
            "4\n\nDifference-Approved: coordinator, Dec 22\n",
        );
        assert_eq!(last(), None);
        commit("DIFFERENCES.md", "one\n", "gone");
        assert_eq!(last(), None);
        commit("other.md", "x\n", "other");
        assert_eq!(last(), None);
        assert!(super::unapproved(&dir, "HEAD~5", "HEAD", &[]).is_some());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR32, spec 036 FR7: a commit's author is checked too, and the vendored Lean sources' lines
    /// and names are left out of the deny check only while `stdlib/` is, at the submitted commit, the tree of the pinned digest:
    /// a hit in any other file is still refused, and one byte changed in `stdlib/` brings its
    /// lines back under the rules.
    #[test]
    fn vendored_upstream_sources_skip_the_deny_rules_only_byte_for_byte() {
        let repo = std::env::temp_dir().join(format!("slean-deny-vendored-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&repo);
        std::fs::create_dir_all(repo.join("stdlib/src")).unwrap();
        let run = |args: &[&str]| {
            let (ok, out) = super::git(&repo, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
            out.trim().to_string()
        };
        run(&["init", "-q"]);
        run(&["config", "user.name", "t"]);
        run(&["config", "user.email", "t@t"]);
        std::fs::write(repo.join("README"), "base\n").unwrap();
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "base"]);
        let base = run(&["rev-parse", "HEAD"]);
        std::fs::write(repo.join("stdlib/src/A.lean"), "-- a Zorbled word\n").unwrap();
        std::fs::write(repo.join("notes.txt"), "zorbled too\n").unwrap();
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "vendor"]);
        let terms = vec!["zorbled".to_string()];
        let digest = crate::lean_src::tree_digest(
            crate::lean_src::files_at(&repo, "HEAD", "stdlib").unwrap(),
        );
        let hits = super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, &digest).unwrap();
        assert_eq!(hits, ["notes.txt:1"], "the vendored file is upstream's");
        let other = super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, "0").unwrap();
        assert_eq!(other.len(), 2, "{other:?}");
        std::fs::write(
            repo.join("stdlib/src/A.lean"),
            "-- a Zorbled word, edited\n",
        )
        .unwrap();
        run(&["commit", "-q", "-am", "edit"]);
        let edited =
            super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, &digest).unwrap();
        assert_eq!(
            edited.len(),
            2,
            "an edited vendored tree is checked: {edited:?}"
        );
        // Who wrote a commit is as public as what it says.
        let mine = run(&["rev-parse", "HEAD"]);
        let author = "--author=A <a@Zorbled.example>";
        run(&["commit", "-q", "--allow-empty", "-m", "an address", author]);
        let of = |tip: &str| super::range_deny_hits(&repo, &mine, tip, &[], &terms).unwrap();
        assert!(
            of("HEAD")[0].starts_with("a commit's author"),
            "{:?}",
            of("HEAD")
        );
        assert!(of(&mine).is_empty());
        let _ = std::fs::remove_dir_all(&repo);
    }

    /// spec 004 FR32: a local deny-rules file's terms (comments and blank lines left out, case
    /// ignored) are refused in a submission's added lines, file names, branch names and commit
    /// messages, each named by its place only, never by the rule or a name holding it (positive
    /// controls: no file, or a submission without the terms, refuses nothing).
    #[test]
    fn local_deny_rules_refuse_by_place_only() {
        let dir = std::env::temp_dir().join(format!("slean-deny-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let rules = dir.join("deny-terms.txt");
        assert!(super::deny_terms(&rules).is_empty());
        // spec 004 FR72: no list, or an empty one, is an error for what pushes to GitHub.
        assert!(super::terms_of(&rules).is_err());
        std::fs::write(&rules, "# nothing yet\n").unwrap();
        assert!(super::terms_of(&rules).is_err());
        std::fs::write(
            &rules,
            "# a comment\n\n  Secret_Codename_XYZ  \nother_dummy_term\n",
        )
        .unwrap();
        let terms = super::deny_terms(&rules);
        assert_eq!(super::terms_of(&rules).as_ref(), Ok(&terms));
        assert_eq!(terms, ["secret_codename_xyz", "other_dummy_term"]);
        let diff = "diff --git a/src/a.rs b/src/a.rs\n--- a/src/a.rs\n+++ b/src/a.rs\n@@ -3,0 +4,2 @@\n+let ok = 1;\n+// SECRET_CODENAME_XYZ here\ndiff --git a/notes/other_dummy_term.md b/notes/other_dummy_term.md\n--- /dev/null\n+++ b/notes/other_dummy_term.md\n@@ -0,0 +1 @@\n+other_dummy_term\n";
        let names = "src/a.rs\nnotes/other_dummy_term.md\n";
        let hits = super::deny_hits(
            &terms,
            diff,
            names,
            &["land/x"],
            "fix\n\nmentions secret_codename_xyz\n",
        );
        assert_eq!(
            hits,
            [
                "src/a.rs:5",
                "changed file #2:1",
                "the name of changed file #2",
                "a commit message (line 3 of the log)"
            ]
        );
        assert!(
            hits.iter()
                .all(|h| !h.to_lowercase().contains("codename") && !h.contains("dummy"))
        );
        // A line that begins with `++ ` (`+++ ` in the diff) is no file's name, and one with `-- ` taken out neither.
        let odd = "diff --git a/a.md b/a.md\n--- a/a.md\n+++ b/a.md\n@@ -1 +1,2 @@\n--- a list\n+++ secret_codename_xyz\n+secret_codename_xyz\n";
        assert_eq!(
            super::deny_hits(&terms, odd, "a.md\n", &[], ""),
            ["a.md:1", "a.md:2"]
        );
        let hits = super::deny_hits(&terms, "", "", &["land/secret_codename_xyz"], "");
        assert_eq!(hits, ["the branch name"]);
        assert!(
            super::deny_hits(
                &terms,
                "+++ b/x.rs\n@@ -1 +1 @@\n+fine\n",
                "x.rs\n",
                &["land/x"],
                "fine"
            )
            .is_empty()
        );
        assert!(super::deny_hits(&[], diff, names, &["land/x"], "secret_codename_xyz").is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR32: a rule in parts refuses a sentence that has them in order, close together, whatever line breaks lie between
    /// them, in an added comment and in a message; one that ends between them, or has them far apart or the other way round, isn't one.
    #[test]
    fn a_rule_in_parts_refuses_a_sentence_over_several_lines() {
        let terms = ["the wug .. gorps .. a blicket".to_string()];
        let diff = "diff --git a/a.rs b/a.rs\n--- a/a.rs\n+++ b/a.rs\n@@ -3 +4,3 @@\n-old\n+    /// Beside it the Wug, as of today,\n+    /// gorps\n+    /// a blicket.\n@@ -9,0 +12,2 @@\n+// the wug\n+fn f() {}\n";
        let at = |diff: &str, message: &str| super::deny_hits(&terms, diff, "a.rs\n", &[], message);
        assert_eq!(at(diff, ""), ["a.rs:4"]);
        let message =
            "xtask: a subject\n\nA line before. The\nwug gorps, now and then, a\nblicket\n";
        assert_eq!(at("", message), ["a commit message (line 3 of the log)"]);
        let far = "x".repeat(81);
        for right in [
            "the wug is here. it gorps a blicket",
            "| the wug | gorps a blicket |",
            "a blicket gorps the wug",
            "the wug gorps",
            &format!("the wug {far} gorps a blicket"),
        ] {
            assert!(at("", right).is_empty(), "{right}");
        }
        // (its second `gorps` is near enough to both)
        let sixty = "x".repeat(60);
        let twice = format!("the wug gorps {sixty} gorps {sixty} a blicket");
        assert_eq!(at("", &twice).len(), 1);
        // (two in one line are one place)
        let twice = "the wug gorps a blicket, the wug gorps a blicket";
        assert_eq!(at("", twice).len(), 1);
    }

    /// spec 035 FR35: `pre-push` refuses a bug-fix commit of the kernel crates (engines/slean-kernel,
    /// ports/slean-kernel-lean) without a `Soundness-Fix:` line naming the issue it fixes or
    /// `none`; other commits need none.
    #[test]
    fn kernel_bug_fixes_say_whether_they_fix_soundness() {
        assert!(super::touches_kernel(
            "README.md\nengines/slean-kernel/src/tc.rs\n"
        ));
        assert!(super::touches_kernel("ports/slean-kernel-lean/src/lib.rs"));
        assert!(!super::touches_kernel(
            "engines/slean-kernel-x/src/lib.rs\nREADME.md"
        ));
        let c = |msg: &str| vec![("deadbeef".to_string(), msg.to_string())];
        assert_eq!(
            super::missing_soundness_commits(&c("slean-kernel: fix a binder\n\nSweep: x\n")).len(),
            1
        );
        assert_eq!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix:  \n")).len(),
            1
        );
        assert!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix: #30\n"))
                .is_empty()
        );
        assert!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix: none\n"))
                .is_empty()
        );
        assert!(super::missing_soundness_commits(&c("slean-kernel: faster binders")).is_empty());
    }

    /// spec 035 FR35: a trailer names its fix by a word that a release can look for on each version.
    #[test]
    fn a_fix_is_named_by_a_word_that_can_be_looked_for() {
        let says = |line: &str| {
            super::unreadable_fix(&format!("slean: fix\n\n{line}\nSweep: x\n")).is_some()
        };
        for right in [
            "Soundness-Fix: none",
            "Soundness-Fix: none (a tactic says less)",
            "Soundness-Fix: #30",
            "Soundness-Fix: #30 (the second way in)",
            "Soundness-Fix: S-step-order",
            "Soundness-Fix: names-of-lean's-in-a-library",
            "Soundness-Fix: panic-position-4.37 (why)",
            "It has no such line, `Soundness-Fix: none: x` in a sentence.",
            // (no release looks for these: a sentence says more)
            "Correctness-Fix: `whnf` looks for what a definition unfolds to in Meta's cache as Lean does",
        ] {
            assert!(!says(right), "{right}");
        }
        for wrong in [
            "Soundness-Fix: none: a definition is refused, none is compiled otherwise",
            "Soundness-Fix: none, but see below",
            "Soundness-Fix: none.",
            "Soundness-Fix: #",
            "Soundness-Fix: `Expr`'s default in `Sym.Arith`",
            "Soundness-Fix: an option that holds a value of another type",
            "Soundness-Fix:",
        ] {
            assert!(says(wrong), "{wrong}");
        }
    }

    /// spec 006 FR14: `pre-push` refuses non-doc bug-fix commits (`fix`/`bug`/`regression`/`crash`/
    /// `leak`/`panic`/`deadlock` and inflections, matched as whole words) lacking a non-empty
    /// `Sweep:` line, and accepts them once `Sweep:` is present as well as non-bug-fix commits
    /// (including words containing `fix` as a substring like `prefix`/`fixture`) and doc-only
    /// commits.
    #[test]
    fn bug_fix_submissions_require_a_sweep_line() {
        for kw in [
            "fix",
            "fixes",
            "fixed",
            "bug",
            "regression",
            "crash",
            "leak",
            "panic",
            "deadlock",
        ] {
            let commits = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp"),
                false,
            )];
            let missing = super::missing_sweep_commits(&commits);
            assert_eq!(missing.len(), 1, "keyword {kw} must require Sweep:");
            let with_empty = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp\n\nSweep:   \n"),
                false,
            )];
            assert_eq!(
                super::missing_sweep_commits(&with_empty).len(),
                1,
                "empty Sweep: must still be refused for {kw}"
            );
            let with_sweep = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp\n\nSweep: audited all 9 sibling sites"),
                false,
            )];
            assert!(
                super::missing_sweep_commits(&with_sweep).is_empty(),
                "non-empty Sweep: must satisfy {kw}"
            );
        }
        // Whole-word matching: substring words (`prefix`, `suffix`, `fixture`) and doc-only commits
        // do not require `Sweep:`.
        let ok = vec![
            (
                "1111111".to_string(),
                "slean-lake: add prefix and suffix fixture helper".to_string(),
                false,
            ),
            (
                "2222222".to_string(),
                "perf/OPPORTUNITIES (docs only): note fix candidate".to_string(),
                true,
            ),
        ];
        assert!(super::missing_sweep_commits(&ok).is_empty());
    }
}
