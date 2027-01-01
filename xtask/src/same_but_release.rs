//! `cargo xtask same-but-release` (spec 036 FR15): a patch release whose official Lean has the sources of the one before is a branch of its own
//! here that has other values alone: which release it is, and what that bundles. What was found of the one's answers then holds for the other,
//! and [`crate::checks::releasable`] asks this before it takes that.

use crate::git::out as git;
use quote::ToTokens as _;
use std::path::Path;

pub const USAGE: &str = "  same-but-release OTHER [COMMIT]
      Whether COMMIT (default: HEAD) differs from the commit OTHER, of the Lean release whose answers it has (`ANSWERS_AS`), in the values that
      name a release and in nothing else (spec 036 FR15): says each value that differs, or everything else that does. (What's written
      down of each version by itself, `merged-away.tsv` and `answered-by-hand.txt`, may be another, and so may a table's comments.)
";

/// The two files that a release's values are in.
pub(crate) const VALUES: &str = "engines/slean-base/src/lean_release.rs";
pub(crate) const HEADER: &str = "engines/slean-rt/include/lean/version.h";

/// What is written down of each version by itself, and no check's answer goes by: what its last merge left away, and the random programs whose
/// two answers somebody compared by hand, a line for each version's own number. (A landing reads them itself: [`crate::land`].)
pub(crate) const SAID_OF_EACH: [&str; 2] = [
    "specs/036-multi-version-compat/merged-away.tsv",
    "xtask/data/answered-by-hand.txt",
];

/// Whether `file` is a table of the specs that has other comments at `commit` than at `other` and nothing else: a version's own table says in its
/// first lines whose it is.
fn has_other_comments_alone(root: &Path, other: &str, commit: &str, file: &str) -> bool {
    let lines = |at: &str| {
        let text = git(root, &["show", &format!("{at}:{file}")]).ok()?;
        let its = text.lines().filter(|l| !l.starts_with('#'));
        Some(its.map(str::to_string).collect::<Vec<_>>())
    };
    let is_table = file.starts_with("specs/") && file.ends_with(".tsv");
    is_table && lines(other).is_some_and(|its| Some(its) == lines(commit))
}

/// The constants of [`VALUES`] that may be others: which release it is, whose answers it has, and the library that it bundles beside. (Not the
/// two other numbers of its version, nor CaDiCaL's, which slean itself is.)
const MAY_DIFFER: [&str; 11] = [
    "VERSION",
    "PATCH",
    "TAG",
    "GITHASH",
    "TOOLCHAIN",
    "TOOLCHAIN_FILE",
    "MANUAL_ROOT",
    "MATHLIB",
    "OPENSSL",
    "LIBUV",
    "ANSWERS_AS",
];

/// What is no comment in `text`, [`VALUES`] of a commit: each item's text, a constant that may be another by its name with its value apart.
fn items(text: &str) -> Result<Vec<(String, Option<String>)>, String> {
    let file = syn::parse_file(text).map_err(|e| format!("{VALUES}: {e}"))?;
    let no_words = |attrs: &mut Vec<syn::Attribute>| attrs.retain(|a| !a.path().is_ident("doc"));
    let item = |item: syn::Item| {
        let syn::Item::Const(mut c) = item else {
            return (item.to_token_stream().to_string(), None);
        };
        no_words(&mut c.attrs);
        let whole = c.to_token_stream().to_string();
        let value = c.expr.to_token_stream().to_string();
        match MAY_DIFFER.iter().any(|n| c.ident == n) {
            true => (whole.replacen(&value, "_", 1), Some(value)),
            false => (whole, None),
        }
    };
    Ok(file.items.into_iter().map(item).collect())
}

/// The value of the constant `name` in `text`, [`VALUES`] of a commit, where it's a text or a name.
fn value_of(text: &str, name: &str) -> Option<String> {
    let start = format!("pub const {name}: &str = ");
    let line = text.lines().find_map(|l| l.strip_prefix(&start))?;
    Some(line.trim_end_matches(';').trim_matches('"').to_string())
}

/// The release whose answers the one of `text`, [`VALUES`] of a commit, has.
fn answers_as(text: &str) -> Option<String> {
    let said = value_of(text, "ANSWERS_AS")?;
    match said.as_str() {
        "VERSION" => value_of(text, "VERSION"),
        _ => Some(said),
    }
}

/// The values in which `commit` differs from `other`, a commit of the release whose answers it has, or an error with everything else in
/// which it does.
pub(crate) fn values(root: &Path, other: &str, commit: &str) -> Result<Vec<String>, String> {
    let read = |at: &str, file: &str| git(root, &["show", &format!("{at}:{file}")]);
    let (before, after) = (read(other, VALUES)?, read(commit, VALUES)?);
    let version = |text: &str| value_of(text, "VERSION").ok_or(format!("{VALUES}: no version"));
    let (old, new) = (version(&before)?, version(&after)?);
    if old == new || answers_as(&after).as_ref() != Some(&old) {
        return Err(format!(
            "Lean {new} has the answers of its own release, and not those of {old}"
        ));
    }
    let mut wrong: Vec<String> = git(root, &["diff", "--name-only", other, commit])?
        .lines()
        .filter(|f| ![VALUES, HEADER].contains(f) && !SAID_OF_EACH.contains(f))
        .filter(|f| !has_other_comments_alone(root, other, commit, f))
        .map(str::to_string)
        .collect();
    let (theirs, ours) = (items(&before)?, items(&after)?);
    let mut values = vec![];
    if theirs.len() != ours.len() {
        wrong.push(format!(
            "{VALUES}: {} items, not {}",
            ours.len(),
            theirs.len()
        ));
    }
    for ((a, was), (b, is)) in theirs.iter().zip(&ours) {
        if a != b {
            wrong.push(format!("{VALUES}: `{b}`, not `{a}`"));
        } else if let (Some(was), Some(is)) = (was, is)
            && was != is
        {
            values.push(format!("{}: {is}, not {was}", b.replace(" = _ ;", "")));
        }
    }
    // (the header is the one that a release of that version gets)
    for (at, version) in [(other, &old), (commit, &new)] {
        let made = crate::release_src::slean_version_h(version)?;
        if read(at, HEADER)?.trim_end() != made.trim_end() {
            wrong.push(format!("{HEADER} at {at}: not Lean {version}'s"));
        }
    }
    match &wrong[..] {
        [] => Ok(values),
        _ => Err(format!(
            "{} differs from {} in more than the values of its release: {}",
            &commit[..commit.len().min(12)],
            &other[..other.len().min(12)],
            wrong.join("; ")
        )),
    }
}

/// The commit of `there`, of the Lean release `answers`, that `commit` differs from in its release's values alone, and that's published
/// ([`crate::checks::is_published`]): what was found of any other is there for whoever has this clone alone.
pub(crate) fn twin<'a>(
    root: &Path,
    commit: &str,
    answers: &str,
    there: impl IntoIterator<Item = &'a String>,
) -> Result<&'a String, String> {
    let its = there.into_iter().filter(|c| {
        crate::land::lean_of(root, c).as_deref() == Some(answers) && values(root, c, commit).is_ok()
    });
    let mut hidden = None;
    for c in its {
        if crate::checks::is_published(root, c) {
            return Ok(c);
        }
        hidden = Some(c);
    }
    Err(match hidden {
        Some(c) => format!(
            "{}, Lean {answers}'s, differs from this one in its release's values alone and has records, but it's on none of origin's published branches (`main` and `lean-*`)",
            &c[..12]
        ),
        None => format!(
            "no commit of Lean {answers}'s has records and differs from this one in its release's values alone (`same-but-release`)"
        ),
    })
}

/// spec 035 FR29: whether a profile that was trained on the sources of the key `of` is one for the tree at `root`, whose key is `sources`: its
/// own, or that of the release whose answers this one has, from a commit not far below that differs in its release's values alone.
pub(crate) fn is_trained_for(root: &Path, of: &str, sources: &str) -> bool {
    use slean_base::lean_release::{ANSWERS_AS, VERSION};
    of == sources || (ANSWERS_AS != VERSION && is_of_the_one_before(root, of, sources))
}

/// [`is_trained_for`] of a release that has another's answers.
fn is_of_the_one_before(root: &Path, of: &str, sources: &str) -> bool {
    let key = |commit: &str| crate::util::source_key_of(root, commit).ok();
    // (a tree with a change that isn't committed is another release's as little as its own)
    if key("HEAD").as_deref() != Some(sources) {
        return false;
    }
    let below = git(root, &["rev-list", "-n20", "HEAD^@"]).unwrap_or_default();
    let found = below.lines().find(|c| key(c).as_deref() == Some(of));
    found.is_some_and(|c| values(root, c, "HEAD").is_ok())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &[])?;
    args.check(&[])?;
    let root = crate::util::repo_root();
    let of = |at: &str| {
        git(
            &root,
            &["rev-parse", "--verify", &format!("{at}^{{commit}}")],
        )
    };
    let (other, commit) = match &args.positional[..] {
        [other] => (of(other)?, of("HEAD")?),
        [other, commit] => (of(other)?, of(commit)?),
        _ => return Err(format!("same-but-release: OTHER [COMMIT]\n{USAGE}")),
    };
    let values = values(&root, &other, &commit)?;
    println!("{commit} is {other} but for these values:");
    values.iter().for_each(|v| println!("  {v}"));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commits::tests::{Repo, git as run_git};

    /// [`VALUES`] of a release, with a sentence of its own in the comments.
    fn text(version: &str, answers_as: &str, cadical: &str) -> String {
        let patch = version.rsplit('.').next().unwrap();
        format!(
            "//! The release {version}.\n\n/// `Lean (version {version}, …)`.\npub const VERSION: &str = \"{version}\";\npub const MINOR: usize = 1;\n\
             pub const PATCH: usize = {patch};\npub const CADICAL: &str = \"{cadical}\";\npub const ANSWERS_AS: &str = {answers_as};\n"
        )
    }

    /// spec 036 FR15: a commit whose release has the answers of the one before is that one's but for its values; one with another file changed, a
    /// value that says more than which release it is, another item, the header of another version, or answers of its own isn't. Comments may
    /// be others, those of a table too, and what's written down of each version by itself.
    #[test]
    fn a_patch_release_differs_in_its_values_alone() {
        let r = Repo::new("same-but-release");
        let w = r.dir();
        let head = || run_git(&w, &["rev-parse", "HEAD"]);
        let header = |v: &str| crate::release_src::slean_version_h(v).unwrap();
        r.commit("a.rs", "a\n", "a program");
        let (table, line) = ("specs/006-rules/its.1.tsv", "a\t1\n");
        let of_table = |version: &str, line: &str| format!("# {version}'s own\n{line}# more\n");
        r.commit(table, &of_table("4.1.0", line), "a table");
        r.commit(HEADER, &header("4.1.0"), "a header");
        r.commit(VALUES, &text("4.1.0", "VERSION", "3"), "a release");
        let before = head();
        let own = "\"4.1.0\"";
        let after = |values: &str, version: &str| {
            run_git(&w, &["reset", "-q", "--hard", &before]);
            std::fs::write(w.join(HEADER), header(version)).unwrap();
            r.commit(VALUES, values, "another release");
            head()
        };
        let right = after(&text("4.1.1", own, "3"), "4.1.1");
        let said = values(&w, &before, &right).unwrap();
        let names: Vec<&str> = said.iter().map(|l| l.split(':').next().unwrap()).collect();
        let of = |name: &str| format!("pub const {name} ");
        assert_eq!(
            names,
            ["VERSION", "PATCH", "ANSWERS_AS"].map(of),
            "{said:?}"
        );
        assert!(said[1].ends_with(": 1, not 0"), "{said:?}");
        let why = |commit: &str| values(&w, &before, commit).unwrap_err();

        for its_own in SAID_OF_EACH {
            r.commit(its_own, "its own\n", "a line of this version's own");
        }
        assert_eq!(values(&w, &before, &head()).unwrap(), said);
        // (the published tool refused 1.29.0 of Lean 4.37.1 for the first line of `one-answer.37.tsv`)
        r.commit(table, &of_table("4.1.1", line), "whose table it is");
        assert_eq!(values(&w, &before, &head()).unwrap(), said);
        r.commit(table, &of_table("4.1.1", "a\t2\n"), "a line of it");
        assert!(why(&head()).ends_with("its.1.tsv"), "{}", why(&head()));
        r.commit(table, &of_table("4.1.1", line), "as it was");
        r.commit("b.tsv", "# a comment\n", "no table of the specs");
        assert!(why(&head()).ends_with("b.tsv"), "{}", why(&head()));
        run_git(&w, &["rm", "-q", "b.tsv"]);
        run_git(&w, &["commit", "-q", "-m", "gone"]);
        r.commit("a.rs", "b\n", "another program");
        assert!(why(&head()).ends_with("release: a.rs"), "{}", why(&head()));
        let solver = after(&text("4.1.1", own, "4"), "4.1.1");
        assert!(why(&solver).contains("CADICAL"), "{}", why(&solver));
        let more = text("4.1.1", own, "3") + "pub fn f() {}\n";
        let more = after(&more, "4.1.1");
        assert!(why(&more).contains("6 items, not 5"), "{}", why(&more));
        let header = after(&text("4.1.1", own, "3"), "4.1.2");
        assert!(why(&header).contains("version.h"), "{}", why(&header));
        let own_answers = after(&text("4.1.1", "VERSION", "3"), "4.1.1");
        assert!(why(&own_answers).contains("its own release"));
        assert!(values(&w, &before, &before).is_err());
        assert!(values(&w, &right, &before).is_err(), "the other way round");

        // a profile of the one's sources is one for the other, and not once a program is another, or a change isn't committed
        let of = |commit: &str| crate::util::source_key_of(&w, commit).unwrap();
        let here = || crate::util::source_key(&w).unwrap();
        run_git(&w, &["reset", "-q", "--hard", &right]);
        assert_eq!(of("HEAD"), here());
        let first = of(&before);
        assert_ne!(first, here());
        assert!(is_of_the_one_before(&w, &first, &here()));
        assert!(!is_of_the_one_before(&w, "0123456789abcdef", &here()));
        std::fs::write(w.join(HEADER), "changed").unwrap();
        assert!(!is_of_the_one_before(&w, &first, &here()));
        run_git(&w, &["reset", "-q", "--hard", &right]);
        r.commit("engines/a/src/lib.rs", "b\n", "another program");
        assert!(!is_of_the_one_before(&w, &first, &here()));
        assert!(is_trained_for(&w, &here(), &here()));
        assert!(!is_trained_for(&w, "0123456789abcdef", &here()));
    }
}
