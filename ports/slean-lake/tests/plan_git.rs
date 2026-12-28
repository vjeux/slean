//! spec 031 FR107: the plan cache's git observations. The module is std only (and slean-base's
//! stamps) and included here on its own, so these tests need no Lean runtime. (Windows has neither the links nor the
//! modes of files that they make.)
#![cfg(unix)]

#[allow(dead_code)]
#[path = "../src/plan/git.rs"]
mod git;

use slean_base::file::FileId;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Where one kind of repository is made: a directory, its home directory and a repository to clone, of
/// three commits, each with a branch and a tag.
struct Place {
    root: PathBuf,
    home: PathBuf,
}

/// Git's answers to the three queries of a load.
type Answers = [Option<String>; 3];

impl Place {
    fn new(root: PathBuf) -> Place {
        let _ = std::fs::remove_dir_all(&root);
        let home = root.join("home");
        let p = Place { root, home };
        p.write(
            "home/.gitconfig",
            "[user]\n\tname = t\n\temail = t@t\n[commit]\n\tgpgsign = false\n[protocol \"file\"]\n\tallow = always\n",
        );
        p.write("shown", "cat \"$1\"\n");
        p.write(
            "home/more.cfg",
            "[url \"https://more/\"]\n\tinsteadOf = gh:\n",
        );
        p.run("up", &["init", "-q", "-b", "main", "."]);
        for n in ["one", "two", "three"] {
            p.write("up/f", &format!("{n}\n"));
            p.write("up/sub/g", "g\n");
            p.run("up", &["add", "."]);
            p.run("up", &["commit", "-q", "-m", n]);
            p.run("up", &["branch", n]);
            p.run("up", &["tag", "-a", "-m", n, &format!("v{n}")]);
        }
        p
    }

    fn write(&self, at: &str, text: &str) {
        let f = self.root.join(at);
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, text).unwrap();
    }

    fn append(&self, at: &str, text: &str) {
        let old = std::fs::read_to_string(self.root.join(at)).unwrap_or_default();
        self.write(at, &format!("{old}{text}"));
    }

    /// `git args` in the directory `at`: whether it succeeded, and its trimmed output.
    fn git(&self, at: &Path, args: &[&str]) -> (bool, String) {
        let o = Command::new("git")
            .args(args)
            .current_dir(at)
            .env("HOME", &self.home)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("git");
        (
            o.status.success(),
            String::from_utf8_lossy(&o.stdout).trim().to_string(),
        )
    }

    fn try_run(&self, at: &str, args: &[&str]) -> bool {
        let at = self.root.join(at);
        std::fs::create_dir_all(&at).unwrap();
        self.git(&at, args).0
    }

    fn run(&self, at: &str, args: &[&str]) {
        assert!(self.try_run(at, args), "git {args:?} in {at}");
    }

    /// The repository `r`, a clone made with `more`.
    fn clone(&self, more: &[&str]) {
        let up = self.root.join("up").to_string_lossy().into_owned();
        let mut args = vec!["clone", "-q"];
        args.extend(more);
        args.extend([up.as_str(), "r"]);
        self.run("", &args);
    }

    /// [`Place::clone`], its configuration followed by `text`.
    fn configured(&self, text: &str) {
        self.clone(&[]);
        if text.contains("url = gh:") {
            self.run("r", &["config", "--unset-all", "remote.origin.url"]);
        }
        self.append("r/.git/config", text);
    }

    fn answers(&self, repo: &Path) -> Answers {
        let answer = |args: &[&str]| {
            let (ok, out) = self.git(repo, args);
            ok.then_some(out)
        };
        [
            answer(&["remote", "get-url", "origin"]),
            answer(&["rev-parse", "--verify", "--end-of-options", "HEAD"]),
            answer(&["diff", "--exit-code", "HEAD"]).map(|_| String::new()),
        ]
    }
}

/// Whether a plan can hold the answers of a kind of repository.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Plain,
    /// As long as no tracked file differs from `HEAD`.
    WhileNoneDiffers,
    Other,
}
use Kind::{Other, Plain, WhileNoneDiffers};

impl Kind {
    /// How many times of `n` changes, one after another, a plan has to hold them at least.
    fn least(self, n: usize) -> usize {
        match self {
            Plain => n / 2,
            WhileNoneDiffers => n / 3,
            Other => 0,
        }
    }
}

/// A configuration with programs for all files and for some, each a file `shown` beside the repository.
const SHOWN: &str = "[diff]\n\texternal = sh ../shown\n[diff \"mine\"]\n\ttextconv = sh ../shown\n\tcommand = sh ../shown\n";

/// The kinds of repository, each made as the directory `r` of a place.
const KINDS: &[(&str, Kind, fn(&Place))] = &[
    ("a clone", Plain, |p| p.clone(&[])),
    ("packed references", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["pack-refs", "--all", "--prune"]);
    }),
    ("a symbolic reference to a symbolic one", Plain, |p| {
        p.clone(&[]);
        p.run(
            "r",
            &["symbolic-ref", "refs/heads/alias", "refs/heads/main"],
        );
        p.run("r", &["symbolic-ref", "HEAD", "refs/heads/alias"]);
    }),
    ("a detached HEAD", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["checkout", "-q", "--detach", "HEAD~1"]);
    }),
    ("a clone at a tag", Plain, |p| {
        p.clone(&["--branch", "vtwo"])
    }),
    ("an unborn branch", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["checkout", "-q", "--orphan", "new"]);
    }),
    ("a shallow clone", Plain, |p| {
        p.clone(&["--depth", "1", "--no-local"]);
    }),
    ("a partial clone", Plain, |p| {
        p.clone(&["--filter=blob:none", "--no-local"]);
    }),
    ("a repository with a linked worktree", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["worktree", "add", "-q", "../linked", "one"]);
    }),
    ("a repository in the middle of a rebase", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["checkout", "-q", "-b", "side", "HEAD~2"]);
        p.write("r/f", "another\n");
        p.run("r", &["commit", "-qam", "side"]);
        assert!(!p.try_run("r", &["rebase", "main"]));
    }),
    ("a repository in the middle of a merge", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["checkout", "-q", "-b", "side", "HEAD~2"]);
        p.write("r/f", "another\n");
        p.run("r", &["commit", "-qam", "side"]);
        assert!(!p.try_run("r", &["merge", "main"]));
    }),
    ("a repository in the middle of a bisection", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["bisect", "start", "HEAD", "HEAD~2"]);
    }),
    ("a branch and a tag named HEAD", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["update-ref", "refs/heads/HEAD", "HEAD~2"]);
        p.run("r", &["update-ref", "refs/tags/HEAD", "HEAD~2"]);
    }),
    ("a replaced commit", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["replace", "HEAD", "HEAD~2"]);
    }),
    ("a file with another name than UTF-8's", Plain, |p| {
        use std::os::unix::ffi::OsStrExt as _;
        p.clone(&[]);
        let name = std::ffi::OsStr::from_bytes(b"\xff\xfe");
        std::fs::write(p.root.join("r").join(name), "x\n").unwrap();
        p.run("r", &["add", "."]);
        p.run("r", &["commit", "-q", "-m", "x"]);
    }),
    ("a rewritten URL", Plain, |p| {
        p.configured("[remote \"origin\"]\n\turl = gh:a/b\n[include]\n\tpath = ~/more.cfg\n");
    }),
    ("an include that is not there yet", Plain, |p| {
        p.configured("[remote \"origin\"]\n\turl = gh:a/b\n[include]\n\tpath = ../later.cfg\n");
    }),
    ("an include on its header's line", Plain, |p| {
        p.configured(
            "[remote \"origin\"]\n\turl = gh:a/b\n[include] path = \"../later.cfg\" # a word\n",
        );
    }),
    ("an include under a condition that holds", Plain, |p| {
        p.configured(
            "[remote \"origin\"]\n\turl = gh:a/b\n[includeIf \"gitdir:**\"]\n\tpath = ~/more.cfg\n",
        );
    }),
    ("an include under a condition that does not", Plain, |p| {
        p.configured(
            "[remote \"origin\"]\n\turl = gh:a/b\n[includeIf \"onbranch:side\"]\n\tpath = ~/more.cfg\n",
        );
    }),
    ("an include of an include", Plain, |p| {
        p.write("home/first.cfg", "[include]\n\tpath = later/second.cfg\n");
        p.configured("[remote \"origin\"]\n\turl = gh:a/b\n[include]\n\tpath = ~/first.cfg\n");
    }),
    ("the list of URLs emptied", Plain, |p| {
        p.configured("[remote \"origin\"]\n\turl =\n\turl = second\n");
    }),
    ("an origin in .git/remotes", Plain, |p| {
        p.clone(&[]);
        p.run("r", &["remote", "remove", "origin"]);
        p.write("r/.git/remotes/origin", "URL: of-the-file\n");
    }),
    ("attributes of the configuration's", Plain, |p| {
        p.configured("[core]\n\tattributesFile = ~/attributes\n");
    }),
    (
        "programs that show how files differ, and none does",
        WhileNoneDiffers,
        |p| p.configured(SHOWN),
    ),
    (
        "one that shows some files, and none differs",
        WhileNoneDiffers,
        |p| {
            p.configured("[diff \"mine\"]\n\ttextconv = sh ../shown\n");
            p.write("r/.git/info/attributes", "f diff=mine\n");
        },
    ),
    // Those whose answers depend on more.
    (
        "programs that show how files differ, and one does",
        Other,
        |p| {
            p.configured(SHOWN);
            p.write("r/f", "changed\n");
        },
    ),
    ("attributes out of a tree", Other, |p| {
        p.configured("[attr]\n\ttree = one\n");
    }),
    ("a branch whose HEAD is a link", Other, |p| {
        p.clone(&[]);
        std::fs::remove_file(p.root.join("r/.git/HEAD")).unwrap();
        std::os::unix::fs::symlink("refs/heads/main", p.root.join("r/.git/HEAD")).unwrap();
    }),
    ("references in tables", Other, |p| {
        // (from git 2.45 on; before, there are none)
        let up = p.root.join("up").to_string_lossy().into_owned();
        if !p.try_run("", &["clone", "-q", "--ref-format=reftable", &up, "r"]) {
            p.clone(&["--shared"]);
        }
    }),
    ("a SHA-256 repository", Other, |p| {
        p.run("r", &["init", "-q", "--object-format=sha256", "."]);
        p.write("r/f", "one\n");
        p.run("r", &["add", "f"]);
        p.run("r", &["commit", "-q", "-m", "one"]);
        p.run("r", &["remote", "add", "origin", "elsewhere"]);
    }),
    ("a clone with alternates", Other, |p| p.clone(&["--shared"])),
    ("a git directory elsewhere", Other, |p| {
        p.clone(&["--separate-git-dir=elsewhere"]);
    }),
    ("a linked worktree", Other, |p| {
        p.run("up", &["worktree", "add", "-q", "../r", "one"]);
    }),
    ("a submodule", Other, |p| {
        p.run("", &["clone", "-q", "up", "super"]);
        p.run("super", &["submodule", "--quiet", "add", "../up", "sub2"]);
        std::os::unix::fs::symlink("super/sub2", p.root.join("r")).unwrap();
    }),
    ("a repository with a submodule", Other, |p| {
        p.clone(&[]);
        p.run("r", &["submodule", "--quiet", "add", "../up", "sub2"]);
        p.run("r", &["commit", "-q", "-m", "sub2"]);
    }),
    ("a configuration of the worktree's own", Other, |p| {
        p.clone(&[]);
        p.run("r", &["config", "extensions.worktreeConfig", "true"]);
        p.run(
            "r",
            &[
                "config",
                "--worktree",
                "remote.origin.url",
                "of-the-worktree",
            ],
        );
    }),
    ("a working tree elsewhere", Other, |p| {
        p.clone(&[]);
        p.run("", &["clone", "-q", "up", "tree"]);
        p.run("r", &["config", "core.worktree", "../../tree"]);
    }),
    ("a split index", Other, |p| {
        p.clone(&[]);
        p.run("r", &["update-index", "--split-index"]);
    }),
    ("a filter", Other, |p| {
        p.clone(&[]);
        p.write("r/.gitattributes", "f filter=mine\n");
    }),
    ("an extension git does not know", Other, |p| {
        p.clone(&[]);
        p.run("r", &["config", "core.repositoryformatversion", "1"]);
        p.run("r", &["config", "extensions.nobodyKnows", "true"]);
    }),
    ("a configuration git refuses", Other, |p| {
        p.configured("[core\n");
    }),
    ("an include of another user's", Other, |p| {
        p.configured("[include]\n\tpath = ~root/none.cfg\n");
    }),
];

/// What can change with a repository, its user's files and what they name.
const CHANGES: &[(&str, fn(&Place))] = &[
    ("nothing", |_| {}),
    ("a file written", |p| p.write("r/f", "changed\n")),
    ("what a program of the user's shows of it", |p| {
        p.write("shown", "echo the same\n");
    }),
    ("and written back", |p| {
        p.try_run("r", &["checkout", "-q", "HEAD", "--", "f"]);
    }),
    ("a file's mode", |p| {
        use std::os::unix::fs::PermissionsExt as _;
        let f = std::fs::File::open(p.root.join("r/f")).unwrap();
        f.set_permissions(std::fs::Permissions::from_mode(0o755))
            .unwrap();
    }),
    ("and back", |p| {
        use std::os::unix::fs::PermissionsExt as _;
        let f = std::fs::File::open(p.root.join("r/f")).unwrap();
        f.set_permissions(std::fs::Permissions::from_mode(0o644))
            .unwrap();
    }),
    ("a commit of nothing", |p| {
        p.try_run("r", &["commit", "-q", "--allow-empty", "-m", "empty"]);
    }),
    ("a reference moved", |p| {
        p.try_run("r", &["update-ref", "HEAD", "HEAD~1"]);
    }),
    ("a branch moved by its name", |p| {
        p.try_run("r", &["update-ref", "refs/heads/main", "HEAD~1"]);
    }),
    ("references packed", |p| {
        p.try_run("r", &["pack-refs", "--all", "--prune"]);
    }),
    ("and moved", |p| {
        p.try_run("r", &["update-ref", "HEAD", "HEAD~1"]);
    }),
    ("a commit replaced", |p| {
        p.try_run("r", &["replace", "-f", "HEAD", "HEAD~1"]);
    }),
    ("its replacement gone", |p| {
        p.try_run("r", &["replace", "-d", "HEAD"]);
    }),
    ("a file it includes", |p| {
        p.write(
            "r/later.cfg",
            "[url \"https://later/\"]\n\tinsteadOf = gh:\n",
        );
    }),
    ("another", |p| {
        p.write(
            "home/later/second.cfg",
            "[url \"https://second/\"]\n\tinsteadOf = gh:a\n",
        );
    }),
    ("the user's configuration", |p| {
        p.append(
            "home/.gitconfig",
            "[url \"https://user/\"]\n\tinsteadOf = /\n",
        );
    }),
    ("the user's other one", |p| {
        p.write(
            "home/.config/git/config",
            "[url \"https://xdg/\"]\n\tinsteadOf = gh:a/\n",
        );
    }),
    ("another branch", |p| {
        p.try_run("r", &["checkout", "-q", "-f", "-B", "side"]);
    }),
    ("another URL", |p| {
        p.try_run(
            "r",
            &["config", "--replace-all", "remote.origin.url", "gh:c/d"],
        );
    }),
    ("an older kind of remote", |p| {
        // (no directory in some of them)
        let at = p.root.join("r/.git/branches");
        let _ = std::fs::create_dir_all(&at);
        let _ = std::fs::write(at.join("origin"), "of-branches\n");
    }),
    ("a directory's place taken by a link", |p| {
        let _ = std::fs::rename(p.root.join("r/sub"), p.root.join("r/moved"));
        let _ = std::os::unix::fs::symlink("moved", p.root.join("r/sub"));
    }),
    ("the git directory's objects gone", |p| {
        let _ = std::fs::rename(p.root.join("r/.git/objects"), p.root.join("objects"));
    }),
    ("the git directory gone", |p| {
        let _ = std::fs::remove_dir_all(p.root.join("r/.git"));
    }),
];

/// What is wrong with the kind `(name, kind, make)`, made in a place of its own; this process's home is
/// the place's.
fn unseen(place: &Place, (name, kind, make): &(&str, Kind, fn(&Place))) -> Vec<String> {
    make(place);
    let repo = place.root.join("r");
    let mut wrong = Vec::new();
    let mut bounded = 0;
    for (i, (what, change)) in CHANGES.iter().enumerate() {
        let before = place.answers(&repo);
        let observed = git::inputs(std::slice::from_ref(&repo));
        if i == 0 && observed.is_ok() != (*kind != Other) {
            wrong.push(format!("{name}: {:?}", observed.as_ref().map(Vec::len)));
        }
        // A file system's clock moves every few milliseconds.
        std::thread::sleep(std::time::Duration::from_millis(12));
        change(place);
        let Ok(observed) = observed else { continue };
        bounded += 1;
        let after = place.answers(&repo);
        let holds = observed.iter().all(|(path, follow, stamp)| {
            use std::os::unix::ffi::OsStrExt as _;
            FileId::at(Path::new(std::ffi::OsStr::from_bytes(path)), *follow) == *stamp
        });
        if before != after && holds {
            wrong.push(format!(
                "{name}, {what}: {before:?} became {after:?}, unseen"
            ));
        }
    }
    if bounded < kind.least(CHANGES.len()) {
        wrong.push(format!(
            "{name}: bounded only {bounded} times of {}",
            CHANGES.len()
        ));
    }
    wrong
}

/// spec 031 FR107: whatever changes git's answers about a repository, of any kind, changes a file the plan
/// observes, or the plan holds no answer about that repository. Red first: a repository whose references are
/// in tables or lead to one another, which replaces a commit, or with another working tree, a filter or
/// another repository's objects was taken for a plain one.
#[test]
fn no_change_of_git_s_answers_goes_unseen() {
    const KIND: &str = "KIND_OF_REPOSITORY";
    if let Ok(which) = std::env::var(KIND) {
        let (i, root) = which.split_once(':').unwrap();
        let place = Place::new(PathBuf::from(root));
        let wrong = unseen(&place, &KINDS[i.parse::<usize>().unwrap()]);
        let _ = std::fs::remove_dir_all(&place.root);
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        return;
    }
    let root = std::env::temp_dir().join(format!("slean-plan-git-{}", std::process::id()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong = std::sync::Mutex::new(Vec::new());
    slean_base::sync::scope(|s| {
        for _ in 0..std::thread::available_parallelism()
            .map_or(4, usize::from)
            .min(32)
        {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= KINDS.len() {
                        return;
                    }
                    let at = root.join(i.to_string());
                    let mut c = Command::new(std::env::current_exe().unwrap());
                    c.args([
                        "--exact",
                        "no_change_of_git_s_answers_goes_unseen",
                        "--nocapture",
                    ])
                    .env(KIND, format!("{i}:{}", at.display()))
                    .env("HOME", at.join("home"))
                    .env_remove("XDG_CONFIG_HOME");
                    for (v, _) in std::env::vars_os() {
                        if v.as_encoded_bytes().starts_with(b"GIT_") {
                            c.env_remove(v);
                        }
                    }
                    let o = c.output().unwrap();
                    if !o.status.success() {
                        let said = [o.stdout, o.stderr].concat();
                        let said = String::from_utf8_lossy(&said).into_owned();
                        wrong
                            .lock()
                            .unwrap()
                            .push(format!("{}:\n{said}", KINDS[i].0));
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&root);
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
