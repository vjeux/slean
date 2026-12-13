//! `cargo xtask cdn` (spec 037): publishes prebuilt `.slean` databases on the CDN repository's
//! GitHub Releases, one release per channel, with the channel's `index.json` (FR2, FR3, FR6).
//! Driven from our own machines through `gh`, as `xtask release` is (spec 035 DEC-1).

use crate::util::Args;
use slean_cdn::{Channel, Entry, Index, SCHEMA};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  cdn publish --repo OWNER/REPO --object PROJECT=FILE [--object ...] [--dry-run]
      Publishes each .slean database FILE (`slean-db build --values`, then `pack`) as PROJECT
      (`lean`, `mathlib@v4.36.0`) on its channel's release of the CDN repository (spec 037):
      creates the release if it is missing (never the latest release), uploads the objects,
      named by their BLAKE3-256 digest, that it lacks, then the channel's index.json. Refuses to
      change the object a published project names. --dry-run prints the gh calls instead.
  cdn entry FILE --project PROJECT
      Prints FILE's index entry and channel as JSON.
";

/// The value store layout (spec 037 FR2) until slean-db exposes `values::LAYOUT` (olean/db,
/// batch 5): 1 is the layout with the module count, the content id, the segment and per-module
/// bounds.
const LAYOUT: u32 = 1;

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let raw: Vec<String> = args.collect();
    let sub = raw.first().cloned().unwrap_or_default();
    let flags = ["repo", "object", "project"];
    let args = Args::parse(raw.into_iter().skip(1), &flags)?;
    args.check(&[&flags[..], &["dry-run"]].concat())?;
    match sub.as_str() {
        "publish" => publish(&args),
        "entry" => {
            let file = args
                .positional
                .first()
                .ok_or("cdn entry FILE --project P")?;
            let project = args.value("project").ok_or("--project")?;
            let (channel, entry) = entry_of(Path::new(file), project)?;
            let v = serde_json::json!({"channel": channel, "entry": entry});
            println!("{}", serde_json::to_string_pretty(&v).unwrap());
            Ok(())
        }
        _ => Err(format!("cdn: publish or entry\n\n{USAGE}")),
    }
}

/// A database file's channel and index entry (FR1, FR2): its digest and size, its value store's
/// content id, its modules (sorted) and its roots.
fn entry_of(path: &Path, project: &str) -> Result<(Channel, Entry), String> {
    let db = slean_db::Db::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let id = slean_db::values::stored_id(&db).ok_or_else(|| {
        format!(
            "{}: no value store (build the database with `slean-db build --values`, spec 037 FR1)",
            path.display()
        )
    })?;
    let mut modules: Vec<String> = (0..db.modules().len() as u32)
        .map(|m| db.module_name(m))
        .collect();
    modules.sort();
    let roots = db.roots().iter().map(|&m| db.module_name(m)).collect();
    let channel = Channel {
        lean_version: db.lean_version.clone(),
        lean_githash: db.githash.clone(),
        format: slean_db::format::VERSION,
        layout: LAYOUT,
    };
    let (size, digest) = slean_cdn::digest_file(path)?;
    let entry = Entry {
        project: project.to_string(),
        digest,
        size,
        content_id: id.iter().map(|b| format!("{b:02x}")).collect(),
        roots,
        modules,
        modules_asset: None,
    };
    Ok((channel, entry))
}

/// The CDN repository's state for one channel.
#[derive(Debug, Default)]
struct Remote {
    release: bool,
    assets: BTreeSet<String>,
    index: Option<Index>,
}

/// One write to GitHub.
#[derive(Debug, PartialEq)]
enum Action {
    CreateRelease { title: String, notes: String },
    Upload { from: PathBuf, name: String },
    UploadIndex { json: String },
}

/// The writes that publish `objects` on `channel`'s release (FR3, FR6): the release if it is
/// missing, every object it lacks, and the index when it gains an entry. An object of a project
/// the index already names with another digest is refused: what a published project names never
/// changes, and a new build of it is a new revision.
fn plan(
    remote: &Remote,
    channel: &Channel,
    objects: &[(Entry, PathBuf)],
) -> Result<Vec<Action>, String> {
    let mut index = match &remote.index {
        Some(i) if i.channel != *channel => {
            return Err(format!(
                "{}: the release's index is for {:?}, not {:?} (spec 037 FR2)",
                channel.tag(),
                i.channel,
                channel
            ));
        }
        Some(i) => i.clone(),
        None => Index {
            schema: SCHEMA,
            channel: channel.clone(),
            objects: Vec::new(),
        },
    };
    let mut actions = Vec::new();
    if !remote.release {
        actions.push(Action::CreateRelease {
            title: format!("slean-cdn {}", channel.tag()),
            notes: format!(
                "Prebuilt slean databases for Lean {} ({}), database format {}, value store layout {} (spec 037). Fetched by slean; see index.json.",
                channel.lean_version, channel.lean_githash, channel.format, channel.layout
            ),
        });
    }
    let mut grew = remote.index.is_none();
    for (e, from) in objects {
        match index.find(&e.project) {
            Some(old) if old.digest != e.digest => {
                return Err(format!(
                    "{} is published as {}; this object is {}: a published project never changes (spec 037 FR3), publish a new revision",
                    e.project, old.digest, e.digest
                ));
            }
            Some(_) => {}
            None => {
                index.objects.push(e.clone());
                grew = true;
            }
        }
        if !remote.assets.contains(&e.file_name()) {
            actions.push(Action::Upload {
                from: from.clone(),
                name: e.file_name(),
            });
        }
    }
    if grew {
        index.objects.sort_by(|a, b| a.project.cmp(&b.project));
        actions.push(Action::UploadIndex {
            json: serde_json::to_string_pretty(&index).unwrap() + "\n",
        });
    }
    Ok(actions)
}

fn publish(args: &Args) -> Result<(), String> {
    let repo = args.value("repo").ok_or("--repo OWNER/REPO")?;
    let dry = args.has("dry-run");
    let mut objects = Vec::new();
    let mut channel: Option<Channel> = None;
    for (k, v) in &args.flags {
        if k != "object" {
            continue;
        }
        let v = v.as_deref().unwrap_or_default();
        let (project, file) = v.split_once('=').ok_or("--object PROJECT=FILE")?;
        let (c, e) = entry_of(Path::new(file), project)?;
        if channel.as_ref().is_some_and(|ch| *ch != c) {
            return Err(format!(
                "{file}: another channel than the other objects' ({}); publish channels apart",
                c.tag()
            ));
        }
        channel = Some(c);
        objects.push((e, PathBuf::from(file)));
    }
    let channel = channel.ok_or("cdn publish: at least one --object PROJECT=FILE")?;
    let tag = channel.tag();
    let remote = read_remote(repo, &tag)?;
    let actions = plan(&remote, &channel, &objects)?;
    if actions.is_empty() {
        eprintln!("cdn: {tag}: already published");
        return Ok(());
    }
    let work = std::env::temp_dir().join(format!("slean-cdn-publish-{}", std::process::id()));
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let r = (|| {
        for a in &actions {
            let argv = gh_argv(a, repo, &tag, &work)?;
            if dry {
                println!("would run: gh {}", argv.join(" "));
                continue;
            }
            crate::release::gh(&argv.iter().map(String::as_str).collect::<Vec<_>>())?;
            eprintln!("cdn: ran gh {} {}", argv[0], argv[1]);
        }
        Ok::<(), String>(())
    })();
    let _ = std::fs::remove_dir_all(&work);
    r
}

/// The gh call for one write; an uploaded file is staged in `work` under its asset name (gh names
/// an asset after its file).
fn gh_argv(a: &Action, repo: &str, tag: &str, work: &Path) -> Result<Vec<String>, String> {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    Ok(match a {
        Action::CreateRelease { title, notes } => s(&[
            "release",
            "create",
            tag,
            "--repo",
            repo,
            "--title",
            title,
            "--notes",
            notes,
            "--latest=false",
        ]),
        Action::Upload { from, name } => {
            let staged = work.join(name);
            if std::fs::hard_link(from, &staged).is_err() {
                std::fs::copy(from, &staged).map_err(|e| format!("{}: {e}", from.display()))?;
            }
            s(&[
                "release",
                "upload",
                tag,
                "--repo",
                repo,
                &staged.display().to_string(),
            ])
        }
        Action::UploadIndex { json } => {
            let staged = work.join("index.json");
            std::fs::write(&staged, json).map_err(|e| e.to_string())?;
            s(&[
                "release",
                "upload",
                tag,
                "--repo",
                repo,
                "--clobber",
                &staged.display().to_string(),
            ])
        }
    })
}

/// The channel release's assets and index, through gh.
fn read_remote(repo: &str, tag: &str) -> Result<Remote, String> {
    let view = crate::release::gh(&["release", "view", tag, "--repo", repo, "--json", "assets"]);
    let Ok(view) = view else {
        return Ok(Remote::default());
    };
    let v: serde_json::Value = serde_json::from_str(&view).map_err(|e| e.to_string())?;
    let assets: BTreeSet<String> = v["assets"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|a| a["name"].as_str().map(str::to_string))
        .collect();
    let index = if assets.contains("index.json") {
        let text = crate::release::gh(&[
            "release",
            "download",
            tag,
            "--repo",
            repo,
            "--pattern",
            "index.json",
            "--output",
            "-",
        ])?;
        let known = slean_cdn::Known {
            formats: &[slean_db::format::VERSION],
            layouts: &[LAYOUT],
        };
        Some(Index::parse(&text, known)?)
    } else {
        None
    };
    Ok(Remote {
        release: true,
        assets,
        index,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn channel() -> Channel {
        Channel {
            lean_version: "4.36.0".into(),
            lean_githash: "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9".into(),
            format: 6,
            layout: 1,
        }
    }

    fn entry(project: &str, d: char) -> Entry {
        Entry {
            project: project.into(),
            digest: d.to_string().repeat(64),
            size: 1,
            content_id: "c".repeat(32),
            roots: vec![],
            modules: vec!["Init".into()],
            modules_asset: None,
        }
    }

    /// spec 037 FR3, FR6: a first publish creates the channel's release (never the latest), uploads
    /// the object and the index; publishing it again does nothing; a new project adds its object
    /// and an index entry; another object for a published project is refused, and so is an index
    /// of another channel.
    #[test]
    fn cdn_publish_adds_objects_and_never_changes_a_project() {
        let ch = channel();
        let lean = (entry("lean", 'a'), PathBuf::from("/x/lean.slean"));
        let first = plan(&Remote::default(), &ch, std::slice::from_ref(&lean)).unwrap();
        assert!(matches!(first[0], Action::CreateRelease { .. }));
        assert_eq!(
            first[1],
            Action::Upload {
                from: PathBuf::from("/x/lean.slean"),
                name: format!("{}.slean", "a".repeat(64))
            }
        );
        let Action::UploadIndex { json } = &first[2] else {
            panic!("{first:?}")
        };
        let index: Index = serde_json::from_str(json).unwrap();
        assert_eq!(index.objects, [lean.0.clone()]);
        let published = Remote {
            release: true,
            assets: [lean.0.file_name(), "index.json".to_string()].into(),
            index: Some(index.clone()),
        };
        assert_eq!(
            plan(&published, &ch, std::slice::from_ref(&lean)).unwrap(),
            []
        );
        let mathlib = (entry("mathlib@v4.36.0", 'b'), PathBuf::from("/x/m.slean"));
        let more = plan(&published, &ch, &[lean.clone(), mathlib.clone()]).unwrap();
        assert_eq!(more.len(), 2, "{more:?}");
        assert!(matches!(&more[0], Action::Upload { name, .. } if *name == mathlib.0.file_name()));
        let Action::UploadIndex { json } = &more[1] else {
            panic!("{more:?}")
        };
        let grown: Index = serde_json::from_str(json).unwrap();
        assert_eq!(grown.objects.len(), 2);
        let changed = (entry("lean", 'd'), PathBuf::from("/x/lean2.slean"));
        assert!(plan(&published, &ch, &[changed]).is_err());
        let other = Channel {
            lean_githash: "0".repeat(40),
            ..ch.clone()
        };
        assert!(plan(&published, &other, &[lean]).is_err());
    }
}
