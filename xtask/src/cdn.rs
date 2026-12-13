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
      change the object a published project names. --lake-files attaches the project's Lake files
      (`cdn lake-files`) as `<digest>.lake.tar.zst` (spec 037 DEC-4). --dry-run prints the gh
      calls instead.
  cdn lake-files --workspace DIR --object FILE --out OUT
      Writes OUT, a tar.zst of the Lake files of FILE's modules in the built Lake workspace DIR:
      for each module, every file Lake wrote for it in its package's `.lake/build/lib/lean` and
      `.lake/build/ir` but the compacted regions the value store holds (spec 037 DEC-4), at
      `<package>/lib/lean/...` and `<package>/ir/...` (the workspace is its directory name).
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
    let flags = [
        "repo",
        "object",
        "project",
        "lake-files",
        "workspace",
        "out",
    ];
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
        "lake-files" => {
            let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
            let file = PathBuf::from(args.value("object").ok_or("--object FILE")?);
            let out = PathBuf::from(args.value("out").ok_or("--out FILE")?);
            let (_, entry) = entry_of(&file, "")?;
            let files = lake_files(&ws, &entry.modules)?;
            write_lake_files(&files, &out)?;
            eprintln!(
                "cdn: {} Lake files of {} modules -> {}",
                files.len(),
                entry.modules.len(),
                out.display()
            );
            Ok(())
        }
        _ => Err(format!("cdn: publish, entry or lake-files\n\n{USAGE}")),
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
        lake_files: None,
    };
    Ok((channel, entry))
}

/// The compacted regions of a module the value store holds (spec 018): a module's Lake files are
/// every other file Lake wrote for it (spec 037 DEC-4).
const STORE_EXTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];

/// Native code Lake builds: never part of the Lake files (spec 037 DEC-4, spec 003 FR14).
const NATIVE: [&str; 6] = ["c.o", "c.o.export", "c.o.noexport", "o", "so", "dylib"];

/// The Lake files of `modules` in the built workspace `ws` (spec 037 DEC-4): (path in the archive,
/// file), sorted. A module is found in the package whose `lib/lean` holds its `.olean`; one that
/// no package holds (the toolchain's `Init`, `Lean`, ...) has none.
fn lake_files(ws: &Path, modules: &[String]) -> Result<Vec<(String, PathBuf)>, String> {
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let root = ws
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .ok_or("--workspace: a directory")?;
    let mut packages = vec![(root, ws.join(".lake/build"))];
    let deps = ws.join(".lake/packages");
    if deps.is_dir() {
        for e in crate::release::sorted_entries(&deps)? {
            let name = e.file_name().to_string_lossy().to_string();
            packages.push((name, e.path().join(".lake/build")));
        }
    }
    let mut listings: std::collections::HashMap<PathBuf, Vec<String>> = Default::default();
    let mut out = Vec::new();
    for m in modules {
        let rel = m.replace('.', "/");
        let Some((pkg, build)) = packages
            .iter()
            .find(|(_, b)| b.join("lib/lean").join(format!("{rel}.olean")).is_file())
        else {
            continue;
        };
        let (dir, last) = rel.rsplit_once('/').unwrap_or(("", &rel));
        for sub in ["lib/lean", "ir"] {
            let d = build.join(sub).join(dir);
            if !listings.contains_key(&d) {
                let names = match std::fs::read_dir(&d) {
                    Ok(rd) => rd
                        .filter_map(|e| e.ok())
                        .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
                        .map(|e| e.file_name().to_string_lossy().to_string())
                        .collect(),
                    Err(_) => Vec::new(),
                };
                listings.insert(d.clone(), names);
            }
            let prefix = format!("{last}.");
            for name in &listings[&d] {
                let Some(ext) = name.strip_prefix(&prefix) else {
                    continue;
                };
                if sub == "lib/lean" && STORE_EXTS.contains(&ext) {
                    continue;
                }
                // Native code (a precompiled module's `.c.o.export`, its hash and trace) is never
                // shipped: Lake compiles it again from the `.c` (spec 003 FR14).
                if NATIVE
                    .iter()
                    .any(|n| ext == *n || ext.starts_with(&format!("{n}.")))
                {
                    continue;
                }
                let inner = if dir.is_empty() {
                    name.clone()
                } else {
                    format!("{dir}/{name}")
                };
                out.push((format!("{pkg}/{sub}/{inner}"), d.join(name)));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Writes `files` as a deterministic tar (sorted, mtime 0, mode 0644, owner 0) through `zstd -19`.
fn write_lake_files(files: &[(String, PathBuf)], out: &Path) -> Result<(), String> {
    use std::io::Write;
    let part = out.with_extension("part");
    let mut zstd = std::process::Command::new("zstd")
        .args(["-19", "-T0", "-q", "-f", "-o"])
        .arg(&part)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let written = (|| {
        let w = std::io::BufWriter::with_capacity(1 << 20, zstd.stdin.take().unwrap());
        let mut b = tar::Builder::new(w);
        for (name, path) in files {
            let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let mut h =
                crate::release::header(tar::EntryType::Regular, 0o644, data.len() as u64, 0);
            b.append_data(&mut h, name, &data[..])
                .map_err(|e| format!("{name}: {e}"))?;
        }
        let mut w = b.into_inner().map_err(|e| e.to_string())?;
        w.flush().map_err(|e| e.to_string())
    })();
    let st = zstd.wait().map_err(|e| e.to_string())?;
    written?;
    if !st.success() {
        return Err(format!("zstd: {st}"));
    }
    std::fs::rename(&part, out).map_err(|e| format!("{}: {e}", out.display()))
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
/// missing, every object (and `extra` asset, such as an object's Lake files) it lacks, and the
/// index when it gains an entry. An object of a project the index already names with another
/// digest or other Lake files is refused: what a published project names never changes, and a
/// new build of it is a new revision.
fn plan(
    remote: &Remote,
    channel: &Channel,
    objects: &[(Entry, PathBuf)],
    extra: &[(String, PathBuf)],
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
            Some(old) if old.digest != e.digest || old.lake_files != e.lake_files => {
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
    for (name, from) in extra {
        if !remote.assets.contains(name) {
            actions.push(Action::Upload {
                from: from.clone(),
                name: name.clone(),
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
    let mut extra = Vec::new();
    for (k, v) in &args.flags {
        if k != "lake-files" {
            continue;
        }
        let v = v.as_deref().unwrap_or_default();
        let (project, file) = v.split_once('=').ok_or("--lake-files PROJECT=FILE")?;
        let Some((e, _)) = objects.iter_mut().find(|(e, _)| e.project == project) else {
            return Err(format!("--lake-files {project}: no --object {project}=..."));
        };
        let (size, digest) = slean_cdn::digest_file(Path::new(file))?;
        let asset = slean_cdn::Asset {
            name: e.lake_files_name(),
            size,
            digest,
        };
        extra.push((asset.name.clone(), PathBuf::from(file)));
        e.lake_files = Some(asset);
    }
    let tag = channel.tag();
    let remote = read_remote(repo, &tag)?;
    let actions = plan(&remote, &channel, &objects, &extra)?;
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
            lake_files: None,
        }
    }

    /// spec 037 DEC-4: a module's Lake files are every file Lake wrote for it in its package's
    /// `lib/lean` and `ir` but the regions the value store holds, under `<package>/...` (the workspace
    /// is its directory name); a module no package holds has none.
    #[test]
    fn lake_files_are_every_file_but_the_stores() {
        let d = std::env::temp_dir().join(format!("slean-cdn-lake-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        let file = |p: &str| {
            let p = ws.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, "x").unwrap();
        };
        for ext in [
            "olean",
            "olean.server",
            "olean.private",
            "ir",
            "ir.sig",
            "trace",
            "ilean",
            "olean.hash",
        ] {
            file(&format!(".lake/build/lib/lean/A/B.{ext}"));
        }
        for ext in [
            "c",
            "c.hash",
            "setup.json",
            "c.o.export",
            "c.o.export.trace",
        ] {
            file(&format!(".lake/build/ir/A/B.{ext}"));
        }
        file(".lake/build/lib/lean/A/BC.trace");
        file(".lake/packages/dep/.lake/build/lib/lean/D.olean");
        file(".lake/packages/dep/.lake/build/lib/lean/D.trace");
        let modules = ["A.B".to_string(), "D".to_string(), "Init".to_string()];
        let names: Vec<String> = lake_files(&ws, &modules)
            .unwrap()
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert_eq!(
            names,
            [
                "dep/lib/lean/D.trace",
                "ws/ir/A/B.c",
                "ws/ir/A/B.c.hash",
                "ws/ir/A/B.setup.json",
                "ws/lib/lean/A/B.ilean",
                "ws/lib/lean/A/B.olean.hash",
                "ws/lib/lean/A/B.trace",
            ]
        );
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 037 FR3, FR6: a first publish creates the channel's release (never the latest), uploads
    /// the object and the index; publishing it again does nothing; a new project adds its object
    /// and an index entry; another object for a published project is refused, and so is an index
    /// of another channel.
    #[test]
    fn cdn_publish_adds_objects_and_never_changes_a_project() {
        let ch = channel();
        let lean = (entry("lean", 'a'), PathBuf::from("/x/lean.slean"));
        let first = plan(&Remote::default(), &ch, std::slice::from_ref(&lean), &[]).unwrap();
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
            plan(&published, &ch, std::slice::from_ref(&lean), &[]).unwrap(),
            []
        );
        let mathlib = (entry("mathlib@v4.36.0", 'b'), PathBuf::from("/x/m.slean"));
        let more = plan(&published, &ch, &[lean.clone(), mathlib.clone()], &[]).unwrap();
        assert_eq!(more.len(), 2, "{more:?}");
        assert!(matches!(&more[0], Action::Upload { name, .. } if *name == mathlib.0.file_name()));
        let Action::UploadIndex { json } = &more[1] else {
            panic!("{more:?}")
        };
        let grown: Index = serde_json::from_str(json).unwrap();
        assert_eq!(grown.objects.len(), 2);
        let changed = (entry("lean", 'd'), PathBuf::from("/x/lean2.slean"));
        assert!(plan(&published, &ch, &[changed], &[]).is_err());
        let other = Channel {
            lean_githash: "0".repeat(40),
            ..ch.clone()
        };
        assert!(plan(&published, &other, &[lean], &[]).is_err());
    }
}
