//! Turn a chapter's *terminal* browser evidence into private inspection images. Subscribe to its atomic local file rename, not a polling timer. This cannot set a verdict.
use inotify::{EventMask, Inotify, WatchMask};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{env, ffi::OsStr, fs, path::Path, process::Command};
type R<T> = Result<T, Box<dyn std::error::Error>>;
fn main() -> R<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("chapter-number full-fingerprint".into());
    }
    let c = args[0].parse::<u64>()?;
    let fp = &args[1];
    if c > 9 || fp.len() != 64 || !fp.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid chapter or release".into());
    }
    let root = env::current_dir()?;
    let raw = fs::read(root.join("book-tools/.build/manifest.json"))?;
    let m: Value = serde_json::from_slice(&raw)?;
    if m["fingerprint"] != *fp || m["stage"] != "release" {
        return Err("wrong release".into());
    }
    let mh = format!("{:x}", Sha256::digest(raw));
    let basename = format!("ch{c:02}-{}", &fp[..12]);
    let qa = root.join("book-site-qa");
    let dir = qa.join(&basename);
    let input = dir.join("test-report.json");
    let views = root.join(format!(
        "book-tools/.build/referee/visual-{}/{c:02}",
        &fp[..4]
    ));
    let mut events = Inotify::init()?;
    let parent = events
        .watches()
        .add(&qa, WatchMask::CREATE | WatchMask::MOVED_TO)?;
    let mut buffer = [0u8; 4096];
    while !dir.is_dir() {
        let mut created = false;
        for ev in events.read_events_blocking(&mut buffer)? {
            if ev.mask.contains(EventMask::Q_OVERFLOW) {
                return Err("lost directory notification".into());
            }
            if ev.wd == parent && ev.name == Some(OsStr::new(&basename)) {
                created = true;
            }
        }
        if created {
            break;
        }
    }
    let actual = events.watches().add(
        &dir,
        WatchMask::MOVED_TO | WatchMask::DELETE_SELF | WatchMask::MOVE_SELF,
    )?;
    loop {
        match fs::read(&input) {
            Ok(b) => {
                let r: Value = serde_json::from_slice(&b)?;
                if r["manifestSha256"] != mh || r["chapter"] != c {
                    return Err("wrong report identity".into());
                }
                if r["failures"].as_array().is_some_and(|v| !v.is_empty()) {
                    return Err(
                        format!("chapter {c} browser reported failure: {}", r["failures"]).into(),
                    );
                }
                match r["status"].as_str() {
                    Some("automated_pass") => break,
                    Some("in_progress") => (),
                    x => return Err(format!("nonpassing state {x:?}").into()),
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
        loop {
            let mut changed = false;
            for e in events.read_events_blocking(&mut buffer)? {
                if e.mask.contains(EventMask::Q_OVERFLOW)
                    || e.wd == actual
                        && e.mask.intersects(
                            EventMask::MOVE_SELF | EventMask::DELETE_SELF | EventMask::IGNORED,
                        )
                {
                    return Err("lost chapter evidence watch".into());
                }
                if e.wd == actual && e.name == Some(OsStr::new("test-report.json")) {
                    changed = true;
                }
            }
            if changed {
                break;
            }
        }
    }
    let exe = env::current_exe()?
        .parent()
        .ok_or("bin directory")?
        .join("book-visual-loupe");
    if !Command::new(exe).arg(&dir).arg(&views).status()?.success() {
        return Err("could not produce chapter views".into());
    }
    let idx: Value = serde_json::from_slice(&fs::read(Path::new(&views).join("index.json"))?)?;
    println!(
        "Chapter {c} verified release {fp}. Inspect: {}. Subjects: {}",
        views.display(),
        idx["views"]
            .as_array()
            .ok_or("no views")?
            .iter()
            .filter_map(|r| r["subject"].as_str())
            .collect::<Vec<_>>()
            .join(", ")
    );
    Ok(())
}
