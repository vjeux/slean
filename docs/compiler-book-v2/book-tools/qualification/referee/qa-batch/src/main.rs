//! One gate process per chapter, bounded concurrency on the shared host. No publishing; no polling. Disabled/unfinished work cannot turn the batch green.
use serde_json::Value;
use std::{
    collections::BTreeSet,
    env, fs,
    path::Path,
    process::Command,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
};
type R<T> = Result<T, Box<dyn std::error::Error>>;
fn main() -> R<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 2 {
        return Err("candidate|release|browser workers [chapter ids or numbers …]".into());
    }
    let kind = args[0].as_str();
    if !matches!(kind, "candidate" | "release" | "browser") {
        return Err("unsupported stage".into());
    }
    let n = args[1].parse::<usize>()?;
    if !(1..=5).contains(&n) {
        return Err("one to five independent workers".into());
    }
    let cwd = env::current_dir()?;
    let tools = cwd.join("book-tools");
    let mpath = tools.join(if kind == "candidate" {
        ".build/candidate-manifest.json"
    } else {
        ".build/manifest.json"
    });
    let m: Value = serde_json::from_slice(&fs::read(&mpath)?)?;
    let fp = m["fingerprint"].as_str().ok_or("no fingerprint")?;
    let chosen = args.iter().skip(2).collect::<Vec<_>>();
    let mut chapters = m["pages"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| {
            (
                p["chapter"].as_u64().unwrap(),
                p["chapter_id"].as_str().unwrap().to_owned(),
            )
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter(|(n, id)| {
            chosen.is_empty()
                || chosen
                    .iter()
                    .any(|s| **s == id.as_str() || **s == n.to_string())
        })
        .collect::<Vec<_>>();
    if chapters.is_empty() || (!chosen.is_empty() && chapters.len() != chosen.len()) {
        return Err("unknown or duplicated chapter".into());
    }
    if !chosen.is_empty() {
        chapters.sort_by_key(|(n, id)| {
            chosen
                .iter()
                .position(|s| **s == id.as_str() || **s == n.to_string())
                .expect("selected earlier")
        });
    }
    let next = AtomicUsize::new(0);
    let errors = Mutex::new(vec![]);
    thread::scope(|t| {
        for _ in 0..n.min(chapters.len()) {
            t.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some((num, id)) = chapters.get(i) else {
                        break;
                    };
                    let result = (|| -> R<()> {
                        let now: Value = serde_json::from_slice(&fs::read(&mpath)?)?;
                        assert_eq!(now["fingerprint"], fp, "manifest changed during batch");
                        let mut c;
                        if kind == "browser" {
                            let out = format!("book-site-qa/ch{num:02}-{}", &fp[..12]);
                            c = Command::new(tools.join("browser-qa/target/debug/book-browser-qa"));
                            c.args([
                                "--site",
                                "book-site",
                                "--manifest",
                                "book-tools/.build/manifest.json",
                                "--chapter",
                                &num.to_string(),
                                "--out",
                                &out,
                            ]);
                        } else {
                            c = Command::new(
                                tools.join("frame-capture/target/debug/book-frame-capture"),
                            );
                            c.args(["--root", ".", "--chapter", id, &format!("--{kind}")]);
                            if kind == "candidate" && *num == 1 {
                                c.arg("--frames-out").arg(
                                    Path::new("book-tools/figures")
                                        .join(id)
                                        .join("first-frames"),
                                );
                            }
                        }
                        println!("{kind} {id} @ {}", &fp[..12]);
                        let r = c.status()?;
                        if !r.success() {
                            return Err(format!("{r}").into());
                        }
                        Ok(())
                    })();
                    if let Err(err) = result {
                        errors.lock().unwrap().push(format!("{kind} {id}: {err}"))
                    }
                }
            });
        }
    });
    let e = errors.into_inner().unwrap();
    if !e.is_empty() {
        return Err(e.join("; ").into());
    }
    println!("{} {kind} chapter gates passed @ {fp}", chapters.len());
    Ok(())
}
