//! Step 15 (spec 031 FR135): packages whose configuration says where they keep what they build. A dependency that sets no
//! directory of its own comes from the channel, wherever the workspace keeps its packages; one that does is compiled, and
//! nothing lies where it would have been by default. Each reads as with stock Lake, the next build builds
//! nothing and doesn't ask the channel, and a directory set later, or no more, is where the next build looks.

use super::{Built, Server, Setting};
use crate::lake_cdn_check::write;
use std::path::Path;
use std::time::Duration;

/// A line of a configuration.
struct Case {
    line: &'static str,
    /// Whether it's the workspace's, not the dependency's.
    of_workspace: bool,
    /// Whether the dependency comes from the channel.
    served: bool,
    /// The dependency's modules, in the workspace.
    modules: &'static str,
}

const DEP: &str = ".lake/packages/dep";

const CASES: [Case; 6] = [
    Case {
        line: "packagesDir = \"deps\"",
        of_workspace: true,
        served: true,
        modules: "deps/dep/.lake/build/lib/lean",
    },
    Case {
        line: "buildDir = \"out\"",
        of_workspace: true,
        served: true,
        modules: ".lake/packages/dep/.lake/build/lib/lean",
    },
    Case {
        line: "leanLibDir = \"lib/lean/\"",
        of_workspace: false,
        served: true,
        modules: ".lake/packages/dep/.lake/build/lib/lean",
    },
    Case {
        line: "buildDir = \"out\"",
        of_workspace: false,
        served: false,
        modules: ".lake/packages/dep/out/lib/lean",
    },
    Case {
        line: "leanLibDir = \"modules\"",
        of_workspace: false,
        served: false,
        modules: ".lake/packages/dep/.lake/build/modules",
    },
    Case {
        line: "irDir = \"c\"",
        of_workspace: false,
        served: false,
        modules: ".lake/packages/dep/.lake/build/lib/lean",
    },
];

/// The configuration of the package at `dir` with `line` in it, or as it was, if it's there already.
fn set(dir: &Path, line: &str, there: bool) -> Result<(), String> {
    let file = dir.join("lakefile.toml");
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let others: Vec<&str> = text.lines().filter(|l| *l != line).collect();
    let line = if there { line } else { "" };
    write(&file, &format!("{line}\n{}\n", others.join("\n")))
}

impl Case {
    /// Has the workspace `ws` say it.
    fn say(&self, ws: &Path) -> Result<(), String> {
        if !self.of_workspace {
            return set(&ws.join(DEP), self.line, true);
        }
        set(ws, self.line, true)?;
        if !self.line.starts_with("packagesDir") {
            return Ok(());
        }
        let moved = |e: std::io::Error| format!("{}: {e}", ws.display());
        std::fs::rename(ws.join(".lake/packages"), ws.join("deps")).map_err(moved)?;
        let manifest = ws.join("lake-manifest.json");
        let text = std::fs::read_to_string(&manifest).map_err(moved)?;
        let (before, after) = (
            "\"packagesDir\": \".lake/packages\"",
            "\"packagesDir\": \"deps\"",
        );
        if !text.contains(before) {
            return Err(format!("{}: no {before}", manifest.display()));
        }
        write(&manifest, &text.replace(before, after))
    }
}

/// See the module's words: what's wrong.
pub(in crate::lake_cdn_check) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    let server = Server::start(&s.channel, None, Duration::ZERO)?;
    let url = server.url();
    let mut wrong = Vec::new();
    let mut must = |what: &str, right: bool, b: &Built| {
        if !right {
            wrong.push(format!(
                "{what}: exit {}, `lean` reads {:?}\n{}{}",
                b.code, b.probe, b.out, b.log
            ));
        }
    };
    for (k, case) in CASES.iter().enumerate() {
        let stock = s.workspace(&format!("own-{k}-stock"))?;
        case.say(&stock)?;
        let stock = s.build(s.reference, &stock, None, &stock.join("cache"), true)?;
        for pack in [true, false] {
            let whose = if case.of_workspace {
                "the workspace's"
            } else {
                "the dependency's"
            };
            let kept = if pack { ".slean files" } else { ".olean files" };
            let what = format!("{whose} {}, {kept}", case.line);
            let ws = s.workspace(&format!("own-{k}-{pack}"))?;
            case.say(&ws)?;
            let cache = ws.join("cache");
            let first = s.build(s.lake, &ws, Some(&url), &cache, pack)?;
            let right = |b: &Built| b.code == 0 && b.probe == stock.probe;
            must(
                &format!("{what}, the first build"),
                right(&first)
                    && first.from_channel() == case.served
                    && ws.join(case.modules).is_dir()
                    && (case.modules.contains(DEP) || !ws.join(DEP).exists())
                    && (!case.modules.contains("/out/")
                        || !ws.join(DEP).join(".lake").join("build").exists()),
                &first,
            );
            let asked = server.sent();
            let next = s.build(s.lake, &ws, Some(&url), &cache, pack)?;
            must(
                &format!("{what}, the next build"),
                right(&next) && !next.out.contains("Built") && server.sent() == asked,
                &next,
            );
        }
    }
    // The dependency there already, then with a directory of its own, then without.
    let stock = s.workspace("own-later-stock")?;
    // (Lake warns of changes in a package that git keeps)
    set(&stock.join(DEP), "", false)?;
    let stock = s.build(s.reference, &stock, None, &stock.join("cache"), true)?;
    for pack in [true, false] {
        let ws = s.workspace(&format!("own-later-{pack}"))?;
        let cache = ws.join("cache");
        let line = "buildDir = \"out\"";
        for (what, own, compiled) in [
            ("no directory of its own", false, false),
            ("one of its own", true, true),
            ("none again", false, false),
        ] {
            set(&ws.join(DEP), line, own)?;
            let b = s.build(s.lake, &ws, Some(&url), &cache, pack)?;
            must(
                &format!("the dependency has {what} (packs: {pack})"),
                b.code == 0 && b.probe == stock.probe && b.from_channel() != compiled,
                &b,
            );
        }
    }
    Ok(wrong)
}
