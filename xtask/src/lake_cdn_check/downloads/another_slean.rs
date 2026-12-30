//! Step 14 (spec 017 FR73): a dependency that a slean with another number compiled or installed comes from
//! the channel, or is compiled again when nothing comes from there. Nothing reads what was there before.

use super::{Built, Server, Setting};
use crate::util::walk;
use slean_base::made;
use std::path::Path;
use std::time::Duration;

/// Has everything in the build directory `build` be of another number: the packs, by their headers, and the
/// modules kept as `.olean` files, by their traces. How many there were.
fn as_another_s(build: &Path) -> Result<usize, String> {
    let mut files = Vec::new();
    walk(build, &mut files);
    let mut n = 0;
    for f in files {
        let fail = |e: std::io::Error| format!("{}: {e}", f.display());
        let mut bytes = std::fs::read(&f).map_err(fail)?;
        if slean_pack::raw::is_ours(&bytes) && slean_pack::raw::is_pack(&bytes) {
            let at = slean_pack::raw::MADE_AT;
            bytes[at] ^= 1;
        } else if let Some(rest) = bytes.strip_prefix(made::trace_start().as_bytes()) {
            let another = made::trace_start().replace(&made::hex(), "0123");
            bytes = [another.as_bytes(), rest].concat();
        } else {
            continue;
        }
        // (a new file: an installed pack is a link to the cache's)
        std::fs::remove_file(&f).map_err(fail)?;
        std::fs::write(&f, bytes).map_err(fail)?;
        n += 1;
    }
    Ok(n)
}

/// See the module's words: what's wrong.
pub(in crate::lake_cdn_check) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    let stock = s.workspace("stock-again")?;
    let stock = s.build(s.reference, &stock, None, &stock.join("cache"), true)?;
    let server = Server::start(&s.channel, None, Duration::ZERO)?;
    let url = server.url();
    let mut wrong = Vec::new();
    for pack in [true, false] {
        for installed in [true, false] {
            for reached in [true, false] {
                let what = format!(
                    "{} by another slean ({}), the channel {}",
                    if installed { "installed" } else { "compiled" },
                    if pack { ".slean files" } else { ".olean files" },
                    if reached { "there" } else { "off" }
                );
                let ws = s.workspace(&format!("another-{pack}-{installed}-{reached}"))?;
                let cache = ws.join("cache");
                let from = |there: bool| Some(if there { url.as_str() } else { "0" });
                let first = s.build(s.lake, &ws, from(installed), &cache, pack)?;
                if first.code != 0 || first.from_channel() != installed {
                    return Err(format!(
                        "{what}: the first build: {}{}",
                        first.out, first.log
                    ));
                }
                let dep = ws.join(".lake/packages/dep/.lake/build");
                let n = as_another_s(&dep)?;
                let mut must = |case: &str, right: bool, b: &Built| {
                    if !right {
                        wrong.push(format!(
                            "{what}, {case}: exit {}, `lean` reads {:?}\n{}{}",
                            b.code, b.probe, b.out, b.log
                        ));
                    }
                };
                let next = s.build(s.lake, &ws, from(reached), &cache, pack)?;
                let right = |b: &Built| b.code == 0 && b.probe == stock.probe;
                must(
                    &format!("the next build, {n} files another's"),
                    n > 0 && right(&next) && next.from_channel() == reached,
                    &next,
                );
                let last = s.build(s.lake, &ws, from(reached), &cache, pack)?;
                must(
                    "the one after",
                    right(&last) && !last.out.contains("Built"),
                    &last,
                );
            }
        }
    }
    Ok(wrong)
}
