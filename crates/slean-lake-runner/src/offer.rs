//! The offer of a loaded workspace to slean's native build (spec 031 FR14, FR20, FR25): the
//! protocol `Lake.sleanDescribe` (Lake/CLI/Serve.lean in slean's Lean) runs for Lake's `build`
//! and `setup-file` with `--slean-describe=<dir>`. The description goes to
//! `<dir>/workspace.json`; slean's verdict comes back in `<dir>/verdict`.

use lean_calls::init::system::io;
use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;
use slean_init::system::init::system::io as sio;

/// slean's verdict on an offered workspace.
#[derive(Debug, PartialEq)]
pub enum Verdict {
    /// slean builds it (Lake exits with 254).
    Native,
    /// Lake runs the command as usual: another verdict, or none in time.
    Lake,
}

/// `dir / name` (`System.FilePath.join`).
fn join(dir: &FilePath, name: &str) -> FilePath {
    FilePath::mk(LString::new(&format!(
        "{}/{name}",
        dir.to_string().as_str()
    )))
}

/// The offer of the loaded workspace `ws`: its description ([`crate::describe::description`],
/// with `setup-file`'s `header`; `quiet` when its load logged nothing, spec 031 FR26) to
/// `<dir>/workspace.json` (through a `.tmp` and a rename), then up to 600000 polls, a millisecond
/// apart, for `<dir>/verdict`. `probe` answers slean's probe request (spec 031 FR20: `probe.txt`
/// in, `probes(request, build)`'s JSON out in `probes.json`, `[]` when it has none; `build` when
/// `<dir>/probe-build` exists, which an answerer that predates it ignores) and waits for the next
/// verdict; `native` is [`Verdict::Native`]; anything else, or no verdict in time,
/// [`Verdict::Lake`].
pub fn slean_describe(
    ws: &Obj,
    dir: &FilePath,
    header: Option<Obj>,
    quiet: bool,
    probes: impl Fn(&str, bool) -> Option<String>,
) -> Result<Verdict, IoError> {
    let text = LString::new(&crate::describe::description(ws, header, quiet));
    let tmp = join(dir, "workspace.json.tmp");
    sio::write_file(&tmp, &text)?;
    io::rename(&tmp, &join(dir, "workspace.json"))?;
    let verdict = join(dir, "verdict");
    for _ in 0..600000u32 {
        if sio::path_exists(&verdict) {
            match sio::read_file(&verdict)?.as_str() {
                "native" => return Ok(Verdict::Native),
                "probe" => {
                    io::remove_file(&verdict)?;
                    let request = sio::read_file(&join(dir, "probe.txt"))?;
                    let build = sio::path_exists(&join(dir, "probe-build"));
                    let answer =
                        probes(request.as_str(), build).unwrap_or_else(|| "[]".to_string());
                    let tmp = join(dir, "probes.json.tmp");
                    sio::write_file(&tmp, &LString::new(&answer))?;
                    io::rename(&tmp, &join(dir, "probes.json"))?;
                    continue;
                }
                _ => return Ok(Verdict::Lake),
            }
        }
        sio::sleep(1);
    }
    Ok(Verdict::Lake)
}
