//! `lake translate-config <lang> [<out-file>]` natively (spec 031 FR39): a port of Lake's
//! `lake.translateConfig` (Lake/CLI/Main.lean; Copyright Microsoft Corporation, Apache 2.0):
//! Lake's argument errors, the root package loaded and its configuration written in the other
//! language through Lake's loader in this process (FR35: `loadPackage`,
//! `Package.mkConfigString`, which prints a `lakefile.lean` with Lean's own pretty printer), the
//! existing output refused, and without an output file the old configuration kept as `.bak`.

use super::cli_args::Invocation;
use super::native::Delegated;
use std::path::PathBuf;

/// `lake translate-config`, natively: the exit code, or why it goes to Lake.
pub(super) fn run(inv: &mut Invocation) -> Result<i32, Delegated> {
    inv.process_options()?;
    // `-K key[=value]` (the root's `lakeOpts`) is read; `-R` changes nothing here.
    let mut opts: Vec<(String, String)> = Vec::new();
    let mut other = inv.opts.other.iter();
    while let Some(o) = other.next() {
        match o.as_str() {
            "-R" | "--reconfigure" => {}
            "-K" => {
                let kv = other.next().ok_or("option -K")?;
                let (k, v) = kv.split_once('=').unwrap_or((kv.as_str(), ""));
                opts.retain(|(k2, _)| k2 != k);
                opts.push((k.to_string(), v.to_string()));
            }
            // Lake ignores every other option for `translate-config` (their arguments skipped).
            o if super::cli_args::takes_arg(o) => {
                other.next();
            }
            _ => {}
        }
    }
    // `mkLoadConfig`: Lake's error for a missing workspace directory (spec 031 FR45).
    let root_dir = inv.opts.root_dir.as_deref().unwrap_or(".");
    let Ok(dir) = std::fs::canonicalize(root_dir) else {
        return Err(Delegated::cli(format!(
            "workspace directory not found: {root_dir}"
        )));
    };
    // Lake's loader runs inside Lean's `main`.
    let Some(lean) = super::offer::loader() else {
        return Err(Delegated::in_lean());
    };
    let log = super::init::Logger::new(inv);
    // As Lake processes `-U`: its deprecation.
    if inv.opts.other.iter().any(|o| o == "-U") {
        log.log(2, "the '-U' shorthand for '--update' is deprecated");
    }
    let mut args = inv.args.clone().into_iter();
    // `parseLangSpec (← takeArg "configuration language")`.
    let lang = match args.next() {
        None => return Ok(log.error("missing configuration language")),
        Some(s) if s.is_empty() => 1,
        Some(s) => match s.to_ascii_lowercase().as_str() {
            "lean" => 0,
            "toml" => 1,
            _ => return Ok(log.error(&format!("unknown configuration language `{s}`"))),
        },
    };
    let out_file = args.next().map(PathBuf::from);
    let rest: Vec<String> = args.collect();
    if !rest.is_empty() {
        return Ok(log.error(&format!("unexpected arguments: {}", rest.join(" "))));
    }
    let root = super::offer::RootLoad {
        dir,
        config_file: inv
            .opts
            .config_file
            .clone()
            .unwrap_or_else(|| "lakefile".to_string()),
        opts,
        out_lv: log.out_rank(),
        ansi: log.ansi_mode(),
    };
    let Ok((config_file, text)) = lean.config_string(&root, lang) else {
        return Ok(1);
    };
    let ext = if lang == 0 { "lean" } else { "toml" };
    let out = out_file
        .clone()
        .unwrap_or_else(|| config_file.with_extension(ext));
    if out.exists() {
        return Ok(log.error(&format!(
            "output configuration file already exists: {}",
            out.display()
        )));
    }
    if let Err(e) = std::fs::write(&out, text) {
        return Ok(log.error(&e.to_string()));
    }
    if out_file.is_none() {
        let mut bak = config_file.clone().into_os_string();
        bak.push(".bak");
        if let Err(e) = std::fs::rename(&config_file, bak) {
            return Ok(log.error(&e.to_string()));
        }
    }
    Ok(0)
}
