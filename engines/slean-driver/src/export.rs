//! `slean export <modules…> [-- <constants…>]`: like the toolchain's `leanexport` (lean4
//! `src/LeanExport.lean`): the lean4export NDJSON of those constants (every non-internal
//! constant of the environment if none are given) and their dependencies, read from the
//! `.olean` files found through `LEAN_PATH`, then the toolchain's `lib/lean`.

use slean_olean::closure::{ModName, SearchPath};
use slean_olean::export::{Options, export, load};
use slean_term::NameId;
use std::path::PathBuf;

/// `Syntax.decodeNameLit ("`" ++ s)`: dotted components, `«…»` quoting a component.
fn name_components(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    for c in s.chars() {
        match c {
            '«' if !quoted => quoted = true,
            '»' if quoted => quoted = false,
            '.' if !quoted => out.push(std::mem::take(&mut cur)),
            c => cur.push(c),
        }
    }
    out.push(cur);
    out
}

/// The toolchain's root: `LEAN_SYSROOT`, else the toolchain this binary is in (`<root>/bin/`,
/// with a `<root>/lib/lean`), else what `lean --print-prefix` answers. Lean's `findSysroot`
/// (Lean/Util/Path.lean) asks `lean` first; the binary's own toolchain comes first here, so that a
/// `lean` on `PATH` (another toolchain, or elan's proxy for this one) is never started for it.
fn sysroot() -> Option<PathBuf> {
    if let Some(root) = std::env::var_os("LEAN_SYSROOT") {
        return Some(PathBuf::from(root));
    }
    if let Some(root) = std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent()?.parent().map(|r| r.to_path_buf()))
        .filter(|root| root.join("lib").join("lean").is_dir())
    {
        return Some(root);
    }
    let out = std::process::Command::new("lean")
        .arg("--print-prefix")
        .output()
        .ok()
        .filter(|out| out.status.success())?;
    let root = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (!root.is_empty()).then(|| PathBuf::from(root))
}

/// `initSearchPath`: `LEAN_PATH`, then the sysroot's `lib/lean`.
fn search_path() -> SearchPath {
    let mut dirs: Vec<PathBuf> = std::env::var_os("LEAN_PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(root) = sysroot() {
        dirs.push(root.join("lib").join("lean"));
    }
    // spec 017 FR46: modules held in `.slean` files and stores, as `lean` finds them.
    slean_db::native::search_path(dirs)
}

pub fn main(args: &[String]) -> i32 {
    let (opts, rest): (Vec<&String>, Vec<&String>) = args
        .iter()
        .partition(|s| s.starts_with("--") && s.len() >= 3);
    if opts.iter().any(|o| *o == "--export-mdata") {
        eprintln!("slean: unsupported: `slean export --export-mdata` is not implemented yet");
        return 2;
    }
    let options = Options {
        export_unsafe: opts.iter().any(|o| *o == "--export-unsafe"),
        ignore_missing: opts.iter().any(|o| *o == "--ignore-missing"),
    };
    let split = rest.iter().position(|s| *s == "--");
    let (imports, constants) = match split {
        Some(i) => (&rest[..i], Some(&rest[i + 1..])),
        None => (&rest[..], None),
    };
    let modules: Vec<ModName> = imports.iter().map(|m| name_components(m)).collect();
    let constants: Option<Vec<Vec<String>>> =
        constants.map(|cs| cs.iter().map(|c| name_components(c)).collect());
    // Deep terms and long dependency chains recurse deeply.
    let worker = std::thread::Builder::new()
        .stack_size(4 << 30)
        .spawn(move || -> Result<(), String> {
            let env = load(&search_path(), &modules).map_err(|e| e.to_string())?;
            let ids: Option<Vec<NameId>> = match &constants {
                None => None,
                Some(cs) => {
                    let mut ids = Vec::with_capacity(cs.len());
                    let mut local = env.store.local();
                    for c in cs {
                        let mut n = NameId::ANONYMOUS;
                        for part in c {
                            n = slean_term::TermsMut::mk_name_str(&mut local, n, part);
                        }
                        if n.is_local() || !env.constants.contains_key(&n) {
                            if options.ignore_missing {
                                continue;
                            }
                            return Err(format!(
                                "Constant {} not found in environment.",
                                c.join(".")
                            ));
                        }
                        ids.push(n);
                    }
                    Some(ids)
                }
            };
            let stdout = std::io::stdout();
            let out = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
            export(&env, ids.as_deref(), options, out).map_err(|e| e.to_string())
        })
        .expect("spawn the export thread");
    match worker.join() {
        Ok(Ok(())) => 0,
        Ok(Err(e)) => {
            eprintln!("slean export: {e}");
            1
        }
        Err(_) => 1,
    }
}
