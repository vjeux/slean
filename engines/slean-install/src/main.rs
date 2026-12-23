//! `slean-install [--tag TAG] [--repo OWNER/REPO] [--from URL] [--elan-home DIR] [--force]
//! [--no-fill]`: installs a slean release for elan (spec 035 FR19), and unpacks its Lean core pack
//! (spec 017 FR52). Without `--tag`, the latest release.
#![forbid(unsafe_code)]

use std::path::PathBuf;

fn usage() -> String {
    let repo = slean_install::REPO;
    format!(
        "usage: slean-install [--tag TAG] [--repo OWNER/REPO] [--from URL] [--elan-home DIR] [--force] [--no-fill]

Installs a slean release (default: the latest of {repo}) where elan keeps its toolchains,
checked against the release's SHA256SUMS. --from takes the assets from another base URL, such as
file:///path/to/a/copy. It unpacks the toolchain's Lean core pack (lib/lean/core.slean), so
that its first `lean` starts at once; --no-fill leaves that to the first `lean`. Then use it with
`elan default {repo}:TAG`, or name it in a project's lean-toolchain."
    )
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("slean-install: {e}");
            std::process::ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let mut tag = None;
    let mut repo = slean_install::REPO.to_string();
    let mut base_url = None;
    let mut elan_home = slean_install::elan_home();
    let mut force = false;
    let mut fill = true;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut value = || {
            it.next()
                .cloned()
                .ok_or_else(|| format!("{a}: a value\n\n{}", usage()))
        };
        match a.as_str() {
            "--tag" => tag = Some(value()?),
            "--repo" => repo = value()?,
            "--from" => base_url = Some(value()?),
            "--elan-home" => elan_home = Some(PathBuf::from(value()?)),
            "--force" => force = true,
            "--no-fill" => fill = false,
            "-h" | "--help" => {
                println!("{}", usage());
                return Ok(());
            }
            _ => return Err(format!("{a}?\n\n{}", usage())),
        }
    }
    let curl = PathBuf::from("curl");
    let tag = match tag {
        Some(t) => t,
        None => slean_install::latest_tag(&repo, &curl)?,
    };
    let elan_home = elan_home.ok_or("no ELAN_HOME and no HOME")?;
    let opts = slean_install::Install {
        repo: repo.clone(),
        tag: tag.clone(),
        base_url,
        elan_home,
        curl,
        force,
        fill,
    };
    let t = std::time::Instant::now();
    let done = slean_install::install(&opts)?;
    match done.unpacked {
        Some(u) => println!(
            "installed {repo}:{tag} in {} ({} files, {} MB) in {:.0} s",
            done.dir.display(),
            u.files,
            u.bytes >> 20,
            t.elapsed().as_secs_f64()
        ),
        None => println!("{repo}:{tag} is installed in {}", done.dir.display()),
    }
    if done.core_unpacked {
        println!("unpacked its Lean core (lib/lean/core.slean)");
    }
    println!("use it with `elan default {repo}:{tag}`, or `{repo}:{tag}` in lean-toolchain");
    Ok(())
}
