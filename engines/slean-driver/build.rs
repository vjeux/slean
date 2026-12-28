//! Sets `cfg(slean_lake_linked)`, `cfg(slean_leanexport_linked)` and `cfg(slean_leanchecker_linked)`
//! when the toolchain's binary links Lean's compiled code: `SLEAN_INTERNAL_LINK_ARGS` names the link
//! arguments `cargo xtask slean` writes for the multi-call binary (spec 004 FR26), whose package
//! (slean-cli) reads them. The tools' `main`s (src/tools) call into Lake's, LeanExport's and
//! LeanChecker's compiled code only then, so that `cargo build` and CI stay free of the Lean build.
//! Its test binaries link as the binary's crates do (spec 004 FR54).
//!
//! And it says how the program is built, for `lean --slean-version --verbose` (spec 004 FR94).

include!("../../engines/slean-rt-core/build_support/test_link.rs");

fn main() {
    test_link("../..");
    println!("cargo::rustc-env=HOW_IT_IS_BUILT={}", how_it_is_built());
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    for cfg in [
        "slean_lake_linked",
        "slean_leanexport_linked",
        "slean_leanchecker_linked",
    ] {
        println!("cargo::rustc-check-cfg=cfg({cfg})");
        // spec 002 FR28/FR29: as slean-frontend's `slean_linked`.
        if std::env::var_os("SLEAN_INTERNAL_LINK_ARGS").is_some()
            || (std::env::var_os("CARGO_FEATURE_SLEAN_RUNTIME").is_some()
                && std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows"))
        {
            println!("cargo::rustc-cfg={cfg}");
        }
    }
}

/// How this program is built, as far as its speed goes by it: the profile's name and what it has ([`settings_of`]), the options that rustc gets besides the
/// profile's, the features, and rustc. (No option may be left out here that changes the code. What `cargo --config` says of a profile, no build script is
/// told, and for a variable that sets it for one package alone cargo doesn't ask this one again.)
fn how_it_is_built() -> String {
    // (the variable `PROFILE` says `release` for all profiles that are built on it: the profile's directory has its name)
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let build = out
        .ancestors()
        .find(|dir| dir.file_name() == Some("build".as_ref()));
    let profile = build.and_then(|dir| dir.parent()?.file_name()?.to_str().map(str::to_string));
    let profile = profile.unwrap_or_else(|| std::env::var("PROFILE").unwrap());
    // (cargo's own directory for `dev` is called otherwise)
    let settings = settings_of(match profile.as_str() {
        "debug" => "dev",
        profile => profile,
    });
    // (each is known to cargo: `slean-runtime` is `CARGO_FEATURE_SLEAN_RUNTIME`)
    let mut features: Vec<String> = std::env::vars()
        .filter_map(|(name, _)| Some(name.strip_prefix("CARGO_FEATURE_")?.to_lowercase()))
        .collect();
    features.sort();
    let given = std::env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let mut options = Vec::new();
    let mut given = given.split('\x1f').filter(|o| !o.is_empty());
    while let Some(option) = given.next() {
        let option = match option {
            // (`-C x` and `-Cx` are one)
            "-C" | "-Z" | "--cfg" | "--remap-path-prefix" | "--check-cfg" => {
                format!("{option}{}", given.next().unwrap_or_default())
            }
            _ => option.to_string(),
        };
        // which file the profile lies in, and where the sources, say nothing of the code; and these three change none
        let says_nothing = [
            "--remap-path-prefix",
            "--check-cfg",
            "-Zthreads",
            "-Zallow-features",
        ];
        if says_nothing.iter().any(|o| option.starts_with(o))
            || option == "--cfgslean_no_crosscheck"
        {
            continue;
        }
        let trained = option.starts_with("-Cprofile-use=");
        options.push(if trained {
            "-Cprofile-use".into()
        } else {
            option
        });
    }
    let rustc = std::process::Command::new(std::env::var_os("RUSTC").unwrap())
        .arg("--version")
        .output();
    let rustc = rustc.map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let or_none = |all: Vec<String>| match all.is_empty() {
        true => "none".to_string(),
        false => all.join(" "),
    };
    format!(
        "profile {profile} {settings}; options {}; features {}; {}",
        or_none(options),
        or_none(features),
        rustc.unwrap_or_default()
    )
}

/// What the profile `name` has: a digest of its part of the workspace's `Cargo.toml`, with what it's built on, and each setting that the environment has
/// for a profile (`CARGO_PROFILE_GATE_LTO=fat`), of which rustc's options say nothing.
fn settings_of(name: &str) -> String {
    let file = "../../Cargo.toml";
    println!("cargo::rerun-if-changed={file}");
    let text = std::fs::read_to_string(file).unwrap();
    let (mut says, mut given) = (Vec::new(), Vec::new());
    let mut next = Some(name.to_string());
    while let Some(name) = next.take() {
        // (how macros and build scripts are built is none of the program's)
        let own = format!("[profile.{name}");
        let mut is_its = false;
        for line in text.lines().map(str::trim) {
            if line.starts_with('[') {
                let rest = line.strip_prefix(&own);
                is_its = rest.is_some_and(|rest| {
                    rest.starts_with([']', '.']) && !rest.contains("build-override")
                });
            }
            if !is_its || line.is_empty() || line.starts_with('#') {
                continue;
            }
            says.push(line.to_string());
            let on = line.strip_prefix("inherits = ");
            next = on.map(|on| on.trim_matches('"').to_string()).or(next);
        }
        let its = format!("CARGO_PROFILE_{}_", name.to_uppercase().replace('-', "_"));
        given.extend(
            std::env::vars()
                .filter(|(name, _)| name.starts_with(&its) && !name.contains("BUILD_OVERRIDE"))
                .map(|(name, value)| format!(" {name}={value}")),
        );
        // (cargo asks this script again only for variables that it has named)
        for setting in [
            "CODEGEN_UNITS",
            "DEBUG",
            "DEBUG_ASSERTIONS",
            "INCREMENTAL",
            "INHERITS",
            "LTO",
            "OPT_LEVEL",
            "OVERFLOW_CHECKS",
            "PANIC",
            "RPATH",
            "SPLIT_DEBUGINFO",
            "STRIP",
        ] {
            println!("cargo::rerun-if-env-changed={its}{setting}");
        }
    }
    use std::hash::{Hash as _, Hasher as _};
    // (rustc's version, by which this hash goes, is in the line too)
    let mut digest = std::hash::DefaultHasher::new();
    says.hash(&mut digest);
    given.sort();
    format!("{:08x}{}", digest.finish() as u32, given.concat())
}
