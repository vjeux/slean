//! spec 035 FR4, DEC-9: the files a release takes from Lean's own source tarball (pinned and
//! verified by `lean_src`) rather than from a stock toolchain. Lean's install copies some of them
//! from its sources: `src/lean` (every `.lean` and `.md` file of its `src/`, for go-to-definition
//! into the core), `bin/leanmake`, `LICENSE`, `LICENSES` and the headers Lean writes by hand
//! (`include/lean/lean.h`, `lean_gmp.h`, `lean_libuv.h`). Its build fills in the others from
//! templates (`include/lean/config.h`, `version.h`, `share/lean/lean.mk`), and so does this module,
//! the way Lean's release build does, with one exception: `lean.mk` names the toolchain's own
//! `llvm-ar` (`leanmake` puts the toolchain's `bin` first on the path) where Lean's names the
//! `llvm-ar` of its build machine.

use crate::release::Platform;
use std::path::{Path, PathBuf};

/// The headers Lean's install copies from `src/include/lean` (spec 035 FR4).
const HEADERS: [&str; 3] = ["lean.h", "lean_gmp.h", "lean_libuv.h"];

/// The release paths this module writes; whatever a stock copy put there is removed first.
const OWNED: [&str; 10] = [
    "src/lean",
    "share/lean/lean.mk",
    "LICENSE",
    "LICENSES",
    "bin/leanmake",
    "include/lean/config.h",
    "include/lean/version.h",
    "include/lean/lean.h",
    "include/lean/lean_gmp.h",
    "include/lean/lean_libuv.h",
];

/// `template` with every `@NAME@` of `vars` replaced; a placeholder left over is an error, so a
/// Lean version whose templates grew one fails the build rather than shipping it unfilled.
pub(crate) fn fill(template: &str, vars: &[(&str, &str)]) -> Result<String, String> {
    let mut out = template.to_string();
    for (name, value) in vars {
        out = out.replace(&format!("@{name}@"), value);
    }
    let bytes = out.as_bytes();
    for (i, b) in bytes.iter().enumerate() {
        if *b != b'@' {
            continue;
        }
        let name: Vec<u8> = bytes[i + 1..]
            .iter()
            .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || **c == b'_')
            .copied()
            .collect();
        if !name.is_empty() && bytes.get(i + 1 + name.len()) == Some(&b'@') {
            return Err(format!(
                "a template's @{}@ has no value (spec 035 FR4)",
                String::from_utf8_lossy(&name)
            ));
        }
    }
    Ok(out)
}

/// The LLVM triple Lean's release build records for `platform` (`LEAN_PLATFORM_TARGET`).
fn platform_target(platform: Platform) -> &'static str {
    match platform {
        Platform::Linux => "x86_64-unknown-linux-gnu",
        Platform::LinuxAarch64 => "aarch64-unknown-linux-gnu",
        Platform::DarwinAarch64 => "arm64-apple-darwin",
        Platform::Darwin => "x86_64-apple-darwin",
        Platform::Windows => "x86_64-w64-windows-gnu",
    }
}

/// `src/version.h.in` filled in as Lean's release build does for `lean` (`4.36.0`, or `4.37.0-rc2`
/// with its special description) on `platform`.
pub fn version_h(template: &str, lean: &str, platform: Platform) -> Result<String, String> {
    let (core, desc) = lean.split_once('-').unwrap_or((lean, ""));
    let parts: Vec<&str> = core.split('.').collect();
    let [major, minor, patch] = parts[..] else {
        return Err(format!("{lean}: not a Lean version"));
    };
    let manual = format!("https://lean-lang.org/doc/reference/{lean}/");
    fill(
        template,
        &[
            ("LEAN_VERSION_MAJOR", major),
            ("LEAN_VERSION_MINOR", minor),
            ("LEAN_VERSION_PATCH", patch),
            ("LEAN_VERSION_IS_RELEASE", "1"),
            ("LEAN_SPECIAL_VERSION_DESC", desc),
            ("LEAN_VERSION_STRING", lean),
            ("LEAN_PLATFORM_TARGET", platform_target(platform)),
            ("LEAN_MANUAL_ROOT", &manual),
        ],
    )
}

/// `src/config.h.in` filled in as Lean's release build does: mimalloc on, not stage 0, and (Lean
/// v4.34 and before) no lazy reference counting.
pub fn config_h(template: &str) -> Result<String, String> {
    fill(
        template,
        &[
            ("LEAN_MIMALLOC", "#define LEAN_MIMALLOC"),
            ("LEAN_LAZY_RC", ""),
            ("LEAN_IS_STAGE0", "#define LEAN_IS_STAGE0 0"),
        ],
    )
}

/// `src/lean.mk.in` filled in as Lean's release build does on `platform` (`src/CMakeLists.txt`:
/// `LEAN_EXTRA_MAKE_OPTS` is `-DwarningAsError=true`, then `LEAN_EXTRA_OPTS`, which macOS's
/// multithreaded build gives a bigger thread stack), except that `LEAN_AR` is the toolchain's own
/// `llvm-ar`, found on the path `leanmake` sets, rather than a path of Lean's build machine.
pub fn lean_mk(template: &str, platform: Platform) -> Result<String, String> {
    let mut extra = " -Dinterpreter.prefer_native=false -Dpp.rawOnError=true".to_string();
    if matches!(platform, Platform::Darwin | Platform::DarwinAarch64) {
        extra.push_str(" -s40000");
    }
    let make_opts = format!(" -DwarningAsError=true {extra}");
    let (separator, system) = match platform {
        Platform::Linux | Platform::LinuxAarch64 => (":", "Linux"),
        Platform::Darwin | Platform::DarwinAarch64 => (":", "Darwin"),
        Platform::Windows => (";", "Windows"),
    };
    fill(
        template,
        &[
            ("CMAKE_AR", "llvm-ar"),
            ("LEAN_EXTRA_MAKE_OPTS", &make_opts),
            ("LEAN_PATH_SEPARATOR", separator),
            ("CMAKE_SYSTEM_NAME", system),
        ],
    )
}

/// The files of Lean's `src/` its install copies into `src/lean`: every `.lean` and `.md` file
/// (`install(DIRECTORY src/ FILES_MATCHING PATTERN "*.lean" PATTERN "*.md")`), relative to `src/`.
pub fn source_files(src: &Path) -> Result<Vec<PathBuf>, String> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            if kind.is_dir() {
                walk(root, &path, out)?;
            } else if kind.is_file() && path.extension().is_some_and(|x| x == "lean" || x == "md") {
                out.push(path.strip_prefix(root).unwrap_or(&path).to_path_buf());
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(src, src, &mut out)?;
    out.sort();
    Ok(out)
}

fn copy(from: &Path, to: &Path) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::copy(from, to).map_err(|e| format!("{}: {e}", from.display()))?;
    Ok(())
}

fn write(to: &Path, text: &str) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::write(to, text).map_err(|e| format!("{}: {e}", to.display()))
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// spec 035 FR4, DEC-9: writes into `stage` (a release's toolchain directory) what it takes from
/// `source`, a verified extraction of Lean `lean`'s source tarball (`lean_src::ensure`), in place of
/// whatever a stock copy put there; returns how many files `src/lean` holds.
pub fn install(
    source: &Path,
    stage: &Path,
    lean: &str,
    platform: Platform,
) -> Result<usize, String> {
    for rel in OWNED {
        let path = stage.join(rel);
        if path.is_dir() {
            std::fs::remove_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        } else if path.symlink_metadata().is_ok() {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    let src = source.join("src");
    let files = source_files(&src)?;
    for rel in &files {
        copy(&src.join(rel), &stage.join("src/lean").join(rel))?;
    }
    for rel in ["LICENSE", "LICENSES"] {
        copy(&source.join(rel), &stage.join(rel))?;
    }
    let leanmake = stage.join("bin/leanmake");
    copy(&src.join("bin/leanmake"), &leanmake)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&leanmake, std::fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("{}: {e}", leanmake.display()))?;
    }
    for h in HEADERS {
        copy(
            &src.join("include/lean").join(h),
            &stage.join("include/lean").join(h),
        )?;
    }
    write(
        &stage.join("include/lean/config.h"),
        &config_h(&read(&src.join("config.h.in"))?)?,
    )?;
    write(
        &stage.join("include/lean/version.h"),
        &version_h(&read(&src.join("version.h.in"))?, lean, platform)?,
    )?;
    write(
        &stage.join("share/lean/lean.mk"),
        &lean_mk(&read(&src.join("lean.mk.in"))?, platform)?,
    )?;
    Ok(files.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR4: Lean v4.36.0's `version.h.in` and `config.h.in` filled in for Linux are the
    /// files of Lean's own v4.36.0 Linux release, byte for byte; a release candidate gets its special
    /// description, and a placeholder the module does not know fails.
    #[test]
    fn headers_are_filled_in_as_leans_release_build_does() {
        let version_in = "#pragma once\n#define LEAN_VERSION_MAJOR @LEAN_VERSION_MAJOR@\n#define LEAN_VERSION_MINOR @LEAN_VERSION_MINOR@\n#define LEAN_VERSION_PATCH @LEAN_VERSION_PATCH@\n#define LEAN_VERSION_IS_RELEASE @LEAN_VERSION_IS_RELEASE@\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"@LEAN_SPECIAL_VERSION_DESC@\"\n\n#define LEAN_VERSION_STRING \"@LEAN_VERSION_STRING@\"\n\n#define LEAN_PLATFORM_TARGET \"@LEAN_PLATFORM_TARGET@\"\n\n#define LEAN_MANUAL_ROOT \"@LEAN_MANUAL_ROOT@\"\n";
        let stock = "#pragma once\n#define LEAN_VERSION_MAJOR 4\n#define LEAN_VERSION_MINOR 36\n#define LEAN_VERSION_PATCH 0\n#define LEAN_VERSION_IS_RELEASE 1\n\n// Additional version description like \"nightly-2018-03-11\"\n#define LEAN_SPECIAL_VERSION_DESC \"\"\n\n#define LEAN_VERSION_STRING \"4.36.0\"\n\n#define LEAN_PLATFORM_TARGET \"x86_64-unknown-linux-gnu\"\n\n#define LEAN_MANUAL_ROOT \"https://lean-lang.org/doc/reference/4.36.0/\"\n";
        assert_eq!(
            version_h(version_in, "4.36.0", Platform::Linux).unwrap(),
            stock
        );
        let rc = version_h(version_in, "4.37.0-rc2", Platform::DarwinAarch64).unwrap();
        assert!(
            rc.contains("#define LEAN_SPECIAL_VERSION_DESC \"rc2\"\n"),
            "{rc}"
        );
        assert!(
            rc.contains("#define LEAN_VERSION_STRING \"4.37.0-rc2\"\n"),
            "{rc}"
        );
        assert!(rc.contains("\"arm64-apple-darwin\""), "{rc}");
        assert!(version_h(version_in, "4.36", Platform::Linux).is_err());
        let config_in =
            "#pragma once\n#include <lean/version.h>\n\n@LEAN_MIMALLOC@\n@LEAN_IS_STAGE0@\n";
        assert_eq!(
            config_h(config_in).unwrap(),
            "#pragma once\n#include <lean/version.h>\n\n#define LEAN_MIMALLOC\n#define LEAN_IS_STAGE0 0\n"
        );
        // Lean v4.34's template, with its lazy reference counting left undefined.
        assert_eq!(
            config_h("@LEAN_MIMALLOC@\n@LEAN_LAZY_RC@\n@LEAN_IS_STAGE0@\n").unwrap(),
            "#define LEAN_MIMALLOC\n\n#define LEAN_IS_STAGE0 0\n"
        );
        assert!(config_h("@LEAN_SOMETHING_NEW@\n").is_err());
    }

    /// spec 035 FR4: `lean.mk` gets Lean's release options and its platform's separator and system
    /// name, with the toolchain's own `llvm-ar` rather than a build machine's; make's own `@` and `$@`
    /// are not placeholders.
    #[test]
    fn lean_mk_is_filled_in_with_no_build_machine_path() {
        let template = "LEAN_AR = @CMAKE_AR@\nLEAN_OPTS += @LEAN_EXTRA_MAKE_OPTS@\nexport LEAN_PATH += @LEAN_PATH_SEPARATOR@$(OLEAN_OUT)\nifeq (@CMAKE_SYSTEM_NAME@, Windows)\n\t@rm -f $@\n\t@$(LEAN_AR) rcs $@ @$@.in\n";
        let linux = lean_mk(template, Platform::Linux).unwrap();
        assert_eq!(
            linux,
            "LEAN_AR = llvm-ar\nLEAN_OPTS +=  -DwarningAsError=true  -Dinterpreter.prefer_native=false -Dpp.rawOnError=true\nexport LEAN_PATH += :$(OLEAN_OUT)\nifeq (Linux, Windows)\n\t@rm -f $@\n\t@$(LEAN_AR) rcs $@ @$@.in\n"
        );
        let mac = lean_mk(template, Platform::DarwinAarch64).unwrap();
        assert!(mac.contains("-Dpp.rawOnError=true -s40000\n"), "{mac}");
        assert!(mac.contains("ifeq (Darwin, Windows)"), "{mac}");
        let windows = lean_mk(template, Platform::Windows).unwrap();
        assert!(windows.contains("LEAN_PATH += ;$(OLEAN_OUT)"), "{windows}");
        assert!(windows.contains("ifeq (Windows, Windows)"), "{windows}");
    }

    /// spec 035 FR4: `src/lean` is every `.lean` and `.md` file of Lean's `src/`, nothing else.
    #[test]
    fn src_lean_is_the_lean_and_md_files_of_leans_src() {
        let dir = std::env::temp_dir().join(format!("slean-release-src-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for f in [
            "Init.lean",
            "Init/Core.lean",
            "lake/README.md",
            "cmake/Modules/README.md",
            "runtime/object.cpp",
            "include/lean/lean.h",
            "lean.mk.in",
        ] {
            write(&dir.join(f), "x").unwrap();
        }
        let files = source_files(&dir).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            files,
            [
                "Init/Core.lean",
                "Init.lean",
                "cmake/Modules/README.md",
                "lake/README.md"
            ]
            .map(PathBuf::from)
        );
    }
}
