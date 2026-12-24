//! Windows build script for `slean-cadical` (spec 028 DEC-3, spec 035 FR11).
//!
//! On Unix, `cadical-sys = "=0.4.1"` compiles CaDiCaL 2.1.2 and its cxx bridge directly.
//! On Windows (`x86_64-pc-windows-gnullvm`), `cadical-sys 0.4.1`'s own build script fails because
//! it compiles POSIX-only `mobical.cpp` (which uses `fork`/`wait`/`SIGBUS`), matches `/cadical.cpp`
//! with a forward slash only, and omits `#include <cstdlib>` in `cadical_bridge.hpp`.
//! Here we compile the exact same CaDiCaL 2.1.2 sources (excluding `cadical.cpp` and `mobical.cpp`
//! by file name) and our Windows cxx bridge with identical defines (`NDEBUG`, `NBUILD`,
//! `NUNLOCKED`, `NTRACING`, `QUIET`, `NCLOSEFROM`, `VERSION="2.1.2"`).

fn main() {
    println!("cargo:rerun-if-env-changed=SLEAN_INTERNAL_CADICAL_SRC");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows") {
        return;
    }
    win::build();
}

mod win {
    use sha2::{Digest, Sha256};
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const CADICAL_URL: &str =
        "https://github.com/arminbiere/cadical/archive/refs/tags/rel-2.1.2.tar.gz";
    const CADICAL_SHA256: &str = "292c2bb8d712d6d05fce3d3df63b922b8fa45e03974a79f7bae5bf68c284f131";

    const BRIDGE_HPP: &str = r#"#pragma once
#include "cadical.hpp"
#include "tracer.hpp"
#include <cstdlib>
#include <memory>
#include <string>
#include <vector>
#include "rust/cxx.h"

using CaDiCaL::Solver;
using CaDiCaL::Terminator;

inline rust::String _slean_cadical_str(const char *str) {
    return str == nullptr ? rust::String("Null") : rust::String(str);
}

inline std::unique_ptr<Solver> constructor() {
    return std::unique_ptr<Solver>(new Solver());
}

inline rust::String signature() { return _slean_cadical_str(Solver::signature()); }
inline rust::String version() { return Solver::version(); }

inline void add(std::unique_ptr<Solver> &solver, int literal) { solver->add(literal); }
inline void clause6(std::unique_ptr<Solver> &solver, const rust::Slice<const int> v) {
    solver->clause(v.data(), v.size());
}
inline bool inconsistent(std::unique_ptr<Solver> &solver) { return solver->inconsistent(); }
inline void assume(std::unique_ptr<Solver> &solver, int lit) { solver->assume(lit); }
inline int solve(std::unique_ptr<Solver> &solver) { return solver->solve(); }
inline int val(std::unique_ptr<Solver> &solver, int lit) { return solver->val(lit); }
inline bool flip(std::unique_ptr<Solver> &solver, int lit) { return solver->flip(lit); }
inline bool flippable(std::unique_ptr<Solver> &solver, int lit) { return solver->flippable(lit); }
inline bool failed(std::unique_ptr<Solver> &solver, int lit) { return solver->failed(lit); }
inline void constrain(std::unique_ptr<Solver> &solver, int lit) { solver->constrain(lit); }
inline bool constraint_failed(std::unique_ptr<Solver> &solver) {
    return solver->constraint_failed();
}
inline int lookahead(std::unique_ptr<Solver> &solver) { return solver->lookahead(); }
inline void reset_assumptions(std::unique_ptr<Solver> &solver) { solver->reset_assumptions(); }
inline void reset_constraint(std::unique_ptr<Solver> &solver) { solver->reset_constraint(); }
inline int state(const std::unique_ptr<Solver> &solver) { return solver->state(); }
inline int status(const std::unique_ptr<Solver> &solver) { return solver->status(); }
inline int vars(std::unique_ptr<Solver> &solver) { return solver->vars(); }
inline void reserve(std::unique_ptr<Solver> &solver, int min_max_var) {
    solver->reserve(min_max_var);
}
inline bool is_valid_option(rust::String name) { return Solver::is_valid_option(name.c_str()); }
inline bool is_preprocessing_option(rust::String name) {
    return Solver::is_preprocessing_option(name.c_str());
}
inline bool is_valid_long_option(rust::String arg) {
    return Solver::is_valid_long_option(arg.c_str());
}
inline int get(std::unique_ptr<Solver> &solver, rust::String name) {
    return solver->get(name.c_str());
}
inline bool set(std::unique_ptr<Solver> &solver, rust::String name, int val) {
    return solver->set(name.c_str(), val);
}
inline bool set_long_option(std::unique_ptr<Solver> &solver, rust::String arg) {
    return solver->set_long_option(arg.c_str());
}
inline bool is_valid_configuration(rust::String name) {
    return Solver::is_valid_configuration(name.c_str());
}
inline bool configure(std::unique_ptr<Solver> &solver, rust::String name) {
    return solver->configure(name.c_str());
}
inline void optimize(std::unique_ptr<Solver> &solver, int val) { solver->optimize(val); }
inline bool limit(std::unique_ptr<Solver> &solver, rust::String arg, int val) {
    return solver->limit(arg.c_str(), val);
}
inline bool is_valid_limit(std::unique_ptr<Solver> &solver, rust::String arg) {
    return solver->is_valid_limit(arg.c_str());
}
inline int active(const std::unique_ptr<Solver> &solver) { return solver->active(); }
inline int64_t redundant(const std::unique_ptr<Solver> &solver) { return solver->redundant(); }
inline int64_t irredundant(const std::unique_ptr<Solver> &solver) { return solver->irredundant(); }
inline int simplify(std::unique_ptr<Solver> &solver, int rounds) {
    return solver->simplify(rounds);
}
inline void terminate(std::unique_ptr<Solver> &solver) { solver->terminate(); }
inline bool frozen(const std::unique_ptr<Solver> &solver, int lit) { return solver->frozen(lit); }
inline void freeze(std::unique_ptr<Solver> &solver, int lit) { solver->freeze(lit); }
inline void melt(std::unique_ptr<Solver> &solver, int lit) { solver->melt(lit); }
inline int fixed(const std::unique_ptr<Solver> &solver, int lit) { return solver->fixed(lit); }
inline void phase(std::unique_ptr<Solver> &solver, int lit) { solver->phase(lit); }
inline void unphase(std::unique_ptr<Solver> &solver, int lit) { solver->unphase(lit); }
inline void conclude(std::unique_ptr<Solver> &solver) { solver->conclude(); }
inline void usage() { Solver::usage(); }
inline void configurations() { Solver::configurations(); }
inline void statistics(std::unique_ptr<Solver> &solver) { solver->statistics(); }
inline void resources(std::unique_ptr<Solver> &solver) { solver->resources(); }

struct CustomTerminator : public Terminator {
    uint8_t *s;
    rust::Fn<bool(uint8_t *)> f;
    CustomTerminator(uint8_t *s, rust::Fn<bool(uint8_t *)> f) : s(s), f(f) {}
    bool terminate() override { return f(s); }
};

inline std::unique_ptr<Terminator> new_terminator(
    uint8_t *initial_state,
    rust::Fn<bool(uint8_t *)> terminate_fn
) {
    return std::unique_ptr<Terminator>(new CustomTerminator(initial_state, terminate_fn));
}

inline void connect_terminator(
    std::unique_ptr<Solver> &solver,
    std::unique_ptr<Terminator> &terminator
) {
    solver->connect_terminator(terminator.get());
}

inline void disconnect_terminator(std::unique_ptr<Solver> &solver) {
    solver->disconnect_terminator();
}
"#;

    fn is_cadical_root(dir: &Path) -> bool {
        dir.join("src").join("solver.cpp").is_file() && dir.join("VERSION").is_file()
    }

    /// CaDiCaL's sources in `dir`'s `vendor`, by either name that `cargo vendor` gives the crate that has them.
    fn vendored(dir: &Path) -> Option<PathBuf> {
        let of = |name: &str| dir.join("vendor").join(name).join("cadical");
        let names = ["cadical-sys", "cadical-sys-0.4.1"];
        names.map(of).into_iter().find(|d| is_cadical_root(d))
    }

    fn find_local_cadical(out_dir: &Path) -> Option<PathBuf> {
        if let Some(named) = std::env::var_os("SLEAN_INTERNAL_CADICAL_SRC").map(PathBuf::from) {
            let named_right = is_cadical_root(&named);
            assert!(
                named_right,
                "slean-cadical: SLEAN_INTERNAL_CADICAL_SRC: {}: not CaDiCaL's sources",
                named.display()
            );
            return Some(named);
        }
        let cached = out_dir.join("cadical-rel-2.1.2");
        if is_cadical_root(&cached) {
            return Some(cached);
        }
        if let Ok(cargo_home) = std::env::var("CARGO_HOME") {
            let cargo_home = PathBuf::from(cargo_home);
            let reg = cargo_home.join("registry").join("src");
            if let Ok(entries) = std::fs::read_dir(&reg) {
                for entry in entries.flatten() {
                    let cand = entry.path().join("cadical-sys-0.4.1").join("cadical");
                    if is_cadical_root(&cand) {
                        return Some(cand);
                    }
                }
            }
            for dir in [Some(&*cargo_home), cargo_home.parent()]
                .into_iter()
                .flatten()
            {
                if let Some(found) = vendored(dir) {
                    return Some(found);
                }
            }
        }
        if let Ok(manifest) = std::env::var("CARGO_MANIFEST_DIR") {
            let root = PathBuf::from(manifest);
            for anc in root.ancestors().take(4) {
                if let Some(found) = vendored(anc) {
                    return Some(found);
                }
            }
        }
        None
    }

    fn download_cadical(out_dir: &Path) -> PathBuf {
        let tgz = out_dir.join("cadical-rel-2.1.2.tar.gz");
        let curl = if cfg!(windows) { "curl.exe" } else { "curl" };
        let st = Command::new(curl)
            .args(["-fsSL", CADICAL_URL, "-o"])
            .arg(&tgz)
            .status()
            .expect("slean-cadical: failed to run curl (set SLEAN_INTERNAL_CADICAL_SRC for offline builds)");
        assert!(
            st.success(),
            "slean-cadical: curl failed downloading CaDiCaL 2.1.2 (set SLEAN_INTERNAL_CADICAL_SRC for offline builds)"
        );
        let bytes = std::fs::read(&tgz).expect("read downloaded cadical tarball");
        let got: String = Sha256::digest(&bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(
            got, CADICAL_SHA256,
            "slean-cadical: SHA-256 mismatch for CaDiCaL 2.1.2 tarball"
        );
        let st = Command::new("tar")
            .arg("-xzf")
            .arg(&tgz)
            .arg("-C")
            .arg(out_dir)
            .status()
            .expect("slean-cadical: failed to run tar");
        assert!(
            st.success(),
            "slean-cadical: tar failed extracting CaDiCaL 2.1.2"
        );
        let dir = out_dir.join("cadical-rel-2.1.2");
        assert!(
            is_cadical_root(&dir),
            "slean-cadical: extracted archive missing src/solver.cpp"
        );
        dir
    }

    pub fn build() {
        let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR"));
        let cadical = find_local_cadical(&out_dir).unwrap_or_else(|| download_cadical(&out_dir));
        let src_dir = cadical.join("src");
        let version = std::fs::read_to_string(cadical.join("VERSION"))
            .expect("slean-cadical: missing VERSION")
            .trim()
            .to_string();

        let bridge_hpp = out_dir.join("slean_cadical_bridge.hpp");
        std::fs::write(&bridge_hpp, BRIDGE_HPP).expect("write slean_cadical_bridge.hpp");

        let mut build = cxx_build::bridge("src/win_bridge.rs");
        build
            .cpp(true)
            .include(&out_dir)
            .include(&src_dir)
            .flag_if_supported("-std=c++11")
            .warnings(false)
            .define("NDEBUG", None)
            .define("NBUILD", None)
            .define("NUNLOCKED", None)
            .define("NTRACING", None)
            .define("QUIET", None)
            .define("NCLOSEFROM", None)
            .define("VERSION", format!("\"{version}\"").as_str())
            .debug(false)
            .opt_level(3);

        let mut files = Vec::new();
        for entry in std::fs::read_dir(&src_dir).expect("read cadical/src") {
            let path = entry.expect("dir entry").path();
            let is_cpp = path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("cpp"));
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if is_cpp
                && !name.eq_ignore_ascii_case("cadical.cpp")
                && !name.eq_ignore_ascii_case("mobical.cpp")
            {
                files.push(path);
            }
        }
        files.sort();
        build.files(&files);

        println!("cargo:rerun-if-changed=src/win_bridge.rs");
        println!("cargo:rerun-if-changed=build.rs");

        if build.get_compiler().is_like_clang() {
            build.cpp_set_stdlib("c++");
        }
        build.compile("slean-cadical-win-bridge");
    }
}
