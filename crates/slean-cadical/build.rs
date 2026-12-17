//! Build script of slean-cadical (spec 028 DEC-3, spec 035 FR11): compiles the crate's cxx bridge
//! (`src/bridge.rs`) and its C++ side, written here to `OUT_DIR`, on every platform.
//!
//! CaDiCaL itself is compiled by cadical-sys (`=0.8.0`: CaDiCaL 3.0.1, the solver Lean v4.37.0
//! links), from the sources its package bundles, offline. Its build exports its package directory
//! to dependents (cxx-build's `DEP_CADICAL_CXXBRIDGE_DIR*`), which is how the bridge includes
//! `cadical-sys/cadical/src/cadical.hpp`. The defines are cadical-sys's: `CaDiCaL::Solver`'s layout
//! depends on them (`NTRACING`), so the bridge sees the class CaDiCaL was compiled as.

use std::path::PathBuf;

const BRIDGE_HPP: &str = r#"#pragma once
#include "cadical-sys/cadical/src/cadical.hpp"
#include "cadical-sys/cadical/src/tracer.hpp"
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <string>
#include <vector>
#include "rust/cxx.h"

namespace slean_cadical {

using Solver = ::CaDiCaL::Solver;
using Terminator = ::CaDiCaL::Terminator;

inline rust::String str_or_null(const char *str) {
    return str == nullptr ? rust::String("Null") : rust::String(str);
}

inline std::unique_ptr<Solver> constructor() {
    return std::unique_ptr<Solver>(new Solver());
}

inline rust::String signature() { return str_or_null(Solver::signature()); }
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
inline void resize(std::unique_ptr<Solver> &solver, int min_max_var) {
    solver->resize(min_max_var);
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

} // namespace slean_cadical
"#;

fn main() {
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR"));
    let include = out_dir.join("include");
    std::fs::create_dir_all(&include).expect("create OUT_DIR/include");
    std::fs::write(include.join("slean_cadical_bridge.hpp"), BRIDGE_HPP)
        .expect("write slean_cadical_bridge.hpp");

    cxx_build::bridge("src/bridge.rs")
        .include(&include)
        .flag_if_supported("-std=c++11")
        .warnings(false)
        .define("NDEBUG", None)
        .define("NBUILD", None)
        .define("NUNLOCKED", None)
        .define("NTRACING", None)
        .define("QUIET", None)
        .define("NCLOSEFROM", None)
        .debug(false)
        .opt_level(3)
        .compile("slean-cadical-bridge");

    println!("cargo:rerun-if-changed=src/bridge.rs");
    println!("cargo:rerun-if-changed=build.rs");
}
