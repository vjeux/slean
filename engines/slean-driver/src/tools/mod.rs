//! The `main`s of the toolchain's tools that the multi-call `lean` runs when started under their
//! names (spec 004 FR26): Lean's Lake, `leanexport` and `leanchecker`, each over its library,
//! CaDiCaL's `cadical` (spec 028 DEC-3) and leangz's `leantar`.

/// `cadical`: CaDiCaL's command-line application (slean-cadical's port of its `App`), the solver
/// binary `bv_decide`'s external path runs.
pub mod cadical {
    pub fn main() -> ! {
        let args: Vec<String> = std::env::args().skip(1).collect();
        std::process::exit(slean_cadical::app::main(&args));
    }
}
/// `leantar`: Lake's module archive tool (slean-leantar's port of leangz v0.1.22-pre2), which stock
/// Lean ships as a binary of its own.
pub mod leantar {
    pub fn main() -> ! {
        slean_olean::leantar::cli::main(std::env::args_os().skip(1).collect())
    }
}
pub mod lake;
pub mod leanchecker;
pub mod leanexport;
pub mod leanmake;
