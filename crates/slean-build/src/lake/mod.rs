//! Lake compatibility: configuration, workspaces, module headers, traces and builds that are
//! bit-for-bit compatible with Lake v4.36.0 (`src/lake` in the Lean repository).

pub mod ansi;
pub mod bases;
pub mod build;
pub mod cdn;
pub mod cli_args;
pub mod config;
pub mod describe_cache;
pub mod exe;
#[cfg(unix)]
pub mod fork_server;
/// spec 030 FR29: no fork-server off Unix (no `fork`): every module job runs in a fresh process.
#[cfg(not(unix))]
pub mod fork_server {
    use super::build::LeanRunner;
    use std::path::Path;

    #[derive(Debug)]
    pub struct ForkServer;

    impl ForkServer {
        pub fn start(_: &Path, _: &str, _: &serde_json::Value) -> Option<ForkServer> {
            None
        }
    }

    impl LeanRunner for ForkServer {
        fn run(
            &self,
            _: &Path,
            _: &[String],
            _: &[(String, String)],
        ) -> Option<std::io::Result<std::process::Output>> {
            None
        }
    }
}
pub mod hash;
pub mod header;
pub mod lean_json;
pub mod mangle;
pub mod native;
pub mod offer;
pub mod slean_files;
pub mod toml;
pub mod trace;
pub mod workspace;

/// spec 031 FR18: the file slean-lake writes into a build directory a downloaded build archive was
/// unpacked into (slean-lake's `build::archive::ARCHIVE_MARKER`, which a test keeps equal).
pub const ARCHIVE_MARKER: &str = ".slean-archive";
