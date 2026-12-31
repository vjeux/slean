//! spec 015 FR35: just-in-time code in Linux perf's JIT map. Under `SLEAN_DEBUG=perf-map`, each
//! function compiled just in time is appended to `/tmp/perf-<pid>.map` once its address is final,
//! as `<start> <size> <name>` (hexadecimal start and size), the form `perf report` reads for code
//! that has no symbol in a mapped file. The name is the Lean declaration's, after its tier
//! (`[jit1]` quick, `[jit2]` thorough), so that a profile tells interpreted code (slean-ir's own
//! frames) from compiled Lean code and attributes the latter to its declarations.

use slean_base::sync::{Mutex, OnceLock};
use std::io::Write;
use std::path::PathBuf;

/// Whether `SLEAN_DEBUG=perf-map` is set (read once per process).
pub(crate) fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| slean_base::debug("perf-map"))
}

/// The map perf reads for process `pid`: always under `/tmp`, whatever `TMPDIR` says.
fn path(pid: u32) -> PathBuf {
    PathBuf::from(format!("/tmp/perf-{pid}.map"))
}

/// One line of the map: `name` compiled at `start`, `size` bytes long.
fn line(start: usize, size: usize, name: &str) -> String {
    format!("{start:x} {size:x} {name}\n")
}

/// Appends `entries` (start, size, name) to this process's map. A forked child gets a map of its
/// own: the file is reopened when the process id is not the one it was opened for. A failure to
/// write is ignored: the map is a profiling aid that must never change what a program does.
pub(crate) fn record(entries: &[(usize, usize, String)]) {
    static FILE: Mutex<Option<(u32, std::fs::File)>> = Mutex::new(None);
    if entries.is_empty() {
        return;
    }
    let pid = std::process::id();
    let mut file = FILE.lock().unwrap_or_else(|e| e.into_inner());
    if file.as_ref().is_none_or(|(p, _)| *p != pid) {
        let Ok(f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path(pid))
        else {
            return;
        };
        *file = Some((pid, f));
    }
    let Some((_, f)) = file.as_mut() else {
        return;
    };
    let text: String = entries
        .iter()
        .filter(|(_, size, _)| *size > 0)
        .map(|(start, size, name)| line(*start, *size, name))
        .collect();
    let _ = f.write_all(text.as_bytes());
}

#[cfg(test)]
mod tests {
    /// spec 015 FR35: entries land in `/tmp/perf-<pid>.map` as perf reads them (hexadecimal start
    /// and size, then the name, which may hold spaces), appended across calls; empty functions are
    /// left out. (Windows has no `/tmp`, and nobody there who would read it.)
    #[cfg(unix)]
    #[test]
    fn entries_are_appended_in_perf_format() {
        let p = super::path(std::process::id());
        let _ = std::fs::remove_file(&p);
        super::record(&[(0x7f00_0000_1000, 0x40, "[jit1] Foo.bar".to_string())]);
        super::record(&[
            (0x7f00_0000_2000, 0x123, "[jit2] Foo.baz._lam_0".to_string()),
            (0x7f00_0000_3000, 0, "[jit2] Empty".to_string()),
        ]);
        let text = std::fs::read_to_string(&p).unwrap();
        let _ = std::fs::remove_file(&p);
        assert_eq!(
            text,
            "7f0000001000 40 [jit1] Foo.bar\n7f0000002000 123 [jit2] Foo.baz._lam_0\n"
        );
    }
}
