//! `SLEAN_EXT_PROFILE=<file>`: for every persistent extension, how long its imported state took
//! to build (`addImportedFn`, in `finalizePersistentExtensions`) and whether anything read the
//! extension's state after the import, appended to `<file>` when the process exits (one line per
//! extension: `<idx> <name> <build µs> <pure> <read>`). It finds the imported states a process
//! never uses: what lazy extension states could save (the design note in
//! `docs/lazy-extension-states.md`). Off, it costs one relaxed load per state read.

use std::collections::HashSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

/// 0: not read yet, 1: off, 2: on.
static MODE: AtomicU8 = AtomicU8::new(0);
/// Whether the import finished (reads before it are the import's own).
static IMPORTED: AtomicBool = AtomicBool::new(false);

#[derive(Default)]
struct Profile {
    built: Vec<(usize, String, u64, bool)>,
    read: HashSet<usize>,
}

static PROFILE: std::sync::LazyLock<Mutex<Profile>> = std::sync::LazyLock::new(Default::default);

/// Whether `SLEAN_EXT_PROFILE` is set.
pub fn enabled() -> bool {
    match MODE.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            let on = std::env::var_os("SLEAN_EXT_PROFILE").is_some_and(|v| !v.is_empty());
            MODE.store(if on { 2 } else { 1 }, Ordering::Relaxed);
            if on {
                slean_rt::io::at_exit(write);
            }
            on
        }
    }
}

/// The imported state of extension `idx` (`name`) took `us` µs to build; `pure` when it is one of
/// the pure-by-construction extensions.
pub fn note_built(idx: usize, name: String, us: u64, pure: bool) {
    if enabled() {
        PROFILE.lock().unwrap().built.push((idx, name, us, pure));
    }
}

/// The import finished: later reads are the process's own.
pub fn import_finished() {
    if enabled() {
        IMPORTED.store(true, Ordering::Relaxed);
    }
}

/// Something read extension `idx`'s state.
pub fn note_read(idx: usize) {
    if MODE.load(Ordering::Relaxed) == 1
        || !enabled()
        || !IMPORTED.load(Ordering::Relaxed)
        || EXPORTING.with(|e| e.get())
    {
        return;
    }
    PROFILE.lock().unwrap().read.insert(idx);
}

fn write() {
    use std::io::Write;
    let Some(path) = std::env::var_os("SLEAN_EXT_PROFILE") else {
        return;
    };
    let p = PROFILE.lock().unwrap();
    let mut out = String::new();
    for (idx, name, us, pure) in &p.built {
        let read = p.read.contains(idx);
        out += &format!("{idx} {name} {us} {} {}\n", *pure as u8, read as u8);
    }
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = f.write_all(out.as_bytes());
    }
}

thread_local! {
    static EXPORTING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While alive, reads on this thread are the export's (`computeExtEntries`), not counted.
pub struct Exporting(bool);

impl Exporting {
    pub fn start() -> Exporting {
        Exporting(EXPORTING.with(|e| e.replace(true)))
    }
}

impl Drop for Exporting {
    fn drop(&mut self) {
        EXPORTING.with(|e| e.set(self.0));
    }
}
