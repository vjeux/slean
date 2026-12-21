//! Local measurement only (not for main): counts the calls compiled Lean code makes through each
//! `#[lean_export]` C entry, written at exit to `$SLEAN_EXPORT_CENSUS/<pid>.txt`.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

pub struct Counter {
    name: &'static str,
    n: AtomicU64,
    registered: AtomicBool,
}

impl Counter {
    pub const fn new(name: &'static str) -> Self {
        Self {
            name,
            n: AtomicU64::new(0),
            registered: AtomicBool::new(false),
        }
    }

    #[inline]
    pub fn hit(&'static self) {
        if self.n.fetch_add(1, Ordering::Relaxed) == 0
            && !self.registered.swap(true, Ordering::AcqRel)
        {
            register(self);
        }
    }
}

static REGISTRY: Mutex<Vec<&'static Counter>> = Mutex::new(Vec::new());
static ONCE: std::sync::Once = std::sync::Once::new();

unsafe extern "C" {
    fn atexit(cb: extern "C" fn()) -> i32;
}

fn register(c: &'static Counter) {
    ONCE.call_once(|| {
        // SAFETY: registers a plain `extern "C" fn()` with the C runtime's exit handlers.
        unsafe {
            atexit(dump);
        }
    });
    if let Ok(mut r) = REGISTRY.lock() {
        r.push(c);
    }
}

extern "C" fn dump() {
    let Ok(dir) = std::env::var("SLEAN_EXPORT_CENSUS") else {
        return;
    };
    let Ok(r) = REGISTRY.lock() else {
        return;
    };
    let mut out = String::new();
    for c in r.iter() {
        out.push_str(c.name);
        out.push(' ');
        out.push_str(&c.n.load(Ordering::Relaxed).to_string());
        out.push('\n');
    }
    let _ = std::fs::write(format!("{dir}/{}.txt", std::process::id()), out);
}
