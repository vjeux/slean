//! spec 017 FR28: a cold directory's other modules, swept behind the walk's own fills: taken only
//! by workers the walk leaves idle, moved ahead when the walk asks for one, and dropped when the
//! import ends (submitted again by a later walk that reads them).

use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

#[derive(Default)]
struct Seen {
    entered: usize,
    open: bool,
    filled: Vec<String>,
}

static SEEN: Mutex<Seen> = Mutex::new(Seen {
    entered: 0,
    open: false,
    filled: Vec::new(),
});
static CHANGED: Condvar = Condvar::new();

/// A filler whose `Block…` modules hold their worker until the gate opens.
fn fill(_slean: &str, name: &str) {
    let mut s = SEEN.lock().unwrap();
    if name.starts_with("Block") {
        s.entered += 1;
        CHANGED.notify_all();
        while !s.open {
            s = CHANGED.wait(s).unwrap();
        }
    }
    s.filled.push(name.to_string());
    CHANGED.notify_all();
}

/// Waits until `done` holds of what was seen (30 s at most).
fn wait_for(done: impl Fn(&Seen) -> bool) {
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut s = SEEN.lock().unwrap();
    while !done(&s) {
        let left = deadline.saturating_duration_since(Instant::now());
        assert!(!left.is_zero(), "filled {:?}", s.filled);
        s = CHANGED.wait_timeout(s, left).unwrap().0;
    }
}

/// spec 017 FR28: with every worker busy, the swept files wait; the one the walk asks for moves to
/// its queue; the import's end drops the rest, which a later walk's submission fills.
#[test]
fn the_sweep_waits_behind_the_walk_and_ends_with_the_import() {
    use slean_olean::prevalidate::{end_sweep, set_filler, submit_fills, submit_sweep};
    let job = |n: &str| (format!("/lib/{n}.slean"), n.to_string());
    set_filler(fill);
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .clamp(2, 16)
        - 1;
    submit_fills((0..workers).map(|i| job(&format!("Block{i}"))).collect());
    wait_for(|s| s.entered == workers);
    submit_sweep((0..10).map(|i| job(&format!("S{i}"))).collect());
    // the walk asks for one the sweep holds: it is the walk's now
    submit_fills(vec![job("S3")]);
    end_sweep();
    SEEN.lock().unwrap().open = true;
    CHANGED.notify_all();
    submit_fills(vec![job("End")]);
    wait_for(|s| s.filled.iter().any(|n| n == "End") && s.filled.iter().any(|n| n == "S3"));
    let swept: Vec<String> = SEEN
        .lock()
        .unwrap()
        .filled
        .iter()
        .filter(|n| n.starts_with('S'))
        .cloned()
        .collect();
    assert_eq!(
        swept,
        ["S3"],
        "the sweep's other files dropped at the import's end"
    );
    // a later walk reads S5: submitted again, filled
    submit_fills(vec![job("S5")]);
    wait_for(|s| s.filled.iter().any(|n| n == "S5"));
}
