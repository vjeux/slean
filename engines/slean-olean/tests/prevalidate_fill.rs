//! spec 017 FR28: the region cache filled ahead of a cold import walk: the own `.slean` files the
//! walk submits are each filled once, on the prevalidation workers, by the registered filler; a
//! process counts as filling once an entry was decoded in it.

use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

static FILLED: Mutex<Vec<(String, String)>> = Mutex::new(Vec::new());
static CHANGED: Condvar = Condvar::new();

fn record(slean: &str, name: &str) {
    FILLED
        .lock()
        .unwrap()
        .push((slean.to_string(), name.to_string()));
    CHANGED.notify_all();
}

/// spec 017 FR28: fills run on the workers, each file once however often submitted (none before a
/// filler is registered), and `filling` says whether this process decoded an entry.
#[test]
fn submitted_fills_run_once_each_on_the_workers() {
    use slean_olean::prevalidate::{filling, note_fill, set_filler, submit_fills};
    let job = |i: usize| (format!("/lib/M{i}.slean"), format!("M{i}"));
    // nothing registered yet: nothing queued
    submit_fills(vec![job(99)]);
    assert!(!filling());
    note_fill();
    assert!(filling());
    set_filler(record);
    submit_fills((0..8).map(job).collect());
    submit_fills((4..12).map(job).collect());
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut got = FILLED.lock().unwrap();
    while got.len() < 12 {
        let left = deadline.saturating_duration_since(Instant::now());
        assert!(!left.is_zero(), "filled only {:?}", *got);
        got = CHANGED.wait_timeout(got, left).unwrap().0;
    }
    let mut names: Vec<String> = got.iter().map(|(_, n)| n.clone()).collect();
    names.sort_by_key(|n| n[1..].parse::<usize>().unwrap());
    let want: Vec<String> = (0..12).map(|i| format!("M{i}")).collect();
    assert_eq!(names, want, "each file filled once");
    assert!(got.iter().all(|(s, n)| s == &format!("/lib/{n}.slean")));
    // the queued file of before the registration was dropped, not filled late
    assert!(!got.iter().any(|(_, n)| n == "M99"));
}
