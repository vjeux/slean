//! spec 031 FR103: a key's value created once by concurrent callers. The module is included on its
//! own (std and slean-rt's task manager, not started here), so this test needs no Lean runtime.

#[allow(dead_code)]
#[path = "../src/build/creating.rs"]
mod creating;

use creating::{Creating, Got};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};

/// spec 031 FR103: eight callers asking for one key at once create it once: the others wait for
/// the creation and find what it stored. A creation that stores nothing leaves the key to the next
/// caller.
#[test]
fn concurrent_callers_create_a_key_once() {
    static CREATING: Creating<String> = Creating::new();
    let stored: Arc<Mutex<Option<u32>>> = Arc::new(Mutex::new(None));
    let creations = Arc::new(AtomicUsize::new(0));
    let start = Arc::new(Barrier::new(8));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let (stored, creations, start) = (stored.clone(), creations.clone(), start.clone());
            std::thread::spawn(move || {
                start.wait();
                let got = CREATING.find_or_create(
                    "pkg/lib:shared".to_string(),
                    None,
                    || *stored.lock().unwrap(),
                    || {
                        creations.fetch_add(1, Ordering::SeqCst);
                        std::thread::sleep(std::time::Duration::from_millis(50));
                        7u32
                    },
                    |v| *stored.lock().unwrap() = Some(*v),
                );
                match got {
                    Got::Found(v) | Got::Created(v) => v,
                }
            })
        })
        .collect();
    for t in threads {
        assert_eq!(t.join().unwrap(), 7);
    }
    assert_eq!(creations.load(Ordering::SeqCst), 1);
    // A failed creation (nothing stored): the next caller creates the key again.
    let failed =
        CREATING.find_or_create("other".to_string(), None, || None::<u32>, || 1u32, |_| {});
    assert!(matches!(failed, Got::Created(1)));
    let again = CREATING.find_or_create("other".to_string(), None, || None::<u32>, || 2u32, |_| {});
    assert!(matches!(again, Got::Created(2)));
}

/// spec 031 FR121: a key's creation does not wait for another key's: two creations that each
/// wait until the other has started both finish (they would deadlock if one waited for the
/// other's end).
#[test]
fn creations_of_two_keys_run_at_once() {
    static CREATING: Creating<u64> = Creating::new();
    let both = Arc::new(Barrier::new(2));
    let threads: Vec<_> = [1u64, 2]
        .into_iter()
        .map(|k| {
            let both = both.clone();
            std::thread::spawn(move || {
                let got = CREATING.find_or_create(
                    k,
                    None,
                    || None::<u64>,
                    || {
                        both.wait();
                        k
                    },
                    |_| {},
                );
                matches!(got, Got::Created(v) if v == k)
            })
        })
        .collect();
    for t in threads {
        assert!(t.join().unwrap());
    }
}

/// spec 031 FR121: values whose keys are equal (one hash for two build keys) take turns: the
/// second waits for the first's creation, then, not finding its own value, creates it; each
/// finds or creates its own value.
#[test]
fn values_of_one_key_take_turns_and_find_their_own() {
    static CREATING: Creating<u64> = Creating::new();
    let stored: Arc<Mutex<Vec<&'static str>>> = Arc::new(Mutex::new(Vec::new()));
    let started = Arc::new(Barrier::new(2));
    let threads: Vec<_> = ["a", "b"]
        .into_iter()
        .enumerate()
        .map(|(i, value)| {
            let (stored, started) = (stored.clone(), started.clone());
            std::thread::spawn(move || {
                if i == 1 {
                    // Ask once the first creation is under way.
                    started.wait();
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                let got = CREATING.find_or_create(
                    7,
                    None,
                    || stored.lock().unwrap().contains(&value).then_some(value),
                    || {
                        if i == 0 {
                            started.wait();
                            std::thread::sleep(std::time::Duration::from_millis(80));
                        }
                        value
                    },
                    |v| stored.lock().unwrap().push(v),
                );
                match got {
                    Got::Found(v) | Got::Created(v) => v,
                }
            })
        })
        .collect();
    let got: Vec<&str> = threads.into_iter().map(|t| t.join().unwrap()).collect();
    assert_eq!(got, ["a", "b"]);
    assert_eq!(*stored.lock().unwrap(), ["a", "b"], "b created after a");
}

/// spec 031 FR103: a caller that a key's creation waits for, itself or through another key's, isn't made to wait for that
/// creation: it creates the value too, as Lake does, and what the first one stored stays there. Asked for in a circle
/// from two threads at once, and once the circle is only closed while somebody waits already. Red first: neither ever
/// ended.
#[test]
fn no_caller_waits_for_itself() {
    static CREATING: Creating<&'static str> = Creating::new();
    for closed_late in [false, true] {
        let both = Arc::new(Barrier::new(2));
        let make = move |mine: &'static str, other: &'static str| {
            let both = both.clone();
            move || {
                let asks = || CREATING.asks(mine, other);
                let got = CREATING.find_or_create(
                    mine,
                    None,
                    || None::<&str>,
                    || {
                        if !closed_late {
                            asks();
                        }
                        both.wait();
                        if closed_late && mine == "p" {
                            std::thread::sleep(std::time::Duration::from_millis(300));
                        }
                        asks();
                        // (its value is made by whoever asks, without asking for anything itself)
                        let got = CREATING.find_or_create(
                            other,
                            Some(&mine),
                            || None::<&str>,
                            || other,
                            |_| {},
                        );
                        matches!(got, Got::Created(v) if v == other)
                    },
                    |_| {},
                );
                matches!(got, Got::Created(true))
            }
        };
        let threads = [make("p", "q"), make("q", "p")].map(std::thread::spawn);
        for t in threads {
            assert!(t.join().unwrap(), "closed late: {closed_late}");
        }
    }
}
