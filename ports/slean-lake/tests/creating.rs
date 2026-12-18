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
    let failed = CREATING.find_or_create("other".to_string(), || None::<u32>, || 1u32, |_| {});
    assert!(matches!(failed, Got::Created(1)));
    let again = CREATING.find_or_create("other".to_string(), || None::<u32>, || 2u32, |_| {});
    assert!(matches!(again, Got::Created(2)));
}
