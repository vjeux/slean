//! spec 003 FR28: what tells one thing that a process opened or made from every other.

use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, Ordering};

/// The number of one thing of this process: nothing else has it, before or after. A key has it as a field, beside whatever
/// else tells two of its entries apart. It can be compared and hashed, and gives its bits to nobody, so that no key is one
/// word made of it and something else.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Serial(NonZeroU64);

impl Serial {
    /// A number that nothing has.
    #[allow(clippy::new_without_default)]
    pub fn new() -> Serial {
        static GIVEN: AtomicU64 = AtomicU64::new(1);
        let n = GIVEN.fetch_add(1, Ordering::Relaxed);
        Serial(NonZeroU64::new(n).expect("fewer than 2^64 things in a process"))
    }
}
