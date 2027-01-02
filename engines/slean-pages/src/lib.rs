//! spec 017 FR83: a constant's type, its value and a recursor's rules as Lean objects, made when somebody first reads them. An import
//! reads hardly any of them, and they were most of the objects that it made.
//!
//! **What it is.** Each of a pack's terms has an address from the moment the pack has a [`Region`]: it follows from the row's
//! number ([`plan`]). At first nobody can read there. The processor stops whoever does, the process's signal handler asks
//! [`read`], which makes the page's objects from the pack's rows ([`make`]) and lets everybody read them, and the read goes
//! on. What's there then are objects as in a module's file: their count is 0, nobody writes or frees them.
//!
//! **Why that's right:** `proofs/PagesMadeWhenRead.lean`, for any number of threads in any order. What the proof asks of the
//! code is done here:
//! - a page's bytes follow from the pack's rows and from where the region lies, and from nothing else ([`make::Rows::make`]);
//! - they're made of what the file said as it was opened: each piece is compared with the checksum that the front has of it;
//! - all of a page is written, through another way to the same memory, before anybody can read it ([`memory`]), and only
//!   then is it said to be open (`words`);
//! - the texts that a page refers to can be read before the page can: a system call that's given one finds it;
//! - whoever waits for another thread's page waits only so long, and makes it then.
//!
//! **Where it isn't done,** everything is made at the import: [`Region::open`] says why.

mod by_row;
#[cfg(target_os = "linux")]
mod cuts;
#[cfg(target_os = "linux")]
mod known;
mod left;
#[cfg(target_os = "linux")]
mod make;
#[cfg(target_os = "linux")]
mod memory;
mod opened;
#[cfg(target_os = "linux")]
mod plan;
#[cfg(target_os = "linux")]
mod region;
#[cfg(target_os = "linux")]
mod same;
#[cfg(target_os = "linux")]
mod words;
#[cfg(all(target_os = "linux", feature = "testing"))]
pub use memory::with_pages_of;
#[cfg(target_os = "linux")]
pub use region::{Region, made, same};

pub use by_row::{ByRow, Hashes, Place};
pub use left::{Asked, left_for_later, with_their_constants};
pub use opened::{says_when, the_one_of};

#[cfg(not(target_os = "linux"))]
mod elsewhere;
#[cfg(not(target_os = "linux"))]
pub use elsewhere::{Region, made, same};

/// The objects that a region's terms refer to and that aren't in it, made before it is, never freed: the numbers from 2^64 on
/// and the maps of metadata, by their rows. They refer to nothing in the region.
pub struct Beside {
    pub nats: Box<[usize]>,
    pub mdatas: Box<[usize]>,
}
