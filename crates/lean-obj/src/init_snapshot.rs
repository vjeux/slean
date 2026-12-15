//! spec 011 FR19: slean-rt-core's recording of the reference cells an import's initializers
//! write (`slean_rt::init_snapshot`), handing its cells and values over as owned objects.

use crate::Obj;

pub use slean_rt::init_snapshot::{producing, start};

/// What a recording saw (`slean_rt::init_snapshot::Recorded`).
pub struct Recorded {
    /// The cells written that existed before the recording started, in the order of their first
    /// write, each with the value it held before that write (`None` when the write found the cell
    /// taken by another thread).
    pub written: Vec<(Obj, Option<Obj>)>,
    /// For each cell of `written`, the initializers that wrote it (`producing`).
    pub writers: Vec<Vec<String>>,
    /// How many cells the recording thread created.
    pub created: usize,
    /// Writes by other threads during the recording.
    pub foreign: u64,
}

/// Ends the recording (`slean_rt::init_snapshot::stop`).
pub fn stop() -> Recorded {
    let r = slean_rt::init_snapshot::stop();
    let writers = r.written.iter().map(|w| w.writers.clone()).collect();
    let written = r
        .written
        .into_iter()
        .map(|w| {
            // SAFETY: `stop` hands over one reference to each cell and to each value before
            // (null when unknown), which the `Obj`s take.
            unsafe {
                (
                    Obj::from_raw(w.cell),
                    (!w.before.is_null()).then(|| Obj::from_raw(w.before)),
                )
            }
        })
        .collect();
    Recorded {
        written,
        writers,
        created: r.created,
        foreign: r.foreign,
    }
}
