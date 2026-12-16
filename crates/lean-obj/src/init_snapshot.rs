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

/// spec 011 FR19: a crate's Rust-side state that the initializers write outside reference cells
/// (registries the ports an `[init]` declaration calls fill, such as slean-env's marks of the
/// extensions it registers), which an import image's initializers' state saves at the end of a
/// recording and a hit puts back instead of running the initializers.
#[derive(Clone, Copy)]
pub struct Participant {
    /// Unique, and the same in every process (the state names its bytes with it).
    pub name: &'static str,
    /// Its whole state once the initializers have run, as bytes (at the end of a recording).
    pub save: fn() -> Vec<u8>,
    /// Puts a saved state back on a hit, before anything reads it: merged into what this process's
    /// builtin initialization made. False when it cannot take the bytes (then nothing of the
    /// state is restored and the initializers run).
    pub restore: fn(&[u8]) -> bool,
}

static PARTICIPANTS: std::sync::Mutex<Vec<Participant>> = std::sync::Mutex::new(Vec::new());

/// Registers `p`, once per name: during startup (a builtin initializer, or the first call of the
/// port that fills the registry), so that it is registered before a miss's recording ends and
/// before a hit restores.
pub fn participate(p: Participant) {
    let mut ps = PARTICIPANTS.lock().unwrap_or_else(|e| e.into_inner());
    if !ps.iter().any(|q| q.name == p.name) {
        ps.push(p);
    }
}

/// The registered participants, in registration order.
pub fn participants() -> Vec<Participant> {
    PARTICIPANTS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
}
