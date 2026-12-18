//! spec 011 FR19: slean-rt-core's recording of the reference cells an import's initializers
//! write (`slean_rt::init_snapshot`), handing its cells and values over as owned objects.

use crate::Obj;

pub use slean_rt::init_snapshot::{producing, start, watching_writes};

/// spec 011 FR32: writes to the reference cell `cell` count in no watch
/// (`slean_rt::init_snapshot::exempt`): a registry slean scopes per import closure.
pub fn exempt(cell: &Obj) {
    slean_rt::init_snapshot::exempt(cell.addr());
}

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

/// spec 011 FR32: a registry's tags (the module that registered each entry, by its name's hash, or
/// `None` for a builtin entry: slean-lean's `initializing_module`) as bytes, for an import image's
/// initializers' state (a [`Participant`]'s `save`): per tag, 0, or 1 and the hash.
pub fn encode_tags(tags: &[Option<u64>]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + tags.len() * 9);
    out.extend_from_slice(&(tags.len() as u32).to_le_bytes());
    for t in tags {
        match t {
            None => out.push(0),
            Some(h) => {
                out.push(1);
                out.extend_from_slice(&h.to_le_bytes());
            }
        }
    }
    out
}

/// spec 011 FR32: the tags [`encode_tags`] wrote; `None` for other bytes.
pub fn decode_tags(b: &[u8]) -> Option<Vec<Option<u64>>> {
    let (n, mut rest) = b.split_at_checked(4)?;
    let n = u32::from_le_bytes(n.try_into().ok()?) as usize;
    let mut tags = Vec::with_capacity(n);
    for _ in 0..n {
        let (&kind, r) = rest.split_first()?;
        rest = r;
        tags.push(match kind {
            0 => None,
            1 => {
                let (h, r) = rest.split_at_checked(8)?;
                rest = r;
                Some(u64::from_le_bytes(h.try_into().ok()?))
            }
            _ => return None,
        });
    }
    rest.is_empty().then_some(tags)
}

/// spec 011 FR32: puts saved tags back over `current` (a registry's tags in a process whose
/// builtin initialization filled it, and no module's initializers ran: a [`Participant`]'s
/// `restore`): the saved ones when they extend the builtin entries (as many or more, the builtin
/// ones untagged).
pub fn restore_tags(current: &mut Vec<Option<u64>>, saved: &[u8]) -> bool {
    let Some(tags) = decode_tags(saved) else {
        return false;
    };
    if tags.len() < current.len() || current.iter().any(Option::is_some) {
        return false;
    }
    if tags[..current.len()].iter().any(Option::is_some) {
        return false;
    }
    *current = tags;
    true
}

#[cfg(test)]
mod tests {
    use super::{decode_tags, encode_tags, restore_tags};

    /// spec 011 FR32: tags read back as written, and nothing else reads as tags.
    #[test]
    fn registry_tags_read_back_only_as_written() {
        let tags = vec![None, Some(7), None, Some(u64::MAX)];
        let b = encode_tags(&tags);
        assert_eq!(decode_tags(&b), Some(tags));
        assert_eq!(decode_tags(&b[..b.len() - 1]), None);
        assert_eq!(decode_tags(&[b.as_slice(), &[0]].concat()), None);
        assert_eq!(decode_tags(&[]), None);
    }

    /// spec 011 FR32: saved tags go back over a builtin-only registry they extend, and only there.
    #[test]
    fn saved_tags_restore_only_over_builtin_entries() {
        let saved = encode_tags(&[None, None, Some(3), Some(4)]);
        let mut builtin = vec![None, None];
        assert!(restore_tags(&mut builtin, &saved));
        assert_eq!(builtin, vec![None, None, Some(3), Some(4)]);
        // a module's entry already there: another closure's, which the saved state would replace
        let mut tagged = vec![None, Some(9)];
        assert!(!restore_tags(&mut tagged, &saved));
        assert_eq!(tagged, vec![None, Some(9)]);
        // more builtin entries than the saving process had, or a saved builtin position tagged
        assert!(!restore_tags(&mut vec![None; 5], &saved));
        assert!(!restore_tags(&mut vec![None; 3], &saved));
    }
}
