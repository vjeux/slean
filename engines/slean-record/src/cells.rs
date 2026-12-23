//! spec 043 FR19: what commands do with the reference cells they did not make: a cache or a registry an
//! initializer made (`initialize cache : IO.Ref …`), a cell another command left in an extension's
//! state. The runtime tells of every read and write compiled code makes of a cell several threads
//! share ([`read`], [`written`]) and of a cell that becomes shared ([`shared`]), whose command it
//! is then.
//!
//! A read of another's cell is recorded with how often the cell had been written: while that count
//! stands, elaborating the command again would read the same value, the state of the process going
//! on from one version of the file to the next, as in Lean's own server. A command that writes
//! another's cell is never given back: Lean would write it again. Nor is the one that made the cell:
//! Lean would make a new one, without that write.

use crate::{CURRENT, Fp, PerSession, Read, Recording, record_with, wrote};
use slean_base::hash::table::{FxHashMap, FxHashSet};

/// The mark of a cell the frame's command made ([`shared`]).
pub(crate) const OWN: u8 = 4;

/// What was written of the cells no command being recorded made, in a session.
#[derive(Default)]
struct Cells {
    /// How often each was written, by its address.
    written: FxHashMap<u64, u64>,
    /// The number of the last frame made when a builtin registry (which slean's ports read,
    /// telling no one) was last written.
    registries: u64,
    /// Whether a command being recorded wrote any.
    by_command: bool,
    /// Whose each cell is: the number of the frame it became shared in ([`shared`]).
    made: FxHashMap<u64, u64>,
    /// The frames whose cells another one has written.
    written_by_others: FxHashSet<u64>,
}

static CELLS: PerSession<Cells> = PerSession::new();

fn key(cell: usize) -> Read {
    Read::Global {
        ref_id: cell as u64,
    }
}

/// The cell becomes shared between threads: the command being recorded made it, since another's
/// was shared (or persistent) before this command could reach it.
pub fn shared(cell: usize) {
    let maker = CURRENT.with(|c| c.try_borrow().ok()?.last().map(|f| f.1));
    CELLS.with(|c| match maker {
        Some(maker) => c.made.insert(cell as u64, maker),
        None => c.made.remove(&(cell as u64)),
    });
    CURRENT.with(|c| {
        // Marking an object shared may happen inside the recorder's own work: a frame in use is left
        // out, and the cell then counts as another's, which only costs a reuse.
        let Ok(frames) = c.try_borrow() else { return };
        for f in frames.iter() {
            if let Ok(mut st) = f.0.try_lock() {
                *st.marks.entry(key(cell)).or_insert(0) |= OWN;
            }
        }
    });
}

/// Compiled code is about to read the cell: a read of the command's, unless it made the cell. (Also
/// where the reads of an extension's state are off, [`crate::unrecorded`]: whoever turned them off
/// records those itself, and knows nothing of what the code it runs does with cells.)
pub fn read(cell: usize) {
    if !its_commands(cell) {
        record_with(key(cell), || times_written(cell as u64));
    }
}

/// Whether the current frame is of a command's linters and the cell one that the command made, which is noted
/// ([`crate::Linted::in_its_cells`]).
fn its_commands(cell: usize) -> bool {
    CURRENT.with(|c| {
        let c = c.borrow();
        let Some(f) = c.last() else { return false };
        let mut st = f.0.lock().unwrap_or_else(|e| e.into_inner());
        let Some(command) = st.lints else {
            return false;
        };
        let its = CELLS.with(|c| c.made.get(&(cell as u64)) == Some(&command));
        st.in_its_cells |= its;
        its
    })
}

/// The cell was written; `registry` when it is one of the builtin initializers'.
pub fn written(cell: usize, registry: bool) {
    let read = key(cell);
    // Whether the command being recorded, if any, made the cell.
    let own = CURRENT.with(|c| {
        c.borrow().last().map(|f| {
            let st = f.0.lock().unwrap_or_else(|e| e.into_inner());
            st.marks.get(&read).is_some_and(|m| m & OWN != 0)
        })
    });
    if own == Some(true) || its_commands(cell) {
        return;
    }
    let by_command = own.is_some();
    CELLS.with(|c| {
        *c.written.entry(cell as u64).or_insert(0) += 1;
        if let Some(maker) = c.made.get(&(cell as u64)) {
            c.written_by_others.insert(*maker);
        }
        if registry {
            c.registries = crate::frames_made();
        }
        c.by_command |= by_command;
    });
    if by_command {
        wrote(read);
    }
}

fn times_written(cell: u64) -> Fp {
    CELLS.with(|c| c.written.get(&cell).copied().unwrap_or(0)) as Fp
}

impl Recording {
    /// Whether the command wrote a cell it did not make.
    pub fn wrote_a_cell(&self) -> bool {
        !self.global_writes().is_empty()
    }

    /// The cells the command wrote and did not make, as their reads.
    pub fn global_writes(&self) -> Vec<Read> {
        let cell = |w: &&Read| matches!(w, Read::Global { .. });
        self.writes.iter().filter(cell).copied().collect()
    }
}

/// Why the command recorded as `rec` would see or leave another state of the process if it were elaborated
/// again now, for what it or others did with cells; `None` when it would not (`rec`: one of its
/// recording's parts, [`Recording::parts`]). `loaded`: its recording
/// is another process's, whose writes this one never saw: here a cell is as the initializers left it,
/// but for what this process's commands wrote.
pub fn moved(rec: &Recording, loaded: bool) -> Option<&'static str> {
    if rec.wrote_a_cell() {
        return Some("wrote a global reference");
    }
    let reads = || {
        rec.reads.iter().filter_map(|(r, fp)| match r {
            Read::Global { ref_id } => Some((*ref_id, *fp)),
            _ => None,
        })
    };
    if loaded {
        if reads().any(|(_, times)| times != 0) {
            return Some("read a global reference written before");
        }
        return (CELLS.with(|c| c.by_command) && reads().next().is_some())
            .then_some("read a global reference, and an edited command wrote one");
    }
    if CELLS.with(|c| c.registries) >= rec.frame {
        return Some("ran before a registry was written");
    }
    if CELLS.with(|c| c.written_by_others.contains(&rec.frame)) {
        return Some("made a global reference that another command wrote");
    }
    reads()
        .any(|(cell, fp)| times_written(cell) != fp)
        .then_some("read a global reference written since")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR19: a command that read another's cell stands while no one writes the cell, and one
    /// that wrote it never does; what a command does with a cell of its own is no read or write of
    /// another's. A command recorded before a builtin registry was written may have read it through
    /// a port, which tells no one: it is elaborated again.
    #[test]
    fn a_read_of_anothers_cell_stands_until_it_is_written() {
        let (mine, theirs) = (0x1000_usize, 0x2000_usize);
        let ((), reader) = crate::recording(|| {
            shared(mine);
            read(mine);
            written(mine, false);
            read(theirs);
        });
        assert_eq!(reader.reads, [(key(theirs), 0)]);
        assert!(!reader.wrote_a_cell());
        assert_eq!(moved(&reader, false), None);
        let ((), writer) = crate::recording(|| written(theirs, false));
        assert!(writer.wrote_a_cell());
        assert!(moved(&writer, false).is_some());
        assert!(moved(&reader, false).is_some());
        // Another process's recording, now that a command of this one wrote a cell.
        assert!(moved(&reader, true).is_some());
        let ((), again) = crate::recording(|| read(theirs));
        assert_eq!(moved(&again, false), None);
        // It read what a write left there, which this process never saw.
        assert_eq!(
            moved(&again, true),
            Some("read a global reference written before")
        );
        // A write made outside any command (an initializer's) is seen too.
        written(theirs, false);
        assert!(moved(&again, false).is_some());
        // The inner frame's own cell is the outer's too, and the outer's is another's to the inner.
        let (inner, outer) = crate::recording(|| {
            crate::recording(|| shared(0x3000));
            read(0x3000);
            shared(mine);
            let ((), inner) = crate::recording(|| read(mine));
            read(mine);
            inner
        });
        assert!(outer.reads.is_empty());
        assert_eq!(inner.reads, [(key(mine), 0)]);
        // Reads of an extension's state being off does not hide a cell's.
        let ((), rec) = crate::recording(|| {
            crate::unrecorded(|| {
                read(theirs);
                written(theirs, false);
            });
        });
        assert_eq!(rec.reads.len(), 1);
        assert!(rec.wrote_a_cell());

        // A cell that another command writes: the one that made it stands no more, whose cell Lean would make
        // again, nor does the writer. Its own writes are its own work.
        let ((), maker) = crate::recording(|| {
            shared(0x5000);
            written(0x5000, false);
        });
        assert_eq!(moved(&maker, false), None);
        crate::recording(|| written(0x5000, false));
        assert!(moved(&maker, false).is_some());
        // (another cell by now, of a later command, where that one was)
        let ((), later) = crate::recording(|| shared(0x5000));
        assert_eq!(moved(&later, false), None);

        let ((), before) = crate::recording(|| {});
        assert_eq!(moved(&before, false), None);
        written(0x4000, true);
        assert!(moved(&before, false).is_some());
        let ((), after) = crate::recording(|| {});
        assert_eq!(moved(&after, false), None);
    }
}
