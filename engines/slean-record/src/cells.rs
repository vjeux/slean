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
//!
//! Every other object that has a state is a cell here ([`Stateful`]): a promise that another command resolves, a task
//! that it cancels, a lock that it takes, a SAT solver. Its state is the cell's value.

use crate::{CURRENT, Fp, OWN, PerSession, Read, Recording, record, record_with, unwrote, wrote};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_rt_core::cell_reads::Stateful;

/// What was written of the cells no command being recorded made, in a session.
#[derive(Default)]
struct Cells {
    /// How often each was written, by its address.
    written: FxHashMap<u64, u64>,
    /// The number of the last frame made when a builtin registry (which slean's ports read,
    /// telling no one) was last written.
    registries: u64,
    /// Those of the builtin initializers that compiled code read or wrote.
    builtin: FxHashSet<u64>,
    /// How many of these writes commands being recorded made.
    by_commands: u64,
    /// Whose each cell is: the number of the frame it became shared in ([`shared`]).
    made: FxHashMap<u64, u64>,
    /// How often others wrote the cells of a frame.
    written_by_others: FxHashMap<u64, u64>,
    /// How often each frame (0: none) has taken a lock more than it freed it, where that isn't 0 ([`lock`]).
    taken: FxHashMap<(u64, u64), i64>,
    /// The locks that anybody has taken or freed.
    locks: FxHashSet<u64>,
    /// `written` as the initializers left it, before the file's first command ([`begin_file`]).
    before: FxHashMap<u64, u64>,
    /// How often a write of each has begun, and has ended, whoever makes it.
    begun: FxHashMap<u64, u64>,
    ended: FxHashMap<u64, u64>,
    /// `begun` before the file's first command.
    begun_before: FxHashMap<u64, u64>,
    /// How many of the former are each frame's.
    own: FxHashMap<(u64, u64), u64>,
    /// Who is told of the first use that a linter makes of a cell, just before it: of the linter's frame and the cell ([`meets`]).
    meets: Option<fn(u64, u64)>,
    met: FxHashSet<(u64, u64)>,
    /// When each linter's frame used each cell.
    times: FxHashMap<(u64, u64), Times>,
    /// Counts on at each use ([`now`]).
    clock: u64,
    /// The linters that have ended, and whether a task of theirs has used a cell since ([`linter_ends`]).
    over: FxHashMap<u64, bool>,
    /// The cells that linters write: no command may use one ([`watch`]).
    of_linters: Option<std::sync::Arc<FxHashSet<u64>>>,
    /// Who's told that one does. (It may end the process.)
    tell: Option<fn()>,
    /// How often others had begun to write each cell when each frame asked for it last, since the file's first command.
    asked: FxHashMap<(u64, u64), u64>,
    /// How often all together have asked again for something that nobody else had changed since, or for a file ([`is_in_vain`]), and how often each frame has.
    in_vain: u64,
    in_vain_of: FxHashMap<u64, u64>,
    /// How often all together had in the last build ([`watch`]).
    had_in_vain: u64,
    /// The frames that have written a cell of others: one may have handed its token on by that.
    hands_on: FxHashSet<u64>,
}

/// spec 043 FR39: from here on the bound session's linters wait for each other, in the order of their commands. So a command that goes by what a linter further down leaves, in one of the cells `of_linters`, may
/// find something else there: `tell` is told of that. And whoever asks again for something that nobody else has changed since may wait for a linter that waits itself: he counts as one that rests
/// ([`slean_rt_core::task::asks_in_vain`]), so that somebody hears of it if nothing else goes on. Many do so who wait for nobody: a linter that keeps something in a cell for itself, and any code of Lean's that asks
/// whether it's traced. So it counts from where one alone has done it more often than all together did in the last build, `had_in_vain`: whoever does wait gets there, and it takes him no time.
pub fn watch(of_linters: FxHashSet<u64>, had_in_vain: u64, tell: fn()) {
    CELLS.with(|c| {
        c.of_linters = Some(std::sync::Arc::new(of_linters));
        c.had_in_vain = had_in_vain;
        c.tell = Some(tell);
    });
}

/// How often all of the session together have asked in vain.
pub fn asked_in_vain() -> u64 {
    CELLS.with(|c| c.in_vain)
}

/// The frame asks in vain.
fn is_in_vain(frame: u64) {
    let is_enough = CELLS.with(|c| {
        c.in_vain += 1;
        let its = c.in_vain_of.entry(frame).or_insert(0);
        *its += 1;
        c.of_linters.is_some() && *its > c.had_in_vain
    });
    if is_enough {
        slean_rt_core::task::asks_in_vain();
    }
}

/// When somebody used a cell, by [`now`]: first and last, and the same of his writes, if he wrote it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Times {
    pub uses: [u64; 2],
    pub writes: Option<[u64; 2]>,
}

/// A moment behind all uses of cells so far.
pub fn now() -> u64 {
    CELLS.with(|c| {
        c.clock += 1;
        c.clock
    })
}

/// Whether the cell is a lock, and all that the linter with the frame `frame` has done with it was to take it and to free it again. Then it has found it free, whoever had it before, and has left it so: it has written nothing there.
/// (What the lock guards is in cells of their own. Who asks whether a lock is free has done more.)
pub fn has_only_held(frame: u64, cell: u64) -> bool {
    CELLS.with(|c| c.has_only_held((frame, cell)))
}

/// When the linter with the frame `frame` used each cell, by its address, and when it wrote it.
pub fn times_of(frame: u64) -> Vec<(u64, Times)> {
    CELLS.with(|c| {
        let its = c.times.iter().filter(|((of, _), _)| *of == frame);
        let of = |(of, times): (&(u64, u64), &Times)| {
            let writes = times.writes.filter(|_| !c.has_only_held(*of));
            (of.1, Times { writes, ..*times })
        };
        its.map(of).collect()
    })
}

/// From here on `told` hears of the first use that each linter makes of each cell, just before it.
pub fn meets(told: fn(u64, u64)) {
    CELLS.with(|c| c.meets = Some(told));
}

/// The number of the frame at work, and whether that's a linter's.
fn who() -> Option<(u64, bool)> {
    CURRENT.with(|c| {
        let c = c.borrow();
        let f = c.last()?;
        let st = f.0.lock().unwrap_or_else(|e| e.into_inner());
        Some((f.1, st.lints.is_some()))
    })
}

/// Whether the run keeps its commands ([`meets`]), for which it's noted what each frame does with each cell. In any other, the language server's above all, nobody asks for that, and it would grow for as long as the process lives.
fn notes_each() -> bool {
    CELLS.with(|c| c.meets.is_some())
}

/// A linter, if one is at work, is about to use the cell, which is one of others: neither it nor its command has made that.
fn is_met(cell: u64) {
    if !notes_each() {
        return;
    }
    let Some((frame, true)) = who() else { return };
    if its_commands(cell as usize) || made_in(cell as usize, frame) {
        return;
    }
    let told = CELLS.with(|c| {
        if let Some(goes_on) = c.over.get_mut(&frame) {
            *goes_on = true;
        }
        c.clock += 1;
        let at = c.clock;
        let uses = [at; 2];
        let its = c.times.entry((frame, cell));
        its.or_insert(Times { uses, writes: None }).uses[1] = at;
        c.meets.filter(|_| c.met.insert((frame, cell)))
    });
    if let Some(told) = told {
        told(frame, cell);
    }
}

/// The linter with the frame `frame` has ended.
pub fn linter_ends(frame: u64) {
    CELLS.with(|c| c.over.insert(frame, false));
}

/// Whether a task of that linter's has used a cell since.
pub fn has_gone_on(frame: u64) -> bool {
    CELLS.with(|c| c.over.get(&frame).copied().unwrap_or(false))
}

/// How often a write of the cell has begun, and has ended, by now.
pub fn writes_of(cell: u64) -> [u64; 2] {
    CELLS.with(|c| [&c.begun, &c.ended].map(|all| all.get(&cell).copied().unwrap_or(0)))
}

/// How many of them are the frame's.
pub fn own_writes(frame: u64, cell: u64) -> u64 {
    CELLS.with(|c| c.own.get(&(frame, cell)).copied().unwrap_or(0))
}

/// Whether no command and no linter had begun one yet when there were `begun`.
pub fn is_as_it_was(cell: u64, begun: u64) -> bool {
    CELLS.with(|c| c.begun_before.get(&cell).copied().unwrap_or(0) == begun)
}

/// The cell is about to be written.
pub fn writes(cell: usize) {
    let cell = cell as u64;
    is_met(cell);
    let who = who().filter(|_| notes_each());
    CELLS.with(|c| {
        *c.begun.entry(cell).or_insert(0) += 1;
        if let Some((frame, _)) = who {
            *c.own.entry((frame, cell)).or_insert(0) += 1;
        }
    });
}

fn ends_to_write(cell: u64) {
    let who = who();
    CELLS.with(|c| {
        *c.ended.entry(cell).or_insert(0) += 1;
        c.clock += 1;
        let at = c.clock;
        if let Some((frame, _)) = who
            && let Some(its) = c.times.get_mut(&(frame, cell))
        {
            // (it has begun with the last use)
            let begun = its.uses[1];
            its.writes.get_or_insert([begun, at])[1] = at;
            its.uses[1] = at;
        }
    });
}

/// A command, if one is at work, uses the cell, which is one of others.
fn is_used(cell: u64) {
    let tell = CELLS.with(|c| {
        c.tell
            .filter(|_| c.of_linters.as_ref().is_some_and(|its| its.contains(&cell)))
    });
    if let Some(tell) = tell
        && let Some((_, false)) = who()
    {
        tell();
    }
}

/// The code at work asks for the cell.
fn is_asked_for(cell: u64) {
    if !notes_each() {
        return;
    }
    let Some((frame, _)) = who() else { return };
    let (others, last) = CELLS.with(|c| {
        let of = |all: &FxHashMap<u64, u64>| all.get(&cell).copied().unwrap_or(0);
        let own = c.own.get(&(frame, cell)).copied().unwrap_or(0);
        let others = of(&c.begun).wrapping_sub(own);
        (others, c.asked.insert((frame, cell), others))
    });
    match last {
        Some(last) if last == others => is_in_vain(frame),
        Some(_) => slean_rt_core::task::has_an_answer(),
        None => {}
    }
}

/// The code at work asks for something outside Lean, which nobody is told of when it changes.
pub fn asks_outside() {
    if notes_each()
        && let Some((frame, _)) = who()
    {
        is_in_vain(frame);
    }
}

impl Cells {
    /// Whether the cell is a lock, and all that the frame has done with it was to take it and to free it again ([`has_only_held`]).
    fn has_only_held(&self, of: (u64, u64)) -> bool {
        self.locks.contains(&of.1) && !self.taken.contains_key(&of) && !self.asked.contains_key(&of)
    }
}

static CELLS: PerSession<Cells> = PerSession::new();

fn key(cell: usize) -> Read {
    Read::Global {
        ref_id: cell as u64,
    }
}

/// The cell becomes shared between threads: the command being recorded made it, since another's
/// was shared (or persistent) before this command could reach it. Or it's made now.
pub fn shared(cell: usize) {
    let maker = CURRENT.with(|c| c.try_borrow().ok()?.last().map(|f| f.1));
    CELLS.with(|c| {
        // (a lock may have been there)
        c.locks.remove(&(cell as u64));
        match maker {
            Some(maker) => c.made.insert(cell as u64, maker),
            None => c.made.remove(&(cell as u64)),
        }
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
/// records those itself, and knows nothing of what the code it runs does with cells.) `builtin`: whether it's one of the
/// builtin initializers'.
pub fn read(cell: usize, builtin: bool) {
    is_met(cell as u64);
    if is_read(cell, builtin) {
        is_used(cell as u64);
    }
    is_asked_for(cell as u64);
}

/// The same of the flag of a cancellation token of slean's own. Who asks that at each of his steps waits for nothing, unless he has given it to somebody.
pub fn token(cell: usize) {
    is_met(cell as u64);
    is_read(cell, false);
    if who().is_some_and(|(frame, _)| CELLS.with(|c| c.hands_on.contains(&frame))) {
        is_asked_for(cell as u64);
    }
}

/// Notes the read, and whether the cell is another's.
fn is_read(cell: usize, builtin: bool) -> bool {
    let is_anothers = !its_commands(cell);
    if is_anothers {
        let times = || {
            CELLS.with(|c| {
                if builtin {
                    c.builtin.insert(cell as u64);
                }
                c.written.get(&(cell as u64)).copied().unwrap_or(0)
            })
        };
        record_with(key(cell), || times() as Fp);
    }
    is_anothers
}

/// Whether the current frame is of a command's linters and the cell one that the command made, which is noted
/// ([`crate::Linted::in_its_cells`]).
fn its_commands(cell: usize) -> bool {
    CURRENT.with(|c| {
        let c = c.borrow();
        let Some(f) = c.last() else { return false };
        let mut st = f.0.lock().unwrap_or_else(|e| e.into_inner());
        let Some(command) = &st.lints else {
            return false;
        };
        let maker = CELLS.with(|c| c.made.get(&(cell as u64)).copied());
        let its = maker.is_some_and(|f| command.contains(&f));
        st.in_its_cells |= its;
        its
    })
}

/// The cell was written; `registry` when it is one of the builtin initializers'.
pub fn written(cell: usize, registry: bool) {
    ends_to_write(cell as u64);
    let by_command = write(cell, false);
    if registry && by_command.is_some() {
        CELLS.with(|c| {
            c.registries = crate::frames_made();
            c.builtin.insert(cell as u64);
        });
    }
}

/// The cell was written, or what was written there last is undone. Whether a command did it, `None` where that's one that
/// made the cell.
fn write(cell: usize, undone: bool) -> Option<bool> {
    let read = key(cell);
    // Whether the command being recorded, if any, made the cell.
    let own = CURRENT.with(|c| {
        c.borrow().last().map(|f| {
            let st = f.0.lock().unwrap_or_else(|e| e.into_inner());
            st.marks.get(&read).is_some_and(|m| m & OWN != 0) || made_in(cell, f.1)
        })
    });
    if own == Some(true) || its_commands(cell) {
        return None;
    }
    if !undone {
        is_used(cell as u64);
        if notes_each()
            && let Some((frame, _)) = who()
        {
            CELLS.with(|c| c.hands_on.insert(frame));
        }
    }
    let count = |n: &mut u64| *n = n.wrapping_add_signed(if undone { -1 } else { 1 });
    let by_command = own.is_some();
    CELLS.with(|c| {
        count(c.written.entry(cell as u64).or_insert(0));
        if let Some(maker) = c.made.get(&(cell as u64)) {
            count(c.written_by_others.entry(*maker).or_insert(0));
        }
        if by_command {
            count(&mut c.by_commands);
        }
    });
    match by_command {
        true if undone => unwrote(read),
        true => wrote(read),
        false => {}
    }
    Some(by_command)
}

/// Whether the frame of that number made the cell.
fn made_in(cell: usize, frame: u64) -> bool {
    CELLS.with(|c| c.made.get(&(cell as u64)) == Some(&frame))
}

/// Whether others than who works now can have the object: a command made it, or an initializer. Any other is the driver's or
/// the server's, which a command reports with (its snapshots' promises), and no state of the file.
fn others_have(o: &Stateful) -> bool {
    // (a task's maker is known only while it runs)
    let maker = crate::number_of(o.context);
    CELLS.with(|c| {
        if let Some(maker) = maker {
            c.made.insert(o.address as u64, maker);
        }
        o.persistent || c.made.contains_key(&(o.address as u64))
    })
}

/// Lean code asks which state the object is in: a read of its cell. A task that hasn't ended does so by itself, once what
/// it waits for has: no write of its cell would tell.
pub fn asked(o: Stateful) {
    if others_have(&o)
        && !CURRENT.with(|c| c.borrow().last().is_some_and(|f| made_in(o.address, f.1)))
    {
        match o.task {
            true => record(Read::Volatile, 0),
            false => read(o.address, false),
        }
    }
}

/// Lean code changed the object's state: its cell was written.
pub fn changed(o: Stateful) {
    if others_have(&o) {
        writes(o.address);
        ends_to_write(o.address as u64);
        write(o.address, false);
    }
}

/// Lean code took the lock, or freed it. A command that frees what it took leaves it as it was, and has written nothing.
pub fn lock(o: Stateful, taken: bool) {
    if !others_have(&o) {
        return;
    }
    let who = CURRENT.with(|c| c.borrow().last().map_or(0, |f| f.1));
    let (before, now) = CELLS.with(|c| {
        c.locks.insert(o.address as u64);
        let n = c.taken.entry((who, o.address as u64)).or_insert(0);
        let before = std::mem::replace(n, *n + if taken { 1 } else { -1 });
        let now = *n;
        if now == 0 {
            c.taken.remove(&(who, o.address as u64));
        }
        (before, now)
    });
    if (before == 0) != (now == 0) {
        writes(o.address);
        ends_to_write(o.address as u64);
        write(o.address, now == 0);
    }
}

/// The initializers of the file's imports have run, and its first command is about to.
pub fn begin_file() {
    CELLS.with(|c| {
        c.before.clone_from(&c.written);
        c.begun_before.clone_from(&c.begun);
    });
}

/// How often the file's commands have written the cell by now.
pub fn written_since(cell: u64) -> u64 {
    CELLS.with(|c| {
        let of = |all: &FxHashMap<u64, u64>| all.get(&cell).copied().unwrap_or(0);
        of(&c.written).wrapping_sub(of(&c.before))
    })
}

/// Whether one that `of` says yes to was written since then, or is being written right now.
pub fn any_written_since(of: impl Fn(u64) -> bool) -> bool {
    let written: Vec<u64> = CELLS.with(|c| {
        let of = |all: &FxHashMap<u64, u64>, cell| all.get(cell).copied().unwrap_or(0);
        let written = c
            .written
            .iter()
            .filter(|(cell, n)| of(&c.before, cell) != **n);
        let now = c.begun.iter().filter(|(cell, n)| of(&c.ended, cell) != **n);
        written.chain(now).map(|(cell, _)| *cell).collect()
    });
    written.into_iter().any(of)
}

/// Whether the cell is one that a builtin initializer made.
pub fn is_builtin(cell: u64) -> bool {
    CELLS.with(|c| c.builtin.contains(&cell))
}

/// How often they had when `times` was read there ([`Read::Global`]).
pub fn times_since(cell: u64, times: Fp) -> u64 {
    let before = CELLS.with(|c| c.before.get(&cell).copied().unwrap_or(0));
    (times as u64).wrapping_sub(before)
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
        return (CELLS.with(|c| c.by_commands) > 0 && reads().next().is_some())
            .then_some("read a global reference, and an edited command wrote one");
    }
    // (what it has of the runs that it goes on from was done then)
    let mut runs = rec.earlier.iter().chain([&rec.frame]);
    if CELLS.with(|c| runs.clone().any(|run| c.registries >= *run)) {
        return Some("ran before a registry was written");
    }
    let wrote = |c: &Cells, run: &u64| c.written_by_others.get(run).is_some_and(|n| *n > 0);
    if CELLS.with(|c| runs.any(|run| wrote(c, run))) {
        return Some("made a global reference that another command wrote");
    }
    reads()
        .any(|(cell, fp)| times_written(cell) != fp)
        .then_some("read a global reference written since")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `test` in a session of its own: what a session's cells went through is one table, and the tests of a crate run at once.
    fn alone(test: fn()) {
        let session = slean_rt_core::session::Session::new();
        session.run(test).expect("the session goes on");
    }

    /// spec 043 FR19: a command that read another's cell stands while no one writes the cell, and one
    /// that wrote it never does; what a command does with a cell of its own is no read or write of
    /// another's. A command recorded before a builtin registry was written may have read it through
    /// a port, which tells no one: it is elaborated again.
    #[test]
    fn a_read_of_anothers_cell_stands_until_it_is_written() {
        alone(|| {
            let (mine, theirs) = (0x1000_usize, 0x2000_usize);
            let ((), reader) = crate::recording(|| {
                shared(mine);
                read(mine, false);
                written(mine, false);
                read(theirs, false);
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
            let ((), again) = crate::recording(|| read(theirs, false));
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
                read(0x3000, false);
                shared(mine);
                let ((), inner) = crate::recording(|| read(mine, false));
                read(mine, false);
                inner
            });
            assert!(outer.reads.is_empty());
            assert_eq!(inner.reads, [(key(mine), 0)]);
            // Reads of an extension's state being off does not hide a cell's.
            let ((), rec) = crate::recording(|| {
                crate::unrecorded(|| {
                    read(theirs, false);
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
        });
    }

    /// spec 043 FR19: what has a state is a cell. A command that another's was changed under, or whose own a later one
    /// changed, stands no more; what a command does to its own is its own work, and a lock that it frees again was never
    /// taken. Whoever asked whether another's task has ended, which hadn't, is asked again. What nobody made that is
    /// told of, the driver's promise for a command's snapshot, is no state of the file.
    #[test]
    fn what_has_a_state_is_a_cell() {
        alone(|| {
            let of = |address, task| Stateful {
                address,
                persistent: false,
                task,
                context: 0,
            };
            let (promise, lock_, drivers) = (of(0x9000, true), of(0xa000, false), of(0xb000, true));
            let ((), maker) = crate::recording(|| {
                shared(promise.address);
                shared(lock_.address);
                asked(promise);
                changed(promise);
                lock(lock_, true);
                lock(lock_, false);
                changed(drivers);
            });
            assert!(maker.reads.is_empty() && !maker.wrote_a_cell());
            assert_eq!(moved(&maker, false), None);
            let ((), asks) = crate::recording(|| {
                asked(drivers);
                asked(lock_);
                lock(lock_, true);
                lock(lock_, true);
                lock(lock_, false);
                lock(lock_, false);
            });
            assert_eq!(asks.reads, [(key(lock_.address), 0)]);
            assert!(!asks.wrote_a_cell(), "it freed what it took");
            assert_eq!((moved(&asks, false), moved(&maker, false)), (None, None));
            // it holds the lock on
            let ((), takes) = crate::recording(|| lock(lock_, true));
            assert!(takes.wrote_a_cell() && moved(&asks, false).is_some());
            assert!(moved(&maker, false).is_some());
            let ((), asks) = crate::recording(|| asked(promise));
            assert!(asks.is_volatile());
            let ((), resolves) = crate::recording(|| changed(promise));
            assert!(resolves.wrote_a_cell());
            // an initializer's, which nobody is told of while it's made
            let initial = Stateful {
                persistent: true,
                ..of(0xc000, false)
            };
            let ((), asks) = crate::recording(|| asked(initial));
            assert_eq!(moved(&asks, false), None);
            crate::recording(|| changed(initial));
            assert!(moved(&asks, false).is_some());
        });
    }

    /// spec 043 FR39, FR12: what each linter does with a cell is noted in a run that keeps its commands, and nowhere else: a language server lives on, and each of its versions has linters of its own.
    #[test]
    fn only_a_run_that_keeps_its_commands_notes_each_linter() {
        alone(|| {
            let cell = 0xf000_usize;
            let linter = || {
                let frame = crate::Frame::of_a_part();
                frame.0.lock().unwrap().lints = Some([0].into());
                let number = frame.1;
                crate::with_frame(frame, || {
                    read(cell, false);
                    writes(cell);
                    written(cell, false);
                    read(cell, false);
                    asks_outside();
                });
                number
            };
            let noted = || {
                CELLS.with(|c| {
                    let frames = [c.times.len(), c.met.len(), c.own.len(), c.asked.len()];
                    (frames, c.hands_on.len(), c.in_vain_of.len())
                })
            };
            let first = linter();
            assert_eq!(noted(), ([0; 4], 0, 0));
            assert_eq!(writes_of(cell as u64), [1, 1], "that's the cell's own");
            meets(|_, _| ());
            let second = linter();
            assert_eq!(noted(), ([1; 4], 1, 1));
            assert_eq!([first, second].map(|of| times_of(of).len()), [0, 1]);
        });
    }

    /// spec 043 FR39: a linter that takes a lock and frees it again has found it free and left it so: it has written nothing there. One that keeps it, or asks whether it's free, has done more.
    #[test]
    fn who_only_holds_a_lock_has_written_nothing() {
        alone(|| {
            meets(|_, _| ());
            let of = |address| Stateful {
                address,
                persistent: true,
                task: false,
                context: 0,
            };
            let (lock_, cell) = (of(0xd000), 0xe000_usize);
            let linter = |does: &dyn Fn()| {
                let frame = crate::Frame::of_a_part();
                frame.0.lock().unwrap().lints = Some([0].into());
                let number = frame.1;
                crate::with_frame(frame, does);
                let times = times_of(number);
                let of = |at: usize| {
                    let its = times.iter().find(|(cell, _)| *cell == at as u64);
                    its.map(|(_, times)| times.writes.is_some())
                };
                let held = has_only_held(number, lock_.address as u64);
                (held, of(lock_.address), of(cell))
            };
            let holds = || {
                lock(lock_, true);
                writes(cell);
                written(cell, false);
                lock(lock_, false);
            };
            assert_eq!(linter(&holds), (true, Some(false), Some(true)));
            assert_eq!(linter(&|| lock(lock_, true)), (false, Some(true), None));
            assert_eq!(linter(&|| lock(lock_, false)), (false, Some(true), None));
            let asks = || {
                asked(lock_);
                holds();
            };
            assert_eq!(linter(&asks), (false, Some(true), Some(true)));
            // (another object at its place is no lock)
            shared(lock_.address);
            assert_eq!(linter(&|| changed(lock_)), (false, Some(true), None));
        });
    }
}
