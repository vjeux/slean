//! spec 031 FR99, spec 043 FR24: where a place that a command below an edit names goes, when the command is given
//! back. What stands below the edit moves by as many lines as the edit added or removed. What stands above it stays:
//! a command can log a message at an earlier declaration, or at a `variable`'s binder. And of a place in the edited
//! commands' own lines nobody knows where it went.
//!
//! A line is a number of any size (spec 002 FR35): a program can name whatever line it likes.

use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::declaration_range::{DeclarationRange, DeclarationRanges};
use lean_types::lean::data::lsp::basic_aux as lsp;
use lean_types::lean::data::lsp::internal::{DeclInfo, DeclInfoApi as _};
use lean_types::lean::data::position::Position;
use lean_types::lean::language::basic::{Snapshot, SnapshotTree};
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog};
use lean_types::prelude::*;

/// Why a splice ends at a command that names a place in the edited commands' lines ([`Shift::line`]).
pub const LOST: &str = "a later command names a place in the edited commands' lines";

/// The bytes that differ between two texts: the edit replaced `old[start..old_end]` by
/// `new[start..new_end]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub old_end: usize,
    pub new_end: usize,
}

/// The edit that turns `old` into `new` (the common prefix and suffix left out, the suffix not
/// overlapping the prefix), or `None` for equal texts.
pub fn edit(old: &str, new: &str) -> Option<Edit> {
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let start = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    if start == a.len() && start == b.len() {
        return None;
    }
    let max_suffix = a.len().min(b.len()) - start;
    let suffix = a
        .iter()
        .rev()
        .zip(b.iter().rev())
        .take(max_suffix)
        .take_while(|(x, y)| x == y)
        .count();
    Some(Edit {
        start,
        old_end: a.len() - suffix,
        new_end: b.len() - suffix,
    })
}

/// How many lines the edit adds (removes, when negative): every later line moves by as many, and
/// so do the later commands' messages (their columns stay).
pub fn line_shift(old: &str, new: &str, e: &Edit) -> i64 {
    let breaks = |s: &[u8]| s.iter().filter(|&&c| c == b'\n').count() as i64;
    breaks(&new.as_bytes()[e.start..e.new_end]) - breaks(&old.as_bytes()[e.start..e.old_end])
}

/// Where the commands below an edit stand, beside where they stood.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Moved {
    /// On other lines.
    pub lines: bool,
    /// At other bytes: on other lines, or on the same below a line that got longer or shorter.
    pub bytes: bool,
}

/// The line that the byte `at` of `text` is on, from 0.
pub fn line_of(text: &str, at: usize) -> u64 {
    let before = &text.as_bytes()[..at.min(text.len())];
    before.iter().filter(|&&c| c == b'\n').count() as u64
}

/// The lines that an edit moves, and by how many.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shift {
    /// Where the edited commands start, the same place in both texts: the line, from 0, and its columns before that, as
    /// Lean counts them and as a language client does.
    edited: u64,
    column: u64,
    character: u64,
    /// The line that the commands below them start on, in the old text, the first on it.
    below: u64,
    /// How many lines down these move; up, when negative.
    by: i64,
}

/// What stands before the byte `at` of `text` on its line.
fn before_on_its_line(text: &str, at: usize) -> Option<&str> {
    text.get(..at)?.rsplit('\n').next()
}

impl Shift {
    /// Of the edit `e`, which makes `new` of `old`, whose edited commands are the bytes from `edited` to `below`. An error
    /// where something else stands before the first command below them on its line now: then its columns move
    /// as well, by as many letters as the edit adds, whatever that is in bytes.
    pub fn of(
        old: &str,
        new: &str,
        e: &Edit,
        edited: usize,
        below: usize,
    ) -> Result<Shift, String> {
        let now = (below + new.len()).checked_sub(old.len());
        let was = before_on_its_line(old, below);
        if was.is_none() || was != now.and_then(|at| before_on_its_line(new, at)) {
            return Err("a later command shares a line with the edit".into());
        }
        let edited = edited.min(old.len());
        let first = &old[old[..edited].rfind('\n').map_or(0, |i| i + 1)..edited];
        Ok(Shift {
            edited: line_of(old, edited),
            column: first.chars().count() as u64,
            character: slean_base::utf16::columns_of(first),
            below: line_of(old, below),
            by: line_shift(old, new, e),
        })
    }

    /// Whether every line stays where it is.
    pub fn is_none(self) -> bool {
        self.by == 0
    }

    /// Where the commands below stand, in a text of `new` bytes made of one of `old`.
    pub fn moved(self, old: usize, new: usize) -> Moved {
        let lines = !self.is_none();
        let bytes = lines || old != new;
        Moved { lines, bytes }
    }

    /// Whether the place on the line `line`, from 0, at `column` is above the edited commands, whose column on their
    /// first line is `first`, counted alike. A range may end where they start (`end`).
    fn stays(self, line: &Nat, column: &Nat, first: u64, end: bool) -> bool {
        let before = |c: u64| c < first || (end && c == first);
        line.to_u64().is_some_and(|line| {
            line < self.edited || (line == self.edited && column.to_u64().is_some_and(before))
        })
    }

    /// The line of that place in the new text. `None`: it was in the edited commands.
    fn line(self, line: &Nat, column: &Nat, first: u64, end: bool) -> Option<Nat> {
        let by = Nat::from_u64(self.by.unsigned_abs());
        match line.to_u64() {
            _ if self.stays(line, column, first, end) => Some(line.clone()),
            Some(line) if line < self.below => None,
            _ if self.by < 0 => Some(line.sub(&by)),
            _ => Some(line.add(&by)),
        }
    }

    /// Where a language client's place is, whose lines count from 0.
    fn lsp_line(self, line: &Nat, character: &Nat, end: bool) -> Option<Nat> {
        self.line(line, character, self.character, end)
    }

    /// Where Lean's position `p` is, whose lines count from 1. (No text has a line 0.)
    fn position(self, p: &Position, end: bool) -> Option<Position> {
        let one = Nat::small(1);
        if p.line().is_zero() {
            return Some(p.clone());
        }
        let line = self.line(&p.line().sub(&one), p.column(), self.column, end)?;
        Some(p.clone().with_line(line.add(&one)))
    }

    /// Where a language client's range `r` is.
    pub fn lsp_range(self, r: &lsp::Range) -> Option<lsp::Range> {
        let place = |p: &lsp::Position, end| {
            let line = self.lsp_line(p.line(), p.character(), end)?;
            Some(p.clone().with_line(line))
        };
        let (start, end) = (place(r.start(), false)?, place(r.end(), true)?);
        Some(r.clone().with_start(start).with_end(end))
    }

    /// Where an `.ilean` says that a declaration is.
    pub fn decl_info(self, d: &DeclInfo) -> Option<DeclInfo> {
        let line = |line, character, end| self.lsp_line(line, character, end);
        let (start, end) = (d.range_start_pos_character(), d.range_end_pos_character());
        let selected = d.selection_range_start_pos_character();
        let selected_end = d.selection_range_end_pos_character();
        Some(DeclInfo::mk(
            line(d.range_start_pos_line(), start, false)?,
            start.clone(),
            line(d.range_end_pos_line(), end, true)?,
            end.clone(),
            line(d.selection_range_start_pos_line(), selected, false)?,
            selected.clone(),
            line(d.selection_range_end_pos_line(), selected_end, true)?,
            selected_end.clone(),
        ))
    }

    fn declaration_range(self, d: &DeclarationRange) -> Option<DeclarationRange> {
        let pos = self.position(d.pos(), false)?;
        let end = self.position(d.end_pos(), true)?;
        Some(d.clone().with_pos(pos).with_end_pos(end))
    }

    /// A declaration's ranges, as `declRangeExt` has them.
    pub fn declaration_ranges(self, v: &Obj) -> Option<Obj> {
        let v = DeclarationRanges::cast_ref(v);
        let range = self.declaration_range(v.range())?;
        let selection = self.declaration_range(v.selection_range())?;
        let moved = v.clone().with_range(range).with_selection_range(selection);
        Some(moved.into_obj())
    }

    /// A `ModuleDoc`: its text, then its `DeclarationRange`.
    pub fn module_doc(self, d: &Obj) -> Option<Obj> {
        let doc = d.structure(2, 0)?;
        let range = self.declaration_range(DeclarationRange::cast_ref(doc.field(1)))?;
        Some(Obj::new_ctor(0, [doc.field(0).clone(), range.into_obj()], 0).finish())
    }

    /// What the command says whose bytes in the old text are `at`: its messages.
    pub fn said_by(self, old: &str, at: (usize, usize)) -> Said {
        // (the line that the next command starts on isn't its own; the one that the file ends on is)
        let last = match at.1 < old.len() {
            true => at.1.saturating_sub(1).max(at.0),
            false => old.len(),
        };
        Said {
            shift: self,
            first: line_of(old, at.0),
            last: line_of(old, last),
        }
    }
}

/// [`Shift`] for the messages of one command below the edit. One in its own lines moves with them, and one above the
/// edit stays. Any other place is one that a program made: at another command below the edit, or a number that stands in
/// the program. Only the command itself can say where that is now.
#[derive(Clone, Copy, Debug)]
pub struct Said {
    shift: Shift,
    /// The lines the command stands on in the old text, from 0.
    first: u64,
    last: u64,
}

impl Said {
    /// Whether the line `line`, from 0, is one of the command's own.
    fn owns(self, line: &Nat) -> bool {
        let own = self.first..=self.last;
        line.to_u64().is_some_and(|l| own.contains(&l))
    }

    fn position(self, p: &Position, end: bool) -> Option<Position> {
        let line = p.line().sub(&Nat::small(1));
        let above = self.shift.stays(&line, p.column(), self.shift.column, end);
        match above || self.owns(&line) {
            true => self.shift.position(p, end),
            false => None,
        }
    }

    /// Where the range `r` of a diagnostic is that's in the command's own lines; `None` for any other.
    pub fn own_range(self, r: &lsp::Range) -> Option<lsp::Range> {
        match self.owns(r.start().line()) && self.owns(r.end().line()) {
            true => self.shift.lsp_range(r),
            false => None,
        }
    }

    fn message(self, m: &BaseMessage<MessageData>) -> Option<BaseMessage<MessageData>> {
        use lean_types::lean::message::BaseMessageApi as _;
        let end = match m.end_pos().get() {
            Some(end) => lean_types::Option::some(self.position(end, true)?),
            None => lean_types::Option::none(),
        };
        let pos = self.position(m.pos(), false)?;
        Some(m.clone().with_pos(pos).with_end_pos(end))
    }

    /// The messages, moved. `None` where only the command can say where one is.
    pub fn log(self, log: &MessageLog) -> Option<MessageLog> {
        use lean_types::lean::data::persistent_array::PersistentArray;
        use lean_types::lean::message::MessageLogApi as _;
        use slean_rt::containers::persistent_array::PersistentArrayExt as _;
        type Messages = PersistentArray<BaseMessage<MessageData>>;
        let moved = |a: &Messages| {
            a.foldl(Some(Messages::empty()), |acc: Option<Messages>, m| {
                let m = self.message(m)?;
                Some(acc?.push(m))
            })
        };
        let (reported, unreported) = (moved(log.reported())?, moved(log.unreported())?);
        let log = log.clone().with_reported(reported);
        Some(log.with_unreported(unreported))
    }

    /// A snapshot of the command with its messages moved, their interactive diagnostics, a cache of them, left out.
    pub fn snapshot(self, s: &Snapshot) -> Option<Snapshot> {
        let d = s.diagnostics().clone();
        let log = self.log(d.msg_log())?;
        let d = d.with_msg_log(log);
        let d = d.with_interactive_diags_ref_q(lean_types::Option::none());
        Some(s.clone().with_diagnostics(d))
    }

    /// The same of a tree of snapshots.
    pub fn tree(self, t: &SnapshotTree) -> Option<SnapshotTree> {
        let children: Option<Vec<_>> = (t.children().iter())
            .map(|c| {
                let moved = self.tree(&c.task().get())?;
                Some(c.clone().with_task(lean_types::Task::pure(moved)))
            })
            .collect();
        let element = self.snapshot(t.element())?;
        Some(SnapshotTree::mk(
            element,
            lean_obj::LArray::from_vec(children?),
        ))
    }
}
