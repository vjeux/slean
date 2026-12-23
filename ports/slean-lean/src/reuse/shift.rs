//! spec 031 FR99, spec 043 FR24: where a place that a command below an edit names goes, when the command is given
//! back. What stands below the edit moves by as many lines as the edit added or removed. What stands above it stays:
//! a command can log a message at an earlier declaration, or at a `variable`'s binder. And of a place in the edited
//! commands' own lines nobody knows where it went.
//!
//! A line is a number of any size (spec 002 FR35): a program can name whatever line it likes.

use super::fast::Edit;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::declaration_range::{
    DeclarationRange, DeclarationRangeApi as _, DeclarationRanges, DeclarationRangesApi as _,
};
use lean_types::lean::data::lsp::basic_aux::{self as lsp, PositionApi as _, RangeApi as _};
use lean_types::lean::data::lsp::internal::{DeclInfo, DeclInfoApi as _};
use lean_types::lean::data::position::{Position, PositionApi as _};
use lean_types::lean::language::basic::{
    DiagnosticsApi as _, Snapshot, SnapshotApi as _, SnapshotTaskApi as _, SnapshotTree,
    SnapshotTreeApi as _,
};
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog};
use lean_types::prelude::*;

/// Why a splice ends at a command that names a place in the edited commands' lines ([`Shift::line`]).
pub const LOST: &str = "a later command names a place in the edited commands' lines";

/// The line that the byte `at` of `text` is on, from 0.
pub fn line_of(text: &str, at: usize) -> u64 {
    let before = &text.as_bytes()[..at.min(text.len())];
    before.iter().filter(|&&c| c == b'\n').count() as u64
}

/// The lines that an edit moves, and by how many.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shift {
    /// The line that the edited commands start on, in the old text, from 0.
    edited: u64,
    /// The line that the commands below them start on, the first on it.
    below: u64,
    /// How many lines down these move; up, when negative.
    by: i64,
}

/// What stands before the byte `at` of `text` on its line, where that's blanks alone.
fn indentation(text: &str, at: usize) -> Option<&str> {
    let line = text.get(..at)?.rsplit('\n').next()?;
    line.chars().all(char::is_whitespace).then_some(line)
}

impl Shift {
    /// Of the edit `e`, which makes `new` of `old`, whose edited commands are the bytes from `edited` to `below`. An error
    /// where the first command below them isn't the first on its line, or is indented otherwise now: then its columns move
    /// as well, by as many letters as the edit adds, whatever that is in bytes.
    pub fn of(
        old: &str,
        new: &str,
        e: &Edit,
        edited: usize,
        below: usize,
    ) -> Result<Shift, String> {
        let now = (below + new.len()).checked_sub(old.len());
        let was = indentation(old, below);
        if was.is_none() || was != now.and_then(|at| indentation(new, at)) {
            return Err("a later command shares a line with the edit".into());
        }
        Ok(Shift {
            edited: line_of(old, edited),
            below: line_of(old, below),
            by: super::fast::line_shift(old, new, e),
        })
    }

    /// Whether every line stays where it is.
    pub fn is_none(self) -> bool {
        self.by == 0
    }

    /// Whether the line `n` of the old text, from 0, is above the edited commands'.
    pub fn stays(self, n: &Nat) -> bool {
        n.to_u64().is_some_and(|line| line < self.edited)
    }

    /// Where the line `n` of the old text is in the new one, both from 0. `None`: it was one of the edited commands'.
    pub fn line(self, n: &Nat) -> Option<Nat> {
        let by = Nat::from_u64(self.by.unsigned_abs());
        match n.to_u64() {
            _ if self.stays(n) => Some(n.clone()),
            Some(line) if line < self.below => None,
            _ if self.by < 0 => Some(n.sub(&by)),
            _ => Some(n.add(&by)),
        }
    }

    /// Where Lean's position `p` is, whose lines count from 1. (No text has a line 0.)
    pub fn position(self, p: &Position) -> Option<Position> {
        let one = Nat::small(1);
        match p.line().is_zero() {
            true => Some(p.clone()),
            false => {
                let line = self.line(&p.line().sub(&one))?.add(&one);
                Some(p.clone().with_line(line))
            }
        }
    }

    /// Where a language client's range `r` is, whose lines count from 0.
    pub fn lsp_range(self, r: &lsp::Range) -> Option<lsp::Range> {
        let place = |p: &lsp::Position| Some(p.clone().with_line(self.line(p.line())?));
        let (start, end) = (place(r.start())?, place(r.end())?);
        Some(r.clone().with_start(start).with_end(end))
    }

    /// Where an `.ilean` says that a declaration is.
    pub fn decl_info(self, d: &DeclInfo) -> Option<DeclInfo> {
        Some(DeclInfo::mk(
            self.line(d.range_start_pos_line())?,
            d.range_start_pos_character().clone(),
            self.line(d.range_end_pos_line())?,
            d.range_end_pos_character().clone(),
            self.line(d.selection_range_start_pos_line())?,
            d.selection_range_start_pos_character().clone(),
            self.line(d.selection_range_end_pos_line())?,
            d.selection_range_end_pos_character().clone(),
        ))
    }

    fn declaration_range(self, d: &DeclarationRange) -> Option<DeclarationRange> {
        let (pos, end) = (self.position(d.pos())?, self.position(d.end_pos())?);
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
        let Some([text, range]) = d.ctor().map(|c| c.fields()) else {
            return None;
        };
        let range = self.declaration_range(DeclarationRange::cast_ref(range))?;
        Some(Obj::new_ctor(0, [text.clone(), range.into_obj()], 0).finish())
    }

    fn message(self, m: &BaseMessage<MessageData>) -> Option<BaseMessage<MessageData>> {
        use lean_types::lean::message::BaseMessageApi as _;
        let end = match m.end_pos().get() {
            Some(end) => lean_types::Option::some(self.position(end)?),
            None => lean_types::Option::none(),
        };
        let pos = self.position(m.pos())?;
        Some(m.clone().with_pos(pos).with_end_pos(end))
    }

    /// The messages of a command below the edit. `None` where one is in the edited commands' lines.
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

    /// A snapshot of a command below the edit with its messages moved, their interactive diagnostics, a cache of them,
    /// left out.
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
