//! spec 043 FR12: a version that its client takes for processed while some of its commands still run.
//!
//! A fast report ([`super::fast_report`]) says that a version is processed while the commands below its edit run once more. Who asks about one
//! of them waits for it, and the next edit interrupts it: what it had got to isn't what the client asked about (a name leads nowhere yet, a file
//! has no symbols from there on). Official Lean's server says that a version is processed once all of its commands have ended, so who edits it
//! after that is answered by whole ones. Here he is, too, or he's told "File changed.".
//!
//! Who edits a version before it's said to be processed knows that it isn't, and gets what there is, as in Lean.

use crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos;
use crate::data::derive_rt::Rt;
use crate::server::snapshot_rpc::protocol;
use lean_obj::LString;
use lean_types::derive::{FromJson as _, get_obj_val_as};
use lean_types::init::prelude::PosRawApi as _;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::lsp::basic_aux::{Position, Range, RangeApi as _};
use lean_types::lean::data::lsp::language_features::{
    ResolvableCompletionItemData, ResolvableCompletionItemDataApi as _,
};
use lean_types::lean::data::position::{FileMap, FileMapApi as _};
use slean_base::sync::{Arc, Mutex, MutexGuard};

/// A version of the file, as its client sees it.
#[derive(Default)]
pub struct Version(Mutex<Seen>);

#[derive(Clone, Copy, Default)]
enum Seen {
    /// Which of its commands still run, or that none does.
    #[default]
    AsItIs,
    /// A fast report said that it's processed. Its commands from the byte `from` of its text on may still run.
    Done { from: usize },
    /// So it was when an edit came, which interrupts these commands.
    CutOff { from: usize },
}

impl Version {
    /// A fast report is about to say that the version is processed. Its commands from the byte `from` of its text on may still run.
    pub fn is_said_to_be_done(&self, from: usize) {
        *self.seen() = Seen::Done { from };
    }

    /// Its full run has ended.
    pub fn is_done(&self) {
        let mut seen = self.seen();
        if let Seen::Done { .. } = *seen {
            *seen = Seen::AsItIs;
        }
    }

    /// An edit has come. This is before it interrupts anything, so whatever is made of an interrupted command is made after it.
    pub fn is_edited(&self) {
        let mut seen = self.seen();
        if let Seen::Done { from } = *seen {
            *seen = Seen::CutOff { from };
        }
    }

    /// Whether the client takes it for processed though some of its commands may still run.
    pub fn may_still_run(&self) -> bool {
        matches!(*self.seen(), Seen::Done { .. })
    }

    fn seen(&self) -> MutexGuard<'_, Seen> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

/// A question about a version, by the commands that its answer is made of.
pub struct Question {
    about: Arc<Version>,
    by: By,
}

enum By {
    /// None, or those that have ended by then.
    None,
    /// Those to this byte of the text.
    To(usize),
    /// Any of them.
    Any,
}

impl Question {
    /// The question `method` with `params` about the version `about`, which has the text `text`.
    pub fn new(about: Arc<Version>, text: &FileMap, method: &str, params: &Json) -> Question {
        // (any, where the place can't be read. The text's end is a place of the last command, as in Lean's `rangeContainsHoverPos`, and none of the
        // text's end itself: who types there has his completions though the next letter comes)
        let last = text.source().as_bytes().len().saturating_sub(1);
        let to = |place: Result<Position, LString>| {
            let place = place.map(|place| lsp_pos_to_utf8_pos(text, place));
            place.map_or(By::Any, |place| By::To(place.byte_idx().cut().min(last)))
        };
        let position = |of: &Json| to(get_obj_val_as::<Rt, _>(of, "position"));
        let by = match method {
            // (whether the version's report has ended, however it did)
            "textDocument/waitForDiagnostics" => By::None,
            // (once an edit has come, those of before: the request hears of it before a command is interrupted)
            "textDocument/inlayHint" => By::None,
            "textDocument/completion"
            | "textDocument/hover"
            | "textDocument/declaration"
            | "textDocument/definition"
            | "textDocument/typeDefinition"
            | "textDocument/signatureHelp"
            | "$/lean/plainGoal"
            | "$/lean/plainTermGoal" => position(params),
            "textDocument/semanticTokens/range" => {
                let range = get_obj_val_as::<Rt, Range>(params, "range");
                to(range.map(|range| range.end().clone()))
            }
            "completionItem/resolve" => {
                let item = get_obj_val_as::<Rt, ResolvableCompletionItemData>(params, "data");
                to(item.map(|item| item.pos().clone()))
            }
            "$/lean/rpc/call" => {
                let called = get_obj_val_as::<Rt, LString>(params, "method");
                let of = get_obj_val_as::<Rt, Json>(params, "params");
                let (Ok(called), Ok(of)) = (called, of) else {
                    return Question { about, by: By::Any };
                };
                match called.as_str() {
                    // (the messages that there are)
                    "Lean.Widget.getInteractiveDiagnostics" => By::None,
                    // (about something that the client was given)
                    "Lean.Widget.InteractiveDiagnostics.msgToInteractive"
                    | "Lean.Widget.InteractiveDiagnostics.infoToInteractive"
                    | "Lean.Widget.getGoToLocation"
                    | "Lean.Widget.lazyTraceChildrenToInteractive"
                    | "Lean.Widget.highlightMatches" => By::None,
                    "Lean.Widget.getWidgetSource" => to(get_obj_val_as::<Rt, _>(&of, "pos")),
                    "Lean.Widget.getInteractiveGoals" | "Lean.Widget.getInteractiveTermGoal" => {
                        position(&of)
                    }
                    "Lean.Widget.getWidgets" => to(Position::from_json::<Rt>(&of)),
                    _ => By::Any,
                }
            }
            protocol::PING | protocol::BRANCH | protocol::RELEASE => By::None,
            _ => By::Any,
        };
        Question { about, by }
    }

    /// Whether an answer that's there now can be made of a command that an edit interrupted, though the client took the version for processed.
    pub fn is_cut_off(&self) -> bool {
        let Seen::CutOff { from } = *self.about.seen() else {
            return false;
        };
        match self.by {
            By::None => false,
            By::To(place) => place >= from,
            By::Any => true,
        }
    }
}
