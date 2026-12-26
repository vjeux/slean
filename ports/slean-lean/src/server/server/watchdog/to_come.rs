//! spec 043 FR12: a file worker tells its client that a file is processed as soon as it is, and collects the version's references for the
//! watchdog behind that, in a time that grows with the file. The watchdog bends go-to answers with these, and answers requests for uses and
//! renames from them. So the worker announces them before it says that the file is processed ([`ANNOUNCED`]), and whoever would be answered
//! from an earlier version's meanwhile is answered once they're there, if the client has still the texts that it had when it asked, and is told
//! that they have changed if not. (In Lean the client is told before they are, too, and a request between the two is answered from the version
//! before.)
//! `proofs/ReferencesToCome.lean` is about this table.

use lean_obj::{Nat, Obj, Shared};
use std::collections::{HashMap, HashSet};

/// The notification by which a worker announces its version's references, itself without any. It stays between the two processes.
pub const ANNOUNCED: &str = "$/slean/ileanInfoToCome";

/// The one with all of a version's references that there are by now. They take the place of those that came piece by piece while the client saw
/// the version in progress (`$/lean/ileanInfoUpdate`), where a place can be twice: a tactic's comes with the tactic, and again with its whole
/// command. Only these, or the final ones, are what was announced. It stays between the two processes, too.
pub const WHOLE: &str = "$/slean/ileanInfoWhole";

/// A worker: an object that it alone has, which lives as long as this does, so that no other worker gets its address.
#[derive(Clone)]
pub struct Worker(pub Shared<Obj>);

impl PartialEq for Worker {
    fn eq(&self, other: &Worker) -> bool {
        self.0.get().ptr_eq(other.0.get())
    }
}

impl Eq for Worker {}

impl std::hash::Hash for Worker {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.get().addr().hash(state);
    }
}

struct Document {
    /// The version that the client sent last.
    version: Shared<Nat>,
    /// Whether this version's references were announced and haven't come yet.
    to_come: bool,
}

/// What becomes of a question that's asked.
#[derive(Debug, PartialEq, Eq)]
pub enum Asked<F> {
    /// Nothing is to come: it's answered at once, as if there were no table.
    Now(F),
    /// It waits. One of the others gives it later.
    Later,
    /// It would have to wait, and the client has opened, changed or closed a document since it asked.
    Overtaken(F),
}

/// The open documents, and the questions `F` that wait for some one's references.
pub struct ToCome<F> {
    /// By their workers. What one says that isn't here, since its document is closed, is no matter.
    documents: HashMap<Worker, Document>,
    /// Each with the workers that it waits for. The client has opened, changed and closed no document since it asked any of them.
    waiting: Vec<(HashSet<Worker>, F)>,
    /// The questions that a worker answers first, by their ids: those since which the client has opened, changed and closed no document.
    handed_on: HashSet<String>,
}

impl<F> Default for ToCome<F> {
    fn default() -> ToCome<F> {
        ToCome {
            documents: HashMap::new(),
            waiting: Vec::new(),
            handed_on: HashSet::new(),
        }
    }
}

impl<F> ToCome<F> {
    /// The client opened the document at `version`, or changed it to that. Gives all questions that wait, whatever they wait for: each was asked
    /// with the texts of before, its own place is in one of them, and what a rename writes goes into all. (What was announced of an earlier
    /// version may not come any more, since a worker stops where it's overtaken. And the references of a document that's opened are its
    /// worker's from now on, which come piece by piece, and no longer those that a build wrote.)
    pub fn changed(&mut self, worker: &Worker, version: Nat) -> Vec<F> {
        self.now(worker, version, false);
        self.overtaken()
    }

    /// The client closed the document, whose text is the disk's from now on. Gives all questions that wait, as [`Self::changed`] does.
    pub fn closed(&mut self, worker: &Worker) -> Vec<F> {
        self.documents.remove(worker);
        self.overtaken()
    }

    /// The worker has ended by itself. Gives the questions that wait for what it announced, which won't come.
    pub fn ended(&mut self, worker: &Worker) -> Vec<F> {
        self.documents.remove(worker);
        let in_vain = self.waiting.extract_if(.., |(of, _)| of.contains(worker));
        in_vain.map(|(_, f)| f).collect()
    }

    /// The worker `before` has ended, since the document's imports have changed, and `worker` goes on with the document as the client has it, at
    /// `version`. Gives the questions that wait for what that one announced. (The others go on: no text has changed.)
    pub fn restarted(&mut self, before: &Worker, worker: &Worker, version: Nat) -> Vec<F> {
        self.now(worker, version, false);
        self.ended(before)
    }

    /// The worker announces the references of `version`. (Where the client has changed the document since, they're no matter.)
    pub fn announced(&mut self, worker: &Worker, version: Nat) {
        if self.is_latest(worker, &version) {
            self.now(worker, version, true);
        }
    }

    /// All references of `version` are where answers are made from, each place once. Gives the questions that wait for no others: to be answered
    /// by what's there now, before anybody else's step.
    pub fn there(&mut self, worker: &Worker, version: Nat) -> Vec<F> {
        if !self.is_latest(worker, &version) {
            return Vec::new();
        }
        self.now(worker, version, false);
        for (of, _) in &mut self.waiting {
            of.remove(worker);
        }
        let ready = self.waiting.extract_if(.., |(of, _)| of.is_empty());
        ready.map(|(_, f)| f).collect()
    }

    /// The client asks the question `f`.
    pub fn ask(&mut self, f: F) -> Asked<F> {
        let of = self.to_come();
        if of.is_empty() {
            return Asked::Now(f);
        }
        self.waiting.push((of, f));
        Asked::Later
    }

    /// The client asks the question `id`, which a worker answers first.
    pub fn hand_on(&mut self, id: String) {
        self.handed_on.insert(id);
    }

    /// The question `id` comes back from its worker, as `f`. (Where nothing is to come, it goes on as if there were no table, though the client
    /// has other texts by now.)
    pub fn ask_back(&mut self, id: &str, f: F) -> Asked<F> {
        let still = self.handed_on.remove(id);
        match still || self.to_come().is_empty() {
            true => self.ask(f),
            false => Asked::Overtaken(f),
        }
    }

    fn overtaken(&mut self) -> Vec<F> {
        self.handed_on.clear();
        let all = std::mem::take(&mut self.waiting);
        all.into_iter().map(|(_, f)| f).collect()
    }

    /// The workers whose references are to come.
    fn to_come(&self) -> HashSet<Worker> {
        let documents = self.documents.iter();
        let to_come = documents.filter(|(_, document)| document.to_come);
        to_come.map(|(worker, _)| worker.clone()).collect()
    }

    fn is_latest(&self, worker: &Worker, version: &Nat) -> bool {
        let document = self.documents.get(worker);
        document.is_some_and(|now| now.version.get() <= version)
    }

    fn now(&mut self, worker: &Worker, version: Nat, to_come: bool) {
        let version = Shared::new(version);
        self.documents
            .insert(worker.clone(), Document { version, to_come });
    }
}
