//! spec 043 FR12, FR2: the references of a text whose commands below an edit are an earlier version's, given back as they were: their places
//! are the earlier text's, and their variables have the numbers that they had behind the commands that the edit replaced. What Lean makes of all
//! commands' info trees at once has to be made of all of them here, too: a `variable`'s uses above and below the edit are one variable's, and a
//! theorem that takes more variables than before gets numbers that others below it had.

use super::found::{Found, Walk};
use super::*;
use crate::elab::language::basic::{get_all, to_snapshot_tree};
use crate::elab::language::lean::types::inst_to_snapshot_tree_command_elaborating_snapshot;
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::lsp::internal::RefIdentView;
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfo, InfoTreeView, PartialContextInfo, PartialContextInfoView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::basic::Snapshot;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};

/// Which numbers the variables below an edit have now. Each command goes on from the number that the one before it left.
#[derive(Clone, PartialEq)]
pub struct Numbers {
    /// What stands before a number: the generator's prefix and a dot.
    prefix: Vec<u8>,
    /// The first number of the edited commands, and the first one below them, before and now.
    edited: Nat,
    was: Nat,
    now: Nat,
}

impl Numbers {
    /// By the generators of fresh names before the edited commands, and behind them as it was and is now. `None`: these don't count alike, or a
    /// program among the edited commands has set one back.
    pub fn new(generators: [&NameGenerator; 3]) -> Option<Numbers> {
        let prefix = generators[0].name_prefix();
        let alike = generators.iter().all(|g| g.name_prefix() == prefix);
        let [edited, was, now] = generators.map(|g| g.idx());
        let go_on = edited <= was && edited <= now;
        (alike && go_on).then(|| Numbers::from(prefix, [edited, was, now]))
    }

    fn from(prefix: &Name, numbers: [&Nat; 3]) -> Numbers {
        let mut prefix = name_to_string(prefix.clone(), true).as_bytes().to_vec();
        prefix.push(b'.');
        let [edited, was, now] = numbers.map(Nat::clone);
        Numbers {
            prefix,
            edited,
            was,
            now,
        }
    }

    /// What the variable `id` is called now. (A proof that's elaborated beside others has numbers below one of its command's: `_uniq.7.1`.)
    /// `None`: it's one of the commands that the edit replaced.
    pub fn now(&self, id: &LString) -> Option<LString> {
        let id_as_it_was = || Some(id.clone());
        let Some(rest) = id.as_bytes().strip_prefix(&self.prefix[..]) else {
            return id_as_it_was();
        };
        let digits = rest.iter().take_while(|c| c.is_ascii_digit()).count();
        let (number, below) = rest.split_at(digits);
        match Nat::from_decimal(number) {
            Some(number) if digits > 0 && number >= self.edited => {
                let from = (number >= self.was).then(|| number.sub(&self.was))?;
                let number = from.add(&self.now).to_string();
                let id = [&self.prefix, number.as_bytes(), below].concat();
                Some(LString::from_bytes(&id))
            }
            _ => id_as_it_was(),
        }
    }
}

/// spec 043 FR38: the info tree `tree` of a command that's given back below an edit, whose fresh names have the numbers that they had: those from `was` on are
/// those from `now` on in the version that the edit made. Another command can have the same by now, so whoever tells variables apart by them has to know this
/// ([`numbers_of`]). Lean's trees have no place for it, but whoever goes through one forgets a command's context at once inside another one: it's in two more
/// of these, inside the tree's own, which stays the outermost.
pub fn numbered(tree: InfoTree, was: &NameGenerator, now: &NameGenerator) -> InfoTree {
    match numbers_in(&tree) {
        // (it was given back before, and this edit is where that one was, or further up)
        Some(([from, to], own)) if to.idx() >= was.idx() => {
            let to = to.idx().sub(was.idx()).add(now.idx());
            put_around(own.clone(), from, &from.clone().with_idx(to))
        }
        // (this one is further down: all of the command's names were behind it, too, so what moves with them begins that much later)
        Some(([from, to], own)) => {
            let first = from.idx().add(&was.idx().sub(to.idx()));
            put_around(own.clone(), &from.clone().with_idx(first), now)
        }
        None => put_around(tree, was, now),
    }
}

/// The same for the info tree `tree` that the command's linters have left which ran again, where `as_in` is the one that it's given back with.
pub fn numbered_as(tree: InfoTree, as_in: &InfoTree) -> InfoTree {
    match numbers_in(as_in) {
        Some(([from, to], _)) => put_around(tree, from, to),
        None => tree,
    }
}

fn put_around(tree: InfoTree, from: &NameGenerator, to: &NameGenerator) -> InfoTree {
    if from.idx() == to.idx() {
        return tree;
    }
    let Some(info) = context_of(&tree).cloned() else {
        return tree;
    };
    // (the tree's own context has the generator of the thread that made it: a proof's is a child of the command's)
    let numbered = |g: &NameGenerator| info.clone().with_ngen(g.clone());
    [numbered(from), numbered(to), info.clone()]
        .into_iter()
        .fold(tree, |tree, info| {
            InfoTree::context(PartialContextInfo::command_ctx(info), tree)
        })
}

/// The command's context that a tree begins with.
fn context_of(tree: &InfoTree) -> Option<&CommandContextInfo> {
    match tree.view() {
        InfoTreeView::Context { i, .. } => match i.view() {
            PartialContextInfoView::CommandCtx { info } => Some(info),
            _ => None,
        },
        _ => None,
    }
}

/// What [`numbered`] has put around a tree: the first number that its names have, and the one that this is now; and the tree.
fn numbers_in(tree: &InfoTree) -> Option<([&NameGenerator; 2], &InfoTree)> {
    fn inside(tree: &InfoTree) -> Option<&InfoTree> {
        match tree.view() {
            InfoTreeView::Context { t, .. } => Some(t),
            _ => None,
        }
    }
    let to = inside(tree)?;
    let from = inside(to)?;
    let own = inside(from)?;
    // (nobody else puts a context around the very same one)
    if !context_of(tree)?.as_obj().ptr_eq(context_of(own)?.as_obj()) {
        return None;
    }
    let [from, to] = [from, to].map(context_of);
    Some(([from?.ngen(), to?.ngen()], own))
}

/// The tree itself, without what [`numbered`] has put around it.
pub fn own(tree: &InfoTree) -> &InfoTree {
    numbers_in(tree).map_or(tree, |(_, own)| own)
}

/// Which numbers the variables of the tree `tree` have now, if its command was given back below an edit that moved them ([`numbered`]).
pub(super) fn numbers_of(tree: &InfoTree) -> Option<Numbers> {
    let ([from, to], _) = numbers_in(tree)?;
    let numbers = [from.idx(), from.idx(), to.idx()];
    Some(Numbers::from(from.name_prefix(), numbers))
}

/// The commands below the edit: the text that they were elaborated from, their info trees, and what became of both.
pub struct Below {
    pub text: FileMap,
    pub trees: LArray<InfoTree>,
    pub shift: crate::reuse::shift::Shift,
    /// Whether what they have of the edited commands' syntax, a `variable`'s, stands at the bytes where it stood.
    pub stays: bool,
    /// The environment behind the edited commands: where these's declarations are now.
    pub env: LeanEnvironment,
    /// `None`: every variable has the number that it had.
    pub numbers: Option<Numbers>,
}

impl Below {
    /// Where the reference between the bytes `at` is now, in `text`; it was at `was`. `None`: that isn't known.
    pub(super) fn place(&self, was: &Range, at: [&PosRaw; 2], text: &FileMap) -> Option<Range> {
        self.shift.lsp_range(was).or_else(|| {
            let [start, stop] = at.map(PosRaw::clone);
            let range = lean_types::lean::syntax::Range::mk(start, stop);
            let place = crate::server::server::utils::syntax_range_to_lsp_range;
            self.stays.then(|| place(text.clone(), range))
        })
    }

    /// Where the declaration `n` is now, which was at `was`.
    pub(super) fn decl_info(&self, was: &DeclInfo, n: &Name) -> Option<DeclInfo> {
        let moved = self.shift.decl_info(was);
        moved.or_else(|| decl_info(&self.env, n))
    }

    pub(super) fn ident(&self, ident: &RefIdent) -> Option<RefIdent> {
        match (&self.numbers, ident.view()) {
            (Some(numbers), RefIdentView::Fvar { module_name, id }) => {
                Some(RefIdent::fvar(module_name.clone(), numbers.now(id)?))
            }
            _ => Some(ident.clone()),
        }
    }
}

/// `findModuleRefs` and `toLspModuleRefs` of the commands above `below`, whose info trees are the `trees` of `text`, and of those below. `None`:
/// something in these isn't known, a place in the edited commands or a variable of theirs.
pub fn module_refs_with(
    (text, trees): (FileMap, LArray<InfoTree>),
    below: Below,
    local_vars: bool,
) -> Option<Prod<LspModuleRefs, Decls>> {
    let mut walk = Walk::new(Found::default(), &text, None);
    trees.iter().for_each(|tree| walk.tree(tree));
    let mut walk = Walk::new(walk.is_over(), &below.text, Some((&below, &text)));
    below.trees.iter().for_each(|tree| walk.tree(tree));
    walk.is_over().into_lsp(local_vars)
}

/// The same of a run that saves or loads a snapshot, for its `.ilean`: of the info trees that a run without the snapshot reports ([`info_trees`]).
/// Those of the commands that a cut-off spliced have the loaded text's positions, which the edit moved ([`crate::reuse::batch::ilean_shift`]).
/// `minimal`: whether that run without has minimal snapshots.
pub fn module_refs_of_snapshots(
    (snap, minimal): (&HeaderParsedSnapshot, bool),
    text: &FileMap,
    env: &LeanEnvironment,
) -> Option<Prod<LspModuleRefs, Decls>> {
    let spliced = crate::reuse::batch::ilean_shift();
    let head = spliced.as_ref().map(|s| (&s.head, s.count));
    let (trees, later) = info_trees(snap, minimal, head);
    let trees = LArray::from_vec(trees);
    let Some(spliced) = spliced else {
        return Some(module_refs(text, &trees, false));
    };
    let below = Below {
        text: crate::data::data::position::of_string(LString::new(&spliced.old_text)),
        trees: LArray::from_vec(later),
        shift: spliced.shift,
        // (nothing is given back where a `variable` moved)
        stays: true,
        env: env.clone(),
        numbers: Some(Numbers::new(spliced.numbers.each_ref())?),
    };
    module_refs_with((text.clone(), trees), below, false)
}

/// spec 043 FR2: the info trees of a run that saves or loads a snapshot (`--incr-save`,
/// `--incr-load`), for its `.ilean`, as a run without either reports them. Such a run keeps full
/// snapshots (`internal.cmdlineSnapshots` off, which the commands a loaded snapshot gives keep in
/// their options), so each command's own elaborator also reported its tactic blocks' info trees,
/// without the context of the declaration holding them; their references come first in the
/// snapshot tree and `dedupReferences` keeps the first of equal ones, so the `.ilean`'s usages lost
/// the name of their declaration (stock Lean's `--incr-load` too). The command's whole info tree,
/// which holds those trees with their context, is the one a run without the snapshot reports: the
/// elaborator's own snapshots are left out, as that run, which makes none, leaves them. The trees
/// come in two parts: those of the commands but `spliced` (the first of a run of commands, and how
/// many), and theirs. (Where a run without the snapshot isn't `minimal`, as somebody turned
/// `internal.cmdlineSnapshots` off for it too, it reports the elaborators' own as well, and they are
/// among these, in its order.)
fn info_trees(
    snap: &HeaderParsedSnapshot,
    minimal: bool,
    spliced: Option<(&CommandParsedSnapshot, usize)>,
) -> (Vec<InfoTree>, Vec<InfoTree>) {
    let (mut own, mut given) = (Vec::new(), Vec::new());
    let push = |out: &mut Vec<_>, s: &Snapshot| {
        if let Some(t) = s.info_tree_q().get() {
            out.push(t.clone());
        }
    };
    push(&mut own, snap.to_snapshot());
    let Some(parsed) = snap.result_q().get() else {
        return (own, given);
    };
    let processed = parsed.processed_snap().task().get().clone();
    push(&mut own, processed.to_snapshot());
    let Some(hps) = processed.result_q().get() else {
        return (own, given);
    };
    let mut cmd = hps.first_cmd_snap().task().get().clone();
    // The spliced commands left, from the first of them on (by identity: the commands this run
    // elaborated keep no position when their snapshots are minimal).
    let mut left = 0;
    loop {
        if let Some((first, count)) = spliced
            && first.as_obj().ptr_eq(cmd.as_obj())
        {
            left = count;
        }
        let out = if left > 0 { &mut given } else { &mut own };
        left = left.saturating_sub(1);
        push(out, cmd.to_snapshot());
        let e = cmd.elab_snap();
        let below = match minimal {
            true => {
                push(out, e.to_snapshot());
                push(out, e.result_snap().task().get().to_snapshot());
                push(out, e.info_tree_snap().task().get().to_snapshot());
                e.report_snap().task().get().clone()
            }
            false => {
                let tree = inst_to_snapshot_tree_command_elaborating_snapshot();
                to_snapshot_tree(Value::from_obj(tree), e.clone().into_obj())
            }
        };
        get_all(below).iter().for_each(|s| push(out, s));
        let next = cmd.next_cmd_snap_q().get().map(|n| n.task().get().clone());
        match next {
            Some(n) => cmd = n,
            None => break,
        }
    }
    (own, given)
}
