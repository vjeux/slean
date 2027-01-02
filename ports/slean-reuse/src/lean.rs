//! The Lean side of the fast path for an edit inside one command (spec 031 FR99; the decisions
//! that need no Lean objects are [`crate::fast`]): the commands of a
//! processed file and their byte ranges, what the edited command changed against the previous
//! run (its command state compared field by field, its environment by extension states and by the
//! constants it added), and the report of a run whose later commands come from the previous run.

use crate::fast::Changed;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoView, Syntax, SyntaxView};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::message::{MessageData, MessageLog, MessageSeverity, SerialMessageApi};
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::prelude::*;
use slean_base::name;
use slean_base::names::{self, NameLit, Part};
use slean_lean::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use slean_lean::env::extra_mod_uses::in_one_alone;
use slean_lean::reuse::batch::with_stash;
use slean_lean::reuse::kept::{BY_DECLARATION, CONST_KINDS, MOD_USES, RANGES, same};
use slean_lean::reuse::shift::Moved;
use slean_record::{CollectedCommand, ConstPart, Fp, Recording, keyed};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::const_map::ConstMapExt as _;
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::time::{Duration, Instant};

/// Why nothing is kept where the parser goes on otherwise from the edited commands ([`parses_alike`](super::left::parses_alike)).
pub const PARSED_OTHERWISE: &str = "the parser goes on otherwise from the edited commands";

/// A processed file's commands: where the first starts (the header's end) and every command in
/// order, the last being the end of the input.
pub struct Commands {
    pub header_end: usize,
    pub header_state: CmdState,
    header_parser: ModuleParserState,
    pub cmds: Vec<CommandParsedSnapshot>,
}

pub fn byte_pos(p: &lean_types::init::prelude::PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(0) as usize
}

/// The commands of a processed file, waiting for each to be parsed; `None` when the header
/// failed.
pub fn commands(snap: &HeaderParsedSnapshot) -> Option<Commands> {
    let parsed = snap.result_q().get()?;
    let header_end = byte_pos(parsed.parser_state().pos());
    let processed = parsed.processed_snap().task().get().clone();
    let hps = processed.result_q().get()?;
    let header_state = hps.cmd_state().clone();
    let header_parser = parsed.parser_state().clone();
    let mut cmd = hps.first_cmd_snap().task().get().clone();
    let mut cmds = Vec::new();
    loop {
        let next = cmd.next_cmd_snap_q().get().map(|n| n.task().get().clone());
        cmds.push(cmd);
        match next {
            Some(n) => cmd = n,
            None => break,
        }
    }
    Some(Commands {
        header_end,
        header_state,
        header_parser,
        cmds,
    })
}

/// What the command `stx` of the file `text` did, whose commands are those of `snap`, each recorded in `recs` by its place.
pub(crate) fn past(
    stx: &Syntax,
    (text, snap): (&str, &HeaderParsedSnapshot),
    recs: &slean_lean::reuse::batch::Recordings,
) -> Option<slean_record::Past> {
    let all = commands(snap)?;
    let is = |c: &CommandParsedSnapshot| c.stx().as_obj().ptr_eq(stx.as_obj());
    let (start, _) = all.spans(text.len())[all.cmds.iter().position(is)?];
    recs.get(&(start as u64))
        .cloned()
        .map(slean_record::Past::of)
}

/// The commands of a processed file that start before byte `until`, waiting only for those to be
/// parsed: a command is parsed once the commands before it have elaborated (their notations may
/// change the parser), so neither the command at `until` nor the ones after it are waited for (the
/// language server's splice, spec 043 FR12, gives the command at an edit's cut). The last one's
/// span runs to the end of the text; its parser position tells where the next one starts.
pub fn commands_to(snap: &HeaderParsedSnapshot, until: usize) -> Option<Commands> {
    let parsed = snap.result_q().get()?;
    let header_end = byte_pos(parsed.parser_state().pos());
    let processed = parsed.processed_snap().task().get().clone();
    let hps = processed.result_q().get()?;
    let header_state = hps.cmd_state().clone();
    let header_parser = parsed.parser_state().clone();
    let mut cmd = hps.first_cmd_snap().task().get().clone();
    let mut cmds = Vec::new();
    loop {
        let start = byte_pos(cmd.parser_state().pos());
        let next = if start < until {
            cmd.next_cmd_snap_q().get().map(|n| n.task().get().clone())
        } else {
            None
        };
        cmds.push(cmd);
        match next {
            Some(n) => cmd = n,
            None => break,
        }
    }
    Some(Commands {
        header_end,
        header_state,
        header_parser,
        cmds,
    })
}

impl Commands {
    /// How many of these commands begin a version whose commands' syntax is `stxs`, the file's first one first: the very
    /// objects, so nothing was elaborated between the two versions. (The same text isn't enough: a command above an edit is
    /// elaborated again where the version in between had another there, and may say or add something else.)
    pub fn begin<'a>(
        &self,
        stxs: impl Iterator<Item = &'a lean_types::init::prelude::Syntax>,
    ) -> usize {
        let both = self.cmds.iter().map(|c| c.stx()).zip(stxs);
        both.take_while(|(c, stx)| c.as_obj().ptr_eq(stx.as_obj()))
            .count()
    }

    /// Each command's byte range in a text of `len` bytes: from where the previous command ended
    /// to its parser position after it (its trailing whitespace and comments included); the last
    /// command runs to the end.
    pub fn spans(&self, len: usize) -> Vec<(usize, usize)> {
        let mut start = self.header_end;
        let n = self.cmds.len();
        self.cmds
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let end = if i + 1 == n {
                    len
                } else {
                    byte_pos(c.parser_state().pos())
                };
                let span = (start, end);
                start = end;
                span
            })
            .collect()
    }

    /// The command state after command `i`.
    pub fn state_after(&self, i: usize) -> CmdState {
        let r = self.cmds[i].elab_snap().result_snap().task().get();
        r.cmd_state().clone()
    }

    /// The parser's state before command `i`.
    pub fn parser_before(&self, i: usize) -> &ModuleParserState {
        let before = i.checked_sub(1).and_then(|before| self.cmds.get(before));
        before.map_or(&self.header_parser, |c| c.parser_state())
    }

    /// The command state before command `i`.
    pub fn state_before(&self, i: usize) -> CmdState {
        if i == 0 {
            self.header_state.clone()
        } else {
            self.state_after(i - 1)
        }
    }
}

/// spec 031 FR99: whether two scope stacks are the same up to the source positions of the syntax
/// they hold (`variable` binders, `attribute` instances, compared by `Syntax.structEq`): an edit
/// that only moves such syntax (a blank line before a `variable`) reaches later commands through
/// positions only, that is through messages pointing into the edited commands, which decline on
/// their own.
fn same_scopes(
    a: &lean_types::List<lean_types::lean::elab::command::scope::Scope>,
    b: &lean_types::List<lean_types::lean::elab::command::scope::Scope>,
) -> bool {
    use lean_types::ListApi as _;
    if a.as_obj().ptr_eq(b.as_obj()) {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    a.iter()
        .zip(b.iter())
        .all(|(x, y)| super::left::same_scope(x, y))
}

/// spec 043 FR12: whether two scope stacks the same up to positions ([`same_scopes`]) hold syntax
/// at different positions: a `variable` binder or an attribute of the edited commands moved. The
/// later commands' states, which a splice keeps, hold the earlier version's, and the next version's
/// commands elaborated after them would take its positions.
pub fn scope_syntax_moved(
    a: &lean_types::List<lean_types::lean::elab::command::scope::Scope>,
    b: &lean_types::List<lean_types::lean::elab::command::scope::Scope>,
) -> bool {
    use lean_types::ListApi as _;
    use lean_types::init::prelude::{TSyntax, TSyntaxApi as _};
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let moved = |(a, b): (&TSyntax, &TSyntax)| {
        !slean_lean::data::vocab::syntax::struct_range_eq(&a.raw(), &b.raw())
    };
    let mut both = a.iter().zip(b.iter());
    !a.as_obj().ptr_eq(b.as_obj())
        && both.any(|(a, b)| {
            a.var_decls().iter().zip(b.var_decls().iter()).any(moved)
                || a.attrs().iter().zip(b.attrs().iter()).any(moved)
        })
}

/// The constants a command added: those registered after the state before it (`constAddedGens`
/// past its `constGen`).
pub fn added_after(env: &LeanEnvironment, base_gen: &Nat) -> Vec<Name> {
    {
        let gens = PersistentHashMap::<Name, Nat>::cast_ref(env.const_added_gens());
        gens.foldl(Vec::new(), |mut acc, n, g| {
            if g > base_gen {
                acc.push(n.clone());
            }
            acc
        })
    }
}

/// The first part of a constant that differs between two runs, if any.
pub(super) fn changed_part(old: &Obj, new: &Obj) -> Option<ConstPart> {
    if old.ptr_eq(new) {
        return None;
    }
    let (Some(o), Some(n)) = (old.ctor(), new.ctor()) else {
        return Some(ConstPart::Exists);
    };
    if o.tag() != n.tag() {
        return Some(ConstPart::Kind);
    }
    // Every `ConstantInfo` holds its `…Val`, whose first field is the `ConstantVal` (name, level
    // parameters, type).
    let val = |c: lean_obj::Ctor<'_>| c.field(0).ctor().map(|v| v.field(0).clone());
    match (val(o), val(n)) {
        // (by the numbers' values: a statement can have one from 2^64 on)
        (Some(a), Some(b)) if same(&a, &b) => {}
        _ => return Some(ConstPart::Interface),
    }
    (!same(old, new)).then_some(ConstPart::Body)
}

/// Waits until the commands whose syntax is `stxs`, all of which ended, do nothing any more: a task of theirs, a kernel check or a
/// linter, may still run when the next command starts, and write a global reference. `Err` after `wait`, once `superseded`, and at
/// once when one has no recording: a command's frame is collected when it ends, one a splice gave back has the recording it had, and
/// no later wait would give it one. Nor does anybody wait for a task that a program made: Lean's next command begins while it runs, and may ask whether it does. And once nobody goes on (spec 010 FR128) such
/// a task waits for what a command below is to do, which begins only behind this.
pub(super) fn settle(
    stxs: &[Obj],
    wait: Duration,
    superseded: impl Fn() -> bool,
) -> Result<(), String> {
    let deadline = Instant::now() + wait;
    // (none of them waits for anything that this thread does)
    slean_rt::task::asks_in_vain();
    let settled = || loop {
        // (asked first: a task that has ended holds nothing any more)
        let somebody_goes_on = slean_rt::task::does_anybody_go_on();
        let settled = with_stash(|stash| {
            let mine: Option<Vec<&CollectedCommand>> = stxs
                .iter()
                .map(|stx| stash.iter().find(|c| c.is_for(stx)))
                .collect();
            let mine = mine.ok_or("an edited command was not recorded")?;
            if mine.iter().any(|c| c.waits_for_a_program()) {
                return Err("a task that an edited command made still runs".into());
            }
            Ok::<_, String>(mine.iter().all(|c| c.settled()))
        })?;
        if settled {
            return Ok(());
        }
        if !somebody_goes_on {
            return Err(
                "a proof or a linter of an edited command waits for a command below".into(),
            );
        }
        if Instant::now() > deadline {
            return Err("an edited command's recording did not settle".into());
        }
        if superseded() {
            return Err("a newer version superseded it".into());
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let settled = settled();
    slean_rt::task::has_an_answer();
    settled
}

/// Waits until the environments that `states` have are as the kernel and what's worked out for others leave them, which whoever compares them asks for. An error where they'd never be, for somebody
/// waits for what a command below does, whose turn comes only behind this: a program can hold the check of a constant back as long as it likes (`Environment.addConstAsync`), and a proof can
/// wait for a promise.
pub(super) fn are_through(states: &[&CmdState]) -> Result<(), String> {
    let all = states.iter().map(|s| s.env());
    let is_through = |env: &LeanEnvironment| {
        env.checked().ends_if_nobody_goes_on() && env.all_realizations().ends_if_nobody_goes_on()
    };
    match all.into_iter().all(is_through) {
        true => Ok(()),
        false => Err("the check of a constant waits for a command below".into()),
    }
}

/// The uses of modules that only one of two runs has noted, by their states of [`MOD_USES`], the file's branch's first: those on that branch, and all. `None` where they aren't known.
fn uses_of_one(pairs: Vec<(Option<&Obj>, Option<&Obj>)>) -> [Option<HashSet<Fp>>; 2] {
    let alone = |(a, b): (Option<&Obj>, Option<&Obj>)| in_one_alone(a?, b?);
    let each: Vec<_> = pairs.into_iter().map(alone).collect();
    let own = each.first().cloned().flatten();
    let all = each.into_iter().collect::<Option<Vec<_>>>();
    [own, all.map(|all| all.into_iter().flatten().collect())]
}

/// The index of Lean's own extension `lit`, and its states in two environments: on the file's branch, and in what the kernel has.
fn states_of(lit: NameLit, envs: [&LeanEnvironment; 2]) -> (Option<usize>, [[Option<Obj>; 2]; 2]) {
    let key = keyed::ext_fp(&lean_types::names::of(lit));
    let exts = slean_lean::env::environment::env_extensions();
    let its = exts
        .iter()
        .find(|e| slean_lean::env::environment::ext_key(e) == key);
    let idx = its.and_then(|e| e.idx().to_small());
    let at = |exts: &LArray<Obj>| exts.get(idx?).cloned();
    let own = envs.map(|env| at(env.base().private().extensions()));
    let checked = envs.map(|env| at(env.checked().get().extensions()));
    (idx, [own, checked])
}

/// Why nothing is given back below an edit of the parser: every later command is parsed with the one that the edit leaves.
pub const ANOTHER_PARSER: &str = "the edit changed the parser";

/// What the edited command changed against the previous run: the constants it added (by part),
/// the extension states it left, with the keys that differ in them where they're maps, and whether the later commands stand
/// elsewhere (`moved`). `Err`
/// names a difference outside the environment (scopes, options, name generators, linter states),
/// which no recording covers.
pub fn changes(
    before: &CmdState,
    old: &CmdState,
    new: &CmdState,
    moved: Moved,
) -> Result<Effects, String> {
    // (The fast report compares the same states at the same time as the cut-off. Where one of two thunks has its value, the other one is asked for it; and for whoever comes while a
    // thread is at that, which nobody waits for, the two would be others. So one comes after the other.)
    static ONE_BY_ONE: lean_obj::session::SessionLocal<slean_base::sync::Mutex<()>> =
        lean_obj::session::SessionLocal::new();
    let one_by_one = ONE_BY_ONE.get();
    let _turn = one_by_one.lock().unwrap_or_else(|e| e.into_inner());
    let (was, now) = (super::left::handed(old), super::left::handed(new));
    if !same_scopes(was.scopes, now.scopes) {
        return Err("scopes changed".into());
    }
    if !same(was.max_rec_depth.as_obj(), now.max_rec_depth.as_obj()) {
        return Err("recursion depth changed".into());
    }
    if was.info_trees != now.info_trees {
        return Err("whether info trees are kept changed".into());
    }
    // (An async declaration takes a child generator, so a new or removed theorem moves the later ones'
    // `_proof_` indices.)
    let [fresh, scope, aux] = [0, 1, 2].map(|i| !same(was.names[i], now.names[i]));
    // (linters that are still at work may hand on anything: nobody waits for them, and those below that are handed it run again)
    let handed = match (was.linter_states, now.linter_states) {
        (Some(a), Some(b)) if !a.as_obj().ptr_eq(b.as_obj()) => {
            let both = a.try_get().zip(b.try_get());
            !both.is_some_and(|(a, b)| same(a.as_obj(), b.as_obj()))
        }
        (a, b) => a.is_some() != b.is_some(),
    };
    let mut changed = Changed {
        foreign: slean_base::natives::foreign_code(),
        handed,
        moved,
        numbers: super::fast::Numbers { fresh, aux },
        given_back: false,
        ..Changed::default()
    };
    let (mut beyond_proofs, mut definition) = (None, None);
    let (mut ranges, mut maps, mut uses) = (Vec::new(), Vec::new(), None);
    let mut parser = false;
    let (oenv, nenv) = (was.env, now.env);
    let mut parts = super::left::Parts::default();
    let compared = super::left::compared(before.env(), [oenv, nenv], &mut parts)?;
    // Constants: those that Lean counts as added, and those that the environments list.
    let base_gen = before.env().const_gen().clone();
    let names = |env: &LeanEnvironment, listed: &[Name]| {
        let mut names = added_after(env, &base_gen);
        let known: HashSet<Name> = names.iter().cloned().collect();
        names.extend(listed.iter().filter(|n| !known.contains(n)).cloned());
        names
    };
    let [old_listed, new_listed] = &compared.added;
    let (old_names, new_names) = (names(oenv, old_listed), names(nenv, new_listed));
    let old_set: HashSet<Fp> = old_names.iter().map(keyed::name_fp).collect();
    let new_set: HashSet<Fp> = new_names.iter().map(keyed::name_fp).collect();
    for n in old_names.iter().chain(&new_names) {
        changed
            .names
            .insert(keyed::name_fp(n), lean_types::names::kept(n));
    }
    for fp in old_set.symmetric_difference(&new_set) {
        changed.constant(*fp, ConstPart::Exists);
    }
    // What the kernel has, the constants that a proof's own task added among it, its matchers and lemmas.
    let own = |env: &LeanEnvironment| {
        let checked = env.checked().get();
        checked.constants_unrecorded().local().clone()
    };
    let (own_before, own_old, own_new) = (own(before.env()), own(oenv), own(nenv));
    // (a constant of which more than its proof is another now, or that's no theorem, or that was there before the edited commands: the
    // later commands' states have it as it was)
    let mut beyond = |name: &Name, part: ConstPart, theorem: bool| {
        let theorem = theorem && !own_before.contains(name);
        if part != ConstPart::Body || !theorem {
            beyond_proofs.get_or_insert_with(|| (name.to_string(), part));
        }
        if !theorem {
            definition.get_or_insert_with(|| name.to_string());
        }
    };
    for c in &compared.changed {
        let fp = keyed::name_fp(&c.name);
        changed.names.insert(fp, lean_types::names::kept(&c.name));
        changed.constant(fp, c.part);
        if !c.nested {
            beyond(&c.name, c.part, c.theorem);
        }
    }
    // (one that's there no more, or only now: a proof's, on its branch)
    let user_name = |n: &Name| {
        lean_types::names::kept(&slean_lean::core::private_name::private_to_user_name(
            n.clone(),
        ))
    };
    let own_names: Vec<_> = old_names.iter().chain(&new_names).map(user_name).collect();
    let is_under_one = |n: &Name| {
        let n = user_name(n);
        own_names.iter().any(|own| own.is_prefix_of(&n))
    };
    for (here, there) in [(&own_old, &own_new), (&own_new, &own_old)] {
        here.added_since(there, |n, _| {
            let fp = keyed::name_fp(n);
            if there.find(n).is_none() && !old_set.contains(&fp) && !new_set.contains(&fp) {
                changed.names.insert(fp, lean_types::names::kept(n));
                changed.constant(fp, ConstPart::Exists);
                if !is_under_one(n) {
                    changed.nested.insert(fp);
                }
            }
        });
    }
    // Who reads one that both runs have and that's another now has to do it again, one from before the edited commands, too: a program can
    // give the kernel an environment of its own.
    own_new.added_since(&own_old, |n, now| {
        let fp = keyed::name_fp(n);
        let was = own_old.find(n);
        if let Some(part) = was.and_then(|was| parts.changed(was.as_obj(), now.as_obj())) {
            changed.names.insert(fp, lean_types::names::kept(n));
            changed.constant(fp, part);
            if new_set.contains(&fp) || own_before.contains(n) {
                beyond(
                    n,
                    part,
                    slean_lean::data::vocab::declaration::is_theorem(now),
                );
            }
        }
    });
    // Extension states, where the environment keeps them: the private kernel environment's for
    // `local` and `mainOnly`, the checked one's for `sync` and `async`.
    let states = |env: &LeanEnvironment| {
        let private = env.base().private().extensions().clone();
        [private, env.checked().get().extensions().clone()]
    };
    let (was, now) = (states(oenv), states(nenv));
    for ext in slean_lean::env::environment::env_extensions().iter() {
        let Some(idx) = ext.idx().to_small() else {
            continue;
        };
        let pairs = || was.iter().zip(&now).map(|(a, b)| (a.get(idx), b.get(idx)));
        let ext_fp = slean_lean::env::environment::ext_key(ext);
        let alike = |(a, b): (Option<&Obj>, Option<&Obj>)| match (a, b) {
            (Some(a), Some(b)) => same_state(ext_fp, [a, b]),
            (None, None) => true,
            _ => false,
        };
        if pairs().all(alike) {
            continue;
        }
        let ext_n = lean_types::compat::env_ext_name(ext);
        // (an extension of a program's own may have the name of one of Lean's, but not its key)
        let is = |lit| ext_fp == keyed::ext_fp(&lean_types::names::of(lit));
        parser |= is(PARSER);
        changed
            .names
            .insert(ext_fp, lean_types::names::kept(&ext_n));
        // (What each of the two runs wrote says nothing of what's there: a command can take back what it did, or have an entry put in by a
        // function of its own.)
        let of = |(a, b): (Option<&Obj>, Option<&Obj>)| declarations_changed(ext_fp, a?, b?);
        let declarations = pairs().map(of).collect::<Option<Vec<_>>>();
        let declarations = declarations.map(|all| all.concat());
        let keys = declarations
            .as_ref()
            .map(|all| all.iter().map(keyed::name_fp).collect());
        // (the first is the file's branch, on which the later commands go on)
        let own = pairs().next();
        if !own.is_none_or(alike) {
            let own_keys = own
                .and_then(of)
                .map(|n| n.iter().map(keyed::name_fp).collect());
            let own_keys = own_keys.or(is(MOD_USES).then(HashSet::new));
            changed.own_exts.insert(ext_fp, own_keys);
        } else if let Some(names) = declarations.as_ref().filter(|_| is_a_name_map(ext_fp)) {
            maps.push((ext_fp, idx, names.clone()));
        }
        if is(MOD_USES) {
            let all;
            [uses, all] = uses_of_one(pairs().collect());
            changed.extension(ext_fp, all);
        } else {
            changed.extension(ext_fp, keys);
        }
        if is(RANGES) {
            ranges = declarations.ok_or("what declRangeExt has of the imports changed")?;
        }
    }
    changed.branches = compared.branches;
    changed.const_set |= compared.reordered;
    changed.realized = super::left::kept_otherwise(before.env(), [oenv, nenv]);
    changed.answers = super::answers::answers_changed(before.env(), [oenv, nenv]);
    let (oq, nq) = (quot_contexts(old)?, quot_contexts(new)?);
    Ok(Effects {
        changed,
        quot_diff: oq.symmetric_difference(&nq).cloned().collect(),
        names_moved: fresh || scope || aux,
        counts_moved: compared.counts_moved,
        own_set: compared.own_set,
        ranges,
        maps,
        uses,
        beyond_proofs,
        definition,
        parser,
    })
}

impl Effects {
    /// Why nothing below can be given back, whatever it read, if so; `in_the_editor`: to the language server.
    pub fn in_the_way(&self, in_the_editor: bool) -> Option<String> {
        // (What a proof made on a branch of its own is in the kernel's environment, and nobody below has it on his: the editor's states get
        // it and lose it. A build writes all that's there into its file, in an order that isn't known here.)
        if self.parser {
            return Some(ANOTHER_PARSER.into());
        }
        if self.own_set || (self.changed.const_set && !in_the_editor) {
            return Some("the set of constants or their order changed".into());
        }
        if self.counts_moved {
            return Some("what Lean counts in the environment changed".into());
        }
        let beyond = self.beyond_proofs.as_ref();
        beyond.map(|(name, part)| format!("{name}'s {part:?} changed"))
    }

    /// What's otherwise in `now` than in `was`, which two runs left at one place, once `changed` is known to be, which the commands above left otherwise that ran. What was given back between
    /// them isn't as it was either, so the states themselves say which numbers the names have, where declarations stand, which modules' uses are noted, and which quotation contexts
    /// are taken.
    pub fn at(mut changed: Changed, [was, now]: [&CmdState; 2]) -> Result<Effects, String> {
        let names = [was, now].map(|s| super::left::handed(s).names.map(Clone::clone));
        let [fresh, scope, aux] = [0, 1, 2].map(|i| !same(&names[0][i], &names[1][i]));
        changed.numbers = super::fast::Numbers { fresh, aux };
        // (one of those that ran may have loaded it, and have left nothing else)
        changed.foreign = slean_base::natives::foreign_code();
        let envs = [was.env(), now.env()];
        let is_one = |[a, b]: &[Option<Obj>; 2]| match (a, b) {
            (Some(a), Some(b)) => a.ptr_eq(b),
            (a, b) => a.is_none() && b.is_none(),
        };
        let otherwise = |lit: NameLit, pair: &[Option<Obj>; 2]| match pair {
            [Some(a), Some(b)] if !is_one(pair) => {
                declarations_changed(keyed::ext_fp(&lean_types::names::of(lit)), a, b)
            }
            _ => Some(Vec::new()),
        };
        let its = states_of(RANGES, envs)
            .1
            .map(|pair| otherwise(RANGES, &pair));
        let its = its.into_iter().collect::<Option<Vec<_>>>();
        let ranges = its.ok_or("what declRangeExt has of the imports changed")?;
        let mut maps = Vec::new();
        for &(lit, ..) in BY_DECLARATION.iter().filter(|(lit, ..)| *lit != RANGES) {
            let ext = keyed::ext_fp(&lean_types::names::of(lit));
            let in_the_kernel_s = !changed.own_exts.contains_key(&ext) && is_a_name_map(ext);
            if changed.exts.contains_key(&ext) && in_the_kernel_s {
                let (idx, [_, checked]) = states_of(lit, envs);
                maps.extend(
                    idx.zip(otherwise(lit, &checked))
                        .map(|(i, all)| (ext, i, all)),
                );
            }
        }
        let name = lean_types::names::of(MOD_USES);
        let key = keyed::ext_fp(&name);
        changed.exts.remove(&key);
        changed.own_exts.remove(&key);
        let pairs = states_of(MOD_USES, envs).1;
        let mut uses = None;
        if !pairs.iter().all(is_one) {
            let alike = |pair: &[Option<Obj>; 2]| match pair {
                [Some(a), Some(b)] => same(a, b),
                [a, b] => a.is_none() && b.is_none(),
            };
            let both = pairs.iter().map(|[a, b]| (a.as_ref(), b.as_ref()));
            let all;
            [uses, all] = uses_of_one(both.collect());
            changed.names.insert(key, lean_types::names::kept(&name));
            changed.exts.insert(key, all);
            if !alike(&pairs[0]) {
                changed.own_exts.insert(key, Some(HashSet::new()));
            }
        }
        let (was, now) = (quot_contexts(was)?, quot_contexts(now)?);
        Ok(Effects {
            changed,
            quot_diff: was.symmetric_difference(&now).cloned().collect(),
            names_moved: fresh || scope || aux,
            counts_moved: false,
            own_set: false,
            ranges: ranges.concat(),
            maps,
            uses,
            beyond_proofs: None,
            definition: None,
            parser: false,
        })
    }
}

/// What the edited command changed against the previous run.
pub struct Effects {
    pub changed: Changed,
    /// The quotation contexts it traded (see `fast::quot_contexts_kept`).
    pub quot_diff: Vec<QuotContext>,
    /// Its name generators moved (fresh ids, macro scopes): a message showing a name (`?m.5`, `?u.3`, `x✝`) would show another
    /// (see [`shows_fresh_names`]). What the later commands' elaboration makes depends on fresh names only where the recording says it
    /// ([`Numbers`](super::fast::Numbers)), and on macro scopes nowhere: each command begins with the first of its own context.
    pub names_moved: bool,
    /// What Lean counts in the environment is another number now ([`left`](super::left)). A program that reads one
    /// of these has made a volatile read; but the later commands' states count on from them.
    pub counts_moved: bool,
    /// Whether the constants on its own branch are others now, or in another order: not those alone that a proof made on a branch of its own.
    pub own_set: bool,
    /// The declarations whose ranges it changed.
    pub ranges: Vec<Name>,
    /// Extensions that know something of each declaration and are otherwise in the kernel's environment alone, by their keys and indices, with the
    /// declarations.
    pub maps: Vec<(Fp, usize, Vec<Name>)>,
    /// The modules whose use only one of the two runs noted on its own branch, by their keys. `None` where that isn't known, or no use is otherwise.
    pub uses: Option<HashSet<Fp>>,
    /// The first constant of which more than its proof is another now, and the part. Lean keeps what it works out from
    /// a definition, the instances it finds and the definition's equations, for commands that never look at the
    /// definition: no recording says that they depend on it (spec 043 FR6). The constants that a proof's own task
    /// added aren't meant: whatever is kept of one is of a command that looked at it.
    pub beyond_proofs: Option<(String, ConstPart)>,
    /// The first of these that's no theorem.
    pub definition: Option<String>,
    /// Whether the parser is another now, by which every later command is parsed.
    pub parser: bool,
}

/// Whether a change to the extension `name` cannot change how a message prints: messages are
/// formatted when they are printed, after their command's recording, so a change to an extension
/// the pretty printer reads (an unexpander, a delaborator, `@[coe]`, `@[pp_nodot]`) would print a
/// later command's reused messages differently. Simp sets, instances, docstrings, the
/// definitional-equation tags (`@[defeq]`, `backward.defeq`: which theorems `dsimp` may use),
/// reducibility and the compiler's inlining attributes, which the pretty printer does not read
/// (its delaborators read matchers' infos, not these), and the bookkeeping of declaration ranges
/// and private constants are such extensions.
pub fn format_neutral(name: &names::Name) -> bool {
    const NEUTRAL: [NameLit; 7] = [
        RANGES,
        MOD_USES,
        CONST_KINDS,
        name!("Lean.defeqAttr"),
        name!("Lean.backwardDefeqAttr"),
        name!("reducibilityCore"),
        name!("Lean.closedTermCacheExt"),
    ];
    // Lean's compiler's extensions (its LCNF and IR declarations, signatures, caches and attributes), which messages never
    // print: code that runs records its own reads.
    const COMPILER: [NameLit; 3] = [
        name!("Lean.Compiler"),
        name!("Lean.IR"),
        name!("_private.Lean.Compiler"),
    ];
    let has = |part: Part<'_>, word: &str| matches!(part, Part::Str(s) if s.contains(word));
    let words = [
        "simp",
        "Simp",
        "instance",
        "Instance",
        "docString",
        "DocString",
        "moduleDoc",
    ];
    let below = |lit: NameLit| {
        let above = names::Name::from(lit);
        above != *name && above.is_prefix_of(name)
    };
    NEUTRAL.into_iter().any(|lit| lit.is(name.parts()))
        || COMPILER.into_iter().any(below)
        || words.iter().any(|w| name.parts().any(|part| has(part, w)))
}

/// Extensions Lean's own parsers read (tokens, syntax kinds, categories, parsers), for every command: a
/// change to them (new notation, a `syntax` command) reaches every later one.
const PARSER: NameLit = name!("Lean.Parser.parserExtension");

/// Whether report text shows names a name generator made: metavariables (`?m.5`, `?u.3`),
/// unique ids, hygienic names, auxiliary declarations (`foo._proof_1_2`, `match_1`).
pub fn shows_fresh_names(s: &str) -> bool {
    [
        "?m.", "?u.", "_uniq.", "_fvar.", "_hyg", "\u{271d}", "_proof_", "match_", "_aux_",
        "_simp_", "_example", "_lambda", "_closed",
    ]
    .iter()
    .any(|p| s.contains(p))
}

/// Whether report text shows `text`'s number of lines as a standalone number, however it was counted:
/// from its line breaks less one to `FileMap.positions.size` (the line breaks, the start and the
/// end): reading the file map
/// records nothing, so a later message counting the file's lines (Mathlib's longFile linter)
/// would show another count once an edit moved lines (spec 031 FR99). A coincidental number
/// only costs a decline.
pub fn shows_line_count(s: &str, text: &str) -> bool {
    let n = text.bytes().filter(|&b| b == b'\n').count() as u64;
    let near = [n.saturating_sub(1), n, n + 1, n + 2];
    s.split(|c: char| !c.is_ascii_digit())
        .filter(|t| !t.is_empty() && t.len() <= 19)
        .filter_map(|t| t.parse::<u64>().ok())
        .any(|v| near.contains(&v))
}

/// spec 043 FR24: whether a message's text says where something stands in the file, as Lean writes it: `5:2` (a recursive call
/// that no measure decreases at, an alternative of an overloaded name that failed), `⟨5, 2⟩` (an info tree's node), `line 5`
/// (what a docstring opens and doesn't close), `line := 5`. The number behind a dot isn't one, but the end of a name
/// (`_uniq.557:1000`, a lemma and its priority). Any other text with such numbers only costs a decline.
pub fn names_a_place(s: &str) -> bool {
    let digit = |c: char| c.is_ascii_digit();
    let mut rest = s;
    while let Some(at) = rest.find(digit) {
        let (before, after) = (&rest[..at], rest[at..].trim_start_matches(digit));
        let and_another = |by: &str| after.strip_prefix(by).is_some_and(|s| s.starts_with(digit));
        let said = before.trim_end_matches(|c: char| !c.is_alphanumeric());
        if (and_another(":") && !before.ends_with('.'))
            || (before.ends_with('⟨') && and_another(", "))
            || (said.len() < before.len() && said.ends_with("line"))
        {
            return true;
        }
        rest = after;
    }
    false
}

/// spec 043 FR24: whether an editor gets a place in the file with the message `m`, beside its text, that an edit above may
/// have moved, lines (`lines`) or only the bytes behind it: in a widget's properties
/// (a suggestion's range, whose text a click replaces), or as the one that a name leads to by itself, a `sorry`'s. It's
/// looked for in what the editor gets, so parts that are made then are made now, and those that it asks for later, a trace's
/// children, are looked through too.
fn has_a_place_beside(m: &MessageData, lines: bool) -> bool {
    use lean_types::lean::elab::info_tree::types::{DelabTermInfoApi as _, Info, InfoView};
    use lean_types::lean::widget::interactive_diagnostic::{
        EmbedFmt, EmbedFmtView, StrictOrLazyView,
    };
    use slean_lean::server::widget::interactive_diagnostic::msg_to_interactive_aux;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let leads_there = |i: &Info| match i.view() {
        InfoView::OfDelabTermInfo { i } => lines && i.location_q().get().is_some(),
        InfoView::OfUserWidgetInfo { .. } | InfoView::OfCustomInfo { .. } => true,
        _ => false,
    };
    // (a list, not a recursion: "3 more entries" is a node below the 50 before it)
    let mut todo = vec![m.clone()];
    while let Some(m) = todo.pop() {
        let Ok(shown) = msg_to_interactive_aux(m) else {
            return true;
        };
        for part in lean_types::Prod::<Format, LArray<EmbedFmt>>::from_obj(shown)
            .snd()
            .iter()
        {
            let is_one = match part.view() {
                EmbedFmtView::Widget { wi, .. } => {
                    slean_lean::reuse::kept::widget_may_move(wi.as_obj(), lines)
                }
                EmbedFmtView::Code { infos, .. } => {
                    infos.foldl(false, |any, _, i| any || leads_there(i))
                }
                EmbedFmtView::Trace { children, .. } => {
                    if let StrictOrLazyView::Lazy { a0 } = children.view() {
                        todo.extend(a0.iter().cloned());
                    }
                    false
                }
                _ => false,
            };
            if is_one {
                return true;
            }
        }
    }
    false
}

/// Whether report text shows names that carry source positions: a `sorry`'s unique tag
/// (`Mod.54.21.54.73.21.73._sorry._@.Mod._hyg.32`, `sorryAx` with `pp.explicit` or `pp.raw`,
/// `` sorry `«Mod:54:21» `` with `pp.sorrySource`) and other macro-scoped names, whose line numbers
/// move with an edit that adds or removes lines while the message positions are moved.
pub fn shows_positions(s: &str) -> bool {
    ["_sorry", "._@.", "sorryAx", "sorry `\u{ab}"]
        .iter()
        .any(|p| s.contains(p))
}

/// A quotation context of the file (Lean's `withInitQuotContext`): `mainModule.num idx |>.str
/// "_hygCtx"`, as (module, idx).
pub type QuotContext = (names::Name, u64);

/// The quotation context that the name `n` is, if it's one.
pub fn quot_context(n: &Name) -> Option<QuotContext> {
    use lean_types::init::prelude::NameView;
    let NameView::Str { pre, str } = n.view() else {
        return None;
    };
    let (module, i) = lean_types::names::numbered(pre)?;
    let context = (lean_types::names::kept(module), i);
    // (that it's just the name that is made of the two again)
    let is_so = str.as_bytes() == b"_hygCtx" && quot_context_name(&context.0, i) == *n;
    is_so.then_some(context)
}

/// The name of the quotation context `i` of `module`.
pub fn quot_context_name(module: &names::Name, i: u64) -> Name {
    let context = Name::num(lean_types::names::object(module), Nat::from_u64(i));
    Name::str(context, LString::new("_hygCtx"))
}

/// The quotation contexts a command state took (`usedQuotCtxts`); `Err` for a name of another
/// shape.
pub fn quot_contexts(s: &CmdState) -> Result<HashSet<QuotContext>, String> {
    use slean_rt::containers::TreeSetExt;
    s.used_quot_ctxts().foldl(Ok(HashSet::new()), |acc, n| {
        let mut acc = acc?;
        let ctx = quot_context(n);
        acc.insert(ctx.ok_or_else(|| format!("quotation context {}", n))?);
        Ok(acc)
    })
}

lean_obj::import! {
    /// `String.hash` (`lean_string_hash`).
    fn string_hash(s: &LString) -> u64 = "lean_string_hash";
}

/// The hint `elabCommandTopLevel` gives `withInitQuotContext` for a command: the hash of its
/// text without leading and trailing whitespace and comments, trimmed, as a `UInt32`.
pub fn text_hint(text: &str, cmd: &CommandParsedSnapshot) -> Option<u64> {
    let stx = cmd.stx();
    let start = byte_pos(slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false).get()?);
    let end =
        byte_pos(slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false).get()?);
    let s = slean_base::chars::trim_ascii(text.get(start..end)?);
    Some(string_hash(&LString::new(s)) & 0xffff_ffff)
}

/// Whether two states of the extension `ext` have the same content. Of a map by names that's what is under each: one that an edit was put into has them in another tree than one that a run made name
/// by name, and nobody can tell that.
fn same_state(ext: Fp, [a, b]: [&Obj; 2]) -> bool {
    same(a, b) || same_by_name(ext, [a, b])
}

/// Whether they're such maps, with the same under each name.
pub(super) fn same_by_name(ext: Fp, [a, b]: [&Obj; 2]) -> bool {
    is_a_name_map(ext) && declarations_changed(ext, a, b).is_some_and(|all| all.is_empty())
}

/// Whether all of the state of `ext`, one of [`BY_DECLARATION`], is a map or a set by the name.
fn is_a_name_map(ext: Fp) -> bool {
    let is = |lit| ext == keyed::ext_fp(&lean_types::names::of(lit));
    let whole = BY_DECLARATION
        .iter()
        .filter(|(_, path, hashed)| *path == [1] && !hashed);
    whole.into_iter().any(|(name, ..)| is(*name))
}

/// What a state of the extension `ext`, one of [`BY_DECLARATION`], has of the imports, and what it knows of each of the file's declarations.
/// `None` where it's another extension's, or has another form.
pub(super) fn known_by_declaration(ext: Fp, state: &Obj) -> Option<(Obj, HashMap<Name, Obj>)> {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    let is = |lit| ext == keyed::ext_fp(&lean_types::names::of(lit));
    let &(_, path, hashed) = BY_DECLARATION.iter().find(|(name, ..)| is(*name))?;
    let imported = state.ctor()?.fields().first()?.clone();
    let step = |at: Obj, &i: &usize| at.ctor()?.fields().get(i).cloned();
    let map = path.iter().try_fold(state.clone(), step)?;
    let put = |mut all: HashMap<Name, Obj>, name: &Name, value: &Obj| {
        all.insert(name.clone(), value.clone());
        all
    };
    let known = match hashed {
        true => PersistentHashMap::<Name, Obj>::cast_ref(&map).foldl(HashMap::new(), put),
        false => TreeMap::<Name, Obj>::cast_ref(&map).foldl(HashMap::new(), put),
    };
    Some((imported, known))
}

/// The declarations of which two states of the extension `ext` don't know the same. `None` where that isn't told by the declaration
/// ([`known_by_declaration`]), or the states don't have the same from the imports.
fn declarations_changed(ext: Fp, was: &Obj, now: &Obj) -> Option<Vec<Name>> {
    let (imported, mut known) = known_by_declaration(ext, was)?;
    let (imported_now, known_now) = known_by_declaration(ext, now)?;
    if !same(&imported, &imported_now) {
        return None;
    }
    let mut changed = Vec::new();
    for (name, now) in known_now {
        if !known.remove(&name).is_some_and(|was| same(&was, &now)) {
            changed.push(name);
        }
    }
    changed.extend(known.into_keys());
    Some(changed)
}

/// `reportMessages`' work (slean-elab's `language::basic::report_messages`) into a string: the
/// messages of the snapshots reported so far and the error count, the end once `maxErrors` is
/// passed.
pub struct Report<'a> {
    opts: &'a Options,
    json: bool,
    severity_overrides: &'a Obj,
    include_end_pos: bool,
    pub out: String,
    pub num_errors: Nat,
    /// `maxErrors` was passed: the process exits with code 1 after the message saying so.
    pub exited: bool,
    /// [`printed`]'s, and what it found.
    looked: Looked,
    names_a_place: bool,
}

/// What [`printed`] looks for places in, of messages whose commands stand elsewhere now, beside the text that it prints.
#[derive(Clone, Copy, Default)]
pub struct Looked {
    pub moved: Moved,
    /// The silent ones, which an editor gets too.
    pub silent: bool,
    /// What a message holds beside its text, which an editor asks for: a widget, what a name leads to.
    pub beside: bool,
}

/// What the messages of a tree say as they're printed now ([`printed`]).
pub struct Printed {
    pub text: String,
    /// What printing them read.
    pub read: Recording,
    /// One of them says where something stands in the file, which may have moved ([`names_a_place`], [`has_a_place_beside`]).
    pub names_a_place: bool,
}

/// The messages of the later commands of the tree `t` as printed now, and what printing them read
/// (spec 043 FR5): a message may look what it shows up when it is printed (`MessageData.lazy`, a
/// constant's signature, a term's notation), after its command's own recording ended.
pub fn printed(t: &SnapshotTree, opts: &Options, looked: Looked) -> Result<Printed, String> {
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let overrides =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj();
    let mut report = Report::new(opts, false, &overrides);
    report.looked = looked;
    let ((), read) = slean_record::recording(|| report.tree(t));
    if report.exited {
        return Err("a later message is past `maxErrors`".into());
    }
    Ok(Printed {
        text: report.out,
        read,
        names_a_place: report.names_a_place,
    })
}

impl<'a> Report<'a> {
    pub fn new(opts: &'a Options, json: bool, severity_overrides: &'a Obj) -> Report<'a> {
        let end_pos_opt =
            slean_lean::lean_globals::lean::language::basic::PRINT_MESSAGE_END_POS.get();
        let include_end_pos = slean_lean::data::data::options::get(opts, end_pos_opt);
        Report {
            opts,
            json,
            severity_overrides,
            include_end_pos,
            out: String::new(),
            num_errors: Nat::small(0),
            exited: false,
            looked: Looked::default(),
            names_a_place: false,
        }
    }

    fn max_errors(&self) -> Nat {
        slean_lean::data::data::options::get(
            self.opts,
            slean_lean::lean_globals::lean::language::basic::MAX_ERRORS.get(),
        )
    }

    fn messages(&mut self, log: &MessageLog) {
        for msg in slean_lean::data::data::persistent_array::to_array(log.unreported()).iter() {
            if self.exited {
                return;
            }
            let is_silent = msg.is_silent();
            let kind = slean_lean::data::vocab::message::kind(msg.data());
            let mut msg = match name_map_find_q::<Boxed<u8>>(self.severity_overrides, &kind).get() {
                Some(severity) => msg
                    .clone()
                    .with_severity(MessageSeverity::from_repr(severity.view())),
                None => msg.clone(),
            };
            if msg.severity() == MessageSeverity::Error {
                self.num_errors = self.num_errors.add(&Nat::small(1));
            }
            let max_errors = self.max_errors();
            let reached = !max_errors.is_zero() && self.num_errors > max_errors;
            if reached {
                let text = format!(
                    "maximum number of errors ({max_errors}; from option `maxErrors`) reached, exiting"
                );
                msg = msg
                    .with_data(slean_lean::data::vocab::message::of_format(Format::text(
                        LString::new(&text),
                    )))
                    .with_severity(MessageSeverity::Error);
            }
            // (an editor gets the silent ones too: they're looked through for places, and are no part of the report)
            if !is_silent || self.looked.silent {
                if self.json {
                    self.out.push_str(
                        slean_lean::data::data::json::compress(
                            slean_lean::data::vocab::message_inline::to_json::message_to_json(msg),
                        )
                        .as_str(),
                    );
                    self.out.push('\n');
                } else {
                    use slean_lean::data::vocab::message_format::{
                        message_serialize, serial_message_to_string,
                    };
                    let Looked { moved, beside, .. } = self.looked;
                    let Moved { lines, bytes } = moved;
                    self.names_a_place |= beside && bytes && has_a_place_beside(msg.data(), lines);
                    let msg = message_serialize(msg);
                    self.names_a_place |=
                        lines && names_a_place(msg.to_base_message().data().as_str());
                    if !is_silent {
                        let text = serial_message_to_string(msg, self.include_end_pos);
                        self.out.push_str(text.as_str());
                    }
                }
            }
            if reached {
                self.exited = true;
            }
        }
    }

    /// `runAndReport`'s walk of a tree: the node's messages, then its children's in order.
    pub fn tree(&mut self, t: &SnapshotTree) {
        self.messages(t.element().diagnostics().msg_log());
        for c in t.children().iter() {
            if self.exited {
                return;
            }
            self.tree(c.task().get());
        }
    }
}

/// A command's snapshot tree, through its instance.
pub fn command_tree(cmd: &CommandParsedSnapshot) -> SnapshotTree {
    slean_lean::elab::language::basic::to_snapshot_tree(
        Value::from_obj(
            slean_lean::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot(
            ),
        ),
        cmd.clone().into_obj(),
    )
}

/// The first token of `stx`: the text that it was parsed from, and where it stands in that; `None` when it has none.
pub fn first_token(stx: &Syntax) -> Option<(LString, Range<usize>)> {
    let place = |i: &SourceInfo| match i.view() {
        SourceInfoView::Original {
            leading,
            pos,
            end_pos,
            ..
        } => Some((leading.str().clone(), byte_pos(pos)..byte_pos(end_pos))),
        _ => None,
    };
    match stx.view() {
        SyntaxView::Node { info, args, .. } => {
            place(info).or_else(|| args.iter().find_map(first_token))
        }
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => place(info),
        _ => None,
    }
}

/// Whether two texts have the same letters at `at`.
pub fn same_letters(a: &str, b: &str, at: Range<usize>) -> bool {
    let letters = a.as_bytes().get(at.clone());
    letters.is_some() && letters == b.as_bytes().get(at)
}

/// Whether what the parser said of the command `cmd`, the bytes `at` of `text`, is what it says of this text. Lean gives a
/// command back whose syntax is the same, with what was said of the letters before it that are no command's ("unexpected
/// token ')'") and of those behind it that end it ("unexpected token 'theorem'; expected term"), and these may be others
/// now. How far behind is the parser's to say (a string that nothing closes), so a command that it complained of has to
/// come from the same text up to the end.
pub fn parsed_from(cmd: &CommandParsedSnapshot, text: &str, at: (usize, usize)) -> bool {
    let to = if parse_logged(cmd) { text.len() } else { at.1 };
    first_token(cmd.stx()).is_some_and(|(was, _)| {
        let same_end = to == at.1 || was.as_str().len() == to;
        same_end && same_letters(was.as_str(), text, at.0..to)
    })
}

/// Whether a command logged messages while it was parsed (a parse error, an unterminated comment
/// running to the end of the input).
pub fn parse_logged(cmd: &CommandParsedSnapshot) -> bool {
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    use lean_types::lean::message::MessageLogApi;
    let log = cmd.to_snapshot().diagnostics().msg_log();
    log.reported().view().size != &Nat::small(0) || log.unreported().view().size != &Nat::small(0)
}
