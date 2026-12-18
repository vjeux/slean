//! spec 043: early cut-off of a batch run with `--incr-load` (FR1–FR4). A run that saves a
//! snapshot (`--incr-save`) records every command's reads (spec 031 FR88, the tasks it spawns
//! included) and stores them beside the snapshot, with the text it processed ([`save`]). A run
//! that loads the snapshot ([`arm`]) reuses the commands before the edit (Lean's own reuse) and
//! elaborates the edited commands again; when the first command after them is reached, it
//! decides ([`try_splice`]) whether the later commands read anything the edited commands changed
//! (the language server's decisions, spec 031 FR99, in [`crate::reuse::fast`] and
//! [`crate::reuse::lean`]). When none did, the later commands are not elaborated: their snapshots
//! are the loaded ones, the last one's state the loaded final state patched by what the edited
//! commands changed (FR3).
//!
//! What the first version patches: the bodies of the constants the edited commands added (a
//! proof edited), and their entries in `declRangeExt`. An edit that moves later lines, changes
//! the set of constants, a name generator, an extension other than `declRangeExt` or anything
//! else declines: the later commands are elaborated as Lean elaborates them. `SLEAN_LOG=incr`
//! says what was decided and why.

use crate::reuse::{fast, lean as rl};
use lean_obj::{Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::EnvExtension;
use lean_types::lean::language::basic::SnapshotTask;
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
};
use lean_types::prelude::*;
use slean_record::{CollectedCommand, ConstPart, Recording};
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// The recordings file's first bytes: `<snapshot>.rec` holds the text the snapshot's run
/// processed, then each command's recording by the byte where the command starts.
const MAGIC: &[u8; 8] = b"SLINCR01";

fn log(what: &str) {
    slean_base::logln!("incr", "slean incr: {what}");
}

/// Starts recording every command's reads (spec 031 FR88), its tasks' included, before the
/// processor elaborates the first command: a run that saves a snapshot or loads one.
pub fn begin_recording() {
    static ON: AtomicBool = AtomicBool::new(false);
    if ON.swap(true, Ordering::Relaxed) {
        return;
    }
    let (capture, enter, exit, release) = slean_record::task_context_hooks();
    slean_rt::task_context::set_task_context_hooks(slean_rt::task_context::TaskContextHooks {
        capture,
        enter,
        exit,
        release,
    });
    slean_record::collect_commands(true);
}

/// The commands collected and not claimed yet.
static STASH: Mutex<Vec<CollectedCommand>> = Mutex::new(Vec::new());

/// The recording collected for a command starting at `pos` whose syntax has the fingerprint
/// `syntax`: the latest settled one.
fn collected_for(pos: u64, syntax: slean_record::Fp) -> Option<Recording> {
    let mut stash = STASH.lock().unwrap_or_else(|e| e.into_inner());
    stash.extend(slean_record::take_collected());
    stash
        .iter()
        .rev()
        .find(|c| c.pos == pos && c.syntax == syntax && c.settled())
        .map(CollectedCommand::recording)
}

/// The recording of every command of the run, for its snapshot: collected in this run, or for a
/// command this run took from the loaded snapshot (reused before the edit, or spliced after it),
/// the loaded one.
fn recordings(text: &str, snap: &HeaderParsedSnapshot) -> Option<Vec<(u64, Recording)>> {
    let cmds = rl::commands(snap)?;
    let spans = cmds.spans(text.len());
    let armed = ARMED.lock().unwrap_or_else(|e| e.into_inner());
    let mut out = Vec::new();
    for (c, &(start, end)) in cmds.cmds.iter().zip(&spans) {
        let pos = start as u64;
        let fp = slean_record::syntax_fp_of(c.stx().as_obj());
        let r = collected_for(pos, fp).or_else(|| {
            let a = armed.as_ref()?;
            // Before the edit: the same text at the same place.
            if end <= a.edit.start {
                return a.recs.get(&pos).cloned();
            }
            // Spliced after it: the loaded command, moved by the edit's bytes.
            if a.spliced && start >= a.cut {
                let old = start + a.old_len - a.new_len;
                return a.recs.get(&(old as u64)).cloned();
            }
            None
        });
        if let Some(r) = r {
            out.push((pos, r));
        }
    }
    Some(out)
}

/// Whether this run may save its snapshot (`--incr-save`): not after splicing later commands.
/// Only the final state is patched (FR3): each spliced command's own state is the loaded run's,
/// with the edited commands' old constants and the old positions, and a later run that reused
/// the commands up to one of them and elaborated from there would end with those. The snapshot
/// already on disk, consistent with its own text, stays for the next run, which computes its edit
/// against that text.
pub fn save_allowed() -> bool {
    let armed = ARMED.lock().unwrap_or_else(|e| e.into_inner());
    match armed.as_ref() {
        Some(a) if a.spliced => {
            log("not saving: the spliced commands' own states are the loaded run's");
            false
        }
        _ => true,
    }
}

/// spec 043 FR4: writes `<incr_file>.rec`, the text the run processed and its commands'
/// recordings, beside the snapshot `--incr-save` wrote.
pub fn save(incr_file: &str, text: &str, snap: &HeaderParsedSnapshot) {
    let Some(recs) = recordings(text, snap) else {
        log("save: no commands, no recordings");
        return;
    };
    let mut out = Vec::with_capacity(text.len() + 64 * recs.len());
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&(text.len() as u64).to_le_bytes());
    out.extend_from_slice(text.as_bytes());
    out.extend_from_slice(&(recs.len() as u64).to_le_bytes());
    for (pos, r) in &recs {
        out.extend_from_slice(&pos.to_le_bytes());
        r.encode(&mut out);
    }
    let path = format!("{incr_file}.rec");
    match std::fs::write(&path, &out) {
        Ok(()) => log(&format!("saved {} recordings to {path}", recs.len())),
        Err(e) => log(&format!("could not write {path}: {e}")),
    }
}

/// The text and the recordings `<incr_file>.rec` holds.
fn load(incr_file: &str) -> Option<(String, HashMap<u64, Recording>)> {
    let bytes = std::fs::read(format!("{incr_file}.rec")).ok()?;
    let mut input = bytes.strip_prefix(MAGIC.as_slice())?;
    let mut u64_ = |input: &mut &[u8]| -> Option<u64> {
        let (b, rest) = input.split_first_chunk::<8>()?;
        *input = rest;
        Some(u64::from_le_bytes(*b))
    };
    let n = usize::try_from(u64_(&mut input)?).ok()?;
    let (text, rest) = input.split_at_checked(n)?;
    let text = std::str::from_utf8(text).ok()?.to_string();
    input = rest;
    let mut recs = HashMap::new();
    for _ in 0..u64_(&mut input)? {
        let pos = u64_(&mut input)?;
        recs.insert(pos, Recording::decode(&mut input)?);
    }
    Some((text, recs))
}

/// A run's cut-off, armed by [`arm`] and taken by [`try_splice`].
struct Armed {
    old_text: String,
    new_text: String,
    old_snap: Shared<HeaderParsedSnapshot>,
    recs: HashMap<u64, Recording>,
    edit: fast::Edit,
    /// The edited commands, `first..after` among the old text's commands.
    first: usize,
    after: usize,
    /// Where the first later command starts in the new text.
    cut: usize,
    old_len: usize,
    new_len: usize,
    /// Whether [`try_splice`] already decided.
    decided: bool,
    /// Whether it spliced the later commands.
    spliced: bool,
    /// Whether the run writes a `.ilean` (`-i`).
    ilean: bool,
}

static ARMED: Mutex<Option<Armed>> = Mutex::new(None);

/// spec 043 FR1: arms the cut-off of a run loading the snapshot `incr_file` (`old_snap`, mapped
/// in) to process `new_text`, when its recordings are there and the edit has later commands.
pub fn arm(incr_file: &str, old_snap: &HeaderParsedSnapshot, new_text: &str, ilean: bool) {
    let Some((old_text, recs)) = load(incr_file) else {
        log("no recordings beside the snapshot: no cut-off");
        return;
    };
    let Some(e) = fast::edit(&old_text, new_text) else {
        log("the text is the snapshot's");
        return;
    };
    let Some(oc) = rl::commands(old_snap) else {
        log("the snapshot has no commands");
        return;
    };
    let spans = oc.spans(old_text.len());
    let Some((first, after)) = fast::edited_commands(&spans, &e) else {
        log("no command after the edit");
        return;
    };
    let Some(cut) = (spans[after].0 + new_text.len()).checked_sub(old_text.len()) else {
        log("no cut");
        return;
    };
    log(&format!(
        "armed: commands {first}..{after} of {} edited, the later ones from byte {cut}",
        oc.cmds.len()
    ));
    *ARMED.lock().unwrap_or_else(|e| e.into_inner()) = Some(Armed {
        old_len: old_text.len(),
        new_len: new_text.len(),
        new_text: new_text.to_string(),
        old_text,
        old_snap: Shared::new(old_snap.clone()),
        recs,
        edit: e,
        first,
        after,
        cut,
        decided: false,
        spliced: false,
        ilean,
    });
}

/// spec 043 FR1: at the start of the command at byte `pos` of the new text, after the edited
/// commands left `cmd_state`, the later commands' snapshots taken from the loaded snapshot (the
/// last one's state patched, FR3) when none of them read what the edited commands changed;
/// `None` to elaborate on.
pub fn try_splice(pos: usize, cmd_state: &CmdState) -> Option<CommandParsedSnapshot> {
    let mut armed = ARMED.lock().unwrap_or_else(|e| e.into_inner());
    let a = armed.as_mut()?;
    if a.decided || pos != a.cut {
        return None;
    }
    a.decided = true;
    match splice(a, cmd_state) {
        Ok(s) => {
            a.spliced = true;
            Some(s)
        }
        Err(why) => {
            log(&format!("declined: {why}"));
            None
        }
    }
}

fn merged<'a>(recs: impl Iterator<Item = &'a Recording>) -> Recording {
    let mut m = Recording::default();
    for r in recs {
        m.reads.extend(r.reads.iter().cloned());
        m.writes.extend(r.writes.iter().cloned());
        m.added.extend(r.added.iter().cloned());
        m.entries.extend(r.entries.iter().cloned());
        m.opaque.extend(r.opaque.iter().cloned());
        m.key_writes.extend(r.key_writes.iter().cloned());
        m.whole.extend(r.whole.iter().cloned());
    }
    m
}

/// The decision and the splice ([`try_splice`]).
fn splice(a: &Armed, new_state: &CmdState) -> Result<CommandParsedSnapshot, String> {
    let started = std::time::Instant::now();
    let old_snap = a.old_snap.get();
    let oc = rl::commands(old_snap).ok_or("the snapshot has no commands")?;
    let spans = oc.spans(a.old_len);
    let (i, j) = (a.first, a.after);
    let last = oc.cmds.len() - 1;
    if j > last {
        return Err("no command after the edit".into());
    }
    // The first version patches no position: the later commands must keep their lines.
    if fast::line_shift(&a.old_text, &a.new_text, &a.edit) != 0 {
        return Err("the edit moves the later lines".into());
    }
    let recorded = |range: &[(usize, usize)], what: &str| -> Result<Vec<&Recording>, String> {
        range
            .iter()
            .map(|s| {
                a.recs
                    .get(&(s.0 as u64))
                    .ok_or_else(|| format!("{what} was not recorded"))
            })
            .collect()
    };
    // The `.ilean`'s references come from the later commands' info trees, whose syntax holds the
    // loaded text's positions, read with the new text's file map.
    if a.ilean && a.old_len != a.new_len {
        return Err("the edit moved the later commands' bytes and a .ilean is written".into());
    }
    // `recordLints` gives a later command's linter message the position of the command's syntax,
    // read with the new text's file map: the loaded syntax's positions, moved by the edit's bytes,
    // would give it another.
    if a.old_len != a.new_len && has_linter_message(&rl::command_tree(&oc.cmds[j])) {
        return Err("a later command has a linter message and the edit moved its bytes".into());
    }
    let later = recorded(&spans[j..=last], "a later command")?;
    let replaced = recorded(&spans[i..j], "an edited command")?;
    // The new edited commands' recordings, settled once their kernel checks are done.
    let _ = new_state.env().checked().get();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let new_rec = loop {
        let mut stash = STASH.lock().unwrap_or_else(|e| e.into_inner());
        stash.extend(slean_record::take_collected());
        let mine: Vec<&CollectedCommand> = stash
            .iter()
            .filter(|c| (c.pos as usize) >= spans[i].0 && (c.pos as usize) < a.cut)
            .collect();
        if !mine.is_empty() && mine.iter().all(|c| c.settled()) {
            let recs: Vec<Recording> = mine.iter().map(|c| c.recording()).collect();
            break merged(recs.iter());
        }
        drop(stash);
        if std::time::Instant::now() > deadline {
            return Err("an edited command's recording did not settle".into());
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    };
    let old_rec = merged(replaced.iter().copied());
    let effects = rl::changes(
        &oc.state_before(i),
        &oc.state_before(j),
        new_state,
        Some(&old_rec),
        Some(&new_rec),
    )?;
    let changed = &effects.changed;
    if effects.names_moved {
        return Err("a name generator moved (later auxiliary names would differ)".into());
    }
    if effects.dedup_changed {
        return Err("extraModUses changed".into());
    }
    let old_final = oc.state_after(last);
    // The quotation contexts the edited commands took instead of the snapshot's: kept apart from
    // every later command's (spec 031 FR99's check), they are patched into the final state.
    if !effects.quot_diff.is_empty() {
        let taken = rl::quot_contexts(&old_final)?;
        let hints: Vec<u64> = oc.cmds[j..last]
            .iter()
            .filter_map(|c| rl::text_hint(&a.old_text, c))
            .collect();
        if !fast::quot_contexts_kept(&effects.quot_diff, &taken, &hints) {
            return Err("a later command's quotation context may move".into());
        }
    }
    if changed.const_set {
        return Err("the set of constants changed".into());
    }
    if let Some((fp, part)) = changed.consts.iter().find(|(_, p)| **p != ConstPart::Body) {
        let name = changed.names.get(fp).cloned().unwrap_or_default();
        return Err(format!("{name}'s {part:?} changed"));
    }
    for rec in &later {
        if rec.is_volatile() {
            return Err("a later command made a volatile read".into());
        }
        if let Some(r) = fast::conflict(&rec.reads, changed) {
            return Err(format!(
                "a later command read {}",
                fast::read_name(&r, changed)
            ));
        }
    }
    // The extensions the patch can apply: `declRangeExt`, by the edited constants' keys.
    let decl_range = decl_range_ext();
    let decl_range_fp = decl_range
        .as_ref()
        .map(|e| slean_record::keyed::ext_fp(&lean_types::compat::env_ext_name(e)));
    for ext in changed.exts.keys() {
        if Some(*ext) != decl_range_fp {
            let name = changed.names.get(ext).cloned().unwrap_or_default();
            return Err(format!("the extension {name} changed"));
        }
    }
    // The constants the edited commands added (the same names in both runs).
    let base_gen = oc.state_before(i).env().const_gen().clone();
    let names = rl::added_after(new_state.env(), &base_gen);
    let mut env = crate::env::environment::replace_local_constants(
        old_final.env().clone(),
        new_state.env(),
        &names,
    )?;
    // The edited constants' declaration ranges, as the new run has them (the recordings' key
    // writes do not always tell a moved range: every added name is put in place).
    {
        let ext = decl_range.ok_or("no declRangeExt")?;
        let idx = ext
            .idx()
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .ok_or("declRangeExt's index")?;
        env = crate::env::environment::replace_map_keys(env, new_state.env(), idx, &names)?;
    }
    let quot_ctxts = patched_quot_ctxts(&oc.state_before(j), new_state, &old_final);
    let final_state = old_final.with_env(env).with_used_quot_ctxts(quot_ctxts);
    // The later commands' snapshots, the last one's state patched, each linked to the next.
    let mut next: Option<CommandParsedSnapshot> = None;
    for idx in (j..=last).rev() {
        let mut c = oc.cmds[idx].clone();
        if idx == last {
            c = with_cmd_state(c, final_state.clone());
        }
        if let Some(n) = next.take() {
            c = with_next(c, n);
        }
        next = Some(c);
    }
    log(&format!(
        "spliced {} later commands in {:.1} ms ({} constants patched)",
        last + 1 - j,
        started.elapsed().as_secs_f64() * 1000.0,
        names.len()
    ));
    next.ok_or_else(|| "no later command".into())
}

/// The quotation contexts of the final state `old_final`, with those the edited commands took in
/// the snapshot's run (in `old_after`, not in `new_after`) replaced by those they took now.
fn patched_quot_ctxts(
    old_after: &CmdState,
    new_after: &CmdState,
    old_final: &CmdState,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    use slean_rt::containers::TreeSetExt;
    use slean_rt::containers::name::quick_cmp;
    let (o, n) = (old_after.used_quot_ctxts(), new_after.used_quot_ctxts());
    let mut set = old_final.used_quot_ctxts().clone();
    set = o.foldl(set, |s, k| {
        if n.contains(quick_cmp, k) {
            s
        } else {
            s.erase(quick_cmp, k)
        }
    });
    n.foldl(set, |s, k| {
        if o.contains(quick_cmp, k) {
            s
        } else {
            s.insert(quick_cmp, k.clone())
        }
    })
}

/// Whether a node of the tree `t` (its children included) holds a linter message.
fn has_linter_message(t: &lean_types::lean::language::basic::SnapshotTree) -> bool {
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let log = t.element().diagnostics().msg_log().clone();
    let msgs = crate::data::vocab::message::reported_plus_unreported(log);
    let linted = msgs.foldl(false, |acc, m| {
        acc || crate::elab::linter::init::tag_entries::is_linter_message(m.data().clone())
    });
    linted
        || t.children()
            .iter()
            .any(|c| has_linter_message(&c.task().get()))
}

/// `declRangeExt`, as an environment extension.
fn decl_range_ext() -> Option<EnvExtension<Obj>> {
    use lean_types::lean::env_extension::{
        MapDeclarationExtension, MapDeclarationExtensionApi as _,
    };
    let ext = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT
        .get()
        .clone();
    let pext = MapDeclarationExtension::<Obj>::cast_ref(ext.as_obj())
        .to_persistent_env_extension()
        .clone();
    Some(::lean_obj::retype(pext.to_env_extension().clone()))
}

/// `cmd` with its result's command state `s`.
fn with_cmd_state(cmd: CommandParsedSnapshot, s: CmdState) -> CommandParsedSnapshot {
    let elab = cmd.elab_snap().clone();
    let rs = elab.result_snap().clone();
    let r: CommandResultSnapshot = rs.task().get().clone();
    let r = r.with_cmd_state(s);
    let rs = rs.with_task(lean_types::Task::pure(r));
    cmd.with_elab_snap(elab.with_result_snap(rs))
}

/// `cmd` followed by `next`.
fn with_next(cmd: CommandParsedSnapshot, next: CommandParsedSnapshot) -> CommandParsedSnapshot {
    let t: Option<SnapshotTask<CommandParsedSnapshot>> = cmd.next_cmd_snap_q().get().cloned();
    let Some(t) = t else {
        return cmd;
    };
    let t = t.with_task(lean_types::Task::pure(next));
    cmd.with_next_cmd_snap_q(LOption::some(t))
}
