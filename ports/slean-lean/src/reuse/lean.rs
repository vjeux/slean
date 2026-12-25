//! The Lean side of the fast path for an edit inside one command (spec 031 FR99; the decisions
//! that need no Lean objects are [`crate::reuse::fast`]): the commands of a
//! processed file and their byte ranges, what the edited command changed against the previous
//! run (its command state compared field by field, its environment by extension states and by the
//! constants it added), and the report of a run whose later commands come from the previous run.

use crate::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use crate::reuse::fast::{Changed, Moved};
use lean_obj::graph::Walk;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{
    Name, SourceInfo, SourceInfoView, SubstringRawApi as _, Syntax, SyntaxView,
};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::{EnvExtension, LeanEnvironment};
use lean_types::lean::language::basic::SnapshotTree;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::message::{MessageData, MessageLog, MessageSeverity};
use lean_types::prelude::*;
use slean_base::names::{self, NameLit, Part};
use slean_record::{ConstPart, Fp, Recording, keyed};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::const_map::ConstMapExt as _;
use std::collections::{HashMap, HashSet};
use std::ops::Range;

/// The node budget of a structural comparison: past it, the states count as different.
const BUDGET: usize = 200_000;

/// A processed file's commands: where the first starts (the header's end) and every command in
/// order, the last being the end of the input.
pub struct Commands {
    pub header_end: usize,
    pub header_state: CmdState,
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
        cmds,
    })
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

    /// The command state before command `i`.
    pub fn state_before(&self, i: usize) -> CmdState {
        if i == 0 {
            self.header_state.clone()
        } else {
            self.state_after(i - 1)
        }
    }
}

fn fingerprint(o: &Obj) -> Option<u128> {
    Walk::new(BUDGET).closures().thunks().fingerprint(o)
}

/// Whether two objects have the same content (within the budget), whatever in either is one object at several places: that
/// can change from run to run, as an answer of the engine's is made of objects that an earlier answer left.
pub(crate) fn same(a: &Obj, b: &Obj) -> bool {
    Walk::new(BUDGET).closures().thunks().same(a, b)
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
    use lean_types::init::prelude::TSyntaxApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    if a.as_obj().ptr_eq(b.as_obj()) {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    let syn = |x: &lean_types::init::prelude::TSyntax, y: &lean_types::init::prelude::TSyntax| {
        slean_init::core_data::init::meta::defs::syntax_struct_eq(x.raw(), y.raw())
    };
    a.iter().zip(b.iter()).all(|(x, y)| {
        same(x.header().as_obj(), y.header().as_obj())
            && same(x.opts().as_obj(), y.opts().as_obj())
            && same(x.curr_namespace().as_obj(), y.curr_namespace().as_obj())
            && same(x.open_decls().as_obj(), y.open_decls().as_obj())
            && same(x.level_names().as_obj(), y.level_names().as_obj())
            && same(x.var_u_ids().as_obj(), y.var_u_ids().as_obj())
            && same(x.included_vars().as_obj(), y.included_vars().as_obj())
            && same(x.omitted_vars().as_obj(), y.omitted_vars().as_obj())
            && x.is_noncomputable() == y.is_noncomputable()
            && x.is_public() == y.is_public()
            && x.is_meta() == y.is_meta()
            && x.var_decls().len() == y.var_decls().len()
            && x.var_decls()
                .iter()
                .zip(y.var_decls().iter())
                .all(|(p, q)| syn(p, q))
            && x.attrs().len() == y.attrs().len()
            && x.attrs()
                .iter()
                .zip(y.attrs().iter())
                .all(|(p, q)| syn(p, q))
    })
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
    use lean_types::init::prelude::TSyntaxApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    if a.as_obj().ptr_eq(b.as_obj()) {
        return false;
    }
    let range = |t: &lean_types::init::prelude::TSyntax| {
        let pos = |tail: bool| {
            let p = if tail {
                slean_init::core_data::init::prelude::syntax_get_tail_pos_q(t.raw(), false)
            } else {
                slean_init::core_data::init::prelude::syntax_get_pos_q(t.raw(), false)
            };
            p.get().and_then(|p| p.byte_idx().to_u64())
        };
        (pos(false), pos(true))
    };
    a.iter().zip(b.iter()).any(|(x, y)| {
        x.var_decls()
            .iter()
            .zip(y.var_decls().iter())
            .any(|(p, q)| range(p) != range(q))
            || x.attrs()
                .iter()
                .zip(y.attrs().iter())
                .any(|(p, q)| range(p) != range(q))
    })
}

/// The constants a command added: the environment's private async constants (every constant it
/// adds, synchronously or not, newest first) past those of the state before it.
pub(crate) fn added_after(env: &LeanEnvironment, before: &LeanEnvironment) -> Vec<Name> {
    use lean_types::lean::environment::{
        AsyncConstApi as _, AsyncConstantInfoApi as _, AsyncConstsApi as _, VisibilityMapApi as _,
    };
    let after = env.async_consts_map().private();
    let base = before.async_consts_map().private();
    let n = after.size().sub(base.size()).to_u64().unwrap_or(0) as usize;
    after
        .rev_list()
        .iter()
        .take(n)
        .map(|c| c.const_info().name().clone())
        .collect()
}

/// The first part of a constant that differs between two runs, if any.
fn changed_part(old: &Obj, new: &Obj) -> Option<ConstPart> {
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
        (Some(a), Some(b)) if fingerprint(&a).is_some() && fingerprint(&a) == fingerprint(&b) => {}
        _ => return Some(ConstPart::Interface),
    }
    (!same(old, new)).then_some(ConstPart::Body)
}

/// What the edited command changed against the previous run: the constants it added (by part),
/// the extension states it left, with the keys of extensions it wrote key by key only (from the
/// two runs' recordings of it), and whether the later commands stand elsewhere (`moved`). `Err`
/// names a difference outside the environment (scopes, options, name generators, linter states),
/// which no recording covers.
pub fn changes(
    before: &CmdState,
    old: &CmdState,
    new: &CmdState,
    old_rec: Option<&Recording>,
    new_rec: Option<&Recording>,
    moved: Moved,
) -> Result<Effects, String> {
    if !same_scopes(old.scopes(), new.scopes()) {
        return Err("scopes changed".into());
    }
    if !same(old.max_rec_depth().as_obj(), new.max_rec_depth().as_obj()) {
        return Err("recursion depth changed".into());
    }
    let flags = |s: &CmdState| (s.info_state().enabled(), s.env().is_exporting());
    if flags(old) != flags(new) {
        return Err("whether info trees are kept, or what is exported, changed".into());
    }
    let module = |s: &CmdState| crate::env::environment::main_module(s.env());
    if module(old) != module(new) {
        return Err("the module's name changed".into());
    }
    // The generators of fresh ids, macro scopes and auxiliary declaration names (an async
    // declaration takes a child generator, so a new or removed theorem moves the later ones'
    // `_proof_` indices).
    let names_moved = !same(old.ngen().as_obj(), new.ngen().as_obj())
        || !same(old.aux_decl_n_gen().as_obj(), new.aux_decl_n_gen().as_obj())
        || !same(
            old.next_macro_scope().as_obj(),
            new.next_macro_scope().as_obj(),
        );
    let linters = |s: &CmdState| -> Option<Obj> {
        s.prev_linter_states()
            .get()
            .map(|t| t.get().clone().into_obj())
    };
    match (linters(old), linters(new)) {
        (None, None) => {}
        (Some(a), Some(b)) if same(&a, &b) => {}
        _ => return Err("linter states changed".into()),
    }
    let mut changed = Changed {
        foreign: slean_base::natives::foreign_code(),
        moved,
        given_back: false,
        ..Changed::default()
    };
    let mut dedup_changed = false;
    let (mut beyond_proofs, mut definition) = (None, None);
    let (oenv, nenv) = (old.env(), new.env());
    // Constants.
    let old_names = added_after(oenv, before.env());
    let new_names = added_after(nenv, before.env());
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
    for n in &new_names {
        let fp = keyed::name_fp(n);
        if !old_set.contains(&fp) {
            continue;
        }
        let find = |env: &LeanEnvironment| crate::env::environment::find(env, n, true);
        // Where a theorem's proof was never elaborated, as it doesn't parse, Lean has one constant for all of them, which says
        // nothing (`mkFallbackConstInfo`). What the theorem states is beside it, and that's what the commands below go by.
        let restated = || {
            let states = |env| crate::env::environment::find_const_val_info(env, n, true);
            match (states(oenv), states(nenv)) {
                (Some(a), Some(b)) => !same(a.as_obj(), b.as_obj()),
                _ => true,
            }
        };
        match (find(oenv), find(nenv)) {
            (Some(a), Some(b)) => {
                let part = changed_part(a.as_obj(), b.as_obj());
                if let Some(part) = part.or_else(|| restated().then_some(ConstPart::Interface)) {
                    changed.constant(fp, part);
                    let is_theorem = crate::data::vocab::declaration::is_theorem(&b);
                    if part != ConstPart::Body || !is_theorem {
                        beyond_proofs.get_or_insert_with(|| (n.to_string(), part));
                    }
                    if !is_theorem {
                        definition.get_or_insert_with(|| n.to_string());
                    }
                }
            }
            (None, None) => {}
            _ => changed.constant(fp, ConstPart::Exists),
        }
    }
    // The constants that a proof's own task added, its matchers and lemmas, are in the checked environment alone: who
    // reads one that both runs have and that's another now has to do it again.
    let own = |env: &LeanEnvironment| {
        let checked = env.checked().get();
        checked.constants_unrecorded().local().clone()
    };
    let (own_before, own_old, own_new) = (own(before.env()), own(oenv), own(nenv));
    // (one that's there no more, or only now)
    for (here, there) in [(&own_old, &own_new), (&own_new, &own_old)] {
        here.foldl((), |(), n, _| {
            let fp = keyed::name_fp(n);
            if there.find(n).is_none() && !old_set.contains(&fp) && !new_set.contains(&fp) {
                changed.names.insert(fp, lean_types::names::kept(n));
                changed.constant(fp, ConstPart::Exists);
            }
        });
    }
    own_new.foldl((), |(), n, now| {
        if own_before.contains(n) {
            return;
        }
        let fp = keyed::name_fp(n);
        let was = own_old.find(n).filter(|_| !new_set.contains(&fp));
        if let Some(part) = was.and_then(|was| changed_part(was.as_obj(), now.as_obj())) {
            changed.names.insert(fp, lean_types::names::kept(n));
            changed.constant(fp, part);
        }
    });
    // Extension states, where the environment keeps them: the private kernel environment's for
    // `local` and `mainOnly`, the checked one's for `sync` and `async`.
    let exts = LArray::<EnvExtension<Obj>>::from_obj(
        lean_obj::monad::LeanRef::<Obj>::new(
            crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .map(|r| r.get())
        .unwrap_or_else(|| LArray::<Obj>::new().into_obj()),
    );
    let (oprivate, nprivate) = (
        oenv.base().private().extensions(),
        nenv.base().private().extensions(),
    );
    let (ochecked, nchecked) = (
        oenv.checked().get().extensions().clone(),
        nenv.checked().get().extensions().clone(),
    );
    for ext in exts.iter() {
        let Some(idx) = ext.idx().to_u64().map(|i| i as usize) else {
            continue;
        };
        let differs = |a: &LArray<Obj>, b: &LArray<Obj>| match (a.get(idx), b.get(idx)) {
            (Some(x), Some(y)) => !same(x, y),
            (None, None) => false,
            _ => true,
        };
        if !(differs(oprivate, nprivate) || differs(&ochecked, &nchecked)) {
            continue;
        }
        let at = |a: &LArray<Obj>| a.get(idx).cloned();
        let (fop, fnp, foc, fnc) = (at(oprivate), at(nprivate), at(&ochecked), at(&nchecked));
        let ext_n = lean_types::compat::env_ext_name(ext);
        let ext_fp = keyed::ext_fp(&ext_n);
        let is = |lit| lean_types::names::is(&ext_n, lit);
        // Every later command is parsed with the parser the edit leaves.
        if is(PARSER) {
            return Err("the edit changed the parser".into());
        }
        if is(DEDUP_ONLY) {
            dedup_changed = true;
            continue;
        }
        // A state the edited commands wrote by adding entries alone, in both runs, the same
        // entries in the same order: the same state, though its structural comparison may say
        // otherwise (spec 043): it walks past the budget on a state holding every imported entry
        // (Batteries' `NameMapExtension`: a thunk over the imports' arrays, Mathlib's
        // `ToDual.translations`), or meets one run's thunk forced and the other's not.
        if entries_alike(ext_fp, old_rec, new_rec) {
            continue;
        }
        changed
            .names
            .insert(ext_fp, lean_types::names::kept(&ext_n));
        let mut keys = changed_keys(ext_fp, old_rec, new_rec);
        // An extension read by declaration name: its states tell which keys differ when no
        // recording does (a realization's declarations add their entries outside it).
        if keys.is_none()
            && let Some(&(_, kind)) = DECL_KEYED.iter().find(|(n, _)| is(*n))
        {
            match (
                decl_keyed_diff(kind, fop.as_ref(), fnp.as_ref()),
                decl_keyed_diff(kind, foc.as_ref(), fnc.as_ref()),
            ) {
                // The same contents (a state built in one environment only, empty): unchanged.
                (Some((a, true)), Some((b, true))) if a.is_empty() && b.is_empty() => continue,
                (Some((a, _)), Some((b, _))) => keys = Some(a.union(&b).copied().collect()),
                _ => {}
            }
        }
        changed.extension(ext_fp, keys);
        if is(name!("Lean.declRangeExt")) {
            changed.positional.insert(ext_fp);
        }
    }
    let (oq, nq) = (quot_contexts(old)?, quot_contexts(new)?);
    Ok(Effects {
        changed,
        quot_diff: oq.symmetric_difference(&nq).cloned().collect(),
        names_moved,
        dedup_changed,
        beyond_proofs,
        definition,
    })
}

/// Whether both recordings wrote the extension `ext` by adding entries only (no other write), and
/// the same entries (by their structural fingerprints, spec 031 FR90), in the same order.
fn entries_alike(ext: Fp, old: Option<&Recording>, new: Option<&Recording>) -> bool {
    let (Some(o), Some(n)) = (old, new) else {
        return false;
    };
    if o.opaque.contains(&ext) || n.opaque.contains(&ext) {
        return false;
    }
    let entries = |r: &Recording| -> Vec<Fp> {
        r.entries
            .iter()
            .filter(|(e, _)| *e == ext)
            .map(|(_, f)| *f)
            .collect()
    };
    let (a, b) = (entries(o), entries(n));
    !a.is_empty() && a == b
}

/// What the edited command changed against the previous run.
pub struct Effects {
    pub changed: Changed,
    /// The quotation contexts it traded (see `fast::quot_contexts_kept`).
    pub quot_diff: Vec<QuotContext>,
    /// Its name generators moved (fresh ids, macro scopes): the later commands' elaboration does
    /// not depend on the names, but a message showing one (`?m.5`, `?u.3`, `x✝`) would show
    /// another (see [`shows_fresh_names`]).
    pub names_moved: bool,
    /// A [`DEDUP_ONLY`] extension changed: only `trace.extraModUses` shows it.
    pub dedup_changed: bool,
    /// The first constant of which more than its proof is another now, and the part. Lean keeps what it works out from
    /// a definition, the instances it finds and the definition's equations, for commands that never look at the
    /// definition: no recording says that they depend on it (spec 043 FR6). The constants that a proof's own task
    /// added aren't meant: whatever is kept of one is of a command that looked at it.
    pub beyond_proofs: Option<(String, ConstPart)>,
    /// The first of these that's no theorem.
    pub definition: Option<String>,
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
    const NEUTRAL: [NameLit; 6] = [
        name!("Lean.declRangeExt"),
        name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"),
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

/// Extensions that elaboration reads only to avoid adding an entry twice (`extraModUses`, the
/// modules a file uses beyond its imports' own uses, for the `.olean`): a change to them shows
/// only in the trace `trace.extraModUses` prints (compiled callers read them whole, so their
/// reads cannot tell).
const DEDUP_ONLY: NameLit = name!("_private.Lean.ExtraModUses.0.Lean.extraModUses");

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
/// have moved, lines (`lines`) or only the bytes behind it: in a widget's properties, where nobody can tell a place from other
/// numbers (a suggestion's range, whose text a click replaces), or as the one that a name leads to by itself, a `sorry`'s. It's
/// looked for in what the editor gets, so parts that are made then are made now, and those that it asks for later, a trace's
/// children, are looked through too.
fn has_a_place_beside(m: &MessageData, lines: bool) -> bool {
    use crate::meta::hint::{TEXT_INSERTION_WIDGET, TRY_THIS_DIFF_WIDGET};
    use crate::server::widget::interactive_diagnostic::msg_to_interactive_aux;
    use lean_types::lean::elab::info_tree::types::{DelabTermInfoApi as _, Info, InfoView};
    use lean_types::lean::widget::interactive_diagnostic::{
        EmbedFmt, EmbedFmtView, StrictOrLazyView,
    };
    use lean_types::lean::widget::types::{Module, ModuleApi as _, WidgetInstanceApi as _};
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let leads_there = |i: &Info| match i.view() {
        InfoView::OfDelabTermInfo { i } => lines && i.location_q().get().is_some(),
        InfoView::OfUserWidgetInfo { .. } | InfoView::OfCustomInfo { .. } => true,
        _ => false,
    };
    // (Lean's own, by the code that they run: a suggestion's range is lines and columns; a named error's has its name alone)
    let runs = |w: &Obj| Module::cast_ref(w).javascript_hash();
    let suggestions = [TEXT_INSERTION_WIDGET.get(), TRY_THIS_DIFF_WIDGET.get()].map(runs);
    let named_error = runs(&crate::env::log::lean_consts::c_l_lean_errordescriptionwidget());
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
                EmbedFmtView::Widget { wi, .. } => match wi.javascript_hash() {
                    hash if hash == named_error => false,
                    hash => lines || !suggestions.contains(&hash),
                },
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

/// The quotation contexts a command state took (`usedQuotCtxts`); `Err` for a name of another
/// shape.
pub fn quot_contexts(s: &CmdState) -> Result<HashSet<QuotContext>, String> {
    use lean_types::init::prelude::NameView;
    use slean_rt::containers::TreeSetExt;
    s.used_quot_ctxts().foldl(Ok(HashSet::new()), |acc, n| {
        let mut acc = acc?;
        let ctx = match n.view() {
            NameView::Str { pre, str } if str.as_str() == "_hygCtx" => match pre.view() {
                NameView::Num { pre, i } => i.to_u64().map(|i| (lean_types::names::kept(pre), i)),
                _ => None,
            },
            _ => None,
        };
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

/// The keys an extension's state changed by, when both runs of the command wrote it key by key
/// only (their key writes' difference; an unexplained difference covers the whole extension).
/// spec 031 FR99: extensions read by declaration name (slean-env records their reads by key:
/// `TagDeclarationExtension.isTagged`, `MapDeclarationExtension.find?`; a read of the whole state
/// is recorded as such), by the shape of their state. A realization (a definition's equation
/// lemmas, realized by the `simp` of a proof) writes them for the declarations it adds outside the
/// command's recording, and a replay of an asynchronous branch's entries rebuilds the state
/// without them in its entry list; the states themselves then tell which keys differ.
const DECL_KEYED: &[(NameLit, DeclKeyed)] = &[
    (name!("Lean.protectedExt"), DeclKeyed::Tags),
    (name!("Lean.auxRecExt"), DeclKeyed::Tags),
    (
        name!("_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"),
        DeclKeyed::Tags,
    ),
    (name!("Lean.noncomputableExt"), DeclKeyed::Tags),
    (
        name!("_private.Lean.Compiler.MetaAttr.0.Lean.metaExt"),
        DeclKeyed::Tags,
    ),
    (
        name!("_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"),
        DeclKeyed::Tags,
    ),
    (name!("Lean.Meta.matcherLikeExt"), DeclKeyed::Tags),
    (name!("Lean.Meta.completionBlackListExt"), DeclKeyed::Tags),
    (
        name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"),
        DeclKeyed::Map,
    ),
    // A `TagAttribute`'s extension, whose state is its `NameSet`.
    (name!("Lean.backwardDefeqAttr"), DeclKeyed::Map),
    // Matchers by name (slean-meta-match's `getMatcherInfo?` records the matcher's key), with
    // the reducibility and inlining a matcher gets (`getReducibilityStatusCore` and
    // `EnumAttributes.getValue` record their keys).
    (
        name!("Lean.Meta.Match.Extension.extension"),
        DeclKeyed::SimpleSMap,
    ),
    (name!("reducibilityCore"), DeclKeyed::Map),
    (name!("Lean.Compiler.inlineAttrs"), DeclKeyed::Map),
    // Auxiliary lemmas by type (slean-tactic-meta's `mkAuxLemma` records the keys it looks up).
    (name!("Lean.Meta.auxLemmasExt"), DeclKeyed::ObjMap),
    // The compiler's caches: closed terms (by term, and their constants by name) and LCNF's
    // `CacheExtension`s (auxiliary declarations by body, base types by name), whose lookups
    // (slean-compiler's) record the keys they look up.
    (name!("Lean.closedTermCacheExt"), DeclKeyed::ClosedTerms),
    (
        name!("Lean.Compiler.LCNF.CacheExtension.register"),
        DeclKeyed::CachePair,
    ),
    // IR declarations by name (slean-compiler-ir's `findEnvDecl` and the interpreter's lookup
    // record the declaration's key).
    (name!("Lean.IR.declMapExt"), DeclKeyed::SimplePHashByName),
    // Simple ground declarations by name (slean-compiler's lookups record the declaration's key).
    (
        name!(
            "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.simpleGroundDeclExt"
        ),
        DeclKeyed::GroundDecls,
    ),
];

/// The state of a [`DECL_KEYED`] extension.
#[derive(Clone, Copy)]
enum DeclKeyed {
    /// A `SimplePersistentEnvExtension Name NameSet` (`TagDeclarationExtension`): its
    /// `PersistentEnvExtensionState.state` is `(entries, set)`.
    Tags,
    /// A `MapDeclarationExtension` (or a `TagAttribute`'s extension): its
    /// `PersistentEnvExtensionState.state` is a `NameMap` (a `NameSet`).
    Map,
    /// A `SimplePersistentEnvExtension` whose state is an `SMap` keyed by names (its wrapper
    /// structure erased): `(entries, map)`, this module's entries in the `SMap`'s
    /// `PersistentHashMap` and the imported ones, the same in both runs, in its `HashMap`.
    SimpleSMap,
    /// `auxLemmasExt`, a plain `EnvExtension` whose state is a `PersistentHashMap` keyed by
    /// `AuxLemmaKey`s (its wrapper structure erased), by slean-record's `keyed::obj_key_fp`.
    ObjMap,
    /// `closedTermCacheExt`: `{ map : PHashMap Expr Name, constNames : NameSet, revExprs }`, its
    /// terms and its constants' names keyed by `obj_key_fp`.
    ClosedTerms,
    /// An LCNF `CacheExtension`: `(entries, map)`, the map a `PersistentHashMap` keyed by
    /// `obj_key_fp`.
    CachePair,
    /// A `SimplePersistentEnvExtension` whose state is a `PersistentHashMap` keyed by names:
    /// `(entries, map)`.
    SimplePHashByName,
    /// `simpleGroundDeclExt`: `{ constNames : PHashMap Name SimpleGroundExpr, revNames }`.
    GroundDecls,
}

/// The keys whose values differ between two states of a [`DECL_KEYED`] extension, from their
/// name sets or maps (this module's; the imported entries are the same in both runs; lazy states
/// forced), and whether the states hold the same contents (the same entries to export as well). `None` when a state is missing or not of that shape, or a
/// value is too large to fingerprint.
fn decl_keyed_diff(
    kind: DeclKeyed,
    a: Option<&Obj>,
    b: Option<&Obj>,
) -> Option<(HashSet<Fp>, bool)> {
    // A `Std.TreeSet`/`Std.TreeMap` keyed by names (`Std.DTreeMap.Internal.Impl`, its wrappers
    // erased): `inner size k v l r` or `leaf`.
    fn tree(t: &Obj, out: &mut HashMap<Fp, u128>) -> Option<()> {
        let Some(c) = t.ctor() else {
            return Some(());
        };
        let [_, k, v, l, r] = c.fields() else {
            return None;
        };
        if c.tag() != 0 {
            return None;
        }
        out.insert(keyed::name_fp(Name::cast_ref(k)), fingerprint(v)?);
        tree(l, out)?;
        tree(r, out)
    }
    // The name set or map, and the entries to export (`Tags`: the entry list's fingerprints).
    let entries = |s: &Obj| -> Option<(HashMap<Fp, u128>, Vec<u128>)> {
        let mut out = HashMap::new();
        let mut list_fps = Vec::new();
        // A `PersistentHashMap` keyed by objects (`obj_key_fp`).
        let obj_map = |m: &Obj, out: &mut HashMap<Fp, u128>| -> bool {
            let mut ok = true;
            slean_rt::containers::phash_map::foldl_obj::<Obj, Obj, ()>(m, (), |(), k, v| {
                match (slean_record::keyed::obj_key_fp(k), fingerprint(v)) {
                    (Some(k), Some(f)) => {
                        out.insert(k, f);
                    }
                    _ => ok = false,
                }
            });
            ok
        };
        // The keys of a tree of names (a `NameSet`), by `obj_key_fp`: present or not.
        fn set_keys(t: &Obj, out: &mut HashMap<Fp, u128>) -> Option<()> {
            let Some(c) = t.ctor() else {
                return Some(());
            };
            let [_, k, _, l, r] = c.fields() else {
                return None;
            };
            out.insert(slean_record::keyed::obj_key_fp(k)?, 1);
            set_keys(l, out)?;
            set_keys(r, out)
        }
        match kind {
            DeclKeyed::ObjMap => {
                return obj_map(s, &mut out).then_some((out, list_fps));
            }
            DeclKeyed::ClosedTerms => {
                let c = s.ctor()?;
                let [map, names, rev_exprs] = c.fields() else {
                    return None;
                };
                if !obj_map(map, &mut out) {
                    return None;
                }
                set_keys(names, &mut out)?;
                list_fps.push(fingerprint(rev_exprs)?);
                return Some((out, list_fps));
            }
            DeclKeyed::CachePair => {
                let p = s.ctor()?;
                let [list, map] = p.fields() else {
                    return None;
                };
                list_fps.push(fingerprint(list)?);
                return obj_map(map, &mut out).then_some((out, list_fps));
            }
            DeclKeyed::SimplePHashByName | DeclKeyed::GroundDecls => {
                let (list, map) = if let DeclKeyed::GroundDecls = kind {
                    // `{ constNames, revNames }`.
                    let c = s.ctor()?;
                    let [map, rev] = c.fields() else {
                        return None;
                    };
                    (rev, map)
                } else {
                    // `PersistentEnvExtensionState`: its `state` is `(entries, map)`.
                    let st = s.ctor()?;
                    let [_, state] = st.fields() else {
                        return None;
                    };
                    let p = state.ctor()?;
                    let [list, map] = p.fields() else {
                        return None;
                    };
                    (list, map)
                };
                list_fps.push(fingerprint(list)?);
                let mut ok = true;
                slean_rt::containers::phash_map::foldl_obj::<Name, Obj, ()>(map, (), |(), k, v| {
                    match fingerprint(v) {
                        Some(f) => {
                            out.insert(keyed::name_fp(k), f);
                        }
                        None => ok = false,
                    }
                });
                return ok.then_some((out, list_fps));
            }
            _ => {}
        }
        let st = s.ctor()?;
        let [_, state] = st.fields() else {
            return None;
        };
        let set = match kind {
            DeclKeyed::ObjMap
            | DeclKeyed::ClosedTerms
            | DeclKeyed::CachePair
            | DeclKeyed::SimplePHashByName
            | DeclKeyed::GroundDecls => return None,
            DeclKeyed::Tags | DeclKeyed::SimpleSMap => {
                let p = state.ctor()?;
                let [list, set] = p.fields() else {
                    return None;
                };
                let mut cur = list;
                while let Some(cons) = cur.ctor() {
                    let [head, tail] = cons.fields() else {
                        return None;
                    };
                    list_fps.push(fingerprint(head)?);
                    cur = tail;
                }
                set
            }
            DeclKeyed::Map => state,
        };
        if let DeclKeyed::SimpleSMap = kind {
            // `SMap`: `map₁` (a `HashMap`, the imported entries) and `map₂` (a `PersistentHashMap`,
            // this module's), `stage₁` a scalar.
            let m = set.ctor()?;
            let [imported, local] = m.fields() else {
                return None;
            };
            let imported_fp = fingerprint(imported)?;
            let mut ok = true;
            PersistentHashMap::<Name, Obj>::cast_ref(local).foldl(
                (),
                |(), k, v| match fingerprint(v) {
                    Some(f) => {
                        out.insert(keyed::name_fp(k), f);
                    }
                    None => ok = false,
                },
            );
            if !ok {
                return None;
            }
            list_fps.push(imported_fp);
        } else {
            tree(set, &mut out)?;
        }
        Some((out, list_fps))
    };
    let ((a, al), (b, bl)) = match (a, b) {
        (None, None) => return Some((HashSet::new(), true)),
        (Some(a), Some(b)) if same(a, b) => return Some((HashSet::new(), true)),
        (Some(a), Some(b)) => (entries(a)?, entries(b)?),
        _ => return None,
    };
    let keys = a
        .keys()
        .chain(b.keys())
        .filter(|k| a.get(*k) != b.get(*k))
        .copied()
        .collect();
    Some((keys, al == bl))
}

fn changed_keys(ext: Fp, old: Option<&Recording>, new: Option<&Recording>) -> Option<HashSet<Fp>> {
    let (old, new) = (old?, new?);
    let keyed_only = |r: &Recording| !r.whole.contains(&ext) && !r.opaque.contains(&ext);
    if !(keyed_only(old) && keyed_only(new)) {
        return None;
    }
    let writes = |r: &Recording| -> HashSet<(Fp, Fp)> {
        r.key_writes
            .iter()
            .filter(|w| w.0 == ext)
            .map(|w| (w.1, w.2))
            .collect()
    };
    let (ow, nw) = (writes(old), writes(new));
    let keys: HashSet<Fp> = ow.symmetric_difference(&nw).map(|w| w.0).collect();
    // Both runs wrote the extension key by key, the same values at the same keys: no key changed,
    // though the states compared unequal (a state too large to compare within the budget, as
    // `protectedExt`'s with every imported name: a theorem made `sorry` writes its name again).
    // Reads of the whole extension still see a change ([`fast::conflict`]); with no write
    // recorded, the difference is unexplained and any key may have changed.
    (!keys.is_empty() || !(ow.is_empty() && nw.is_empty())).then_some(keys)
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
        let end_pos_opt = crate::lean_globals::lean::language::basic::PRINT_MESSAGE_END_POS.get();
        let include_end_pos = crate::data::data::options::get(opts, end_pos_opt);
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
        crate::data::data::options::get(
            self.opts,
            crate::lean_globals::lean::language::basic::MAX_ERRORS.get(),
        )
    }

    fn messages(&mut self, log: &MessageLog) {
        for msg in crate::data::data::persistent_array::to_array(log.unreported()).iter() {
            if self.exited {
                return;
            }
            let is_silent = msg.is_silent();
            let kind = crate::data::vocab::message::kind(msg.data());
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
                    .with_data(crate::data::vocab::message::message_of_format(
                        Format::text(LString::new(&text)),
                    ))
                    .with_severity(MessageSeverity::Error);
            }
            // (an editor gets the silent ones too: they're looked through for places, and are no part of the report)
            if !is_silent || self.looked.silent {
                if self.json {
                    self.out.push_str(
                        crate::data::data::json::compress(
                            crate::data::vocab::message_inline::to_json::message_to_json(msg),
                        )
                        .as_str(),
                    );
                    self.out.push('\n');
                } else {
                    use crate::data::vocab::message_format::{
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
    crate::elab::language::basic::to_snapshot_tree(
        Value::from_obj(
            crate::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot(),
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
