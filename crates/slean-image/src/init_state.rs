//! spec 011 FR19: what the imports' initializers changed, kept in an import image so that a later
//! import that hits the image restores it instead of running them (vjeux's Option A: `import
//! Mathlib` runs 466 initializers, nearly all registrations into builtin reference cells, and
//! their code faults in about 270 MB of module files).
//!
//! On a miss, [`begin`] starts recording the importing thread's writes to reference cells (slean-rt
//! `init_snapshot`) right before the import runs the initializers, and [`end`] stops it right
//! after. What changed is:
//! - every cell that existed before and was written, with its new value, named by the exported
//!   global whose slot holds it (`l_…`), or by the `[init]` value that is it;
//! - every `[init]` value stored since [`begin`] (slean-ir's `init_global_entries`), by name; the
//!   cells those values create are saved with them, values included.
//!
//! A cell nothing names or a write by another thread refuses the state: nothing is kept, and a hit
//! runs the initializers as before. A value an image cannot hold (an external object, such as
//! Mathlib's one `Std.Mutex`) fails the image's save: an `[init]` value holding one is then left
//! out, its declaration recorded to run again on a hit ([`take_rerun`]), unless it also wrote a cell
//! (`init_snapshot::producing` tags each write with its initializer) or a cell holds one, which
//! refuse the state. The image keeps the state as the third field of its root, beside the
//! environment; [`restore`] on a hit stores the `[init]` values, then writes each cell.

use lean_obj::monad::LeanRef;
use lean_obj::threads::Shared;
use lean_obj::{LArray, LString, Obj, Value as _};
use slean_ir::name::{Comp, Name};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

/// The names of the `[init]` values stored when the recording started.
static BEFORE: Mutex<Option<HashSet<String>>> = Mutex::new(None);
/// The state the next save keeps (from the last recording that succeeded).
static PENDING: Mutex<Option<Shared<Obj>>> = Mutex::new(None);
/// The initializers that wrote a cell during the last recording (`init_snapshot::producing`): an
/// `[init]` value of one of them cannot be left out of the state and run again on a hit.
static CELL_WRITERS: Mutex<Option<HashSet<String>>> = Mutex::new(None);
/// The `[init]` declarations the last restored state left out, to run again ([`take_rerun`]), as
/// names in the state's form.
static RERUN: Mutex<Vec<Shared<Obj>>> = Mutex::new(Vec::new());
/// The state the last import image loaded holds, until [`restore`] takes it.
static LOADED: Mutex<Option<Shared<Obj>>> = Mutex::new(None);

/// What a state holds, for logs and measurements.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    /// Cells named by an exported global.
    pub globals: usize,
    /// Cells that are `[init]` values stored before the recording.
    pub named_cells: usize,
    /// `[init]` values stored during the recording.
    pub named: usize,
    /// `[init]` values left out (an external object), whose declarations run again on a hit.
    pub rerun: usize,
}

fn key(n: &Name) -> String {
    n.to_string_escaped(true)
}

/// A name as an array of its components: strings, and natural numbers (boxed).
fn name_obj(n: &Name) -> Obj {
    let comps = n
        .comps()
        .iter()
        .map(|c| match c {
            Comp::Str(s) => LString::new(s).into_obj(),
            Comp::Num(i) => lean_obj::Nat::from_u64(*i).into_obj(),
        })
        .collect();
    LArray::from_vec(comps).into_obj()
}

fn obj_name(o: &Obj) -> Option<Name> {
    let comps = LArray::<Obj>::cast_ref(o)
        .iter()
        .map(|c| match c.unbox() {
            Some(i) => Some(Comp::Num(i as u64)),
            None if c.tag() == Some(slean_rt::lean::LeanString as u8) => {
                Some(Comp::Str(LString::cast_ref(c).as_str().into()))
            }
            None => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Name::from_comps(comps))
}

/// The `[init]` values stored now, by name.
fn init_values() -> Vec<(Name, Obj)> {
    slean_ir::interp::init_global_entries()
        .into_iter()
        .map(|(n, o)| {
            // SAFETY: slean-ir's `[init]` values are persistent objects (or scalars) it keeps for the
            // process: the `Obj` borrows nothing and counts nothing.
            (n, unsafe { lean_obj::ffi::from_raw::<Obj>(o.cast()) })
        })
        .collect()
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// Starts recording, right before an import runs its modules' initializers: false when a
/// recording already runs (nothing is then kept for this import).
pub fn begin() -> bool {
    *PENDING.lock().unwrap_or_else(|e| e.into_inner()) = None;
    if !lean_obj::init_snapshot::start() {
        return false;
    }
    let names = init_values().iter().map(|(n, _)| key(n)).collect();
    *BEFORE.lock().unwrap_or_else(|e| e.into_inner()) = Some(names);
    true
}

/// Ends the recording, right after the initializers ran, and keeps what they changed for the
/// image the import saves next: its summary, or why nothing is kept.
pub fn end() -> Result<Summary, String> {
    end_with(&lean_obj::dynsym::object_slots())
}

/// [`end`], the exported 8-byte slots given (name, address).
fn end_with(slots: &[(&[u8], usize, usize)]) -> Result<Summary, String> {
    let rec = lean_obj::init_snapshot::stop();
    let before = BEFORE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .ok_or("no recording ran")?;
    if rec.foreign > 0 {
        return Err(format!(
            "{} writes to reference cells by other threads during the initializers",
            rec.foreign
        ));
    }
    let values = init_values();
    // the initializers that wrote any cell (running one of them again would write it twice)
    let cell_writers: HashSet<String> = rec.writers.iter().flatten().cloned().collect();
    // the cells whose value changed (a `modify` that put the same value back changed nothing)
    let changed: Vec<(Obj, Obj)> = rec
        .written
        .into_iter()
        .filter_map(|(cell, old)| {
            let now = LeanRef::<Obj>::new(cell.clone())?.get();
            (!old.is_some_and(|o| o.ptr_eq(&now))).then_some((cell, now))
        })
        .collect();
    let wanted: HashSet<usize> = changed.iter().map(|(c, _)| c.addr()).collect();
    // each written cell's global: of the exported slots holding it, the first `l_` name
    let mut globals: HashMap<usize, &[u8]> = HashMap::new();
    for &(name, _, w) in slots {
        if wanted.contains(&w) && name.starts_with(b"l_") {
            let e = globals.entry(w).or_insert(name);
            if name < *e {
                *e = name;
            }
        }
    }
    let by_value: HashMap<usize, &Name> = values.iter().map(|(n, o)| (o.addr(), n)).collect();
    let (mut cell_globals, mut cell_named) = (Vec::new(), Vec::new());
    for (cell, now) in changed {
        if let Some(sym) = globals.get(&cell.addr()) {
            let sym = std::str::from_utf8(sym).map_err(|e| e.to_string())?;
            cell_globals.push(pair(LString::new(sym).into_obj(), now));
        } else if let Some(n) = by_value.get(&cell.addr()) {
            cell_named.push(pair(name_obj(n), now));
        } else {
            return Err(
                "an initializer wrote a reference cell no global or [init] value names".into(),
            );
        }
    }
    // No walk of the values here: through the initializers' interpreted closures they reach the
    // whole environment (tens of millions of objects for Mathlib), which the image's compactor
    // walks once anyway. A value it cannot hold (an external object) fails that save, which is
    // then made again without the state ([`refused_entries`] names the entries).
    let named: Vec<Obj> = values
        .iter()
        .filter(|(n, _)| !before.contains(&key(n)))
        .map(|(n, o)| pair(name_obj(n), o.clone()))
        .collect();
    let summary = Summary {
        globals: cell_globals.len(),
        named_cells: cell_named.len(),
        named: named.len(),
        rerun: 0,
    };
    let state = Obj::new_ctor(
        0,
        [
            LArray::from_vec(cell_globals).into_obj(),
            LArray::from_vec(cell_named).into_obj(),
            LArray::from_vec(named).into_obj(),
            // the `[init]` declarations left out, to run again on a hit ([`without_refused`])
            LArray::<Obj>::from_vec(Vec::new()).into_obj(),
        ],
        0,
    )
    .finish();
    *PENDING.lock().unwrap_or_else(|e| e.into_inner()) = Some(Shared::new(state));
    *CELL_WRITERS.lock().unwrap_or_else(|e| e.into_inner()) = Some(cell_writers);
    Ok(summary)
}

/// A hasher for object addresses (8-aligned, distinct): one multiplication.
#[derive(Default)]
struct AddrHasher(u64);

impl std::hash::Hasher for AddrHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!("addresses only")
    }
    fn write_usize(&mut self, a: usize) {
        self.0 = (a as u64 >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

/// Which entries of `state` (as [`end_with`] made it: kind 0 the globals' cells, 1 the named cells,
/// 2 the `[init]` values) have a value reaching an external object (a `Std.Mutex`, a Rust closure),
/// as (kind, index): what makes an image fail to take the state. One walk for all the entries,
/// each object visited once (whether it reaches one is remembered), at most `budget` objects
/// (the values reach the whole environment): `None` when the budget ran out first.
fn reaching_externals(state: &Obj, budget: usize) -> Option<Vec<(usize, usize)>> {
    use lean_obj::graph::Node;
    use slean_rt::lean::LeanExternal;
    let c = state.ctor()?;
    // whether an object reaches an external object (false while its children are under way: a
    // cycle through a reference cell is not followed twice)
    let mut memo: HashMap<usize, bool, std::hash::BuildHasherDefault<AddrHasher>> =
        HashMap::default();
    let children = |o: &Obj| -> Vec<Obj> {
        match lean_obj::graph::node(o) {
            Node::Ctor { fields, .. } => fields.to_vec(),
            Node::Array(xs) => xs.to_vec(),
            Node::Closure { fixed, .. } => fixed.to_vec(),
            Node::Thunk(Some(v)) | Node::Ref(v) => vec![v.clone()],
            _ => Vec::new(),
        }
    };
    let mut hits = Vec::new();
    for kind in 0..3 {
        for (i, entry) in LArray::<Obj>::cast_ref(c.field(kind)).iter().enumerate() {
            let value = entry.ctor()?.field(1).clone();
            if value.unbox().is_some() {
                continue;
            }
            let mut stack = vec![(value.clone(), false)];
            while let Some((o, expanded)) = stack.pop() {
                let a = o.addr();
                if expanded {
                    let reaches = children(&o)
                        .iter()
                        .any(|k| k.unbox().is_none() && memo.get(&k.addr()) == Some(&true));
                    memo.insert(a, reaches);
                    continue;
                }
                if memo.contains_key(&a) {
                    continue;
                }
                if memo.len() >= budget {
                    return None;
                }
                if matches!(lean_obj::graph::node(&o), Node::Opaque(t) if t == LeanExternal as u8) {
                    memo.insert(a, true);
                    continue;
                }
                memo.insert(a, false);
                stack.push((o.clone(), true));
                for k in children(&o) {
                    if k.unbox().is_none() && !memo.contains_key(&k.addr()) {
                        stack.push((k, false));
                    }
                }
            }
            if memo.get(&value.addr()) == Some(&true) {
                hits.push((kind, i));
            }
        }
    }
    Some(hits)
}

/// The name of an entry of `state`: its global's symbol (kind 0), else its `[init]` name.
fn entry_label(state: &Obj, kind: usize, i: usize) -> String {
    let label = state
        .ctor()
        .map(|c| LArray::<Obj>::cast_ref(c.field(kind)).as_slice()[i].clone())
        .and_then(|e| e.ctor().map(|p| p.field(0).clone()));
    match label {
        Some(l) if l.is_string() => LString::cast_ref(&l).as_str().to_string(),
        Some(l) => obj_name(&l).map_or_else(|| "?".into(), |n| key(&n)),
        None => "?".into(),
    }
}

/// The entries of `state` whose values hold an external object, by name, at most 8, within a walk
/// of at most `budget` objects (for the log of a save that failed on the state).
pub(crate) fn refused_entries(state: &Obj, budget: usize) -> Vec<String> {
    let hits = reaching_externals(state, budget).unwrap_or_default();
    hits.iter()
        .take(8)
        .map(|&(k, i)| entry_label(state, k, i))
        .collect()
}

/// spec 011 FR19: `state` without its `[init]` values that hold an external object (Mathlib's
/// `Std.Mutex.new` in Mathlib.Tactic.Linter.Header), their declarations recorded to run again on a
/// hit ([`take_rerun`]), and how many. Refused (why) when a cell reaches an external object (a
/// registry holding it), when such a declaration also wrote a cell during the recording (running
/// it again would write it twice), or when the walk cannot tell.
pub(crate) fn without_refused(state: &Obj) -> Result<(Obj, usize), String> {
    let hits = reaching_externals(state, 1 << 22)
        .ok_or("the values reach too many objects to find the external ones")?;
    if hits.is_empty() {
        return Err("no value holds an external object".into());
    }
    let writers = CELL_WRITERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
        .unwrap_or_default();
    let mut drop = HashSet::new();
    for &(kind, i) in &hits {
        let label = entry_label(state, kind, i);
        if kind != 2 {
            return Err(format!("the cell {label} holds an external object"));
        }
        if writers.contains(&label) {
            return Err(format!(
                "{label} holds an external object and wrote reference cells: running it again would write them twice"
            ));
        }
        drop.insert(i);
    }
    let c = state.ctor().ok_or("a malformed initializers' state")?;
    let (mut kept, mut rerun) = (Vec::new(), Vec::new());
    for (i, entry) in LArray::<Obj>::cast_ref(c.field(2)).iter().enumerate() {
        if drop.contains(&i) {
            let name = entry
                .ctor()
                .ok_or("a malformed initializers' state")?
                .field(0);
            rerun.push(name.clone());
        } else {
            kept.push(entry.clone());
        }
    }
    let n = rerun.len();
    let reduced = Obj::new_ctor(
        0,
        [
            c.field(0).clone(),
            c.field(1).clone(),
            LArray::from_vec(kept).into_obj(),
            LArray::from_vec(rerun).into_obj(),
        ],
        0,
    )
    .finish();
    Ok((reduced, n))
}

/// The state the next save keeps, taken (none when the last recording kept nothing).
pub(crate) fn take_pending() -> Option<Obj> {
    PENDING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .map(Shared::into_inner)
}

/// Records the state the image just loaded holds (or none).
pub(crate) fn set_loaded(state: Option<Obj>) {
    *LOADED.lock().unwrap_or_else(|e| e.into_inner()) = state.map(Shared::new);
}

/// On a hit, restores what the image's initializers changed instead of running them: its summary,
/// or why the initializers must run (the image holds no state, or a cell or value cannot be
/// restored). Everything is checked before anything is written: a refusal changes nothing.
pub fn restore() -> Result<Summary, String> {
    restore_with(&|sym| lean_obj::dynsym::lookup(sym.as_bytes()))
}

/// spec 011 FR19: the `[init]` declarations whose values the restored state left out (they held an
/// external object), in their original order, taken: the importer runs each again (slean-ir's
/// `run_init_decl`) after [`restore`].
pub fn take_rerun() -> Vec<Name> {
    std::mem::take(&mut *RERUN.lock().unwrap_or_else(|e| e.into_inner()))
        .into_iter()
        .filter_map(|o| obj_name(&o.into_inner()))
        .collect()
}

/// [`restore`], an exported slot's address looked up by `slot`.
fn restore_with(slot: &dyn Fn(&str) -> Option<usize>) -> Result<Summary, String> {
    let state = LOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .map(Shared::into_inner)
        .ok_or("the image holds no initializers' state")?;
    let c = state.ctor().ok_or("a malformed initializers' state")?;
    let entries = |i: usize| -> Result<Vec<(Obj, Obj)>, String> {
        LArray::<Obj>::cast_ref(c.field(i))
            .iter()
            .map(|p| {
                let p = p.ctor().ok_or("a malformed initializers' state")?;
                Ok((p.field(0).clone(), p.field(1).clone()))
            })
            .collect()
    };
    let name = |o: &Obj| obj_name(o).ok_or_else(|| "a malformed [init] name".to_string());
    // check: every global holds a cell, every named cell exists, no named value is stored yet
    let stored: HashMap<String, Obj> = init_values()
        .into_iter()
        .map(|(n, o)| (key(&n), o))
        .collect();
    let mut named = Vec::new();
    for (n, v) in entries(2)? {
        let n = name(&n)?;
        if stored.contains_key(&key(&n)) {
            return Err(format!(
                "{}: an [init] value is already stored",
                n.display_cpp()
            ));
        }
        named.push((n, v));
    }
    let mut cells = Vec::new();
    for (sym, v) in entries(0)? {
        let sym = LString::cast_ref(&sym).as_str().to_string();
        let addr = slot(&sym).ok_or_else(|| format!("no global {sym} in this binary"))?;
        // SAFETY: `sym` named an object global holding a reference cell in the process that saved
        // the image, a build of this binary (the image's key pins it), whose builtin
        // initialization put the same kind of value there.
        let cell = unsafe { lean_obj::dynsym::slot_obj(addr) }
            .and_then(LeanRef::<Obj>::new)
            .ok_or_else(|| format!("{sym} holds no reference cell"))?;
        cells.push((cell, v));
    }
    let named_cells = entries(1)?;
    for (n, v) in &named_cells {
        let n = name(n)?;
        let cell = stored
            .get(&key(&n))
            .cloned()
            .and_then(LeanRef::<Obj>::new)
            .ok_or_else(|| format!("{}: no [init] reference cell", n.display_cpp()))?;
        cells.push((cell, v.clone()));
    }
    // the declarations whose values were left out (an external object), run again by the caller
    let rerun: Vec<Obj> = match c.fields().get(3) {
        Some(r) => LArray::<Obj>::cast_ref(r).as_slice().to_vec(),
        None => Vec::new(),
    };
    for r in &rerun {
        name(r)?;
    }
    // write
    let summary = Summary {
        globals: cells.len() - named_cells.len(),
        named_cells: named_cells.len(),
        named: named.len(),
        rerun: rerun.len(),
    };
    *RERUN.lock().unwrap_or_else(|e| e.into_inner()) = rerun.into_iter().map(Shared::new).collect();
    for (n, v) in named {
        slean_ir::interp::set_init_global(&n, lean_obj::ffi::into_raw(v).cast())?;
    }
    for (cell, v) in cells {
        cell.set(v);
    }
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// A stand-in for an exported object global: its slot.
    static SLOT: AtomicUsize = AtomicUsize::new(0);

    fn cell_value(c: &LeanRef<Obj>) -> Option<usize> {
        c.get().unbox()
    }

    /// spec 011 FR19: a recording keeps the cells written (named by the global holding them) and
    /// the `[init]` values stored meanwhile; a restore refuses, writing nothing, when a value is
    /// stored already, and otherwise writes each cell back.
    #[test]
    fn the_initializers_state_names_and_restores_what_they_changed() {
        let cell = LeanRef::<Obj>::alloc(Obj::boxed(1));
        SLOT.store(cell.as_obj().addr(), Ordering::SeqCst);
        let slot_addr = &SLOT as *const AtomicUsize as usize;
        let slots: Vec<(&[u8], usize, usize)> =
            vec![(b"l_test_initRef", slot_addr, cell.as_obj().addr())];
        let lookup = |s: &str| (s == "l_test_initRef").then_some(slot_addr);
        let untouched = LeanRef::<Obj>::alloc(Obj::boxed(7));

        // an initializer writes the cell, reads the other, and stores an `[init]` value
        assert!(begin());
        cell.set(Obj::boxed(2));
        untouched.modify(|v| v);
        let named = Name::from_dotted("Test.initValue");
        slean_ir::interp::set_init_global(&named, lean_obj::ffi::into_raw(Obj::boxed(5)).cast())
            .unwrap();
        let summary = end_with(&slots).unwrap();
        assert_eq!(
            summary,
            Summary {
                globals: 1,
                named_cells: 0,
                named: 1,
                rerun: 0
            }
        );
        let state = take_pending().expect("a state kept");

        // a hit in a process where the value is already stored: refused, nothing written
        cell.set(Obj::boxed(1));
        set_loaded(Some(state));
        let why = restore_with(&lookup).unwrap_err();
        assert!(why.contains("already stored"), "{why}");
        assert_eq!(cell_value(&cell), Some(1), "a refusal writes nothing");

        // a recording with no new value: restored in full
        assert!(begin());
        cell.set(Obj::boxed(3));
        assert_eq!(end_with(&slots).unwrap().named, 0);
        let state = take_pending().unwrap();
        cell.set(Obj::boxed(1));
        set_loaded(Some(state));
        assert_eq!(restore_with(&lookup).unwrap().globals, 1);
        assert_eq!(cell_value(&cell), Some(3));
        assert!(restore_with(&lookup).is_err(), "a state is restored once");

        // a written cell nothing names: refused
        let stray = LeanRef::<Obj>::alloc(Obj::boxed(0));
        assert!(begin());
        stray.set(Obj::boxed(1));
        assert!(end_with(&slots).unwrap_err().contains("names"));
        assert!(take_pending().is_none());

        // a value holding a finished task (as an interpreted closure holds the environment it ran
        // in): kept, the task by value
        assert!(begin());
        let task = lean_obj::LTask::pure(Obj::boxed(4)).into_obj();
        cell.set(Obj::new_ctor(0, [task], 0).finish());
        assert!(end_with(&slots).is_ok());
        assert!(take_pending().is_some());

        // a value holding an external object: kept by the recording (no walk of the values, which
        // reach the whole environment); the save then fails on it and names the entry
        assert!(begin());
        let rust = lean_obj::closure::Closure::from_fn(1, |a| a[0].clone()).into_obj();
        cell.set(Obj::new_ctor(0, [Obj::boxed(7), rust], 0).finish());
        assert!(end_with(&slots).is_ok());
        let state = take_pending().unwrap();
        assert_eq!(
            refused_entries(&state, 1 << 20),
            vec!["l_test_initRef".to_string()]
        );
        // within a visit budget too small to reach the external object: nothing named
        assert!(refused_entries(&state, 2).is_empty());
        // a cell holding one cannot be left out
        let why = without_refused(&state).unwrap_err();
        assert!(why.contains("the cell l_test_initRef"), "{why}");

        // the initializers that wrote cells are known to the save (a recording's producers)
        assert!(begin());
        lean_obj::init_snapshot::producing("Test.registrar", || cell.set(Obj::boxed(8)));
        end_with(&slots).unwrap();
        let writers = CELL_WRITERS.lock().unwrap().clone().unwrap();
        assert_eq!(writers, HashSet::from(["Test.registrar".to_string()]));
        take_pending().unwrap();

        // an `[init]` value holding an external object (Mathlib's `Std.Mutex.new`), whose declaration
        // wrote no cell: left out of the state, its declaration run again on a hit
        let external = || {
            let rust = lean_obj::closure::Closure::from_fn(1, |a| a[0].clone()).into_obj();
            Obj::new_ctor(0, [rust], 0).finish()
        };
        let state_of = |named: Vec<Obj>| {
            let global = pair(LString::new("l_test_initRef").into_obj(), Obj::boxed(8));
            Obj::new_ctor(
                0,
                [
                    LArray::from_vec(vec![global]).into_obj(),
                    LArray::<Obj>::from_vec(Vec::new()).into_obj(),
                    LArray::from_vec(named).into_obj(),
                    LArray::<Obj>::from_vec(Vec::new()).into_obj(),
                ],
                0,
            )
            .finish()
        };
        let held = Name::from_dotted("Test.mutexValue");
        let state = state_of(vec![pair(name_obj(&held), external())]);
        assert_eq!(
            refused_entries(&state, 1 << 20),
            vec!["Test.mutexValue".to_string()]
        );
        let (reduced, n) = without_refused(&state).unwrap();
        assert_eq!(n, 1);
        cell.set(Obj::boxed(1));
        set_loaded(Some(reduced));
        let s = restore_with(&lookup).unwrap();
        assert_eq!((s.globals, s.named, s.rerun), (1, 0, 1));
        assert_eq!(cell_value(&cell), Some(8));
        let rerun: Vec<String> = take_rerun().iter().map(key).collect();
        assert_eq!(rerun, vec!["Test.mutexValue".to_string()]);
        assert!(take_rerun().is_empty(), "taken once");

        // such a declaration that also wrote a cell: refused (running it again would write twice)
        *CELL_WRITERS.lock().unwrap() = Some(HashSet::from(["Test.mutexValue".to_string()]));
        let why = without_refused(&state).unwrap_err();
        assert!(why.contains("wrote reference cells"), "{why}");
    }
}
