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
//! refuse the state.
//!
//! A kept value refers to the objects that existed before the recording instead of holding them
//! ([`Baseline`]: those reachable from a written cell's value before its first write, such as a
//! registry's older elements, which hold the builtin initialization's Rust closures): the new
//! objects leading to one are copied with a placeholder and a patch (cell, field path), and a hit
//! resolves the patches against its own cells, whose builtin initialization filled them the same
//! way (each referred cell must have the shape the saving process saw).
//!
//! The image keeps the state as the third field of its root, beside the environment; [`restore`]
//! on a hit stores the `[init]` values, then writes each cell.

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
/// The objects the last recording's walks skip ([`skip_set`]): the import's environment and its
/// nearest objects, by address (live until the import's save).
static SKIPPED: Mutex<Vec<usize>> = Mutex::new(Vec::new());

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
    /// Rust-side registries saved or put back (`lean_obj::init_snapshot::Participant`).
    pub rust: usize,
}

fn key(n: &Name) -> String {
    n.to_string_escaped(true)
}

/// A name as an array of its components: strings, and natural numbers (boxed).
pub(crate) fn name_obj(n: &Name) -> Obj {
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
    SKIPPED.lock().unwrap_or_else(|e| e.into_inner()).clear();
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
    end_skipping(&[])
}

/// [`end`], the objects `skip` (the import's environment: the image's root, which the initializers'
/// interpreted closures hold) kept as they are without being walked: the rewrite against the
/// older objects ([`Rewrite`]) would otherwise walk the whole environment for nothing (the
/// environment, built by the import, holds no object older than the recording an image could not
/// hold: the image saves it anyway, as its root).
pub fn end_skipping(skip: &[Obj]) -> Result<Summary, String> {
    #[cfg(target_os = "linux")]
    {
        end_with(&lean_obj::dynsym::object_slots(), skip)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let slots = own_slots();
        let slots: Vec<(&[u8], usize, usize)> = slots
            .iter()
            .map(|(n, a, w)| (n.as_bytes(), *a, *w))
            .collect();
        end_with(&slots, skip)
    }
}

/// spec 011 FR34: the exported data symbols named `l_…` of slean's own image that can be 8-byte
/// slots (8-aligned in a writable data section), each with its address and the word it holds now:
/// on macOS from the images' Mach-O symbol tables (their `__DATA` segment's symbols), on Windows
/// from the in-process symbol table (its entries in a writable data section). Linux reads its
/// ELF table's 8-byte objects instead (`dynsym::object_slots`).
#[cfg(not(target_os = "linux"))]
fn own_slots() -> Vec<(String, usize, usize)> {
    #[cfg(target_os = "macos")]
    let candidates: Vec<(String, usize)> = crate::macho_table()
        .data
        .iter()
        .map(|(a, n)| (n.clone(), *a as usize))
        .collect();
    #[cfg(windows)]
    let candidates: Vec<(String, usize)> = lean_obj::dynsym::own_symbols()
        .iter()
        .filter(|(_, n, data)| *data && n.starts_with("l_"))
        .map(|(a, n, _)| (n.clone(), *a))
        .collect();
    #[cfg(not(any(target_os = "macos", windows)))]
    let candidates: Vec<(String, usize)> = Vec::new();
    candidates
        .into_iter()
        .filter(|(_, a)| a % 8 == 0)
        .map(|(n, a)| {
            // SAFETY: `a` is an 8-aligned address in a data section of an image the process keeps
            // loaded (the executable's, or a library's it read the table of), whose page is mapped
            let w = unsafe { lean_obj::dynsym::slot_word(a) };
            (n, a, w)
        })
        .collect()
}

/// [`end_skipping`], the exported 8-byte slots given (name, address).
fn end_with(slots: &[(&[u8], usize, usize)], skip: &[Obj]) -> Result<Summary, String> {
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
    let changed: Vec<(Obj, Option<Obj>, Obj)> = rec
        .written
        .into_iter()
        .filter_map(|(cell, old)| {
            let now = LeanRef::<Obj>::new(cell.clone())?.get();
            (!old.as_ref().is_some_and(|o| o.ptr_eq(&now))).then_some((cell, old, now))
        })
        .collect();
    let wanted: HashSet<usize> = changed.iter().map(|(c, _, _)| c.addr()).collect();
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
    // each written cell's label (its global's symbol, or its `[init]` name), value before and now
    let (mut by_global, mut by_name) = (Vec::new(), Vec::new());
    for (cell, old, now) in changed {
        if let Some(sym) = globals.get(&cell.addr()) {
            let sym = std::str::from_utf8(sym).map_err(|e| e.to_string())?;
            by_global.push((LString::new(sym).into_obj(), old, now));
        } else if let Some(n) = by_value.get(&cell.addr()) {
            by_name.push((name_obj(n), old, now));
        } else {
            return Err(
                "an initializer wrote a reference cell no global or [init] value names".into(),
            );
        }
    }
    // spec 011 FR32: each cell the initializers wrote, by its label, for the registries a process's
    // several import closures must each see their own part of (`SLEAN_LOG=image-stats`)
    if slean_base::log("image-stats").is_some() {
        for (label, _, _) in &by_global {
            let label = LString::from_obj(label.clone());
            stats!("slean-image: initializers' cell {}", label.as_str());
        }
        for (label, _, _) in &by_name {
            stats!("slean-image: initializers' cell [init] {label:?}");
        }
    }
    // The objects the cells held before (the builtin initialization's): referred to, not kept
    // ([`Baseline`]); cell `i` is the `i`th of the globals' cells then the named ones.
    let roots: Vec<(u32, Obj)> = by_global
        .iter()
        .chain(&by_name)
        .enumerate()
        .filter_map(|(i, (_, old, _))| Some((i as u32, old.clone()?)))
        .collect();
    let t = std::time::Instant::now();
    let skip = skip_set(skip);
    *SKIPPED.lock().unwrap_or_else(|e| e.into_inner()) = skip.iter().copied().collect();
    let base = Baseline::build(&roots)?;
    let indexed_in = t.elapsed();
    let mut rw = Rewrite::new(&base, skip);
    // No walk for external objects here: through the initializers' interpreted closures the values
    // reach the whole environment (tens of millions of objects for Mathlib), which the image's
    // compactor walks once anyway. A value it cannot hold fails that save, which is then made
    // again without the `[init]` values holding one, or without the state ([`without_refused`]).
    let mut entries = |cells: Vec<(Obj, Option<Obj>, Obj)>| -> Result<Vec<Obj>, String> {
        cells
            .into_iter()
            .map(|(label, _, now)| rw.entry(label, &now))
            .collect()
    };
    let (cell_globals, cell_named) = (entries(by_global)?, entries(by_name)?);
    let mut named = Vec::new();
    for (n, o) in values.iter().filter(|(n, _)| !before.contains(&key(n))) {
        named.push(rw.entry(name_obj(n), o)?);
    }
    // each referred cell's shape, which a hit's own must have
    let cells_used: HashSet<u32> = base.index.values().map(|(c, _)| *c).collect();
    let shapes: Vec<Obj> = roots
        .iter()
        .filter(|(c, _)| cells_used.contains(c))
        .map(|(c, old)| pair(nat(*c as usize), nat(shape(old) as usize)))
        .collect();
    // spec 011 FR19: the Rust-side state the initializers wrote outside reference cells
    let rust: Vec<Obj> = lean_obj::init_snapshot::participants()
        .iter()
        .map(|p| {
            pair(
                LString::new(p.name).into_obj(),
                lean_obj::LScalarArray::<u8>::from_slice(&(p.save)()).into_obj(),
            )
        })
        .collect();
    let summary = Summary {
        globals: cell_globals.len(),
        named_cells: cell_named.len(),
        named: named.len(),
        rerun: 0,
        rust: rust.len(),
    };
    stats!(
        "slean-image: initializers' state: {} older objects indexed (in {:?}), {} newer objects walked, {} references to the older ones, {} copies, in {:?}",
        base.index.len(),
        indexed_in,
        rw.memo.len(),
        rw.patches.len(),
        rw.dirty.len(),
        t.elapsed()
    );
    let state = Obj::new_ctor(
        0,
        [
            LArray::from_vec(cell_globals).into_obj(),
            LArray::from_vec(cell_named).into_obj(),
            LArray::from_vec(named).into_obj(),
            // the `[init]` declarations left out, to run again on a hit ([`without_refused`])
            LArray::<Obj>::from_vec(Vec::new()).into_obj(),
            // the references to older objects, the copies a hit rebuilds, the cells' shapes
            LArray::from_vec(rw.patches).into_obj(),
            LArray::from_vec(rw.dirty).into_obj(),
            LArray::from_vec(shapes).into_obj(),
            // the Rust-side registries the initializers filled, each by its participant's name
            LArray::from_vec(rust).into_obj(),
        ],
        0,
    )
    .finish();
    *PENDING.lock().unwrap_or_else(|e| e.into_inner()) = Some(Shared::new(state));
    *CELL_WRITERS.lock().unwrap_or_else(|e| e.into_inner()) = Some(cell_writers);
    Ok(summary)
}

/// How many steps from the objects to skip [`skip_set`] reaches.
const SKIP_DEPTH: usize = 3;
/// The most objects [`skip_set`] gathers.
const SKIP_CAP: usize = 1 << 20;

/// The objects the walks of a recording skip: `roots` (the import's environment) and the objects
/// within [`SKIP_DEPTH`] steps of them ([`path_children`]), at most [`SKIP_CAP`]. The initializers'
/// interpreted closures hold the environments they ran in, earlier versions of the import's,
/// whose objects past their first levels it shares (its kernel environment's maps, its
/// extensions' states): a walk entering one stops there instead of covering the environment
/// (olean/db's control: 4.2 million objects walked, the budget's, with the final environment
/// alone skipped).
fn skip_set(roots: &[Obj]) -> HashSet<usize, std::hash::BuildHasherDefault<AddrHasher>> {
    let mut set: HashSet<usize, std::hash::BuildHasherDefault<AddrHasher>> = HashSet::default();
    let mut frontier: Vec<Obj> = roots
        .iter()
        .filter(|o| o.unbox().is_none())
        .cloned()
        .collect();
    set.extend(frontier.iter().map(|o| o.addr()));
    for _ in 0..SKIP_DEPTH {
        let mut next = Vec::new();
        for o in &frontier {
            for k in path_children(o) {
                if set.len() >= SKIP_CAP {
                    return set;
                }
                if k.unbox().is_none() && set.insert(k.addr()) {
                    next.push(k);
                }
            }
        }
        frontier = next;
    }
    set
}

/// The addresses the last recording skipped ([`skip_set`]), for the save's search of the values
/// holding an external object ([`without_refused`]): the import's environment, which the save's
/// root is, keeps them alive until then.
pub(crate) fn skipped() -> Vec<usize> {
    SKIPPED.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// The children of an object as the baseline's paths walk them: constructor and closure fields
/// and array elements. A reference cell's or a thunk's value is not followed: the recording may
/// have set or computed it (a hit's own differs), so such an object is a leaf.
fn path_children(o: &Obj) -> Vec<Obj> {
    use lean_obj::graph::Node;
    match lean_obj::graph::node(o) {
        Node::Ctor { fields, .. } => fields.to_vec(),
        Node::Array(xs) => xs.to_vec(),
        Node::Closure { fixed, .. } => fixed.to_vec(),
        _ => Vec::new(),
    }
}

/// spec 011 FR19: the objects that existed before the recording, as kept values reach them:
/// every object reachable from the value a written cell held before its first write, by address,
/// with that cell (its index among the state's cells: the globals', then the named ones) and the
/// field path from that value ([`path_children`]). The state refers to such an object instead of
/// holding it (a registry\'s older elements hold the builtin initialization\'s Rust closures, which
/// no image can hold), and a hit resolves the reference against its own cells, which its own
/// builtin initialization filled the same way.
#[derive(Default)]
struct Baseline {
    index: HashMap<usize, (u32, Vec<u32>), std::hash::BuildHasherDefault<AddrHasher>>,
}

/// The most objects a baseline indexes.
const BASELINE_BUDGET: usize = 1 << 22;
/// The most objects the rewrite of the kept values walks.
const REWRITE_BUDGET: usize = 1 << 22;

impl Baseline {
    fn build(roots: &[(u32, Obj)]) -> Result<Baseline, String> {
        let mut index: HashMap<usize, (u32, Vec<u32>), _> = HashMap::default();
        for (cell, root) in roots {
            let mut queue = std::collections::VecDeque::from([(root.clone(), Vec::new())]);
            while let Some((o, path)) = queue.pop_front() {
                if o.unbox().is_some() || index.contains_key(&o.addr()) {
                    continue;
                }
                if index.len() >= BASELINE_BUDGET {
                    return Err("the cells' older values reach too many objects".into());
                }
                for (i, k) in path_children(&o).into_iter().enumerate() {
                    let mut p = path.clone();
                    p.push(i as u32);
                    queue.push_back((k, p));
                }
                index.insert(o.addr(), (*cell, path));
            }
        }
        Ok(Baseline { index })
    }

    fn get(&self, o: &Obj) -> Option<&(u32, Vec<u32>)> {
        if o.unbox().is_some() {
            return None;
        }
        self.index.get(&o.addr())
    }
}

/// Kept values rewritten against a [`Baseline`]: each baseline object they reach replaced by a
/// placeholder (`box 0`) and a patch `(container, field, cell, path)`, the new objects leading to
/// one copied (each copy `dirty`: a hit rebuilds it), every other object kept as it is.
struct Rewrite<'a> {
    base: &'a Baseline,
    /// Objects kept as they are without being walked ([`skip_set`]).
    skip: HashSet<usize, std::hash::BuildHasherDefault<AddrHasher>>,
    /// Each object visited: its copy, or none when it needs none.
    memo: HashMap<usize, Option<Obj>, std::hash::BuildHasherDefault<AddrHasher>>,
    patches: Vec<Obj>,
    dirty: Vec<Obj>,
}

fn nat(n: usize) -> Obj {
    lean_obj::Nat::from_u64(n as u64).into_obj()
}

impl<'a> Rewrite<'a> {
    fn new(
        base: &'a Baseline,
        skip: HashSet<usize, std::hash::BuildHasherDefault<AddrHasher>>,
    ) -> Rewrite<'a> {
        Rewrite {
            base,
            skip,
            memo: HashMap::default(),
            patches: Vec::new(),
            dirty: Vec::new(),
        }
    }

    fn patch(&mut self, container: &Obj, field: usize, at: &(u32, Vec<u32>), print: u64) {
        let path: Vec<Obj> = at.1.iter().map(|&i| nat(i as usize)).collect();
        self.patches.push(
            Obj::new_ctor(
                0,
                [
                    container.clone(),
                    nat(field),
                    nat(at.0 as usize),
                    LArray::from_vec(path).into_obj(),
                    // the older object's fingerprint, which the hit's must have
                    nat(print as usize),
                ],
                0,
            )
            .finish(),
        );
    }

    /// `v` rewritten (a new value: `v` itself is not in the baseline): its copy when it reaches a
    /// baseline object, else `v`. Refused when an object to copy is not a constructor, array or
    /// closure (a reference cell, thunk or task between a kept value and an older object).
    fn value(&mut self, v: &Obj) -> Result<Obj, String> {
        let mut stack = vec![(v.clone(), false)];
        while let Some((o, expanded)) = stack.pop() {
            if o.unbox().is_some() || self.base.get(&o).is_some() {
                continue;
            }
            if !expanded {
                if self.memo.contains_key(&o.addr()) {
                    continue;
                }
                // provisional (a cycle through a reference cell is not followed twice)
                self.memo.insert(o.addr(), None);
                // an object to skip, or past the walk's budget: kept as it is (an older object it
                // reaches is then saved with it, or fails the save: never a wrong state)
                if self.skip.contains(&o.addr()) || self.memo.len() > REWRITE_BUDGET {
                    continue;
                }
                stack.push((o.clone(), true));
                for k in path_children(&o) {
                    if k.unbox().is_none() && !self.memo.contains_key(&k.addr()) {
                        stack.push((k, false));
                    }
                }
                continue;
            }
            let kids = path_children(&o);
            let mut patched = Vec::new();
            let mut changed = false;
            let fields: Vec<Obj> = kids
                .iter()
                .enumerate()
                .map(|(i, k)| {
                    if let Some(at) = self.base.get(k) {
                        patched.push((i, at.clone(), fingerprint(k)));
                        changed = true;
                        // a placeholder of its own: the image's compactor merges objects with
                        // identical bytes, and two copies holding only placeholders (the nodes of a
                        // rebuilt hash map holding older keys and values) would become one, their
                        // references then all resolved into that one
                        Obj::boxed(self.patches.len() + patched.len())
                    } else if let Some(Some(copy)) =
                        (k.unbox().is_none()).then(|| self.memo.get(&k.addr()).cloned().flatten())
                    {
                        changed = true;
                        copy
                    } else {
                        k.clone()
                    }
                })
                .collect();
            if !changed {
                continue;
            }
            let copy = lean_obj::graph::with_fields(&o, fields).ok_or(
                "a reference cell, thunk or task lies between a kept value and an older object",
            )?;
            for (i, at, print) in &patched {
                self.patch(&copy, *i, at, *print);
            }
            self.dirty.push(copy.clone());
            self.memo.insert(o.addr(), Some(copy));
        }
        Ok(match self.memo.get(&v.addr()) {
            Some(Some(copy)) => copy.clone(),
            _ => v.clone(),
        })
    }

    /// The entry `pair(label, v)`, `v` rewritten; `v` itself in the baseline is a patch of the
    /// pair's second field.
    fn entry(&mut self, label: Obj, v: &Obj) -> Result<Obj, String> {
        if let Some(at) = self.base.get(v).cloned() {
            // a placeholder of its own (see `value`)
            let p = pair(label, Obj::boxed(self.patches.len() + 1));
            self.patch(&p, 1, &at, fingerprint(v));
            self.dirty.push(p.clone());
            return Ok(p);
        }
        Ok(pair(label, self.value(v)?))
    }
}

/// spec 011 FR19: a fingerprint of `o` the same in every process running this binary: its kind,
/// constructor tag, scalar bytes, string bytes, scalar array, and its children's, two levels down
/// (no address: a closure's function is its arity, and a Rust closure without data's entry, its
/// first fixed argument, is its offset from a fixed point of the binary). A reference to an older
/// object resolves by position (a path from a cell's value), and the hit's object there must have
/// the fingerprint the saving process's had: a builtin initialization that built a registry in
/// another shape (another insertion order) would otherwise put another object in its place.
fn fingerprint(o: &Obj) -> u64 {
    use std::hash::{Hash, Hasher};
    fn go(o: &Obj, depth: u32, h: &mut std::hash::DefaultHasher) {
        use lean_obj::graph::Node;
        let kids: &[Obj] = match lean_obj::graph::node(o) {
            Node::Scalar(w) => {
                (0u8, w).hash(h);
                &[]
            }
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                (1u8, tag, fields.len(), scalars).hash(h);
                fields
            }
            Node::Array(xs) => {
                (2u8, xs.len()).hash(h);
                xs
            }
            Node::ScalarArray { elem, data } => {
                (3u8, elem, data).hash(h);
                &[]
            }
            Node::String(b) => {
                (4u8, b).hash(h);
                &[]
            }
            Node::Closure { fun, arity, fixed } => {
                (5u8, arity, fixed.len()).hash(h);
                // A Rust closure without data keeps its entry's address as its first fixed
                // argument (a boxed scalar), which moves between runs of this position-independent
                // binary: its offset from a fixed point of the binary instead (no addresses).
                match lean_obj::graph::unboxed_entry_offset(fun, fixed) {
                    Some(entry) => {
                        entry.hash(h);
                        &fixed[1..]
                    }
                    None => fixed,
                }
            }
            Node::Thunk(v) => {
                (6u8, v.is_some()).hash(h);
                &[]
            }
            Node::Ref(_) => {
                7u8.hash(h);
                &[]
            }
            Node::Opaque(t) => {
                (8u8, t).hash(h);
                &[]
            }
        };
        if depth > 0 {
            for k in kids {
                go(k, depth - 1, h);
            }
        }
    }
    let mut h = std::hash::DefaultHasher::new();
    go(o, 2, &mut h);
    // a boxed scalar's range
    h.finish() >> 2
}

/// The object at `path` from `root` ([`path_children`]), or why it is not there.
fn follow(root: &Obj, path: &[usize]) -> Result<Obj, String> {
    let mut o = root.clone();
    for &i in path {
        o = path_children(&o)
            .into_iter()
            .nth(i)
            .ok_or("an older object is not where the image found it")?;
    }
    Ok(o)
}

/// A hit's copy of a state object the save copied (`dirty`): its fields, each patched one the
/// resolved older object, each dirty one rebuilt, the others as the image holds them.
fn rebuild(
    root: &Obj,
    patches: &HashMap<usize, Vec<(usize, Obj)>>,
    dirty: &HashSet<usize>,
    memo: &mut HashMap<usize, Obj>,
) -> Result<Obj, String> {
    let mut stack = vec![(root.clone(), false)];
    while let Some((o, expanded)) = stack.pop() {
        if memo.contains_key(&o.addr()) {
            continue;
        }
        let kids = path_children(&o);
        if !expanded {
            stack.push((o.clone(), true));
            for k in kids {
                if k.unbox().is_none() && dirty.contains(&k.addr()) && !memo.contains_key(&k.addr())
                {
                    stack.push((k, false));
                }
            }
            continue;
        }
        let mut fields: Vec<Obj> = kids
            .iter()
            .map(|k| match k.unbox() {
                None if dirty.contains(&k.addr()) => {
                    memo.get(&k.addr()).cloned().unwrap_or_else(|| k.clone())
                }
                _ => k.clone(),
            })
            .collect();
        for (i, target) in patches.get(&o.addr()).into_iter().flatten() {
            *fields
                .get_mut(*i)
                .ok_or("a malformed initializers' state")? = target.clone();
        }
        let copy =
            lean_obj::graph::with_fields(&o, fields).ok_or("a malformed initializers' state")?;
        memo.insert(o.addr(), copy);
    }
    memo.get(&root.addr())
        .cloned()
        .ok_or_else(|| "a malformed initializers' state".into())
}

/// What a hit's cell value must look like for an image's references into it: an array's length,
/// a constructor's tag and field count, a closure's field count (0 for anything else).
fn shape(o: &Obj) -> u64 {
    use lean_obj::graph::Node;
    match lean_obj::graph::node(o) {
        Node::Array(xs) => (1 << 48) | xs.len() as u64,
        Node::Ctor { tag, fields, .. } => (2 << 48) | (u64::from(tag) << 16) | fields.len() as u64,
        Node::Closure { fixed, .. } => (3 << 48) | fixed.len() as u64,
        _ => 0,
    }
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
/// each object visited once (whether it reaches one is remembered), at most `budget` objects:
/// `None` when the budget ran out first. The objects at the addresses `skip` (the image's root,
/// the import's environment, which the initializers' interpreted closures hold: the image saves it
/// in any case) are not walked.
fn reaching_externals(state: &Obj, budget: usize, skip: &[usize]) -> Option<Vec<(usize, usize)>> {
    use lean_obj::graph::Node;
    use slean_rt::lean::LeanExternal;
    let c = state.ctor()?;
    // whether an object reaches an external object (false while its children are under way: a
    // cycle through a reference cell is not followed twice)
    let mut memo: HashMap<usize, bool, std::hash::BuildHasherDefault<AddrHasher>> =
        HashMap::default();
    for &a in skip {
        memo.insert(a, false);
    }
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
pub(crate) fn refused_entries(state: &Obj, budget: usize, skip: &[usize]) -> Vec<String> {
    let hits = reaching_externals(state, budget, skip).unwrap_or_default();
    hits.iter()
        .take(8)
        .map(|&(k, i)| entry_label(state, k, i))
        .collect()
}

/// spec 011 FR19: `state` without its `[init]` values that hold an external object (Mathlib's
/// `Std.Mutex.new` in Mathlib.Tactic.Linter.Header), their declarations recorded to run again on a
/// hit ([`take_rerun`]), and how many: `None` when no value holds one (the state as it is). Refused
/// (why) when a cell reaches an external object (a registry holding it), when such a declaration
/// also wrote a cell during the recording (running it again would write it twice), or when the
/// walk cannot tell. `skip`: as [`reaching_externals`].
pub(crate) fn without_refused(state: &Obj, skip: &[usize]) -> Result<Option<(Obj, usize)>, String> {
    let hits = reaching_externals(state, 1 << 22, skip)
        .ok_or("the values reach too many objects to find the external ones")?;
    if hits.is_empty() {
        return Ok(None);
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
    let field = |i: usize| {
        c.fields()
            .get(i)
            .cloned()
            .unwrap_or_else(|| LArray::<Obj>::from_vec(Vec::new()).into_obj())
    };
    let reduced = Obj::new_ctor(
        0,
        [
            c.field(0).clone(),
            c.field(1).clone(),
            LArray::from_vec(kept).into_obj(),
            LArray::from_vec(rerun).into_obj(),
            field(4),
            field(5),
            field(6),
            field(7),
        ],
        0,
    )
    .finish();
    Ok(Some((reduced, n)))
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
    // spec 011 FR34: without the ELF table (macOS, Windows), a global's slot by `dlsym`'s lookup
    // (on Windows, slean's in-process symbol table's)
    if lean_obj::dynsym::has_table() {
        restore_with(&|sym| lean_obj::dynsym::lookup(sym.as_bytes()))
    } else {
        restore_with(&|sym| {
            let c = std::ffi::CString::new(sym).ok()?;
            let a = lean_obj::dynsym::dlsym_addr(&c);
            (a != 0).then_some(a)
        })
    }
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
    // each entry: its pair (which a hit may have to rebuild), label and value as the image holds them
    let entries = |i: usize| -> Result<Vec<(Obj, Obj, Obj)>, String> {
        LArray::<Obj>::cast_ref(c.field(i))
            .iter()
            .map(|o| {
                let p = o.ctor().ok_or("a malformed initializers' state")?;
                Ok((o.clone(), p.field(0).clone(), p.field(1).clone()))
            })
            .collect()
    };
    let list = |i: usize| -> Vec<Obj> {
        c.fields()
            .get(i)
            .map(|f| LArray::<Obj>::cast_ref(f).as_slice().to_vec())
            .unwrap_or_default()
    };
    let malformed = || "a malformed initializers' state".to_string();
    let nat_of = |o: &Obj| o.unbox().ok_or_else(malformed);
    let name = |o: &Obj| obj_name(o).ok_or_else(|| "a malformed [init] name".to_string());
    // check: every global holds a cell, every named cell exists, no named value is stored yet
    let stored: HashMap<String, Obj> = init_values()
        .into_iter()
        .map(|(n, o)| (key(&n), o))
        .collect();
    let mut named = Vec::new();
    for (p, n, v) in entries(2)? {
        let n = name(&n)?;
        if stored.contains_key(&key(&n)) {
            return Err(format!(
                "{}: an [init] value is already stored",
                n.display_cpp()
            ));
        }
        named.push((n, p, v));
    }
    let mut cells = Vec::new();
    for (p, sym, v) in entries(0)? {
        let sym = LString::cast_ref(&sym).as_str().to_string();
        let addr = slot(&sym).ok_or_else(|| format!("no global {sym} in this binary"))?;
        // SAFETY: `sym` named an object global holding a reference cell in the process that saved
        // the image, a build of this binary (the image's key pins it), whose builtin
        // initialization put the same kind of value there.
        let cell = unsafe { lean_obj::dynsym::slot_obj(addr) }
            .and_then(LeanRef::<Obj>::new)
            .ok_or_else(|| format!("{sym} holds no reference cell"))?;
        cells.push((cell, p, v));
    }
    let named_cells = entries(1)?;
    for (p, n, v) in &named_cells {
        let n = name(n)?;
        let cell = stored
            .get(&key(&n))
            .cloned()
            .and_then(LeanRef::<Obj>::new)
            .ok_or_else(|| format!("{}: no [init] reference cell", n.display_cpp()))?;
        cells.push((cell, p.clone(), v.clone()));
    }
    // the references to older objects, resolved against this process's own cell values (read
    // before any is written): each referred cell must have the shape the image saw
    let current: Vec<Obj> = cells.iter().map(|(cell, _, _)| cell.get()).collect();
    for s in list(6) {
        let s = s.ctor().ok_or_else(malformed)?;
        let (i, code) = (nat_of(s.field(0))?, nat_of(s.field(1))?);
        let now = current.get(i).ok_or_else(malformed)?;
        if shape(now) != code as u64 {
            return Err(format!(
                "cell {i} does not hold what the image's process held"
            ));
        }
    }
    let mut patches: HashMap<usize, Vec<(usize, Obj)>> = HashMap::new();
    for p in list(4) {
        let p = p.ctor().ok_or_else(malformed)?;
        let (field, i) = (nat_of(p.field(1))?, nat_of(p.field(2))?);
        let path: Vec<usize> = LArray::<Obj>::cast_ref(p.field(3))
            .iter()
            .map(nat_of)
            .collect::<Result<_, _>>()?;
        let target = follow(current.get(i).ok_or_else(malformed)?, &path)?;
        // the object there must be the one the saving process referred to (its fingerprint)
        let print = p.fields().get(4).ok_or_else(malformed)?;
        if fingerprint(&target) as usize != nat_of(print)? {
            return Err(format!(
                "an older object differs from the image's (cell {i}, path {path:?})"
            ));
        }
        patches
            .entry(p.field(0).addr())
            .or_default()
            .push((field, target));
    }
    let dirty: HashSet<usize> = list(5).iter().map(|o| o.addr()).collect();
    let mut memo = HashMap::new();
    let mut value_of = |p: &Obj, v: &Obj| -> Result<Obj, String> {
        if dirty.contains(&p.addr()) {
            let p = rebuild(p, &patches, &dirty, &mut memo)?;
            Ok(p.ctor().ok_or_else(malformed)?.field(1).clone())
        } else if v.unbox().is_none() && dirty.contains(&v.addr()) {
            rebuild(v, &patches, &dirty, &mut memo)
        } else {
            Ok(v.clone())
        }
    };
    let named: Vec<(Name, Obj)> = named
        .into_iter()
        .map(|(n, p, v)| Ok((n, value_of(&p, &v)?)))
        .collect::<Result<_, String>>()?;
    let cells: Vec<(LeanRef<Obj>, Obj)> = cells
        .into_iter()
        .map(|(cell, p, v)| Ok((cell, value_of(&p, &v)?)))
        .collect::<Result<_, String>>()?;
    // the declarations whose values were left out (an external object), run again by the caller
    let rerun: Vec<Obj> = match c.fields().get(3) {
        Some(r) => LArray::<Obj>::cast_ref(r).as_slice().to_vec(),
        None => Vec::new(),
    };
    for r in &rerun {
        name(r)?;
    }
    // the Rust-side registries, put back last before the writes: a participant missing here or
    // refusing its bytes refuses the restore (the initializers then run)
    let registered = lean_obj::init_snapshot::participants();
    let mut rust = Vec::new();
    for e in list(7) {
        let p = e.ctor().ok_or_else(malformed)?;
        let n = LString::cast_ref(p.field(0)).as_str().to_string();
        let part = *registered
            .iter()
            .find(|q| q.name == n)
            .ok_or_else(|| format!("no participant {n} in this process"))?;
        rust.push((part, p.field(1).clone()));
    }
    for (part, bytes) in &rust {
        if !(part.restore)(lean_obj::LScalarArray::<u8>::cast_ref(bytes).as_slice()) {
            return Err(format!("{}: its saved state was refused", part.name));
        }
    }
    // write
    let summary = Summary {
        globals: cells.len() - named_cells.len(),
        named_cells: named_cells.len(),
        named: named.len(),
        rerun: rerun.len(),
        rust: rust.len(),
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

    /// An object an image cannot hold, as Rust code is (Mathlib's `Std.Mutex.new`, Lean's
    /// `envExtensionsRef` entries): an external object of a class with no compaction. A closure of
    /// a plain Rust function is no longer one: `Closure::from_fn` makes it an ordinary Lean
    /// closure (spec 003 FR13).
    fn external_object() -> Obj {
        struct Opaque;
        impl lean_obj::external::ExternalValue for Opaque {}
        lean_obj::external::ExternalClass::<Opaque>::of().wrap(Opaque)
    }

    fn cell_value(c: &LeanRef<Obj>) -> Option<usize> {
        c.get().unbox()
    }

    /// spec 011 FR19: a recording keeps the cells written (named by the global holding them) and
    /// the `[init]` values stored meanwhile; a restore refuses, writing nothing, when a value is
    /// stored already, and otherwise writes each cell back.
    #[test]
    fn the_initializers_state_names_and_restores_what_they_changed() {
        // a state of one global holding a plain value
        let state_of_plain = || {
            let global = pair(LString::new("l_test_initRef").into_obj(), Obj::boxed(8));
            let empty = || LArray::<Obj>::from_vec(Vec::new()).into_obj();
            Obj::new_ctor(
                0,
                [
                    LArray::from_vec(vec![global]).into_obj(),
                    empty(),
                    empty(),
                    empty(),
                ],
                0,
            )
            .finish()
        };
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
        let summary = end_with(&slots, &[]).unwrap();
        assert_eq!(
            summary,
            Summary {
                globals: 1,
                named_cells: 0,
                named: 1,
                rerun: 0,
                rust: lean_obj::init_snapshot::participants().len(),
            }
        );
        let state = take_pending().expect("a state kept");

        // a hit in a process where the value is already stored: refused, nothing written
        cell.set(Obj::boxed(1));
        set_loaded(Some(state));
        let why = restore_with(&lookup).unwrap_err();
        assert!(why.contains("already stored"), "{why}");
        assert_eq!(cell_value(&cell), Some(1), "a refusal writes nothing");

        // a Rust-side registry an initializer fills (a participant): saved with the state, put back
        // on a hit; refusing its bytes refuses the restore, nothing written
        static BITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        static REFUSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
        lean_obj::init_snapshot::participate(lean_obj::init_snapshot::Participant {
            name: "test.bits",
            save: || BITS.load(Ordering::SeqCst).to_le_bytes().to_vec(),
            restore: |b| match <[u8; 8]>::try_from(b) {
                Ok(a) if !REFUSE.load(Ordering::SeqCst) => {
                    BITS.fetch_or(u64::from_le_bytes(a), Ordering::SeqCst);
                    true
                }
                _ => false,
            },
        });
        assert!(begin());
        cell.set(Obj::boxed(6));
        BITS.fetch_or(0b101, Ordering::SeqCst);
        assert!(end_with(&slots, &[]).unwrap().rust >= 1);
        let state = take_pending().unwrap();
        (BITS.store(0, Ordering::SeqCst), cell.set(Obj::boxed(1)));
        REFUSE.store(true, Ordering::SeqCst);
        set_loaded(Some(state.clone()));
        let why = restore_with(&lookup).unwrap_err();
        assert!(
            why.contains("test.bits: its saved state was refused"),
            "{why}"
        );
        assert_eq!(cell_value(&cell), Some(1), "a refusal writes nothing");
        REFUSE.store(false, Ordering::SeqCst);
        set_loaded(Some(state));
        assert!(restore_with(&lookup).unwrap().rust >= 1);
        assert_eq!(BITS.load(Ordering::SeqCst), 0b101, "put back");
        assert_eq!(cell_value(&cell), Some(6));

        // a recording with no new value: restored in full
        assert!(begin());
        cell.set(Obj::boxed(3));
        assert_eq!(end_with(&slots, &[]).unwrap().named, 0);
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
        assert!(end_with(&slots, &[]).unwrap_err().contains("names"));
        assert!(take_pending().is_none());

        // a value holding a finished task (as an interpreted closure holds the environment it ran
        // in): kept, the task by value
        assert!(begin());
        let task = lean_obj::LTask::pure(Obj::boxed(4)).into_obj();
        cell.set(Obj::new_ctor(0, [task], 0).finish());
        assert!(end_with(&slots, &[]).is_ok());
        assert!(take_pending().is_some());

        // a value holding an external object, two objects deep: kept by the recording (no walk of
        // the values, which reach the whole environment); the save then fails on it and names the
        // entry
        assert!(begin());
        let rust = Obj::new_ctor(0, [external_object()], 0).finish();
        cell.set(Obj::new_ctor(0, [Obj::boxed(7), rust], 0).finish());
        assert!(end_with(&slots, &[]).is_ok());
        let state = take_pending().unwrap();
        assert_eq!(
            refused_entries(&state, 1 << 20, &[]),
            vec!["l_test_initRef".to_string()]
        );
        // a state whose values hold no external object is kept as it is
        assert!(without_refused(&state_of_plain(), &[]).unwrap().is_none());
        // within a visit budget too small to reach the external object (two objects above it):
        // nothing named
        assert!(refused_entries(&state, 2, &[]).is_empty());
        // a cell holding one cannot be left out
        let why = without_refused(&state, &[]).unwrap_err();
        assert!(why.contains("the cell l_test_initRef"), "{why}");

        // the initializers that wrote cells are known to the save (a recording's producers)
        assert!(begin());
        lean_obj::init_snapshot::producing("Test.registrar", || cell.set(Obj::boxed(8)));
        end_with(&slots, &[]).unwrap();
        let writers = CELL_WRITERS.lock().unwrap().clone().unwrap();
        assert_eq!(writers, HashSet::from(["Test.registrar".to_string()]));
        take_pending().unwrap();

        // an `[init]` value holding an external object (Mathlib's `Std.Mutex.new`), whose declaration
        // wrote no cell: left out of the state, its declaration run again on a hit
        let external = || {
            let rust = external_object();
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
            refused_entries(&state, 1 << 20, &[]),
            vec!["Test.mutexValue".to_string()]
        );
        let (reduced, n) = without_refused(&state, &[]).unwrap().unwrap();
        assert_eq!(n, 1);
        cell.set(Obj::boxed(1));
        set_loaded(Some(reduced));
        let s = restore_with(&lookup).unwrap();
        assert_eq!((s.globals, s.named, s.rerun), (1, 0, 1));
        assert_eq!(cell_value(&cell), Some(8));
        let rerun: Vec<String> = take_rerun().iter().map(key).collect();
        assert_eq!(rerun, vec!["Test.mutexValue".to_string()]);
        assert!(take_rerun().is_empty(), "taken once");

        // the image's root (the environment the interpreted closures hold) is not walked: a value
        // holding it and an external object is named within a budget the root alone would exhaust
        let env_like = LArray::from_vec(
            (0..64)
                .map(|i| Obj::new_ctor(0, [Obj::boxed(i)], 0).finish())
                .collect(),
        )
        .into_obj();
        let both = Obj::new_ctor(0, [env_like.clone(), external()], 0).finish();
        let with_root = state_of(vec![pair(name_obj(&held), both)]);
        assert!(
            refused_entries(&with_root, 16, &[]).is_empty(),
            "the root exhausts the budget"
        );
        assert_eq!(
            refused_entries(&with_root, 16, &[env_like.addr()]),
            vec!["Test.mutexValue".to_string()]
        );

        // such a declaration that also wrote a cell: refused (running it again would write twice)
        *CELL_WRITERS.lock().unwrap() = Some(HashSet::from(["Test.mutexValue".to_string()]));
        let why = without_refused(&state, &[]).unwrap_err();
        assert!(why.contains("wrote reference cells"), "{why}");

        // a registry the builtin initialization filled with Rust closures (envExtensionsRef), which an
        // initializer appends to: the state refers to the older elements instead of holding them, and a
        // hit resolves the references against its own registry
        let rust = |i: usize| {
            let f = external_object();
            Obj::new_ctor(0, [Obj::boxed(i), f], 0).finish()
        };
        let registry = |n: usize| LArray::from_vec((0..n).map(rust).collect::<Vec<_>>()).into_obj();
        cell.set(registry(2));
        assert!(begin());
        let ext = Obj::new_ctor(0, [Obj::boxed(2), Obj::boxed(9)], 0).finish();
        cell.modify(|v| {
            let mut xs = LArray::<Obj>::from_obj(v).as_slice().to_vec();
            xs.push(ext.clone());
            LArray::from_vec(xs).into_obj()
        });
        end_with(&slots, &[]).unwrap();
        let state = take_pending().unwrap();
        assert!(
            refused_entries(&state, 1 << 20, &[]).is_empty(),
            "no Rust closure kept"
        );
        // a hit: its own builtin registry, other objects of the same shape
        let own = registry(2);
        cell.set(own.clone());
        set_loaded(Some(state.clone()));
        assert_eq!(restore_with(&lookup).unwrap().globals, 1);
        let now = LArray::<Obj>::from_obj(cell.get());
        let own = LArray::<Obj>::from_obj(own);
        assert_eq!(now.len(), 3);
        assert!(
            now.as_slice()[0].ptr_eq(&own.as_slice()[0])
                && now.as_slice()[1].ptr_eq(&own.as_slice()[1])
        );
        assert_eq!(now.as_slice()[2].ctor().unwrap().field(1).unbox(), Some(9));
        // a hit whose registry differs (another length): refused, nothing written
        cell.set(registry(3));
        set_loaded(Some(state.clone()));
        let why = restore_with(&lookup).unwrap_err();
        assert!(why.contains("does not hold"), "{why}");
        assert_eq!(LArray::<Obj>::from_obj(cell.get()).len(), 3);
        // copies that hold only older objects (a rebuilt hash map's nodes holding older keys and
        // values) get placeholders of their own: the image's compactor merges objects with
        // identical bytes, which would make them one object whose references all resolve alike
        let pair_of = |n: usize| {
            let (a, b) = (rust(n), rust(n + 1));
            (
                LArray::from_vec(vec![a.clone(), b.clone()]).into_obj(),
                a,
                b,
            )
        };
        let (old, a, b) = pair_of(0);
        cell.set(old);
        assert!(begin());
        cell.set(
            LArray::from_vec(vec![
                Obj::new_ctor(0, [a], 0).finish(),
                Obj::new_ctor(0, [b], 0).finish(),
            ])
            .into_obj(),
        );
        end_with(&slots, &[]).unwrap();
        let held = take_pending().unwrap();
        let dirty = LArray::<Obj>::cast_ref(held.ctor().unwrap().field(5));
        let marks: HashSet<Option<usize>> = dirty
            .iter()
            .filter_map(|d| d.ctor().filter(|c| c.fields().len() == 1))
            .map(|c| c.field(0).unbox())
            .collect();
        assert_eq!(marks.len(), 2, "two copies, two placeholders: {marks:?}");
        cell.set(registry(2));

        // a hit whose registry holds another object where the image referred to one (a builtin
        // initialization in another order): refused by the fingerprints, nothing written
        let other = LArray::from_vec(vec![Obj::new_ctor(0, [Obj::boxed(5)], 0).finish(), rust(1)]);
        cell.set(other.into_obj());
        set_loaded(Some(state));
        let why = restore_with(&lookup).unwrap_err();
        assert!(why.contains("an older object differs"), "{why}");
        assert_eq!(
            LArray::<Obj>::from_obj(cell.get()).len(),
            2,
            "nothing written"
        );

        // a map update (Std.HashMap's buckets): a new bucket list whose tail is an older one, beside
        // older buckets: the new nodes are copied, the older ones referred to
        let map = |b0: Obj, b1: Obj| {
            Obj::new_ctor(
                0,
                [Obj::boxed(2), LArray::from_vec(vec![b0, b1]).into_obj()],
                0,
            )
            .finish()
        };
        let bucket = |k: usize, tail: Obj| Obj::new_ctor(1, [rust(k), tail], 0).finish();
        cell.set(map(bucket(0, Obj::boxed(0)), bucket(1, Obj::boxed(0))));
        assert!(begin());
        cell.modify(|m| {
            let c = m.ctor().unwrap();
            let bs = LArray::<Obj>::cast_ref(c.field(1)).as_slice().to_vec();
            let fresh = Obj::new_ctor(1, [Obj::boxed(7), bs[1].clone()], 0).finish();
            map(bs[0].clone(), fresh)
        });
        end_with(&slots, &[]).unwrap();
        let state = take_pending().unwrap();
        assert!(
            refused_entries(&state, 1 << 20, &[]).is_empty(),
            "no Rust closure kept"
        );
        let (o0, o1) = (bucket(0, Obj::boxed(0)), bucket(1, Obj::boxed(0)));
        cell.set(map(o0.clone(), o1.clone()));
        set_loaded(Some(state));
        restore_with(&lookup).unwrap();
        let m = cell.get();
        let bs = LArray::<Obj>::cast_ref(m.ctor().unwrap().field(1))
            .as_slice()
            .to_vec();
        assert!(bs[0].ptr_eq(&o0));
        let fresh = bs[1].ctor().unwrap();
        assert_eq!(fresh.field(0).unbox(), Some(7));
        assert!(fresh.field(1).ptr_eq(&o1));

        // an earlier version of the environment (an interpreted closure's), sharing an object two
        // steps below the skipped one, is walked down to that object only
        let shared = Obj::new_ctor(0, [registry(1)], 0).finish();
        let final_env =
            Obj::new_ctor(0, [Obj::new_ctor(0, [shared.clone()], 0).finish()], 0).finish();
        let set = skip_set(std::slice::from_ref(&final_env));
        assert!(set.contains(&shared.addr()) && set.contains(&final_env.addr()));
        let earlier =
            Obj::new_ctor(0, [Obj::new_ctor(0, [shared.clone()], 0).finish()], 0).finish();
        let empty = Baseline::default();
        let mut rw = Rewrite::new(&empty, set);
        rw.value(&earlier).unwrap();
        assert!(rw.memo.contains_key(&shared.addr()), "met");
        assert_eq!(
            rw.memo.len(),
            3,
            "earlier, its field and the shared object, not below it"
        );

        // an object the importer names to skip (its environment, which the interpreted closures hold)
        // is kept as it is, not walked: an older object behind it is not referred to
        let patches = |state: &Obj| LArray::<Obj>::cast_ref(state.ctor().unwrap().field(4)).len();
        let older = registry(1);
        cell.set(older.clone());
        let env_like = Obj::new_ctor(
            0,
            [LArray::<Obj>::from_obj(older.clone()).as_slice()[0].clone()],
            0,
        )
        .finish();
        for (skip, refs) in [(vec![], 1), (vec![env_like.clone()], 0)] {
            assert!(begin());
            cell.set(Obj::new_ctor(0, [env_like.clone(), Obj::boxed(3)], 0).finish());
            end_with(&slots, &skip).unwrap();
            assert_eq!(
                patches(&take_pending().unwrap()),
                refs,
                "skipping {}",
                skip.len()
            );
            cell.set(older.clone());
        }
    }

    /// spec 011 FR19: a fingerprint has no addresses: a Rust closure without data, whose first
    /// fixed argument is its entry's address (`Closure::from_fn_with`), fingerprints the same in
    /// another run of this binary, whose code is mapped elsewhere (the hit of an image whose
    /// initializers' state refers to `Lean.Compiler.LCNF.mkOrderedDeclSetExt`'s extension declined
    /// for that reason, Dec 17).
    #[test]
    fn a_closure_fingerprint_is_the_same_in_every_run() {
        const CHILD: &str = "INIT_STATE_FINGERPRINT_CHILD";
        let print = || {
            let c = lean_obj::closure::Closure::from_fn_with([Obj::boxed(7)], 1, |caps, _| {
                caps[0].clone()
            });
            (
                fingerprint(&c.into_obj()),
                fingerprint as fn(&Obj) -> u64 as usize,
            )
        };
        if std::env::var_os(CHILD).is_some() {
            let (f, code) = print();
            println!("fingerprint {f} {code}");
            return;
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "init_state::tests::a_closure_fingerprint_is_the_same_in_every_run",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        let line = text
            .lines()
            .find_map(|l| l.strip_prefix("fingerprint "))
            .unwrap_or_else(|| panic!("the child printed no fingerprint: {text}"));
        let mut words = line.split_whitespace().map(|w| w.parse::<usize>().unwrap());
        let (child, child_code) = (words.next().unwrap(), words.next().unwrap());
        let (here, code) = print();
        assert_eq!(
            child as u64, here,
            "the same closure fingerprints otherwise in another run (code at {child_code:#x} there, {code:#x} here)"
        );
    }
}
