//! Live Lean objects as an object graph for slean-olean's compactor (`object_compactor`'s view of
//! the heap, lean4 `src/runtime/compact.cpp`).

use crate::RegionView;
use slean_olean::writer::{Child, Node, ObjGraph, Shared};
use slean_olean::{Error, Result};
use slean_os::late::is_late;
use slean_rt::lean::*;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The objects reachable from a root, with the regions whose objects are referenced rather
/// than copied (sorted by `begin`).
pub struct LiveGraph<'a> {
    pub deps: &'a [RegionView],
    /// The replacements written for external objects (see [`Replacements`]).
    pub replacements: &'a Replacements,
    /// How many references to pack-built objects it wrote ([`PACK_REF_HOOK`]).
    pub pack_refs: &'a std::cell::Cell<u64>,
    /// The data of the module whose file is written, by the addresses of what each official file has: whoever hears of an object that a function goes
    /// through hears of all that these hold, and not of themselves (`slean_rt::observe::goes_through`). None for other files.
    pub module: &'a [usize],
}

/// spec 017 FR54: the mark of a region word that refers to an object a pack's row builds (a
/// snapshot of an environment imported from module packs, whose objects lie in no region): above
/// any address a process maps (non-canonical on x86-64 and aarch64), 8-byte aligned (no scalar).
pub const PACK_REF_MARK: u64 = 0xFF80_0000_0000_0000;

/// The word that refers to row `row` of table `table` of the `dep`-th pack the region's reader
/// is given: `MARK | dep << 39 | table << 35 | row << 3`.
pub fn pack_ref(dep: u16, table: u8, row: u32) -> u64 {
    PACK_REF_MARK | (dep as u64) << 39 | ((table & 0xF) as u64) << 35 | (row as u64) << 3
}

/// The (pack index, table, row) a region word refers to, if it is a pack reference ([`pack_ref`]).
pub fn pack_ref_parts(w: u64) -> Option<(u16, u8, u32)> {
    (w & PACK_REF_MARK == PACK_REF_MARK && w & 7 == 0).then(|| {
        (
            ((w >> 39) & 0xFFFF) as u16,
            ((w >> 35) & 0xF) as u8,
            ((w >> 3) & 0xFFFF_FFFF) as u32,
        )
    })
}

/// spec 017 FR54: the reference a compactor writes for the persistent object at an address, when a
/// pack's row built it and the region may refer to that pack (slean-lean's `pack_read`, during a
/// snapshot's save): [`pack_ref`]'s word.
static PACK_REF_HOOK: slean_base::sync::OnceLock<fn(usize) -> Option<u64>> =
    slean_base::sync::OnceLock::new();

/// Sets the hook a compactor asks whether an object is a pack row's ([`PACK_REF_HOOK`]).
pub fn set_pack_ref_hook(hook: fn(usize) -> Option<u64>) {
    let _ = PACK_REF_HOOK.set(hook);
}

/// The replacements of the external objects met so far (spec 003 FR15), by the external's
/// address: made once per external, and held as long as the compactor that wrote them, whose
/// table keys objects by address across the parts of a file.
pub type Replacements =
    std::cell::RefCell<slean_base::hash::table::FxHashMap<usize, lean_obj::Shared<lean_obj::Obj>>>;

/// Runs what may call a program's code, and gives back the error that this raises.
type Catch = fn(&mut dyn FnMut()) -> Result<(), String>;

/// spec 010 FR112: how a thunk without a value gets one ([`thunk_value`]), in a process that runs Lean code: stock Lean writes a file in a
/// `catch`, so an error that the thunk's code raises is the file's.
static CATCH: slean_base::sync::OnceLock<Catch> = slean_base::sync::OnceLock::new();

/// Sets [`CATCH`].
pub fn set_catch(catch: Catch) {
    let _ = CATCH.set(catch);
}

/// The value of the thunk `o`, which is made now if there's none yet.
///
/// # Safety
/// `o` is a live thunk.
unsafe fn thunk_value(o: *mut lean_object) -> Result<*mut lean_object> {
    // SAFETY: the caller's.
    let value = unsafe {
        (*lean_to_thunk(slean_rt::session::thunk_of(o)))
            .m_value
            .load(Ordering::Acquire)
    };
    let Some(catch) = CATCH.get().filter(|_| value.is_null()) else {
        // SAFETY: the caller's.
        return Ok(unsafe { lean_thunk_get(o) });
    };
    let mut value = std::ptr::null_mut();
    // SAFETY: the caller's.
    catch(&mut || value = unsafe { lean_thunk_get(o) }).map_err(Error::Raised)?;
    Ok(value)
}

/// Whether the snapshot that's written refers to the object at `addr` ([`PACK_REF_HOOK`]).
fn refers_to(addr: usize) -> bool {
    PACK_REF_HOOK.get().is_some_and(|h| h(addr).is_some())
}

impl LiveGraph<'_> {
    /// The object being compacted as the graph's root.
    ///
    /// # Safety
    /// `o` is a live object, a scalar or one with a readable header.
    pub unsafe fn root(&self, o: *mut lean_object) -> Child<usize> {
        // SAFETY: the caller's.
        let is_closure = !lean_is_scalar(o) && unsafe { lean_ptr_tag(o) } == LeanClosure;
        match lean_is_scalar(o) {
            true => Child::Scalar(o as usize as u64),
            false => (is_closure.then(|| self.closure(o as usize)).flatten())
                .unwrap_or(Child::Obj(o as usize)),
        }
    }

    /// spec 015 FR86: what the closure at `addr` is written as, if it stands for another.
    fn closure(&self, addr: usize) -> Option<Child<usize>> {
        let mut reps = self.replacements.borrow_mut();
        let r = match reps.entry(addr) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(lean_obj::Shared::new(lean_obj::states::stands_for(addr)?))
            }
        };
        Some(Child::Obj(r.get().addr()))
    }

    /// The child at `o`, an external object with a replacement (`lean_obj::external`) being
    /// that replacement, written in the external's place; an empty array that stands for
    /// deferred entries ([`with_entries`](slean_rt::object::with_entries)), with those entries.
    fn child(&self, o: *mut lean_object) -> Child<usize> {
        if lean_is_scalar(o) {
            return Child::Scalar(o as usize as u64);
        }
        // (what a file has that nobody may have read yet, spec 017 FR83: a snapshot that refers to its row reads nothing of it)
        if is_late(o.addr()) && refers_to(o.addr()) {
            return Child::Obj(o.addr());
        }
        // SAFETY: `o` is a live object reachable from the root being compacted (its header is
        // readable, and an array's size).
        let (tag, empty_array) = unsafe {
            let tag = lean_ptr_tag(o);
            (tag, tag == LeanArray && array_size(o) == 0)
        };
        if empty_array {
            // spec 017 FR54: an empty array a snapshot refers to (a module's deferred entries, by
            // their row) is written as that reference ([`LiveGraph::external`]), its entries
            // never built.
            if !refers_to(o.addr()) {
                // SAFETY: a live array.
                unsafe { slean_rt::object::with_entries(o) };
            }
        }
        if tag == LeanClosure {
            return self.closure(o as usize).unwrap_or(Child::Obj(o as usize));
        }
        if tag != LeanExternal {
            return Child::Obj(o as usize);
        }
        self.replacement(o).unwrap_or(Child::Obj(o as usize))
    }

    /// The replacement of the external object `o`, if its value gives one.
    fn replacement(&self, o: *mut lean_object) -> Option<Child<usize>> {
        let mut reps = self.replacements.borrow_mut();
        let r = match reps.entry(o as usize) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                // SAFETY: `o` is a live object reachable from the root being compacted, alive
                // for the call.
                let r = unsafe { lean_obj::external::compact_as_raw(o) }?;
                e.insert(lean_obj::Shared::new(r))
            }
        };
        let r = r.get();
        Some(if r.is_scalar() {
            Child::Scalar(r.addr() as u64)
        } else {
            Child::Obj(r.addr())
        })
    }
}

fn err(m: impl Into<String>) -> Error {
    Error::Corrupt(m.into())
}

/// The object `o` of the kind `tag`, `child` saying what each that it holds is. `None` where that can't say it, and for a kind whose objects do
/// or hold more than what's in them: a thunk, a task, a promise, a cell, a closure, an external object.
///
/// # Safety
/// `o` is a live object of that kind, that nobody writes into while this reads it.
#[allow(non_upper_case_globals)]
unsafe fn plain_node<'a>(
    o: *mut lean_object,
    tag: u8,
    mut child: impl FnMut(*mut lean_object) -> Option<Child<usize>>,
) -> Result<Option<Node<'a, usize>>> {
    // SAFETY: the caller's word. Each kind's words and bytes are read as its layout has them.
    unsafe {
        Ok(match tag {
            0..=LeanMaxCtorTag => {
                let n = lean_ctor_num_objs(o);
                let own = slean_rt::object::own_fields(o);
                let fields: Option<_> = (0..own).map(|i| child(lean_ctor_get(o, i))).collect();
                let size = lean_object_byte_size(o);
                let start = 8 + 8 * n as usize;
                if size < start {
                    return Err(err(format!("constructor of {size} bytes with {n} fields")));
                }
                let scalars = std::slice::from_raw_parts((o as *const u8).add(start), size - start);
                fields.map(|fields| Node::Ctor {
                    tag: slean_rt::object::own_tag(o),
                    fields,
                    scalars,
                })
            }
            LeanArray => {
                let p = lean_array_cptr(o);
                let elements: Option<_> = (0..array_size(o)).map(|i| child(*p.add(i))).collect();
                elements.map(Node::Array)
            }
            LeanScalarArray => {
                let elem = lean_sarray_elem_size(o);
                let n = lean_sarray_size(o);
                let data = std::slice::from_raw_parts(lean_sarray_cptr(o), n * elem as usize);
                Some(Node::ScalarArray(elem as u8, data))
            }
            LeanString => {
                let sz = lean_string_size(o);
                let bytes = std::slice::from_raw_parts(lean_string_cstr(o), sz - 1);
                // (spec 010 FR85: whoever imports the file would refuse all of it)
                if string_may_be_no_text(o) && std::str::from_utf8(bytes).is_err() {
                    return Err(err("a string that is no UTF-8 cannot be written to a file"));
                }
                Some(Node::String(bytes, lean_string_len(o) as u64))
            }
            LeanMPZ => {
                let m = &*(o as *const mpz_object);
                let n = m.m_size.unsigned_abs() as usize;
                let limbs = std::slice::from_raw_parts(m.m_digits, n).to_vec();
                Some(Node::Mpz(m.m_size < 0, limbs))
            }
            _ => None,
        })
    }
}

/// How many elements the array `o` has: all of them are there. (Another thread may give an empty one its elements meanwhile, once:
/// `LArray::fill`.)
///
/// # Safety
/// `o` is a live array.
unsafe fn array_size(o: *mut lean_object) -> usize {
    // SAFETY: a word of the array (the caller's), that is only written by an atomic store while other threads have the array.
    let size = unsafe { AtomicUsize::from_ptr(std::ptr::addr_of_mut!((*lean_to_array(o)).m_size)) };
    size.load(Ordering::Acquire)
}

/// Whether nobody has the object at `id` but what led to it: its count is 1, or -1 where other threads may have it.
fn held_once(id: usize) -> bool {
    // SAFETY: a live object, reachable from the root being compacted.
    let count = unsafe { lean_internal_get_rc(id as *mut lean_object) };
    matches!(count, 1 | -1)
}

/// The objects as several threads read them at once, while the one that asked for the file waits for them (spec 017 FR85). None of them is
/// written meanwhile: a count is one atomic word, and a thunk's or a task's value stays once it's there. What asks one of this module's hooks
/// or runs a program's code is left to the one thread: an empty array that may stand for entries, an external object, a closure, a thunk or a
/// task without its value; and so is an object of which somebody hears (spec 043 FR34). So is what can change: a cell, a promise.
struct SeenByAll;

impl Shared for SeenByAll {
    type Id = usize;

    fn size(&self, id: usize) -> usize {
        let o = id as *mut lean_object;
        // SAFETY: a live object, reachable from the root being compacted. Its header and its count of elements are written by nobody.
        let size = unsafe {
            match lean_ptr_tag(o) {
                0..=LeanMaxCtorTag => lean_object_byte_size(o),
                LeanArray => 24 + 8 * array_size(o),
                LeanScalarArray => 24 + lean_sarray_size(o) * lean_sarray_elem_size(o) as usize,
                LeanString => 32 + lean_string_size(o),
                LeanMPZ => 24 + 8 * (*(o as *const mpz_object)).m_size.unsigned_abs() as usize,
                _ => 24,
            }
        };
        size.next_multiple_of(8)
    }

    fn plain(&self, id: usize) -> Result<Option<Node<'_, usize>>> {
        let o = id as *mut lean_object;
        let child = |c: *mut lean_object| {
            if lean_is_scalar(c) {
                return Some(Child::Scalar(c as usize as u64));
            }
            // SAFETY: what a live object holds is live; its header, and an array's size, are written by nobody.
            let left = unsafe {
                match lean_ptr_tag(c) {
                    // (one that waits for its entries: `LArray::to_fill`)
                    LeanArray => slean_rt::object::may_wait(c),
                    LeanClosure | LeanExternal => true,
                    _ => false,
                }
            };
            (!left).then_some(Child::Obj(c as usize))
        };
        let there = |value: *mut lean_object| (!value.is_null()).then(|| child(value)).flatten();
        // SAFETY: a live object, reachable from the root being compacted.
        unsafe {
            Ok(match lean_ptr_tag(o) {
                // (who hears of it asks for whom this thread works)
                0..=LeanMaxCtorTag if slean_rt::observe::is_told_of(o) => None,
                LeanThunk => {
                    let its = lean_to_thunk(slean_rt::session::thunk_of(o));
                    there((*its).m_value.load(Ordering::Acquire)).map(Node::Thunk)
                }
                LeanTask => {
                    there((*lean_to_task(o)).m_value.load(Ordering::Acquire)).map(Node::Task)
                }
                tag => plain_node(o, tag, child)?,
            })
        }
    }

    fn held_once(&self, id: usize) -> bool {
        held_once(id)
    }
}

impl ObjGraph for LiveGraph<'_> {
    type Id = usize;

    /// (What stands for an external object is held by [`Replacements`] alone, and led to by all that hold that one.)
    fn held_once(&self, id: usize) -> bool {
        self.replacements.borrow().is_empty() && held_once(id)
    }

    /// (Where a region refers to what lies elsewhere, the one thread looks for each object there.)
    fn shared(&self) -> Option<&dyn Shared<Id = usize>> {
        let elsewhere = !self.deps.is_empty() || PACK_REF_HOOK.get().is_some();
        (!elsewhere).then_some(&SeenByAll)
    }

    fn node(&self, id: usize) -> Result<Node<'_, usize>> {
        let o = id as *mut lean_object;
        // SAFETY: `id` is a live Lean object reachable from the root being compacted; the
        // compactor only reads it.
        unsafe {
            let tag = lean_ptr_tag(o);
            if tag <= LeanMaxCtorTag && !self.module.is_empty() && !self.module.contains(&id) {
                slean_rt::observe::goes_through(o);
            }
            if let Some(node) = plain_node(o, tag, |c| Some(self.child(c)))? {
                return Ok(node);
            }
            Ok(match tag {
                // Compacting a thunk forces it, and a task waits for it, as in Lean.
                LeanThunk => Node::Thunk(self.child(thunk_value(o)?)),
                LeanTask => Node::Task(self.child(slean_rt::task::task_value(o))),
                LeanPromise => {
                    Node::Promise(self.child((*lean_to_promise(o)).m_result as *mut lean_object))
                }
                LeanRef => Node::Ref(self.child((*lean_to_ref(o)).m_value)),
                LeanClosure => {
                    let n = lean_closure_num_fixed(o);
                    let args = lean_closure_arg_cptr(o);
                    Node::Closure {
                        fun: lean_closure_fun(o) as usize as u64,
                        arity: lean_closure_arity(o) as u16,
                        fixed: (0..n as usize).map(|i| self.child(*args.add(i))).collect(),
                    }
                }
                LeanExternal => {
                    // `SLEAN_DEBUG=compact`: which native value it is, by the symbol of its
                    // class's finalizer (the message stays Lean's otherwise)
                    if !slean_base::debug("compact") {
                        let why = "external objects cannot be compacted";
                        return Err(Error::Unwritable(why.into()));
                    }
                    let fin = (*lean_get_external_class(o))
                        .m_finalize
                        .map_or(core::ptr::null(), |f| f as *const libc::c_void);
                    #[cfg(unix)]
                    let (class, boxed) = {
                        let of = |p: *const libc::c_void| slean_os::objects::of(p as usize);
                        let mut info: libc::Dl_info = core::mem::zeroed();
                        let found = !fin.is_null() && libc::dladdr(fin, &mut info) != 0;
                        let class = if found && !info.dli_sname.is_null() {
                            std::ffi::CStr::from_ptr(info.dli_sname)
                                .to_string_lossy()
                                .into_owned()
                        } else if found && !info.dli_fname.is_null() {
                            // a symbol of no dynamic table: its file and offset, for `addr2line -f`
                            format!(
                                "{fin:?} ({}+{:#x})",
                                std::ffi::CStr::from_ptr(info.dli_fname).to_string_lossy(),
                                fin as usize - of(fin).map_or(0, |o| o.base)
                            )
                        } else {
                            format!("{fin:?}")
                        };
                        // and, for a boxed Rust closure (a fat pointer: data, vtable), the code its vtable's
                        // methods are in, for `addr2line -f`
                        let data = lean_get_external_data(o) as *const usize;
                        let mut boxed = String::new();
                        let mut vinfo: libc::Dl_info = core::mem::zeroed();
                        if !data.is_null() {
                            let vtable = *data.add(1) as *const usize;
                            if !vtable.is_null()
                                && libc::dladdr(vtable as *const libc::c_void, &mut vinfo) != 0
                                && let Some(its) = of(vtable.cast())
                            {
                                // entries 3 to 5: the closure's `call_once`, `call_mut`, `call`
                                let offs: Vec<String> = (3..6)
                                    .map(|i| *vtable.add(i))
                                    .filter(|&f| its.has(f))
                                    .map(|f| format!("{:#x}", f - its.base))
                                    .collect();
                                boxed = format!(
                                    "; its data's vtable calls {}+[{}]",
                                    std::ffi::CStr::from_ptr(vinfo.dli_fname).to_string_lossy(),
                                    offs.join(", ")
                                );
                            }
                        }
                        (class, boxed)
                    };
                    #[cfg(windows)]
                    let (class, boxed) = (format!("{fin:?}"), String::new());
                    return Err(Error::Unwritable(format!(
                        "external objects cannot be compacted (an external object whose class finalizes with {class}{boxed})"
                    )));
                }
                t => return Err(err(format!("cannot compact an object with tag {t}"))),
            })
        }
    }

    /// An object of a dependency region, or one a pack's row built ([`PACK_REF_HOOK`]): only
    /// objects without a reference count can be.
    fn external(&self, id: usize) -> Option<u64> {
        // SAFETY: a live object.
        if !is_late(id) && unsafe { lean_has_rc(id as *mut lean_object) } {
            return None;
        }
        if !self.deps.is_empty() {
            let i = self.deps.partition_point(|r| r.begin <= id);
            if let Some(r) = i.checked_sub(1).and_then(|i| self.deps.get(i))
                && id < r.begin + r.size
            {
                return Some((r.base_addr + (id - r.begin)) as u64);
            }
        }
        let w = PACK_REF_HOOK.get()?(id)?;
        self.pack_refs.set(self.pack_refs.get() + 1);
        Some(w)
    }
}
