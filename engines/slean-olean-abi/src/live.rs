//! Live Lean objects as an object graph for slean-olean's compactor (`object_compactor`'s view of
//! the heap, lean4 `src/runtime/compact.cpp`).

use crate::RegionView;
use slean_olean::writer::{Child, Node, ObjGraph};
use slean_olean::{Error, Result};
use slean_rt::lean::*;

/// The objects reachable from a root, with the regions whose objects are referenced rather
/// than copied (sorted by `begin`).
pub struct LiveGraph<'a> {
    pub deps: &'a [RegionView],
    /// The replacements written for external objects (see [`Replacements`]).
    pub replacements: &'a Replacements,
    /// How many references to pack-built objects it wrote ([`PACK_REF_HOOK`]).
    pub pack_refs: &'a std::cell::Cell<u64>,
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

/// spec 017 FR59: what gives an empty array about to be written the elements it stands for, in place,
/// if it stands for any: the entries a pack-held module's import deferred (slean-lean's `pack_read`),
/// by the array's address.
static EMPTY_ARRAY_HOOK: slean_base::sync::OnceLock<fn(usize)> = slean_base::sync::OnceLock::new();

/// Sets the hook a compactor calls with each empty array it writes ([`EMPTY_ARRAY_HOOK`]).
pub fn set_empty_array_hook(hook: fn(usize)) {
    let _ = EMPTY_ARRAY_HOOK.set(hook);
}

/// spec 015 FR86: what a closure is written as, if not as it is, by its address: slean-ir's over code
/// compiled just in time, whose address says nothing to the process that reads the file, is written as the
/// interpreter's own over the same function.
static CLOSURE_HOOK: slean_base::sync::OnceLock<fn(usize) -> Option<lean_obj::Obj>> =
    slean_base::sync::OnceLock::new();

/// Sets the hook a compactor asks what a closure it writes stands for ([`CLOSURE_HOOK`]).
pub fn set_closure_hook(hook: fn(usize) -> Option<lean_obj::Obj>) {
    let _ = CLOSURE_HOOK.set(hook);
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

    /// What the closure at `addr` is written as, if it stands for another ([`CLOSURE_HOOK`]).
    fn closure(&self, addr: usize) -> Option<Child<usize>> {
        let hook = CLOSURE_HOOK.get()?;
        let mut reps = self.replacements.borrow_mut();
        let r = match reps.entry(addr) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(lean_obj::Shared::new(hook(addr)?))
            }
        };
        Some(Child::Obj(r.get().addr()))
    }

    /// The child at `o`, an external object with a replacement (`lean_obj::external`) being
    /// that replacement, written in the external's place; an empty array that stands for
    /// deferred entries ([`EMPTY_ARRAY_HOOK`]), with those entries.
    fn child(&self, o: *mut lean_object) -> Child<usize> {
        if lean_is_scalar(o) {
            return Child::Scalar(o as usize as u64);
        }
        // SAFETY: `o` is a live object reachable from the root being compacted (its header is
        // readable, and an array's size).
        let (tag, empty_array) = unsafe {
            let tag = lean_ptr_tag(o);
            (tag, tag == LeanArray && lean_array_size(o) == 0)
        };
        if empty_array {
            // spec 017 FR54: an empty array a snapshot refers to (a module's deferred entries, by
            // their row) is written as that reference ([`LiveGraph::external`]), its entries
            // never built.
            if !PACK_REF_HOOK.get().is_some_and(|h| h(o as usize).is_some())
                && let Some(give) = EMPTY_ARRAY_HOOK.get()
            {
                give(o as usize);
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

impl ObjGraph for LiveGraph<'_> {
    type Id = usize;

    fn node(&self, id: usize) -> Result<Node<'_, usize>> {
        let o = id as *mut lean_object;
        // SAFETY: `id` is a live Lean object reachable from the root being compacted; the
        // compactor only reads it.
        unsafe {
            let tag = lean_ptr_tag(o);
            Ok(match tag {
                0..=LeanMaxCtorTag => {
                    let n = lean_ctor_num_objs(o);
                    let own = slean_rt::object::own_fields(o);
                    let fields = (0..own).map(|i| self.child(lean_ctor_get(o, i))).collect();
                    let size = lean_object_byte_size(o);
                    let start = 8 + 8 * n as usize;
                    if size < start {
                        return Err(err(format!("constructor of {size} bytes with {n} fields")));
                    }
                    let scalars =
                        std::slice::from_raw_parts((o as *const u8).add(start), size - start);
                    Node::Ctor {
                        tag,
                        fields,
                        scalars,
                    }
                }
                LeanArray => {
                    let n = lean_array_size(o);
                    let p = lean_array_cptr(o);
                    Node::Array((0..n).map(|i| self.child(*p.add(i))).collect())
                }
                LeanScalarArray => {
                    let elem = lean_sarray_elem_size(o);
                    let n = lean_sarray_size(o);
                    let data = std::slice::from_raw_parts(lean_sarray_cptr(o), n * elem as usize);
                    Node::ScalarArray(elem as u8, data)
                }
                LeanString => {
                    let sz = lean_string_size(o);
                    let bytes = std::slice::from_raw_parts(lean_string_cstr(o), sz - 1);
                    // (spec 010 FR84: whoever imports the file would refuse all of it)
                    if string_may_be_no_text(o) && std::str::from_utf8(bytes).is_err() {
                        return Err(err("a string that is no UTF-8 cannot be written to a file"));
                    }
                    Node::String(bytes, lean_string_len(o) as u64)
                }
                LeanMPZ => {
                    let m = &*(o as *const mpz_object);
                    let n = m.m_size.unsigned_abs() as usize;
                    let limbs = std::slice::from_raw_parts(m.m_digits, n).to_vec();
                    Node::Mpz(m.m_size < 0, limbs)
                }
                // Compacting a thunk forces it, and a task waits for it, as in Lean.
                LeanThunk => Node::Thunk(self.child(lean_thunk_get(o))),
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
                        return Err(err("external objects cannot be compacted"));
                    }
                    let fin = (*lean_get_external_class(o))
                        .m_finalize
                        .map_or(core::ptr::null(), |f| f as *const libc::c_void);
                    #[cfg(unix)]
                    let (class, boxed) = {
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
                                fin as usize - info.dli_fbase as usize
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
                                && !vinfo.dli_fbase.is_null()
                            {
                                // entries 3 to 5: the closure's `call_once`, `call_mut`, `call`
                                let base = vinfo.dli_fbase as usize;
                                let offs: Vec<String> = (3..6)
                                    .map(|i| *vtable.add(i))
                                    .filter(|&f| f > base)
                                    .map(|f| format!("{:#x}", f - base))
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
                    return Err(err(format!(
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
        if unsafe { lean_has_rc(id as *mut lean_object) } {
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
