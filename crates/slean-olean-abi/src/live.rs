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
    /// Write an unevaluated thunk as such ([`Node::LazyThunk`], heap images) instead of forcing
    /// it as Lean's compactor does (`.olean` files).
    pub lazy_thunks: bool,
    /// With `lazy_thunks`, whether an unevaluated thunk whose closure runs the code at this address
    /// may stay unevaluated; the others are forced as Lean's compactor does (a heap image holds
    /// only closures of exported Lean functions: a thunk of Rust code, such as a lazy imported
    /// extension state of spec 017 FR23, is evaluated when saved).
    pub keep_lazy: fn(usize) -> bool,
    /// The replacements written for external objects (see [`Replacements`]).
    pub replacements: &'a Replacements,
}

/// The replacements of the external objects met so far (spec 003 FR15), by the external's
/// address: made once per external, and held as long as the compactor that wrote them, whose
/// table keys objects by address across the parts of a file.
pub type Replacements =
    std::cell::RefCell<rustc_hash::FxHashMap<usize, lean_obj::Shared<lean_obj::Obj>>>;

impl LiveGraph<'_> {
    /// The child at `o`, an external object with a replacement (`lean_obj::external`) being
    /// that replacement, written in the external's place.
    fn child(&self, o: *mut lean_object) -> Child<usize> {
        if lean_is_scalar(o) {
            return Child::Scalar(o as usize as u64);
        }
        // SAFETY: `o` is a live object reachable from the root being compacted (its header is
        // readable).
        if unsafe { lean_ptr_tag(o) } != LeanExternal {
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
                    let fields = (0..n).map(|i| self.child(lean_ctor_get(o, i))).collect();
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
                    Node::String(bytes, lean_string_len(o) as u64)
                }
                LeanMPZ => {
                    let m = &*(o as *const mpz_object);
                    let n = m.m_size.unsigned_abs() as usize;
                    let limbs = std::slice::from_raw_parts(m.m_digits, n).to_vec();
                    Node::Mpz(m.m_size < 0, limbs)
                }
                // Compacting a thunk forces it, and a task waits for it, as in Lean.
                LeanThunk => {
                    let t = &*lean_to_thunk(o);
                    let v = t.m_value.load(std::sync::atomic::Ordering::Acquire);
                    let c = t.m_closure.load(std::sync::atomic::Ordering::Acquire);
                    // (both null: another thread is evaluating it; wait for its value)
                    if self.lazy_thunks
                        && v.is_null()
                        && !c.is_null()
                        && !lean_is_scalar(c)
                        && lean_ptr_tag(c) == LeanClosure
                        && (self.keep_lazy)(lean_closure_fun(c) as usize)
                    {
                        Node::LazyThunk(self.child(c))
                    } else {
                        Node::Thunk(self.child(lean_thunk_get(o)))
                    }
                }
                LeanTask => Node::Task(self.child(lean_task_get(o))),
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
                LeanExternal => return Err(err("external objects cannot be compacted")),
                t => return Err(err(format!("cannot compact an object with tag {t}"))),
            })
        }
    }

    /// An object of a dependency region (only objects without a reference count can be).
    fn external(&self, id: usize) -> Option<u64> {
        if self.deps.is_empty() {
            return None;
        }
        // SAFETY: a live object.
        if unsafe { lean_has_rc(id as *mut lean_object) } {
            return None;
        }
        let i = self.deps.partition_point(|r| r.begin <= id);
        let r = self.deps.get(i.checked_sub(1)?)?;
        (id < r.begin + r.size).then(|| (r.base_addr + (id - r.begin)) as u64)
    }
}
