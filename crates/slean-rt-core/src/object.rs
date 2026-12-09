//! Object lifetime (deletion, persistence, multi-threading marks), panics, arrays, scalar arrays,
//! thunks, external classes and once-cells. Ported from `src/runtime/object.cpp` and parts of
//! `src/runtime/io.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::lean::*;
use core::ffi::{c_char, c_void};
use core::sync::atomic::{AtomicPtr, Ordering};
use std::io::Write;
use std::sync::atomic::AtomicBool;

// ---------------------------------------------------------------------------------------------
// Panics

static EXIT_ON_PANIC: AtomicBool = AtomicBool::new(false);
static PANIC_MESSAGES: AtomicBool = AtomicBool::new(true);

fn should_abort_on_panic() -> bool {
    std::env::var_os("LEAN_ABORT_ON_PANIC").is_some()
}

fn abort_on_panic() {
    if should_abort_on_panic() {
        std::process::abort();
    }
}

/// Writes directly to file descriptor 2, bypassing Lean's (redirectable) stderr stream.
pub(crate) fn raw_stderr(bytes: &[u8]) {
    let _ = std::io::stderr().write_all(bytes);
}

/// `lean_internal_panic` as a Rust function (usable without the `abi` feature).
pub fn internal_panic(msg: &[u8]) -> ! {
    raw_stderr(b"INTERNAL PANIC: ");
    raw_stderr(msg);
    raw_stderr(b"\n");
    abort_on_panic();
    crate::io::flush_std_streams();
    std::process::exit(1);
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic(msg: *const c_char) -> ! {
    internal_panic(unsafe { core::ffi::CStr::from_ptr(msg) }.to_bytes())
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_out_of_memory() -> ! {
    lean_internal_panic(c"out of memory".as_ptr())
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_unreachable() -> ! {
    lean_internal_panic(c"unreachable code has been reached".as_ptr())
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_rc_overflow() -> ! {
    lean_internal_panic(c"reference counter overflowed".as_ptr())
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_overflow() -> ! {
    lean_internal_panic(c"integer overflow in runtime computation".as_ptr())
}

/// Reports a failed `assert` in C code compiled without `NDEBUG`.
#[abi]
pub unsafe extern "C-unwind" fn lean_notify_assert(
    file: *const c_char,
    line: i32,
    cond: *const c_char,
) {
    let (file, cond) = unsafe {
        (
            core::ffi::CStr::from_ptr(file),
            core::ffi::CStr::from_ptr(cond),
        )
    };
    raw_stderr(
        format!(
            "{}:{}: assertion violation: {}\n",
            file.to_string_lossy(),
            line,
            cond.to_string_lossy()
        )
        .as_bytes(),
    );
    std::process::abort();
}

#[abi]
pub extern "C-unwind" fn lean_set_exit_on_panic(flag: bool) {
    EXIT_ON_PANIC.store(flag, Ordering::Relaxed);
}

/// `setExitOnPanic (exit : Bool) : BaseIO Unit`
#[abi]
pub extern "C-unwind" fn lean_internal_set_exit_on_panic(exit: u8) -> lean_obj_res {
    EXIT_ON_PANIC.store(exit != 0, Ordering::Relaxed);
    lean_box(0)
}

#[abi]
pub extern "C-unwind" fn lean_set_panic_messages(flag: bool) {
    PANIC_MESSAGES.store(flag, Ordering::Relaxed);
}

fn panic_eprintln(line: &[u8], force_stderr: bool) {
    if force_stderr || EXIT_ON_PANIC.load(Ordering::Relaxed) || should_abort_on_panic() {
        // If we are about to kill the process, we should skip the Lean stderr buffer
        raw_stderr(line);
        raw_stderr(b"\n");
    } else {
        unsafe { crate::io::io_eprintln(crate::string::mk_string_from_bytes(line)) };
    }
}

fn print_backtrace(force_stderr: bool) {
    #[cfg(target_env = "gnu")]
    unsafe {
        let mut buf = [core::ptr::null_mut::<c_void>(); 100];
        let n = libc::backtrace(buf.as_mut_ptr(), buf.len() as i32);
        let symbols = libc::backtrace_symbols(buf.as_ptr(), n);
        if !symbols.is_null() {
            for i in 0..n as usize {
                panic_eprintln(
                    core::ffi::CStr::from_ptr(*symbols.add(i)).to_bytes(),
                    force_stderr,
                );
            }
            libc::free(symbols as *mut c_void);
            if n as usize == buf.len() {
                panic_eprintln(b"...", force_stderr);
            }
        }
    }
    #[cfg(not(target_env = "gnu"))]
    panic_eprintln(b"(stack trace unavailable)", force_stderr);
}

fn lean_panic_impl(msg: &[u8], force_stderr: bool) {
    if PANIC_MESSAGES.load(Ordering::Relaxed) {
        panic_eprintln(msg, force_stderr);
        let bt = std::env::var_os("LEAN_BACKTRACE");
        if bt.as_deref() != Some(std::ffi::OsStr::new("0")) {
            panic_eprintln(b"backtrace:", force_stderr);
            print_backtrace(force_stderr);
        }
    }
    abort_on_panic();
    if EXIT_ON_PANIC.load(Ordering::Relaxed) {
        crate::io::flush_std_streams();
        std::process::exit(1);
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_panic(msg: *const c_char, force_stderr: bool) {
    lean_panic_impl(
        unsafe { core::ffi::CStr::from_ptr(msg) }.to_bytes(),
        force_stderr,
    )
}

#[abi]
pub unsafe extern "C-unwind" fn lean_panic_fn(
    default_val: lean_obj_arg,
    msg: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        lean_panic_impl(lean_string_bytes(msg), false);
        lean_dec(msg);
    }
    default_val
}

#[abi]
pub unsafe extern "C-unwind" fn lean_panic_fn_borrowed(
    default_val: b_lean_obj_arg,
    msg: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        lean_inc(default_val);
        lean_panic_fn(default_val, msg)
    }
}

#[abi]
pub extern "C-unwind" fn lean_sorry(_: u8) -> lean_obj_res {
    lean_internal_panic(c"executed 'sorry'".as_ptr())
}

// ---------------------------------------------------------------------------------------------
// Object sizes and deallocation

#[abi]
pub unsafe extern "C-unwind" fn lean_object_byte_size(o: *mut lean_object) -> usize {
    unsafe {
        match lean_ptr_tag(o) {
            LeanArray => lean_array_byte_size(o),
            LeanScalarArray => lean_sarray_byte_size(o),
            LeanString => lean_string_byte_size(o),
            LeanClosure => lean_closure_byte_size(o),
            _ => (*o).m_cs_sz as usize,
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_object_data_byte_size(o: *mut lean_object) -> usize {
    unsafe {
        match lean_ptr_tag(o) {
            LeanArray => lean_array_data_byte_size(o),
            LeanScalarArray => lean_sarray_data_byte_size(o),
            LeanString => lean_string_data_byte_size(o),
            LeanClosure => lean_closure_data_byte_size(o),
            _ => (*o).m_cs_sz as usize,
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_free_object(o: *mut lean_object) {
    unsafe {
        match lean_ptr_tag(o) {
            LeanArray => crate::alloc::dealloc(o, lean_array_byte_size(o)),
            LeanScalarArray => crate::alloc::dealloc(o, lean_sarray_byte_size(o)),
            LeanString => crate::alloc::dealloc(o, lean_string_byte_size(o)),
            LeanClosure => crate::alloc::dealloc(o, lean_closure_byte_size(o)),
            LeanMPZ => crate::nat::free_mpz(o),
            _ => lean_free_small_object(o),
        }
    }
}

// The deletion worklist threads objects through their (dead) `m_rc` and `m_cs_sz` fields: the
// pointer goes in the low 48 bits, `m_other`/`m_tag` (bytes 6 and 7) are preserved.

#[inline(always)]
unsafe fn get_next(o: *mut lean_object) -> *mut lean_object {
    unsafe { ((o as *const u64).read() & 0x0000_ffff_ffff_ffff) as *mut lean_object }
}

#[inline(always)]
unsafe fn set_next(o: *mut lean_object, n: *mut lean_object) {
    unsafe {
        let p = o as *mut u64;
        p.write((p.read() & 0xffff_0000_0000_0000) | n as u64);
    }
}

#[inline(always)]
unsafe fn push_back(todo: &mut *mut lean_object, v: *mut lean_object) {
    unsafe { set_next(v, *todo) };
    *todo = v;
}

#[inline(always)]
unsafe fn dec_todo(o: *mut lean_object, todo: &mut *mut lean_object) {
    if lean_is_scalar(o) {
        return;
    }
    unsafe {
        let rc = lean_internal_get_rc(o);
        if rc > 1 {
            lean_internal_set_rc(o, rc - 1);
        } else if rc == 1 {
            push_back(todo, o);
        } else if lean_is_never_freed(o) {
        } else if lean_rc_atomic(o).fetch_add(1, Ordering::AcqRel) == -1 {
            push_back(todo, o);
        }
    }
}

#[inline(never)]
unsafe fn lean_del_core_other(
    o: *mut lean_object,
    tag: u8,
    mut todo: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        match tag {
            LeanClosure => {
                let it = lean_closure_arg_cptr(o);
                for i in 0..lean_closure_num_fixed(o) as usize {
                    dec_todo(*it.add(i), &mut todo);
                }
                crate::alloc::dealloc(o, lean_closure_byte_size(o));
            }
            LeanArray => {
                let it = lean_array_cptr(o);
                for i in 0..lean_array_size(o) {
                    dec_todo(*it.add(i), &mut todo);
                }
                crate::alloc::dealloc(o, lean_array_byte_size(o));
            }
            LeanScalarArray => crate::alloc::dealloc(o, lean_sarray_byte_size(o)),
            LeanString => crate::alloc::dealloc(o, lean_string_byte_size(o)),
            LeanMPZ => crate::nat::free_mpz(o),
            LeanThunk => {
                let t = lean_to_thunk(o);
                let c = (*t).m_closure.load(Ordering::Relaxed);
                if !c.is_null() {
                    dec_todo(c, &mut todo);
                }
                let v = (*t).m_value.load(Ordering::Relaxed);
                if !v.is_null() {
                    dec_todo(v, &mut todo);
                }
                lean_free_small_object(o);
            }
            LeanRef => {
                let v = (*lean_to_ref(o)).m_value;
                if !v.is_null() {
                    dec_todo(v, &mut todo);
                }
                lean_free_small_object(o);
            }
            LeanTask => crate::task::deactivate_task(lean_to_task(o)),
            LeanPromise => crate::task::deactivate_promise(lean_to_promise(o)),
            LeanExternal => {
                let e = lean_to_external(o);
                if let Some(fin) = (*(*e).m_class).m_finalize {
                    fin((*e).m_data);
                }
                lean_free_small_object(o);
            }
            _ => lean_internal_panic_unreachable(),
        }
    }
    todo
}

#[inline(always)]
unsafe fn lean_del_core(o: *mut lean_object, mut todo: *mut lean_object) -> *mut lean_object {
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag <= LeanMaxCtorTag {
            let it = lean_ctor_obj_cptr(o);
            for i in 0..lean_ctor_num_objs(o) as usize {
                dec_todo(*it.add(i), &mut todo);
            }
            lean_free_small_object(o);
            todo
        } else {
            lean_del_core_other(o, tag, todo)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_inc_ref_huge_n(o: *mut lean_object, mut n: usize) {
    unsafe {
        if lean_is_st(o) {
            let rc = lean_internal_get_rc(o);
            if n > (i32::MAX - rc) as usize {
                lean_internal_set_rc(o, LEAN_RC_STUCK_ST);
            } else {
                lean_internal_set_rc(o, rc + n as i32);
            }
        } else {
            while n > 0 && lean_is_unstuck_mt(o) {
                let chunk = n.min(LEAN_RC_INC_MAX);
                lean_rc_atomic(o).fetch_sub(chunk as i32, Ordering::Relaxed);
                n -= chunk;
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_dec_ref_cold(mut o: *mut lean_object) {
    unsafe {
        if lean_internal_get_rc(o) != 1 {
            if lean_is_never_freed(o) {
                return;
            }
            if lean_rc_atomic(o).fetch_add(1, Ordering::AcqRel) != -1 {
                return;
            }
        }
        let mut todo: *mut lean_object = core::ptr::null_mut();
        loop {
            todo = lean_del_core(o, todo);
            if todo.is_null() {
                return;
            }
            o = todo;
            todo = get_next(todo);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Persistent and multi-threaded marks

/// A work stack that stays on the C stack for small graphs (like Lean's `buffer<object*>`), so
/// marking a small object graph allocates nothing.
pub(crate) struct Todo {
    inline: [*mut lean_object; 32],
    len: usize,
    spill: Vec<*mut lean_object>,
}

impl Todo {
    #[inline(always)]
    pub(crate) fn new(o: *mut lean_object) -> Todo {
        let mut t = Todo {
            inline: [core::ptr::null_mut(); 32],
            len: 0,
            spill: Vec::new(),
        };
        t.push(o);
        t
    }
    #[inline(always)]
    pub(crate) fn push(&mut self, o: *mut lean_object) {
        if self.len < self.inline.len() {
            self.inline[self.len] = o;
            self.len += 1;
        } else {
            self.spill.push(o);
        }
    }
    #[inline(always)]
    pub(crate) fn pop(&mut self) -> Option<*mut lean_object> {
        if let Some(o) = self.spill.pop() {
            return Some(o);
        }
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.inline[self.len])
    }
}

/// Pushes the children of `o` (any object kind) on `todo`; `on_external` handles external objects.
unsafe fn push_children(
    o: *mut lean_object,
    todo: &mut Todo,
    on_external: unsafe extern "C-unwind" fn(lean_obj_arg) -> lean_obj_res,
) {
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag <= LeanMaxCtorTag {
            let it = lean_ctor_obj_cptr(o);
            for i in 0..lean_ctor_num_objs(o) as usize {
                todo.push(*it.add(i));
            }
            return;
        }
        match tag {
            LeanScalarArray | LeanString | LeanMPZ => {}
            LeanExternal => {
                let f = lean_alloc_closure(on_external as *mut c_void, 1, 0);
                let e = lean_to_external(o);
                if let Some(fe) = (*(*e).m_class).m_foreach {
                    fe((*e).m_data, f);
                }
                lean_dec(f);
            }
            LeanTask => todo.push(lean_task_get(o)),
            LeanPromise => todo.push((*lean_to_promise(o)).m_result as *mut lean_object),
            LeanClosure => {
                let it = lean_closure_arg_cptr(o);
                for i in 0..lean_closure_num_fixed(o) as usize {
                    todo.push(*it.add(i));
                }
            }
            LeanArray => {
                let it = lean_array_cptr(o);
                for i in 0..lean_array_size(o) {
                    todo.push(*it.add(i));
                }
            }
            LeanThunk => {
                let t = lean_to_thunk(o);
                let c = (*t).m_closure.load(Ordering::Relaxed);
                if !c.is_null() {
                    todo.push(c);
                }
                let v = (*t).m_value.load(Ordering::Relaxed);
                if !v.is_null() {
                    todo.push(v);
                }
            }
            LeanRef => {
                let v = (*lean_to_ref(o)).m_value;
                if !v.is_null() {
                    todo.push(v);
                }
            }
            _ => lean_internal_panic_unreachable(),
        }
    }
}

unsafe extern "C-unwind" fn mark_persistent_fn(o: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_mark_persistent(o) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_mark_persistent(o: *mut lean_object) {
    let mut todo = Todo::new(o);
    while let Some(o) = todo.pop() {
        unsafe {
            if !lean_is_scalar(o) && lean_has_rc(o) {
                lean_internal_set_rc(o, 0);
                push_children(o, &mut todo, mark_persistent_fn);
            }
        }
    }
}

unsafe extern "C-unwind" fn mark_mt_fn(o: lean_obj_arg) -> lean_obj_res {
    unsafe {
        lean_mark_mt(o);
        lean_dec(o);
    }
    lean_box(0)
}

#[inline(always)]
unsafe fn is_unshared(o: *mut lean_object) -> bool {
    let rc = unsafe { lean_internal_get_rc(o) };
    rc > 0 || rc <= LEAN_RC_STUCK_ST
}

#[abi]
pub unsafe extern "C-unwind" fn lean_mark_mt(o: *mut lean_object) {
    unsafe {
        if lean_is_scalar(o) || !is_unshared(o) {
            return;
        }
        let mut todo = Todo::new(o);
        while let Some(o) = todo.pop() {
            if !lean_is_scalar(o) && is_unshared(o) {
                let rc = lean_internal_get_rc(o);
                lean_internal_set_rc(
                    o,
                    if rc < 0 || -rc <= LEAN_RC_STICKY_DROP {
                        LEAN_RC_STICKY
                    } else {
                        -rc
                    },
                );
                push_children(o, &mut todo, mark_mt_fn);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Thunks

#[abi]
pub unsafe extern "C-unwind" fn lean_thunk_get_core(t: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe {
        let th = lean_to_thunk(t);
        let c = (*th)
            .m_closure
            .swap(core::ptr::null_mut(), Ordering::SeqCst);
        if !c.is_null() {
            let r = lean_apply_1(c, lean_box(0));
            lean_mark_mt(r);
            (*th).m_value.store(r, Ordering::SeqCst);
            r
        } else {
            // Another thread is executing the closure.
            loop {
                let v = (*th).m_value.load(Ordering::SeqCst);
                if !v.is_null() {
                    return v;
                }
                std::thread::yield_now();
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Arrays

#[abi]
pub unsafe extern "C-unwind" fn lean_array_mk(lst: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let mut n = 0;
        let mut it = lst;
        while !lean_is_scalar(it) {
            n += 1;
            it = lean_ctor_get(it, 1);
        }
        let r = lean_alloc_array(n, n);
        let mut it = lst;
        let mut i = 0;
        while !lean_is_scalar(it) {
            let h = lean_ctor_get(it, 0);
            lean_inc(h);
            *lean_array_cptr(r).add(i) = h;
            i += 1;
            it = lean_ctor_get(it, 1);
        }
        lean_dec(lst);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_array_to_list(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let mut r = lean_box(0);
        let n = lean_array_size(a);
        for i in (0..n).rev() {
            let h = lean_array_get_core(a, i);
            lean_inc(h);
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, h);
            lean_ctor_set(c, 1, r);
            r = c;
        }
        lean_dec(a);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_array_get_panic(def_val: lean_obj_arg) -> lean_obj_res {
    unsafe {
        lean_panic_fn(
            def_val,
            crate::string::mk_string("Error: index out of bounds"),
        )
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_array_set_panic(
    a: lean_obj_arg,
    v: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        lean_dec(v);
        lean_panic_fn(a, crate::string::mk_string("Error: index out of bounds"))
    }
}

fn should_abort_on_nonlinearity() -> bool {
    std::env::var_os("LEAN_ABORT_ON_NONLINEAR").is_some()
}

#[abi]
pub unsafe extern "C-unwind" fn lean_mk_array(n: lean_obj_arg, v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = if lean_is_scalar(n) {
            lean_unbox(n)
        } else {
            let s = crate::nat::nat_to_usize_or_oom(n);
            lean_dec(n);
            s
        };
        let r = lean_alloc_array(sz, sz);
        let it = lean_array_cptr(r);
        for i in 0..sz {
            *it.add(i) = v;
        }
        if sz == 0 {
            lean_dec(v);
        } else if sz > 1 {
            lean_inc_n(v, sz - 1);
        }
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_copy_expand_array(
    a: lean_obj_arg,
    expand: bool,
) -> lean_obj_res {
    unsafe {
        let sz = lean_array_size(a);
        let mut cap = lean_array_capacity(a);
        if expand {
            cap = (cap + 1) * 2;
        }
        let r = lean_alloc_array(sz, cap);
        if lean_array_is_marked_linear(a) {
            lean_array_mark_linear_core(r);
        }
        let src = lean_array_cptr(a);
        let dst = lean_array_cptr(r);
        if lean_is_exclusive(a) {
            core::ptr::copy_nonoverlapping(src, dst, sz);
            crate::alloc::dealloc(a, lean_array_byte_size(a));
        } else {
            for i in 0..sz {
                let x = *src.add(i);
                lean_inc(x);
                *dst.add(i) = x;
            }
            lean_dec(a);
        }
        r
    }
}

#[abi]
#[inline(never)]
pub unsafe extern "C-unwind" fn lean_copy_expand_array_nonlinear(
    a: lean_obj_arg,
    expand: bool,
) -> lean_obj_res {
    unsafe {
        if lean_array_is_marked_linear(a) && should_abort_on_nonlinearity() {
            lean_internal_panic(
                c"array marked by `Array.markLinear` was used non-linearly".as_ptr(),
            );
        }
        lean_copy_expand_array(a, expand)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_array_push(a: lean_obj_arg, v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = if lean_is_exclusive(a) {
            if lean_array_capacity(a) > lean_array_size(a) {
                a
            } else {
                lean_copy_expand_array(a, true)
            }
        } else {
            lean_copy_expand_array_nonlinear(a, lean_array_capacity(a) < 2 * lean_array_size(a) + 1)
        };
        let arr = lean_to_array(r);
        let sz = (*arr).m_size;
        *lean_array_cptr(r).add(sz) = v;
        (*arr).m_size = sz + 1;
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Scalar arrays

#[abi]
pub unsafe extern "C-unwind" fn lean_copy_sarray(a: lean_obj_arg, cap: usize) -> lean_obj_res {
    unsafe {
        let esz = lean_sarray_elem_size(a);
        let sz = lean_sarray_size(a);
        let r = lean_alloc_sarray(esz, sz, cap);
        if lean_sarray_is_marked_linear(a) {
            lean_sarray_mark_linear_core(r);
        }
        core::ptr::copy_nonoverlapping(lean_sarray_cptr(a), lean_sarray_cptr(r), esz as usize * sz);
        lean_dec(a);
        r
    }
}

#[abi]
#[inline(never)]
pub unsafe extern "C-unwind" fn lean_copy_sarray_nonlinear(
    a: lean_obj_arg,
    cap: usize,
) -> lean_obj_res {
    unsafe {
        if lean_sarray_is_marked_linear(a) && should_abort_on_nonlinearity() {
            lean_internal_panic(
                c"scalar array marked by `markLinear` was used non-linearly".as_ptr(),
            );
        }
        lean_copy_sarray(a, cap)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_sarray_ensure_capacity(
    a: lean_obj_arg,
    min_cap: usize,
    exact: bool,
) -> lean_obj_res {
    unsafe {
        let cap = lean_sarray_capacity(a);
        if min_cap <= cap {
            a
        } else if lean_is_exclusive(a) {
            lean_copy_sarray(a, if exact { min_cap } else { min_cap * 2 })
        } else {
            lean_copy_sarray_nonlinear(a, if exact { min_cap } else { min_cap * 2 })
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_sarray_eq_cold(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> bool {
    unsafe {
        let len = lean_sarray_elem_size(a1) as usize * lean_sarray_size(a1);
        core::slice::from_raw_parts(lean_sarray_cptr(a1), len)
            == core::slice::from_raw_parts(lean_sarray_cptr(a2), len)
    }
}

unsafe fn sarray_bytes<'a>(a: b_lean_obj_arg) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(lean_sarray_cptr(a), lean_sarray_size(a)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { sarray_bytes(a1) < sarray_bytes(a2) }
}

/// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_compare(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> u8 {
    unsafe { sarray_bytes(a1).cmp(sarray_bytes(a2)) as i8 as u8 }.wrapping_add(1)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_mk(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = lean_array_size(a);
        let r = lean_alloc_sarray(1, sz, sz);
        let d = lean_sarray_cptr(r);
        for i in 0..sz {
            *d.add(i) = lean_unbox(lean_array_get_core(a, i)) as u8;
        }
        lean_dec(a);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_data(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = lean_sarray_size(a);
        let r = lean_alloc_array(sz, sz);
        let s = lean_sarray_cptr(a);
        for i in 0..sz {
            *lean_array_cptr(r).add(i) = lean_box(*s.add(i) as usize);
        }
        lean_dec(a);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_push(a: lean_obj_arg, b: u8) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(
            a,
            lean_sarray_size(a) + 1,
            false,
        ));
        let s = lean_to_sarray(r);
        *lean_sarray_cptr(r).add((*s).m_size) = b;
        (*s).m_size += 1;
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_copy_slice(
    src: b_lean_obj_arg,
    o_src_off: lean_obj_arg,
    dest: lean_obj_arg,
    o_dest_off: lean_obj_arg,
    o_len: lean_obj_arg,
    exact: bool,
) -> lean_obj_res {
    unsafe {
        let ssz = lean_sarray_size(src);
        let dsz = lean_sarray_size(dest);
        let src_off = crate::nat::lean_nat_to_size_t(o_src_off);
        if src_off > ssz {
            return dest;
        }
        let len = crate::nat::lean_nat_to_size_t(o_len).min(ssz - src_off);
        let dest_off = crate::nat::lean_nat_to_size_t(o_dest_off).min(dsz);
        let new_dsz = dsz.max(dest_off + len);
        let r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(dest, new_dsz, exact));
        (*lean_to_sarray(r)).m_size = new_dsz;
        core::ptr::copy_nonoverlapping(
            lean_sarray_cptr(src).add(src_off),
            lean_sarray_cptr(r).add(dest_off),
            len,
        );
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_byte_array_hash(a: b_lean_obj_arg) -> u64 {
    unsafe { crate::hash::hash_str(sarray_bytes(a), 11) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_float_array_mk(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = lean_array_size(a);
        let r = lean_alloc_sarray(8, sz, sz);
        let d = lean_float_array_cptr(r);
        for i in 0..sz {
            *d.add(i) = lean_unbox_float(lean_array_get_core(a, i));
        }
        lean_dec(a);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_float_array_data(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = lean_sarray_size(a);
        let r = lean_alloc_array(sz, sz);
        let s = lean_float_array_cptr(a);
        for i in 0..sz {
            *lean_array_cptr(r).add(i) = lean_box_float(*s.add(i));
        }
        lean_dec(a);
        r
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_float_array_push(a: lean_obj_arg, d: f64) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(
            a,
            lean_sarray_size(a) + 1,
            false,
        ));
        let s = lean_to_sarray(r);
        *lean_float_array_cptr(r).add((*s).m_size) = d;
        (*s).m_size += 1;
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Names and runtime info

#[abi]
pub unsafe extern "C-unwind" fn lean_name_eq(mut n1: b_lean_obj_arg, mut n2: b_lean_obj_arg) -> u8 {
    unsafe {
        if n1 == n2 {
            return 1;
        }
        if lean_is_scalar(n1) != lean_is_scalar(n2)
            || lean_name_hash_ptr(n1) != lean_name_hash_ptr(n2)
        {
            return 0;
        }
        loop {
            if lean_ptr_tag(n1) != lean_ptr_tag(n2) {
                return 0;
            }
            if lean_ptr_tag(n1) == 1 {
                if !lean_string_eq(lean_ctor_get(n1, 1), lean_ctor_get(n2, 1)) {
                    return 0;
                }
            } else if !lean_nat_eq(lean_ctor_get(n1, 1), lean_ctor_get(n2, 1)) {
                return 0;
            }
            n1 = lean_ctor_get(n1, 0);
            n2 = lean_ctor_get(n2, 0);
            if n1 == n2 {
                return 1;
            }
            if lean_is_scalar(n1) != lean_is_scalar(n2) {
                return 0;
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_closure_max_args(_: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_unsigned_to_nat(LEAN_CLOSURE_MAX_ARGS) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_max_small_nat(_: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_usize_to_nat(LEAN_MAX_SMALL_NAT) }
}

// ---------------------------------------------------------------------------------------------
// Debugging helpers

#[abi]
pub unsafe extern "C-unwind" fn lean_dbg_trace(s: lean_obj_arg, f: lean_obj_arg) -> lean_obj_res {
    unsafe {
        crate::io::io_eprintln(s);
        lean_apply_1(f, lean_box(0))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_dbg_sleep(ms: u32, f: lean_obj_arg) -> lean_obj_res {
    std::thread::sleep(std::time::Duration::from_millis(ms as u64));
    unsafe { lean_apply_1(f, lean_box(0)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_dbg_trace_if_shared(
    s: b_lean_obj_arg,
    a: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(a) && !lean_is_exclusive(a) {
            let mut msg = b"shared RC ".to_vec();
            msg.extend_from_slice(lean_string_bytes(s));
            crate::io::io_eprintln(crate::string::mk_string_from_bytes(&msg));
        }
    }
    a
}

#[abi]
pub unsafe extern "C-unwind" fn lean_dbg_stack_trace(f: lean_obj_arg) -> lean_obj_res {
    print_backtrace(false);
    unsafe { lean_apply_1(f, lean_box(0)) }
}

// ---------------------------------------------------------------------------------------------
// External classes

#[abi]
pub extern "C-unwind" fn lean_register_external_class(
    finalize: lean_external_finalize_proc,
    foreach: lean_external_foreach_proc,
) -> *mut lean_external_class {
    // Classes live for the whole process.
    Box::into_raw(Box::new(lean_external_class {
        m_finalize: finalize,
        m_foreach: foreach,
    }))
}

// ---------------------------------------------------------------------------------------------
// Once cells (closed terms initialized on first use)

unsafe fn lock_simple_atomic(tok: *mut lean_once_cell_t) {
    unsafe {
        while (*tok)
            .lock
            .compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::thread::yield_now();
        }
    }
}

unsafe fn unlock_simple_atomic(tok: *mut lean_once_cell_t) {
    unsafe { (*tok).lock.store(0, Ordering::Release) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_obj_once_cold(
    loc: *mut *mut lean_object,
    tok: *mut lean_once_cell_t,
    init: unsafe extern "C-unwind" fn() -> *mut lean_object,
) -> *mut lean_object {
    unsafe {
        lock_simple_atomic(tok);
        if (*tok).state.load(Ordering::Acquire) != 1 {
            *loc = init();
            lean_mark_persistent(*loc);
            (*tok).state.store(1, Ordering::Release);
        }
        unlock_simple_atomic(tok);
        *loc
    }
}

macro_rules! once_cold {
    ($($name:ident: $t:ty),* $(,)?) => {$(
        #[abi]
        pub unsafe extern "C-unwind" fn $name(loc: *mut $t, tok: *mut lean_once_cell_t, init: unsafe extern "C-unwind" fn() -> $t) -> $t {
            unsafe {
                lock_simple_atomic(tok);
                if (*tok).state.load(Ordering::Acquire) != 1 {
                    *loc = init();
                    (*tok).state.store(1, Ordering::Release);
                }
                unlock_simple_atomic(tok);
                *loc
            }
        }
    )*};
}
once_cold! {
    lean_uint8_once_cold: u8, lean_uint16_once_cold: u16, lean_uint32_once_cold: u32,
    lean_uint64_once_cold: u64, lean_usize_once_cold: usize, lean_float32_once_cold: f32,
    lean_float_once_cold: f64,
}

// ---------------------------------------------------------------------------------------------
// ST refs (`src/runtime/io.cpp`)

#[abi]
pub unsafe extern "C-unwind" fn lean_st_mk_ref(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_small_object(16);
        lean_set_st_header(o, LeanRef as u32, 0);
        (*lean_to_ref(o)).m_value = a;
        o
    }
}

#[inline(always)]
unsafe fn mt_ref_val<'a>(r: *mut lean_object) -> &'a AtomicPtr<lean_object> {
    unsafe { AtomicPtr::from_ptr(&raw mut (*lean_to_ref(r)).m_value) }
}

/// Refs created during initialization are persistent and may be shared between threads.
#[inline(always)]
unsafe fn ref_maybe_mt(r: b_lean_obj_arg) -> bool {
    unsafe { lean_is_mt(r) || lean_is_persistent(r) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_st_ref_get(r: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if ref_maybe_mt(r) {
            let a = mt_ref_val(r);
            loop {
                let v = a.swap(core::ptr::null_mut(), Ordering::SeqCst);
                if !v.is_null() {
                    lean_inc(v);
                    a.swap(v, Ordering::SeqCst);
                    return v;
                }
            }
        } else {
            let v = (*lean_to_ref(r)).m_value;
            lean_inc(v);
            v
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_st_ref_take(r: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if ref_maybe_mt(r) {
            let a = mt_ref_val(r);
            loop {
                let v = a.swap(core::ptr::null_mut(), Ordering::SeqCst);
                if !v.is_null() {
                    return v;
                }
            }
        } else {
            let v = (*lean_to_ref(r)).m_value;
            (*lean_to_ref(r)).m_value = core::ptr::null_mut();
            v
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_st_ref_put(
    r: b_lean_obj_arg,
    a: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if ref_maybe_mt(r) {
            lean_mark_mt(a);
            mt_ref_val(r).swap(a, Ordering::SeqCst);
        } else {
            let old = (*lean_to_ref(r)).m_value;
            if !old.is_null() {
                lean_dec(old);
            }
            (*lean_to_ref(r)).m_value = a;
        }
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_st_ref_swap(
    r: b_lean_obj_arg,
    a: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if ref_maybe_mt(r) {
            lean_mark_mt(a);
            let v = mt_ref_val(r);
            loop {
                let old = v.load(Ordering::SeqCst);
                if !old.is_null()
                    && v.compare_exchange(old, a, Ordering::SeqCst, Ordering::SeqCst)
                        .is_ok()
                {
                    return old;
                }
            }
        } else {
            let old = (*lean_to_ref(r)).m_value;
            if old.is_null() {
                lean_internal_panic(c"null reference read".as_ptr());
            }
            (*lean_to_ref(r)).m_value = a;
            old
        }
    }
}

#[abi]
pub extern "C-unwind" fn lean_st_ref_ptr_eq(r1: b_lean_obj_arg, r2: b_lean_obj_arg) -> u8 {
    (r1 == r2) as u8
}

#[abi]
pub unsafe extern "C-unwind" fn lean_runtime_mark_multi_threaded(a: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_mark_mt(a) };
    a
}

#[abi]
pub unsafe extern "C-unwind" fn lean_runtime_mark_persistent(a: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_mark_persistent(a) };
    a
}

#[abi]
pub extern "C-unwind" fn lean_runtime_forget(_o: lean_obj_arg) -> lean_obj_res {
    lean_box(0)
}
