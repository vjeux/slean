//! On Windows a second stack is a fiber's. The system has a record of each thread's stack: it goes by that as the stack grows and as it runs over, and changes it
//! where a thread goes from one fiber to another.

use core::cell::Cell;
use core::ffi::c_void;
use core::ptr::null;
use windows_sys::Win32::System::Memory::{MEM_DECOMMIT, VirtualFree};
use windows_sys::Win32::System::Threading::{
    ConvertFiberToThread, ConvertThreadToFiberEx, CreateFiberEx, DeleteFiber, IsThreadAFiber,
    SwitchToFiber,
};

type Code = unsafe extern "C-unwind" fn(*mut u8);

/// The fiber has the registers for floats, and how they round, for itself (the name and the number of `winbase.h`).
const FIBER_FLAG_FLOAT_SWITCH: u32 = 1;

/// What a fiber of ours is to do next, and what it says.
struct Work {
    /// Where the thread came from, and goes back to.
    from: Cell<*mut c_void>,
    code: Cell<Option<(Code, *mut u8)>>,
    /// Whether the code has returned.
    ended: Cell<bool>,
    /// Its stack's lowest address, and one near its first frame.
    stack: Cell<(usize, usize)>,
}

/// A fiber for evaluations. Its stack takes memory once it's used.
pub(super) struct Stack {
    fiber: *mut c_void,
    work: Box<Work>,
    pub(super) low: usize,
    pub(super) top: usize,
}

// SAFETY: a fiber that no thread runs belongs to no thread: any may run or delete it.
unsafe impl Send for Stack {}

/// The calling thread as a fiber: only from one that it is can it go to another. It's one no longer than it has to be: Rust's standard library runs no destructors of thread-locals
/// where a thread is a fiber as it ends.
struct AsFiber {
    fiber: *mut c_void,
    /// Whether it became one for this.
    is_new: bool,
}

impl AsFiber {
    /// `None`: the system has no memory for it.
    fn new() -> Option<AsFiber> {
        // SAFETY: no preconditions; a thread that's no fiber becomes one, with the stack that it has.
        let (is_new, fails) = unsafe {
            let is_new = IsThreadAFiber() == 0;
            let becomes = || ConvertThreadToFiberEx(null(), FIBER_FLAG_FLOAT_SWITCH);
            (is_new, is_new && becomes().is_null())
        };
        if fails {
            return None;
        }
        let fiber: *mut c_void;
        // SAFETY: what the system's header reads for the fiber that runs (`NT_TIB::FiberData`).
        unsafe {
            core::arch::asm!("mov {}, gs:[0x20]", out(reg) fiber, options(nostack, pure, readonly, preserves_flags));
        }
        Some(AsFiber { fiber, is_new })
    }
}

impl Drop for AsFiber {
    fn drop(&mut self) {
        if self.is_new {
            // SAFETY: the thread is back on the stack that it became one on.
            unsafe { ConvertFiberToThread() };
        }
    }
}

/// What a fiber of ours runs: the work that it finds each time that a thread comes to it.
unsafe extern "system" fn runs(work: *mut c_void) {
    // SAFETY: the box's in its `Stack`, which deletes the fiber before that goes.
    let work = unsafe { &*work.cast::<Work>() };
    let _signals = slean_os::SignalStack::new();
    let here = slean_base::stack::here();
    let low = slean_os::stack().map_or(0, |(low, _)| low);
    work.stack.set((low, here));
    loop {
        if let Some((code, data)) = work.code.take() {
            // SAFETY: what `enter` was given, which waits for it.
            unsafe { code(data) };
            work.ended.set(true);
        }
        // SAFETY: the fiber that the thread came from, which waits in `enter` or in `Stack::new`.
        unsafe { SwitchToFiber(work.from.get()) };
    }
}

impl Stack {
    /// One of `size` bytes, if the system gives it.
    pub(super) fn new(size: usize) -> Option<Stack> {
        let from = AsFiber::new()?;
        let work = Box::new(Work {
            from: Cell::new(from.fiber),
            code: Cell::new(None),
            ended: Cell::new(false),
            stack: Cell::new((0, 0)),
        });
        let its = (&raw const *work).cast::<c_void>();
        // SAFETY: `runs` gets the box, which stays where it is. It's made, and says where its stack is.
        let fiber = unsafe {
            let fiber = CreateFiberEx(0, size, FIBER_FLAG_FLOAT_SWITCH, Some(runs), its);
            if fiber.is_null() {
                return None;
            }
            SwitchToFiber(fiber);
            fiber
        };
        let (low, top) = work.stack.get();
        let stack = Stack {
            fiber,
            work,
            low,
            top,
        };
        (low != 0).then_some(stack)
    }

    /// Gives back what lies below `at`, which no frame uses: the fiber never runs again.
    pub(super) fn keep_above(&mut self, at: usize) {
        const PAGE: usize = 4096;
        let to = at.saturating_sub(PAGE) / PAGE * PAGE;
        if to > self.low {
            // SAFETY: whole pages of the fiber's stack below every frame on it, which stay reserved.
            unsafe { VirtualFree(self.low as *mut c_void, to - self.low, MEM_DECOMMIT) };
        }
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        // SAFETY: nobody runs the fiber, and nothing refers to its stack.
        unsafe { DeleteFiber(self.fiber) };
    }
}

/// The stack that the calling thread runs on, the one that it began with or a fiber's: its lowest address, and its highest.
pub(super) struct Own {
    pub(super) low: usize,
    pub(super) first: usize,
}

pub(super) fn own() -> Own {
    let low_and_size = slean_os::stack();
    let (low, size) = low_and_size.unwrap_or_else(|| (slean_base::stack::end(), 0));
    Own {
        low,
        first: low + size,
    }
}

/// Runs `f(data)` on `stack`, and says whether it has returned: it hasn't where [`back`] came from there with what `saved` got.
///
/// # Safety
/// Nothing uses `stack`, and `saved` is valid for a write until this returns.
pub(super) unsafe fn enter(
    stack: &Stack,
    _: Own,
    f: Code,
    data: *mut u8,
    saved: *mut *mut u8,
) -> bool {
    let work = &stack.work;
    let from = AsFiber::new().expect("the system has memory");
    work.from.set(from.fiber);
    work.code.set(Some((f, data)));
    work.ended.set(false);
    // SAFETY: the caller's contract, and a fiber that nobody runs, on a thread that's one itself.
    unsafe {
        saved.write(from.fiber.cast());
        SwitchToFiber(stack.fiber);
    }
    work.ended.get()
}

/// Goes back to the call of [`enter`] that saved `at`.
///
/// # Safety
/// That call has not returned, and nothing on the stack that it went to runs again.
pub(super) unsafe fn back(at: *mut u8) -> ! {
    // SAFETY: the caller's contract: the fiber waits in `enter`.
    unsafe { SwitchToFiber(at.cast()) };
    unreachable!("a stack that was left runs again")
}
