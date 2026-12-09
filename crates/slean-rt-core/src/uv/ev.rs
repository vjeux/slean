//! A Rust port of the parts of libuv's event loop that Lean's bindings use (libuv 1.48.0:
//! `src/unix/core.c`, `loop.c`, `async.c`, `linux.c` (epoll), `src/timer.c`; MIT license, see
//! `LICENSE-libuv`): handles with active/ref/closing flags, `uv_run(UV_RUN_ONCE)`, timers ordered
//! by due time then start order, an eventfd-based async wakeup, IO watchers on epoll, the pending
//! queue, and close callbacks. Every function here runs under the event-loop lock of
//! `event_loop.rs`, so the state is unsynchronized.

use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use std::collections::{BTreeMap, HashMap, VecDeque};

pub const ACTIVE: u32 = 1;
pub const REF: u32 = 2;
pub const CLOSING: u32 = 4;
pub const CLOSED: u32 = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Async,
    Timer,
    Signal,
    Tcp,
    Udp,
}

pub type CloseCb = unsafe fn(*mut Handle);

/// The common header of every handle (first field of each handle type).
#[repr(C)]
pub struct Handle {
    pub kind: Kind,
    pub flags: u32,
    /// The binding's data (Lean object or struct).
    pub data: *mut c_void,
    pub close_cb: Option<CloseCb>,
    next_closing: *mut Handle,
}

impl Handle {
    pub const fn new(kind: Kind) -> Handle {
        Handle {
            kind,
            flags: REF,
            data: null_mut(),
            close_cb: None,
            next_closing: null_mut(),
        }
    }
    pub fn is_active(&self) -> bool {
        self.flags & ACTIVE != 0
    }
    pub fn is_closing(&self) -> bool {
        self.flags & (CLOSING | CLOSED) != 0
    }
}

/// An fd registered with epoll; `cb` runs with the ready events.
pub struct IoWatcher {
    pub fd: c_int,
    /// The events wanted (`EPOLLIN`, `EPOLLOUT`).
    pub events: u32,
    registered: u32,
    /// Queued for the pending phase (`uv__io_feed`).
    pending: bool,
    pub cb: unsafe fn(*mut IoWatcher, u32),
    pub data: *mut c_void,
}

impl IoWatcher {
    pub const fn new(cb: unsafe fn(*mut IoWatcher, u32)) -> IoWatcher {
        IoWatcher {
            fd: -1,
            events: 0,
            registered: 0,
            pending: false,
            cb,
            data: null_mut(),
        }
    }
}

pub type TimerCb = unsafe fn(*mut Timer);

#[repr(C)]
pub struct Timer {
    pub handle: Handle,
    cb: Option<TimerCb>,
    timeout: u64,
    repeat: u64,
    start_id: u64,
}

impl Timer {
    pub const fn new() -> Timer {
        Timer {
            handle: Handle::new(Kind::Timer),
            cb: None,
            timeout: 0,
            repeat: 0,
            start_id: 0,
        }
    }
}

impl Default for Timer {
    fn default() -> Self {
        Self::new()
    }
}

#[repr(C)]
pub struct Async {
    pub handle: Handle,
    pending: bool,
    cb: Option<unsafe fn(*mut Async)>,
}

impl Async {
    pub const fn new() -> Async {
        Async {
            handle: Handle::new(Kind::Async),
            pending: false,
            cb: None,
        }
    }
}

impl Default for Async {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Loop {
    /// The loop's cached time in milliseconds (`uv_now`).
    pub time: u64,
    active_handles: u32,
    active_reqs: u32,
    closing: *mut Handle,
    /// Watchers fed to the pending phase (`uv__io_feed`); their callback runs with `EPOLLOUT`.
    pending: VecDeque<*mut IoWatcher>,
    timers: BTreeMap<(u64, u64), *mut Timer>,
    timer_counter: u64,
    epfd: c_int,
    watchers: HashMap<c_int, *mut IoWatcher>,
    async_fd: c_int,
    async_watcher: Box<IoWatcher>,
    asyncs: Vec<*mut Async>,
    /// Signals blocked while polling (`UV_LOOP_BLOCK_SIGNAL`).
    pub block_sigprof: bool,
}

unsafe impl Send for Loop {}

/// `uv__hrtime(UV_CLOCK_FAST)` in milliseconds: `CLOCK_MONOTONIC_COARSE` when it has millisecond
/// resolution.
fn now_ms() -> u64 {
    use std::sync::OnceLock;
    static CLOCK: OnceLock<libc::clockid_t> = OnceLock::new();
    let id = *CLOCK.get_or_init(|| {
        let mut t: libc::timespec = unsafe { core::mem::zeroed() };
        if unsafe { libc::clock_getres(libc::CLOCK_MONOTONIC_COARSE, &mut t) } == 0
            && t.tv_nsec <= 1_000_000
        {
            libc::CLOCK_MONOTONIC_COARSE
        } else {
            libc::CLOCK_MONOTONIC
        }
    });
    let mut t: libc::timespec = unsafe { core::mem::zeroed() };
    if unsafe { libc::clock_gettime(id, &mut t) } != 0 {
        std::process::abort();
    }
    (t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64) / 1_000_000
}

impl Loop {
    pub fn new() -> Loop {
        unsafe {
            let epfd = libc::epoll_create1(libc::EPOLL_CLOEXEC);
            let async_fd = libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK);
            if epfd < 0 || async_fd < 0 {
                crate::object::internal_panic(b"failed to initialize the event loop");
            }
            let mut l = Loop {
                time: now_ms(),
                active_handles: 0,
                active_reqs: 0,
                closing: null_mut(),
                pending: VecDeque::new(),
                timers: BTreeMap::new(),
                timer_counter: 0,
                epfd,
                watchers: HashMap::new(),
                async_fd,
                async_watcher: Box::new(IoWatcher::new(async_io)),
                asyncs: Vec::new(),
                block_sigprof: false,
            };
            let w: *mut IoWatcher = &mut *l.async_watcher;
            (*w).fd = async_fd;
            (*w).events = libc::EPOLLIN as u32;
            l.io_update(w);
            l
        }
    }

    // -----------------------------------------------------------------------------------------
    // Handles

    pub unsafe fn handle_start(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & ACTIVE != 0 {
                return;
            }
            (*h).flags |= ACTIVE;
            if (*h).flags & REF != 0 {
                self.active_handles += 1;
            }
        }
    }

    pub unsafe fn handle_stop(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & ACTIVE == 0 {
                return;
            }
            (*h).flags &= !ACTIVE;
            if (*h).flags & REF != 0 {
                self.active_handles -= 1;
            }
        }
    }

    /// `uv_ref`
    pub unsafe fn handle_ref(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & REF != 0 {
                return;
            }
            (*h).flags |= REF;
            if (*h).flags & CLOSING != 0 {
                return;
            }
            if (*h).flags & ACTIVE != 0 {
                self.active_handles += 1;
            }
        }
    }

    /// `uv_unref`
    pub unsafe fn handle_unref(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & REF == 0 {
                return;
            }
            (*h).flags &= !REF;
            if (*h).flags & CLOSING != 0 {
                return;
            }
            if (*h).flags & ACTIVE != 0 {
                self.active_handles -= 1;
            }
        }
    }

    pub fn req_register(&mut self) {
        self.active_reqs += 1;
    }

    pub fn req_unregister(&mut self) {
        self.active_reqs -= 1;
    }

    /// `uv_close`: the kind-specific part (`close_kind`) runs now, the callback in the closing
    /// phase of the loop.
    pub unsafe fn close(
        &mut self,
        h: *mut Handle,
        cb: Option<CloseCb>,
        close_kind: impl FnOnce(&mut Loop),
    ) {
        unsafe {
            (*h).flags |= CLOSING;
            (*h).close_cb = cb;
            close_kind(self);
            self.make_close_pending(h);
        }
    }

    pub unsafe fn make_close_pending(&mut self, h: *mut Handle) {
        unsafe {
            (*h).next_closing = self.closing;
            self.closing = h;
        }
    }

    unsafe fn run_closing_handles(&mut self) {
        unsafe {
            let mut p = self.closing;
            self.closing = null_mut();
            while !p.is_null() {
                let q = (*p).next_closing;
                if (*p).kind == Kind::Signal && !super::signal_ev::finish_close_ready(self, p) {
                    // signals still in the signal pipe: back into the queue
                    self.make_close_pending(p);
                } else {
                    match (*p).kind {
                        Kind::Tcp => super::stream::destroy(p as *mut super::stream::Tcp),
                        Kind::Udp => super::udp_ev::finish_close(p as *mut super::udp_ev::Udp),
                        _ => {}
                    }
                    (*p).flags |= CLOSED;
                    self.handle_unref(p);
                    if let Some(cb) = (*p).close_cb {
                        cb(p);
                    }
                }
                p = q;
            }
        }
    }

    pub fn alive(&self) -> bool {
        self.active_handles > 0
            || self.active_reqs > 0
            || !self.pending.is_empty()
            || !self.closing.is_null()
    }

    // -----------------------------------------------------------------------------------------
    // Timers

    pub unsafe fn timer_start(
        &mut self,
        t: *mut Timer,
        cb: TimerCb,
        timeout: u64,
        repeat: u64,
    ) -> c_int {
        unsafe {
            if (*t).handle.is_closing() {
                return super::UV_EINVAL;
            }
            self.timer_stop(t);
            (*t).cb = Some(cb);
            (*t).timeout = self.time.checked_add(timeout).unwrap_or(u64::MAX);
            (*t).repeat = repeat;
            (*t).start_id = self.timer_counter;
            self.timer_counter += 1;
            self.timers.insert(((*t).timeout, (*t).start_id), t);
            self.handle_start(t as *mut Handle);
            0
        }
    }

    pub unsafe fn timer_stop(&mut self, t: *mut Timer) {
        unsafe {
            if (*t).handle.is_active() {
                self.timers.remove(&((*t).timeout, (*t).start_id));
                self.handle_stop(t as *mut Handle);
            }
        }
    }

    unsafe fn timer_again(&mut self, t: *mut Timer) {
        unsafe {
            if let Some(cb) = (*t).cb {
                if (*t).repeat != 0 {
                    self.timer_stop(t);
                    let r = (*t).repeat;
                    self.timer_start(t, cb, r, r);
                }
            }
        }
    }

    fn next_timeout(&self) -> c_int {
        match self.timers.keys().next() {
            None => -1,
            Some(&(due, _)) if due <= self.time => 0,
            Some(&(due, _)) => (due - self.time).min(i32::MAX as u64) as c_int,
        }
    }

    unsafe fn run_timers(&mut self) {
        unsafe {
            let mut ready = Vec::new();
            while let Some((&(due, _), &t)) = self.timers.iter().next() {
                if due > self.time {
                    break;
                }
                self.timer_stop(t);
                ready.push(t);
            }
            for t in ready {
                // a callback may have closed or restarted a later timer of this batch
                if (*t).handle.is_closing() {
                    continue;
                }
                self.timer_again(t);
                if let Some(cb) = (*t).cb {
                    cb(t);
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Async wakeups

    pub unsafe fn async_init(&mut self, a: *mut Async, cb: Option<unsafe fn(*mut Async)>) {
        unsafe {
            (*a).cb = cb;
            (*a).pending = false;
            self.asyncs.push(a);
            self.handle_start(a as *mut Handle);
        }
    }

    /// `uv_async_send`: may be called from any thread without the loop lock.
    pub unsafe fn async_send_fd(fd: c_int) {
        let one: u64 = 1;
        unsafe {
            libc::write(fd, &one as *const u64 as *const c_void, 8);
        }
    }

    pub fn async_fd(&self) -> c_int {
        self.async_fd
    }

    // -----------------------------------------------------------------------------------------
    // IO watchers

    /// Registers `w` for `w.events` (or updates / removes the registration when they change).
    pub unsafe fn io_update(&mut self, w: *mut IoWatcher) {
        unsafe {
            let fd = (*w).fd;
            if (*w).events == (*w).registered {
                return;
            }
            let mut ev = libc::epoll_event {
                events: (*w).events,
                u64: fd as u64,
            };
            let op = if (*w).registered == 0 {
                libc::EPOLL_CTL_ADD
            } else if (*w).events == 0 {
                libc::EPOLL_CTL_DEL
            } else {
                libc::EPOLL_CTL_MOD
            };
            if libc::epoll_ctl(self.epfd, op, fd, &mut ev) == 0 || op == libc::EPOLL_CTL_DEL {
                (*w).registered = (*w).events;
            }
            if (*w).events == 0 {
                self.watchers.remove(&fd);
            } else {
                self.watchers.insert(fd, w);
            }
        }
    }

    /// `uv__io_start`
    pub unsafe fn io_start(&mut self, w: *mut IoWatcher, events: u32) {
        unsafe {
            (*w).events |= events;
            self.io_update(w);
        }
    }

    /// `uv__io_stop`
    pub unsafe fn io_stop(&mut self, w: *mut IoWatcher, events: u32) {
        unsafe {
            if (*w).fd == -1 {
                return;
            }
            (*w).events &= !events;
            self.io_update(w);
        }
    }

    pub fn io_active(&self, w: *const IoWatcher, events: u32) -> bool {
        unsafe { (*w).events & events != 0 }
    }

    /// `uv__io_feed`: runs the watcher's callback in the next pending phase.
    pub unsafe fn io_feed(&mut self, w: *mut IoWatcher) {
        unsafe {
            if !(*w).pending {
                (*w).pending = true;
                self.pending.push_back(w);
            }
        }
    }

    /// `uv__io_close`: stops watching `w` entirely (before its fd is closed).
    pub unsafe fn io_close(&mut self, w: *mut IoWatcher) {
        unsafe {
            if (*w).fd == -1 {
                return;
            }
            (*w).events = 0;
            self.io_update(w);
            if (*w).pending {
                (*w).pending = false;
                self.pending.retain(|&p| p != w);
            }
        }
    }

    unsafe fn run_pending(&mut self) {
        unsafe {
            let batch: Vec<*mut IoWatcher> = self.pending.drain(..).collect();
            for w in batch {
                // a callback may have closed a later watcher of this batch
                if !(*w).pending {
                    continue;
                }
                (*w).pending = false;
                ((*w).cb)(w, libc::EPOLLOUT as u32);
            }
        }
    }

    unsafe fn io_poll(&mut self, timeout: c_int) {
        unsafe {
            let mut events: [libc::epoll_event; 1024] = core::mem::zeroed();
            let mut sigset: libc::sigset_t = core::mem::zeroed();
            libc::sigemptyset(&mut sigset);
            if self.block_sigprof {
                libc::sigaddset(&mut sigset, libc::SIGPROF);
            }
            let n = loop {
                let n = if self.block_sigprof {
                    libc::epoll_pwait(self.epfd, events.as_mut_ptr(), 1024, timeout, &sigset)
                } else {
                    libc::epoll_wait(self.epfd, events.as_mut_ptr(), 1024, timeout)
                };
                if n == -1 && crate::io::errno() == libc::EINTR {
                    if timeout == 0 {
                        break 0;
                    }
                    // update the time; a signal may have woken us before a timer is due
                    break 0;
                }
                break n;
            };
            self.time = now_ms();
            for ev in events.iter().take(n.max(0) as usize) {
                let fd = ev.u64 as c_int;
                // a callback may have stopped watching this fd
                let Some(&w) = self.watchers.get(&fd) else {
                    continue;
                };
                let mut e = ev.events;
                // errors and hangups are reported to whatever the watcher waits for
                if e & (libc::EPOLLERR | libc::EPOLLHUP) as u32 != 0 {
                    e |= (*w).events & (libc::EPOLLIN | libc::EPOLLOUT) as u32;
                }
                e &= (*w).events | (libc::EPOLLERR | libc::EPOLLHUP) as u32;
                if e != 0 {
                    ((*w).cb)(w, e);
                }
            }
        }
    }

    /// `uv_run(loop, UV_RUN_ONCE)`
    pub unsafe fn run_once(&mut self) -> bool {
        unsafe {
            let mut r = self.alive();
            if !r {
                self.time = now_ms();
            }
            if r {
                let can_sleep = self.pending.is_empty();
                self.run_pending();
                let timeout = if can_sleep { self.backend_timeout() } else { 0 };
                self.io_poll(timeout);
                for _ in 0..8 {
                    if self.pending.is_empty() {
                        break;
                    }
                    self.run_pending();
                }
                self.run_closing_handles();
                self.time = now_ms();
                self.run_timers();
                r = self.alive();
            }
            r
        }
    }

    fn backend_timeout(&self) -> c_int {
        if (self.active_handles > 0 || self.active_reqs > 0)
            && self.pending.is_empty()
            && self.closing.is_null()
        {
            self.next_timeout()
        } else {
            0
        }
    }
}

impl Default for Loop {
    fn default() -> Self {
        Self::new()
    }
}

/// The async eventfd became readable: drain it and run the async callbacks that were sent.
unsafe fn async_io(w: *mut IoWatcher, _events: u32) {
    unsafe {
        let mut buf = [0u8; 8];
        while libc::read((*w).fd, buf.as_mut_ptr() as *mut c_void, 8) == 8 {}
        super::dns::run_completed();
        let l = super::event_loop::loop_ptr();
        let asyncs = (*l).asyncs.clone();
        for a in asyncs {
            if let Some(cb) = (*a).cb {
                cb(a);
            }
        }
    }
}
