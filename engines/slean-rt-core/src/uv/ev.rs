//! A Rust port of the parts of libuv's event loop that Lean's bindings use (libuv 1.48.0:
//! `src/unix/core.c`, `loop.c`, `async.c`, `linux.c` (epoll), `kqueue.c`, `src/timer.c`; MIT
//! license, see `LICENSE-libuv`): handles with active/ref/closing flags, `uv_run(UV_RUN_ONCE)`,
//! timers ordered by due time then start order, an async wakeup on an eventfd (a pipe on
//! Darwin), IO watchers on epoll (kqueue on Darwin), the pending queue, and close callbacks.
//! Every function here runs under the event-loop lock of `event_loop.rs`, so the state is
//! unsynchronized.

use super::net_os::{INVALID_SOCK, RawSock, is_valid_sock};
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use std::collections::{BTreeMap, HashMap, VecDeque};

pub const ACTIVE: u32 = 1;
pub const REF: u32 = 2;
pub const CLOSING: u32 = 4;
pub const CLOSED: u32 = 8;

// The events of an IO watcher (libuv's `POLLIN`, ...): epoll's bits on Linux, the same values
// on Darwin (kqueue) and Windows (`WSAPoll`).
#[cfg(target_os = "linux")]
pub const POLLIN: u32 = libc::EPOLLIN as u32;
#[cfg(target_os = "linux")]
pub const POLLOUT: u32 = libc::EPOLLOUT as u32;
#[cfg(target_os = "linux")]
pub const POLLERR: u32 = libc::EPOLLERR as u32;
#[cfg(target_os = "linux")]
pub const POLLHUP: u32 = libc::EPOLLHUP as u32;
#[cfg(not(target_os = "linux"))]
pub const POLLIN: u32 = 0x001;
#[cfg(not(target_os = "linux"))]
pub const POLLOUT: u32 = 0x004;
#[cfg(not(target_os = "linux"))]
pub const POLLERR: u32 = 0x008;
#[cfg(not(target_os = "linux"))]
pub const POLLHUP: u32 = 0x010;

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
    /// The session it is of, by its number: the one that made it (0: none).
    pub of: u64,
    pub flags: u32,
    /// The binding's data (Lean object or struct).
    pub data: *mut c_void,
    pub close_cb: Option<CloseCb>,
    next_closing: *mut Handle,
}

impl Handle {
    /// A new handle, of the bound session.
    pub fn new(kind: Kind) -> Handle {
        Handle {
            kind,
            of: crate::session::bound_session_id(),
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

/// A descriptor/socket registered with the poller; `cb` runs with the ready events.
pub struct IoWatcher {
    pub fd: RawSock,
    /// The events wanted ([`POLLIN`], [`POLLOUT`]).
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
            fd: INVALID_SOCK,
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
    pub fn new() -> Timer {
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
    pub fn new() -> Async {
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
    /// How many of both are each session's, by its number (spec 044 FR44).
    active_of: HashMap<u64, u32>,
    closing: *mut Handle,
    /// Watchers fed to the pending phase (`uv__io_feed`); their callback runs with [`POLLOUT`].
    pending: VecDeque<*mut IoWatcher>,
    timers: BTreeMap<(u64, u64), *mut Timer>,
    timer_counter: u64,
    /// The epoll descriptor (Linux), kqueue (Darwin), or unused (Windows `WSAPoll`).
    #[cfg_attr(windows, allow(dead_code))]
    backend_fd: c_int,
    watchers: HashMap<RawSock, *mut IoWatcher>,
    /// Where `uv_async_send` writes: eventfd (Linux), pipe write end (Darwin), or loopback TCP
    /// socket write end (Windows), whose read side `async_watcher` watches.
    async_fd: RawSock,
    async_watcher: Box<IoWatcher>,
    asyncs: Vec<*mut Async>,
    /// `emfile_fd`: an open descriptor that nobody uses, for [`super::stream`] to give up when there's none left (-1: none yet).
    #[cfg(unix)]
    pub spare_fd: c_int,
    /// Signals blocked while polling (`UV_LOOP_BLOCK_SIGNAL`).
    pub block_sigprof: bool,
}

// SAFETY: the loop is used only under the event-loop lock (`event_loop.rs`), on whichever thread holds
// it; its pointers name handles and watchers that live until they are closed or unregistered.
unsafe impl Send for Loop {}

/// `uv__hrtime(UV_CLOCK_FAST)` in milliseconds.
fn now_ms() -> u64 {
    #[cfg(unix)]
    {
        #[cfg(target_os = "linux")]
        let id = {
            use slean_base::sync::OnceLock;
            static CLOCK: OnceLock<libc::clockid_t> = OnceLock::new();
            *CLOCK.get_or_init(|| {
                let mut t = libc::timespec {
                    tv_sec: 0,
                    tv_nsec: 0,
                };
                // SAFETY: `t` is writable.
                if unsafe { libc::clock_getres(libc::CLOCK_MONOTONIC_COARSE, &mut t) } == 0
                    && t.tv_nsec <= 1_000_000
                {
                    libc::CLOCK_MONOTONIC_COARSE
                } else {
                    libc::CLOCK_MONOTONIC
                }
            })
        };
        #[cfg(target_os = "macos")]
        let id = libc::CLOCK_UPTIME_RAW;
        let mut t = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `t` is writable.
        if unsafe { libc::clock_gettime(id, &mut t) } != 0 {
            std::process::abort();
        }
        (t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64) / 1_000_000
    }
    #[cfg(windows)]
    // SAFETY: `GetTickCount64` takes no arguments and returns monotonic milliseconds since boot.
    unsafe {
        windows_sys::Win32::System::SystemInformation::GetTickCount64()
    }
}

/// A kqueue change or event slot for `fd`.
#[cfg(target_os = "macos")]
const fn kevent_of(fd: c_int, filter: i16, flags: u16) -> libc::kevent {
    libc::kevent {
        ident: fd as usize,
        filter,
        flags,
        fflags: 0,
        data: 0,
        udata: null_mut(),
    }
}

impl Loop {
    pub fn new() -> Loop {
        // SAFETY: descriptor-creating calls; the async watcher is boxed, so it stays at its address
        // while registered.
        unsafe {
            // The poller and the async wakeup: epoll + eventfd on Linux; kqueue + pipe on Darwin;
            // `WSAPoll` + loopback TCP wakeup socket pair on Windows.
            #[cfg(target_os = "linux")]
            let (backend_fd, async_rd, async_wr) = {
                let epfd = libc::epoll_create1(libc::EPOLL_CLOEXEC);
                let efd = libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK);
                (epfd, efd, efd)
            };
            #[cfg(target_os = "macos")]
            let (backend_fd, async_rd, async_wr) = {
                let kq = libc::kqueue();
                let mut p: [c_int; 2] = [-1, -1];
                if kq >= 0
                    && crate::os::set_cloexec_nonblock(kq, false) == 0
                    && crate::os::pipe_cloexec(&mut p, true) == 0
                {
                    (kq, p[0], p[1])
                } else {
                    (-1, -1, -1)
                }
            };
            #[cfg(windows)]
            let (backend_fd, async_rd, async_wr) = match super::net_os::make_wakeup_pair() {
                Ok((rd, wr)) => (0, rd, wr),
                Err(_) => (-1, INVALID_SOCK, INVALID_SOCK),
            };
            if backend_fd < 0 || !is_valid_sock(async_rd) || !is_valid_sock(async_wr) {
                crate::object::internal_panic(b"failed to initialize the event loop");
            }
            let mut l = Loop {
                time: now_ms(),
                active_handles: 0,
                active_reqs: 0,
                active_of: HashMap::new(),
                closing: null_mut(),
                pending: VecDeque::new(),
                timers: BTreeMap::new(),
                timer_counter: 0,
                backend_fd,
                watchers: HashMap::new(),
                async_fd: async_wr,
                async_watcher: Box::new(IoWatcher::new(async_io)),
                asyncs: Vec::new(),
                #[cfg(unix)]
                spare_fd: -1,
                block_sigprof: false,
            };
            let w: *mut IoWatcher = &mut *l.async_watcher;
            (*w).fd = async_rd;
            (*w).events = POLLIN;
            l.io_update(w);
            l
        }
    }

    // -----------------------------------------------------------------------------------------
    // Handles

    /// # Safety
    /// `h` is a live handle of this loop.
    pub unsafe fn handle_start(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & ACTIVE != 0 {
                return;
            }
            (*h).flags |= ACTIVE;
            if (*h).flags & REF != 0 {
                self.active_handles += 1;
                self.one_more((*h).of);
            }
        }
    }

    /// # Safety
    /// `h` is a live handle of this loop.
    pub unsafe fn handle_stop(&mut self, h: *mut Handle) {
        unsafe {
            if (*h).flags & ACTIVE == 0 {
                return;
            }
            (*h).flags &= !ACTIVE;
            if (*h).flags & REF != 0 {
                self.active_handles -= 1;
                self.one_less((*h).of);
            }
        }
    }

    /// `uv_ref`
    ///
    /// # Safety
    /// `h` is a live handle of this loop.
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
                self.one_more((*h).of);
            }
        }
    }

    /// `uv_unref`
    ///
    /// # Safety
    /// `h` is a live handle of this loop.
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
                self.one_less((*h).of);
            }
        }
    }

    /// A request of the session `of` starts.
    pub fn req_register(&mut self, of: u64) {
        self.active_reqs += 1;
        self.one_more(of);
    }

    /// A request of the session `of` ended.
    pub fn req_unregister(&mut self, of: u64) {
        self.active_reqs -= 1;
        self.one_less(of);
    }

    fn one_more(&mut self, of: u64) {
        *self.active_of.entry(of).or_default() += 1;
    }

    fn one_less(&mut self, of: u64) {
        if let std::collections::hash_map::Entry::Occupied(mut n) = self.active_of.entry(of) {
            *n.get_mut() -= 1;
            if *n.get() == 0 {
                n.remove();
            }
        }
    }

    /// `uv_close`: the kind-specific part (`close_kind`) runs now, the callback in the closing
    /// phase of the loop.
    ///
    /// # Safety
    /// `h` is a live handle of this loop, not closing, that stays at its address until its close
    /// callback ran.
    pub unsafe fn close(
        &mut self,
        h: *mut Handle,
        cb: Option<CloseCb>,
        close_kind: impl FnOnce(&mut Loop),
    ) {
        // SAFETY: the function's contract.
        unsafe {
            (*h).flags |= CLOSING;
            (*h).close_cb = cb;
            close_kind(self);
            self.make_close_pending(h);
        }
    }

    /// # Safety
    /// `h` is a live handle of this loop, not queued already, that stays at its address until the
    /// closing phase ran it.
    pub unsafe fn make_close_pending(&mut self, h: *mut Handle) {
        unsafe {
            (*h).next_closing = self.closing;
            self.closing = h;
        }
    }

    /// # Safety
    /// The queued handles are live (see `make_close_pending`).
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

    /// spec 044 FR44: whether the loop has work of the session `of`: [`Loop::alive`] in a process of its
    /// own. (What waits in `pending` is a handle's or a request's that is active.)
    pub fn alive_for(&self, of: u64) -> bool {
        let mut closing = self.closing;
        while !closing.is_null() {
            // SAFETY: the queued handles are live (see `make_close_pending`).
            let h = unsafe { &*closing };
            if h.of == of {
                return true;
            }
            closing = h.next_closing;
        }
        self.active_of.contains_key(&of)
    }

    // -----------------------------------------------------------------------------------------
    // Timers

    /// `uv_update_time`: the clock is asked again. Called where a program starts a timer, with the event-loop lock held:
    /// the loop last asked when something woke it.
    pub fn update_time(&mut self) {
        self.time = now_ms();
    }

    /// # Safety
    /// `t` is a live timer handle that stays at its address until it is stopped or closed.
    pub unsafe fn timer_start(
        &mut self,
        t: *mut Timer,
        cb: TimerCb,
        timeout: u64,
        repeat: u64,
    ) -> c_int {
        // SAFETY: the function's contract.
        unsafe {
            if (*t).handle.is_closing() {
                return super::UV_EINVAL;
            }
            self.timer_stop(t);
            (*t).cb = Some(cb);
            (*t).timeout = self.time.saturating_add(timeout);
            (*t).repeat = repeat;
            (*t).start_id = self.timer_counter;
            self.timer_counter += 1;
            self.timers.insert(((*t).timeout, (*t).start_id), t);
            self.handle_start(t as *mut Handle);
            0
        }
    }

    /// # Safety
    /// `t` is a live timer handle.
    pub unsafe fn timer_stop(&mut self, t: *mut Timer) {
        unsafe {
            if (*t).handle.is_active() {
                self.timers.remove(&((*t).timeout, (*t).start_id));
                self.handle_stop(t as *mut Handle);
            }
        }
    }

    /// # Safety
    /// `t` is a live timer handle.
    unsafe fn timer_again(&mut self, t: *mut Timer) {
        unsafe {
            if let Some(cb) = (*t).cb
                && (*t).repeat != 0
            {
                self.timer_stop(t);
                let r = (*t).repeat;
                self.timer_start(t, cb, r, r);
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

    /// # Safety
    /// The started timers are live (see `timer_start`).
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

    /// # Safety
    /// `a` is a live async handle that stays at its address for the loop's life.
    pub unsafe fn async_init(&mut self, a: *mut Async, cb: Option<unsafe fn(*mut Async)>) {
        unsafe {
            (*a).cb = cb;
            (*a).pending = false;
            self.asyncs.push(a);
            self.handle_start(a as *mut Handle);
        }
    }

    /// `uv_async_send`: may be called from any thread without the loop lock.
    ///
    /// # Safety
    /// `fd` is a loop's async descriptor/socket (`async_fd`).
    pub unsafe fn async_send_fd(fd: RawSock) {
        #[cfg(unix)]
        {
            let one: u64 = 1;
            unsafe {
                libc::write(fd, &one as *const u64 as *const c_void, 8);
            }
        }
        #[cfg(windows)]
        {
            let one: u8 = 1;
            // SAFETY: `fd` is the loopback TCP wake-up sender socket; sends 1 byte.
            unsafe {
                windows_sys::Win32::Networking::WinSock::send(fd, &one as *const u8, 1, 0);
            }
        }
    }

    pub fn async_fd(&self) -> RawSock {
        self.async_fd
    }

    // -----------------------------------------------------------------------------------------
    // IO watchers

    /// Registers `w` for `w.events` (or updates / removes the registration when they change).
    ///
    /// # Safety
    /// `w` is a live watcher whose fd is open; while it has events it stays at its address (the
    /// loop keeps a pointer to it).
    pub unsafe fn io_update(&mut self, w: *mut IoWatcher) {
        unsafe {
            let fd = (*w).fd;
            if (*w).events == (*w).registered {
                return;
            }
            #[cfg(target_os = "linux")]
            {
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
                if libc::epoll_ctl(self.backend_fd, op, fd, &mut ev) == 0
                    || op == libc::EPOLL_CTL_DEL
                {
                    (*w).registered = (*w).events;
                }
            }
            // kqueue watches reads and writes as two filters: add the newly wanted, delete the
            // no longer wanted (level-triggered, as epoll without `EPOLLET`).
            #[cfg(target_os = "macos")]
            {
                let (old, new) = ((*w).registered, (*w).events);
                let mut changes = [kevent_of(fd, 0, 0); 2];
                let mut n = 0;
                for (bit, filter) in [(POLLIN, libc::EVFILT_READ), (POLLOUT, libc::EVFILT_WRITE)] {
                    let flags = match (old & bit != 0, new & bit != 0) {
                        (false, true) => libc::EV_ADD,
                        (true, false) => libc::EV_DELETE,
                        _ => continue,
                    };
                    changes[n] = kevent_of(fd, filter, flags);
                    n += 1;
                }
                let r = libc::kevent(
                    self.backend_fd,
                    changes.as_ptr(),
                    // fits: at most two changes
                    n as c_int,
                    null_mut(),
                    0,
                    core::ptr::null(),
                );
                // a removal counts even when it fails, as `EPOLL_CTL_DEL` (the fd may be closed
                // already, which drops its filters)
                if r != -1 || new == 0 {
                    (*w).registered = new;
                }
            }
            #[cfg(windows)]
            {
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
    ///
    /// # Safety
    /// `w` is a live watcher whose fd is open; while it has events it stays at its address (the
    /// loop keeps a pointer to it).
    pub unsafe fn io_start(&mut self, w: *mut IoWatcher, events: u32) {
        unsafe {
            (*w).events |= events;
            self.io_update(w);
        }
    }

    /// `uv__io_stop`
    ///
    /// # Safety
    /// `w` is a live watcher.
    pub unsafe fn io_stop(&mut self, w: *mut IoWatcher, events: u32) {
        unsafe {
            if !is_valid_sock((*w).fd) {
                return;
            }
            (*w).events &= !events;
            self.io_update(w);
        }
    }

    pub fn io_active(&self, w: &IoWatcher, events: u32) -> bool {
        w.events & events != 0
    }

    /// `uv__io_feed`: runs the watcher's callback in the next pending phase.
    ///
    /// # Safety
    /// `w` is a live watcher that stays at its address until its pending callback ran or
    /// `io_close`.
    pub unsafe fn io_feed(&mut self, w: *mut IoWatcher) {
        unsafe {
            if !(*w).pending {
                (*w).pending = true;
                self.pending.push_back(w);
            }
        }
    }

    /// `uv__io_close`: stops watching `w` entirely (before its fd is closed).
    ///
    /// # Safety
    /// `w` is a live watcher.
    pub unsafe fn io_close(&mut self, w: *mut IoWatcher) {
        unsafe {
            if !is_valid_sock((*w).fd) {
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

    /// # Safety
    /// The pending watchers are live (see `io_feed`).
    unsafe fn run_pending(&mut self) {
        unsafe {
            let batch: Vec<*mut IoWatcher> = self.pending.drain(..).collect();
            for w in batch {
                // a callback may have closed a later watcher of this batch
                if !(*w).pending {
                    continue;
                }
                (*w).pending = false;
                ((*w).cb)(w, POLLOUT);
            }
        }
    }

    /// # Safety
    /// The registered watchers are live (see `io_update`).
    unsafe fn io_poll(&mut self, timeout: c_int) {
        #[cfg(unix)]
        unsafe {
            let mut sigset: libc::sigset_t = core::mem::zeroed();
            libc::sigemptyset(&mut sigset);
            if self.block_sigprof {
                libc::sigaddset(&mut sigset, libc::SIGPROF);
            }
            #[cfg(target_os = "linux")]
            let mut events: [libc::epoll_event; 1024] = core::mem::zeroed();
            #[cfg(target_os = "linux")]
            let n = if self.block_sigprof {
                libc::epoll_pwait(self.backend_fd, events.as_mut_ptr(), 1024, timeout, &sigset)
            } else {
                libc::epoll_wait(self.backend_fd, events.as_mut_ptr(), 1024, timeout)
            };
            // kqueue has no signal mask of its own: libuv blocks `SIGPROF` around `kevent`
            #[cfg(target_os = "macos")]
            let mut events = [kevent_of(0, 0, 0); 1024];
            #[cfg(target_os = "macos")]
            let n = {
                let ts = libc::timespec {
                    tv_sec: (timeout / 1000) as libc::time_t,
                    tv_nsec: ((timeout % 1000) * 1_000_000) as libc::c_long,
                };
                let mut saved: libc::sigset_t = core::mem::zeroed();
                if self.block_sigprof {
                    libc::pthread_sigmask(libc::SIG_BLOCK, &sigset, &mut saved);
                }
                let n = libc::kevent(
                    self.backend_fd,
                    core::ptr::null(),
                    0,
                    events.as_mut_ptr(),
                    1024,
                    if timeout < 0 { core::ptr::null() } else { &ts },
                );
                if self.block_sigprof {
                    libc::pthread_sigmask(libc::SIG_SETMASK, &saved, null_mut());
                }
                n
            };
            // EINTR: a signal may have woken us before a timer is due; update the time
            let n = if n == -1 && crate::io::errno() == libc::EINTR {
                0
            } else {
                n
            };
            self.time = now_ms();
            super::event_loop::notice_ends();
            for ev in events.iter().take(n.max(0) as usize) {
                #[cfg(target_os = "linux")]
                let (fd, mut e) = (ev.u64 as c_int, ev.events);
                // libuv's kqueue reading: the filter's event, errors as `POLLERR` (end of file
                // is left to the read or write that follows)
                #[cfg(target_os = "macos")]
                let (fd, mut e) = (
                    ev.ident as c_int,
                    match ev.filter {
                        libc::EVFILT_READ => POLLIN,
                        libc::EVFILT_WRITE => POLLOUT,
                        _ => 0,
                    } | if ev.flags & libc::EV_ERROR != 0 {
                        POLLERR
                    } else {
                        0
                    },
                );
                // a callback may have stopped watching this fd
                let Some(&w) = self.watchers.get(&fd) else {
                    continue;
                };
                // errors and hangups are reported to whatever the watcher waits for
                if e & (POLLERR | POLLHUP) != 0 {
                    e |= (*w).events & (POLLIN | POLLOUT);
                }
                e &= (*w).events | (POLLERR | POLLHUP);
                if e != 0 {
                    ((*w).cb)(w, e);
                }
            }
        }
        #[cfg(windows)]
        // SAFETY: polls every registered socket watcher via `WSAPoll` and dispatches callbacks.
        unsafe {
            use windows_sys::Win32::Networking::WinSock::{
                POLLERR as W_POLLERR, POLLHUP as W_POLLHUP, POLLNVAL as W_POLLNVAL,
                POLLRDNORM as W_POLLRDNORM, POLLWRNORM as W_POLLWRNORM, WSAPOLLFD, WSAPoll,
            };
            let mut pfds: Vec<WSAPOLLFD> = self
                .watchers
                .iter()
                .map(|(&fd, &w)| {
                    let ev = (*w).events;
                    let mut events: i16 = 0;
                    if ev & POLLIN != 0 {
                        events |= W_POLLRDNORM as i16;
                    }
                    if ev & POLLOUT != 0 {
                        events |= W_POLLWRNORM as i16;
                    }
                    WSAPOLLFD {
                        fd,
                        events,
                        revents: 0,
                    }
                })
                .collect();
            let n = if pfds.is_empty() {
                if timeout > 0 {
                    std::thread::sleep(std::time::Duration::from_millis(timeout as u64));
                }
                0
            } else {
                // fits: the process's open sockets
                WSAPoll(pfds.as_mut_ptr(), pfds.len() as u32, timeout)
            };
            self.time = now_ms();
            super::event_loop::notice_ends();
            if n <= 0 {
                return;
            }
            for pfd in &pfds {
                if pfd.revents == 0 {
                    continue;
                }
                let Some(&w) = self.watchers.get(&pfd.fd) else {
                    continue;
                };
                let r = pfd.revents as u32;
                let mut e = 0u32;
                if r & (W_POLLRDNORM as u32) != 0 {
                    e |= POLLIN;
                }
                if r & (W_POLLWRNORM as u32) != 0 {
                    e |= POLLOUT;
                }
                if r & ((W_POLLERR | W_POLLNVAL) as u32) != 0 {
                    e |= POLLERR;
                }
                if r & (W_POLLHUP as u32) != 0 {
                    e |= POLLHUP;
                }
                if e & (POLLERR | POLLHUP) != 0 {
                    e |= (*w).events & (POLLIN | POLLOUT);
                }
                e &= (*w).events | (POLLERR | POLLHUP);
                if e != 0 {
                    ((*w).cb)(w, e);
                }
            }
        }
    }

    /// `uv_run(loop, UV_RUN_ONCE)`
    ///
    /// # Safety
    /// The caller holds the event-loop lock, and the loop's handles and watchers are live (see
    /// `timer_start`, `io_update`, `io_feed` and `make_close_pending`).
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
///
/// # Safety
/// Called by the loop for its async watcher, with the event-loop lock held.
unsafe fn async_io(w: *mut IoWatcher, _events: u32) {
    unsafe {
        #[cfg(unix)]
        {
            let mut buf = [0u8; 8];
            while libc::read((*w).fd, buf.as_mut_ptr() as *mut c_void, 8) == 8 {}
        }
        #[cfg(windows)]
        {
            let mut buf = [0u8; 64];
            while windows_sys::Win32::Networking::WinSock::recv(
                (*w).fd,
                buf.as_mut_ptr(),
                // fits: an array of 64 bytes
                buf.len() as c_int,
                0,
            ) > 0
            {}
            super::signal_ev::run_pending();
        }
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
