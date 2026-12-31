//! A Rust port of the parts of libuv's event loop that Lean's bindings use (libuv 1.48.0:
//! `src/unix/core.c`, `loop.c`, `async.c`, `linux.c` (epoll), `kqueue.c`, `src/timer.c`; MIT
//! license, see `LICENSE-libuv`): handles with active/ref/closing flags, `uv_run(UV_RUN_ONCE)`,
//! timers ordered by due time then start order, an async wakeup on an eventfd (a pipe on
//! Darwin), IO watchers on epoll (kqueue on Darwin), the pending queue, and close callbacks.
//! Every function of the loop runs under the event-loop lock of `event_loop.rs`, so the state is
//! unsynchronized. Only the wait for events ([`Wait::wait`]) runs without it: other threads start and stop what the loop
//! watches meanwhile, which epoll and kqueue take up at once, and wake it only for what it would come to too late
//! ([`Loop::wake`]).

use super::net_os::{INVALID_SOCK, RawSock, is_valid_sock};
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

pub const ACTIVE: u32 = 1;
pub const REF: u32 = 2;
pub const CLOSING: u32 = 4;
pub const CLOSED: u32 = 8;
/// A thread uses the handle's descriptor without the event-loop lock ([`super::stream::write`]). Who closes the handle meanwhile
/// leaves the descriptor and the last part of closing to that one ([`Loop::close`]).
pub const IN_USE: u32 = 16;
/// The session that has the handle is over, and its socket closed with it ([`Loop::closes_the_sockets_of`]); or it's [`IN_USE`], and whoever uses it closes it.
pub const LET_GO: u32 = 32;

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
    /// The number that the poller says with each event ([`Loop::asks`]), and the number since which [`POLLIN`] is wanted, and
    /// [`POLLOUT`]. An event that says an earlier one is of a file that was closed since and had the same descriptor, or of a read
    /// or write that was stopped since: whoever asks now waits for its own.
    number: u32,
    asked: [u32; 2],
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
            number: 0,
            asked: [0; 2],
            pending: false,
            cb,
            data: null_mut(),
        }
    }

    /// Which of the wanted events were asked for after the poller had found one that says `number`.
    fn asked_after(&self, number: u32) -> u32 {
        // (the numbers begin again at 0 some time: one is after another if it's less than half a round ahead)
        let after = |asked: u32| asked.wrapping_sub(number).wrapping_sub(1) < u32::MAX / 2;
        let bits = [POLLIN, POLLOUT].into_iter().zip(self.asked);
        let bits = bits.filter(|&(bit, asked)| self.events & bit != 0 && after(asked));
        bits.fold(0, |bits, (bit, _)| bits | bit)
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
    /// spec 044 FR46: which handles of each session have a socket, by its number.
    sockets_of: HashMap<u64, HashSet<*mut Handle>>,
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
    block_sigprof: bool,
    /// Until when the loop's thread waits, without the event-loop lock ([`Wait`]): a time of the loop's, 0 for not at all,
    /// `u64::MAX` for until something happens; none while it doesn't wait.
    waits_until: Option<u64>,
    /// Something that it waits for changed in a way that the wait under way doesn't see.
    changed: bool,
    /// How many times an event was asked for that wasn't wanted before ([`IoWatcher::number`]).
    asks: u32,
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
            slean_os::abort();
        }
        (t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64) / 1_000_000
    }
    #[cfg(windows)]
    // SAFETY: `GetTickCount64` takes no arguments and returns monotonic milliseconds since boot.
    unsafe {
        windows_sys::Win32::System::SystemInformation::GetTickCount64()
    }
}

/// What epoll says with an event of `fd`, whose watcher has the number `number`.
#[cfg(target_os = "linux")]
fn event_data(fd: c_int, number: u32) -> u64 {
    // fits: an open descriptor is no negative number
    u64::from(number) << 32 | u64::from(fd as u32)
}

/// A kqueue change or event slot for `fd`, whose watcher has the number `number`.
#[cfg(target_os = "macos")]
const fn kevent_of(fd: c_int, filter: i16, flags: u16, number: u32) -> libc::kevent {
    libc::kevent {
        ident: fd as usize,
        filter,
        flags,
        fflags: 0,
        data: 0,
        udata: core::ptr::without_provenance_mut(number as usize),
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
                sockets_of: HashMap::new(),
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
                waits_until: None,
                changed: false,
                asks: 0,
            };
            let w: *mut IoWatcher = &mut *l.async_watcher;
            (*w).fd = async_rd;
            l.io_start(w, POLLIN);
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

    /// The handle `h` has a socket from now on.
    ///
    /// # Safety
    /// `h` is a live handle of this loop, until it's told that it has none ([`Loop::has_no_socket`]).
    pub unsafe fn has_a_socket(&mut self, h: *mut Handle) {
        // SAFETY: the function's contract.
        let of = unsafe { (*h).of };
        if of != 0 {
            self.sockets_of.entry(of).or_default().insert(h);
        }
    }

    /// The handle `h` has no socket any more.
    ///
    /// # Safety
    /// `h` is a live handle of this loop.
    pub unsafe fn has_no_socket(&mut self, h: *mut Handle) {
        use std::collections::hash_map::Entry;
        // SAFETY: the function's contract.
        let of = unsafe { (*h).of };
        if let Entry::Occupied(mut its) = self.sockets_of.entry(of) {
            its.get_mut().remove(&h);
            if its.get().is_empty() {
                its.remove();
            }
        }
    }

    /// spec 044 FR46: closes the sockets of the session `of`, as the system closes a process's at its end. Nobody is told who waits for one of them there: who has the other end finds it gone. (One to which a thread is just writing, without the event-loop
    /// lock, that one closes as soon as it's back: [`LET_GO`].)
    ///
    /// # Safety
    /// The caller holds the event-loop lock.
    pub unsafe fn closes_the_sockets_of(&mut self, of: u64) {
        let all = self.sockets_of.get(&of).into_iter().flatten().copied();
        // (each goes out of there as it's closed)
        for h in all.collect::<Vec<*mut Handle>>() {
            // SAFETY: a live handle, of the kind that it says.
            unsafe {
                (*h).flags |= LET_GO;
                match (*h).kind {
                    Kind::Tcp => super::stream::close(self, h.cast()),
                    _ => super::udp_ev::close(self, h.cast()),
                }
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
            if (*h).flags & IN_USE == 0 {
                self.make_close_pending(h);
            }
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

    /// `uv_loop_configure(loop, UV_LOOP_BLOCK_SIGNAL, SIGPROF)`
    pub fn block_signal(&mut self) {
        self.block_sigprof = true;
        self.changed = true;
    }

    // -----------------------------------------------------------------------------------------
    // IO watchers

    /// Registers `w` for `w.events` (or updates / removes the registration when they change).
    ///
    /// # Safety
    /// `w` is a live watcher whose fd is open; while it has events it stays at its address (the
    /// loop keeps a pointer to it).
    unsafe fn io_update(&mut self, w: *mut IoWatcher) {
        unsafe {
            let fd = (*w).fd;
            if (*w).events == (*w).registered {
                return;
            }
            #[cfg(target_os = "linux")]
            {
                let mut ev = libc::epoll_event {
                    events: (*w).events,
                    u64: event_data(fd, (*w).number),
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
                let mut changes = [kevent_of(fd, 0, 0, 0); 2];
                let mut n = 0;
                for (bit, filter) in [(POLLIN, libc::EVFILT_READ), (POLLOUT, libc::EVFILT_WRITE)] {
                    let flags = match (old & bit != 0, new & bit != 0) {
                        (false, true) => libc::EV_ADD,
                        (true, false) => libc::EV_DELETE,
                        _ => continue,
                    };
                    changes[n] = kevent_of(fd, filter, flags, (*w).number);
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
            // (`WSAPoll` watches what it was given when it began)
            #[cfg(windows)]
            {
                (*w).registered = (*w).events;
                self.changed = true;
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
            let new = events & !(*w).events;
            if new != 0 {
                self.asks = self.asks.wrapping_add(1);
                (*w).number = self.asks;
                for (bit, asked) in [POLLIN, POLLOUT].into_iter().zip(&mut (*w).asked) {
                    if new & bit != 0 {
                        *asked = self.asks;
                    }
                }
                (*w).events |= new;
            }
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

    /// What `uv_run(loop, UV_RUN_ONCE)` does before it waits: the pending phase. `wait` is what it waits for then, without the
    /// event-loop lock.
    ///
    /// # Safety
    /// The caller holds the event-loop lock, and the loop's handles and watchers are live (see
    /// `timer_start`, `io_update`, `io_feed` and `make_close_pending`).
    pub unsafe fn before_wait(&mut self, wait: &mut Wait) {
        // SAFETY: the function's contract.
        unsafe {
            let can_sleep = self.pending.is_empty();
            self.run_pending();
            // (the wait is reckoned from now, not from before callbacks that took long)
            self.update_time();
            wait.timeout = if can_sleep { self.backend_timeout() } else { 0 };
            wait.backend_fd = self.backend_fd;
            wait.block_sigprof = self.block_sigprof;
            #[cfg(windows)]
            {
                let watchers = self.watchers.iter();
                wait.watched = watchers
                    .map(|(&fd, &w)| watched(fd, (*w).events, (*w).number))
                    .collect();
            }
        }
        self.changed = false;
        self.waits_until = Some(match wait.timeout {
            0 => 0,
            // (none is negative but "until something happens")
            ms => u64::try_from(ms).map_or(u64::MAX, |ms| self.time.saturating_add(ms)),
        });
    }

    /// What `uv_run(loop, UV_RUN_ONCE)` does once it has waited: the callbacks of what `wait` found, the pending phase, the
    /// closing phase and the timers.
    ///
    /// # Safety
    /// As [`Loop::before_wait`]'s, which `wait` had been given to.
    pub unsafe fn after_wait(&mut self, wait: &Wait) {
        self.waits_until = None;
        self.time = now_ms();
        super::event_loop::notice_ends();
        // SAFETY: the function's contract; a watcher is looked up when its event's turn comes.
        unsafe {
            for (fd, number, mut e) in wait.events() {
                // a callback may have stopped watching this fd, or another thread while nobody held the lock
                let Some(&w) = self.watchers.get(&fd) else {
                    continue;
                };
                // errors and hangups are reported to whatever the watcher waits for
                if e & (POLLERR | POLLHUP) != 0 {
                    e |= (*w).events & (POLLIN | POLLOUT);
                }
                e &= (*w).events | (POLLERR | POLLHUP);
                // what was asked for since the poller found this isn't told of it, and hears of what is still so from the next wait
                let later = (*w).asked_after(number);
                if e & later != 0 {
                    e &= (*w).events & !later;
                }
                if e != 0 {
                    ((*w).cb)(w, e);
                }
            }
            for _ in 0..8 {
                if self.pending.is_empty() {
                    break;
                }
                self.run_pending();
            }
            self.run_closing_handles();
            self.time = now_ms();
            self.run_timers();
        }
    }

    /// Whether the loop's thread has to be woken now ([`Loop::async_send_fd`]): it waits, and would come too late to what the
    /// calling thread, which holds the event-loop lock, has just given it: a timer that's due before all others, something
    /// pending, a handle to close, or anything that the wait under way doesn't see.
    pub fn wake(&mut self) -> bool {
        let Some(until) = self.waits_until else {
            return false;
        };
        let now = self.changed || !self.pending.is_empty() || !self.closing.is_null();
        let next = match self.timers.keys().next() {
            _ if now => 0,
            Some(&(due, _)) => due,
            None => u64::MAX,
        };
        let wake = next < until;
        if wake {
            // (once)
            self.waits_until = Some(0);
        }
        wake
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

/// How many events one wait finds at most.
#[cfg(unix)]
const EVENTS: usize = 1024;

/// What the loop's thread waits for ([`Loop::before_wait`]), and what came ([`Loop::after_wait`]). It has all that the wait needs, so
/// that nobody holds the event-loop lock meanwhile.
pub struct Wait {
    /// In milliseconds; negative: until something happens.
    timeout: c_int,
    #[cfg_attr(windows, allow(dead_code))]
    backend_fd: c_int,
    #[cfg_attr(windows, allow(dead_code))]
    block_sigprof: bool,
    #[cfg(target_os = "linux")]
    came: Vec<libc::epoll_event>,
    #[cfg(target_os = "macos")]
    came: Vec<libc::kevent>,
    /// `WSAPoll`'s descriptors, with their watchers' numbers.
    #[cfg(windows)]
    watched: Vec<(windows_sys::Win32::Networking::WinSock::WSAPOLLFD, u32)>,
}

impl Wait {
    pub fn new() -> Wait {
        Wait {
            timeout: 0,
            backend_fd: -1,
            block_sigprof: false,
            #[cfg(unix)]
            came: Vec::with_capacity(EVENTS),
            #[cfg(windows)]
            watched: Vec::new(),
        }
    }

    /// Waits. The calling thread doesn't hold the event-loop lock.
    #[cfg(unix)]
    pub fn wait(&mut self) {
        self.came.clear();
        // fits: 1024
        let room = EVENTS as c_int;
        // SAFETY: the poller is open for the process, `came` has room for `EVENTS` events, of which the system writes the `n`
        // first, and the signal sets are written before they are read.
        unsafe {
            let mut sigset: libc::sigset_t = core::mem::zeroed();
            libc::sigemptyset(&mut sigset);
            if self.block_sigprof {
                libc::sigaddset(&mut sigset, libc::SIGPROF);
            }
            let came = self.came.as_mut_ptr();
            #[cfg(target_os = "linux")]
            let n = if self.block_sigprof {
                libc::epoll_pwait(self.backend_fd, came, room, self.timeout, &sigset)
            } else {
                libc::epoll_wait(self.backend_fd, came, room, self.timeout)
            };
            // kqueue has no signal mask of its own: libuv blocks `SIGPROF` around `kevent`
            #[cfg(target_os = "macos")]
            let n = {
                let ts = libc::timespec {
                    tv_sec: (self.timeout / 1000) as libc::time_t,
                    tv_nsec: ((self.timeout % 1000) * 1_000_000) as libc::c_long,
                };
                let forever = self.timeout < 0;
                let mut saved: libc::sigset_t = core::mem::zeroed();
                if self.block_sigprof {
                    libc::pthread_sigmask(libc::SIG_BLOCK, &sigset, &mut saved);
                }
                let n = libc::kevent(
                    self.backend_fd,
                    core::ptr::null(),
                    0,
                    came,
                    room,
                    if forever { core::ptr::null() } else { &ts },
                );
                if self.block_sigprof {
                    libc::pthread_sigmask(libc::SIG_SETMASK, &saved, null_mut());
                }
                n
            };
            // (none where a signal ended the wait before a timer is due: the loop asks the clock and goes on)
            self.came.set_len(usize::try_from(n).unwrap_or(0));
        }
    }

    /// Waits. The calling thread doesn't hold the event-loop lock.
    #[cfg(windows)]
    pub fn wait(&mut self) {
        use windows_sys::Win32::Networking::WinSock::{WSAPOLLFD, WSAPoll};
        let mut fds: Vec<WSAPOLLFD> = self.watched.iter().map(|(p, _)| *p).collect();
        // (the loop's own waker is always among them)
        // fits: the process's open sockets
        // SAFETY: `fds` is an array of that many descriptors to poll.
        let n = unsafe { WSAPoll(fds.as_mut_ptr(), fds.len() as u32, self.timeout) };
        for (watched, p) in self.watched.iter_mut().zip(fds) {
            watched.0.revents = if n > 0 { p.revents } else { 0 };
        }
    }

    /// What came: descriptor, number of its watcher then, and events.
    #[cfg(target_os = "linux")]
    fn events(&self) -> impl Iterator<Item = (c_int, u32, u32)> {
        let came = self.came.iter();
        came.map(|ev| {
            let data = ev.u64;
            // as `event_data` made it
            (data as u32 as c_int, (data >> 32) as u32, ev.events)
        })
    }

    /// What came: descriptor, number of its watcher then, and events, as libuv reads kqueue's: the filter's event, errors as
    /// `POLLERR` (end of file is left to the read or write that follows).
    #[cfg(target_os = "macos")]
    fn events(&self) -> impl Iterator<Item = (c_int, u32, u32)> {
        let came = self.came.iter();
        came.map(|ev| {
            let e = match ev.filter {
                libc::EVFILT_READ => POLLIN,
                libc::EVFILT_WRITE => POLLOUT,
                _ => 0,
            };
            let error = if ev.flags & libc::EV_ERROR != 0 {
                POLLERR
            } else {
                0
            };
            // as `kevent_of` made it
            (ev.ident as c_int, ev.udata.addr() as u32, e | error)
        })
    }

    /// What came: descriptor, number of its watcher then, and events.
    #[cfg(windows)]
    fn events(&self) -> impl Iterator<Item = (RawSock, u32, u32)> {
        use windows_sys::Win32::Networking::WinSock::{
            POLLERR as W_POLLERR, POLLHUP as W_POLLHUP, POLLNVAL as W_POLLNVAL,
            POLLRDNORM as W_POLLRDNORM, POLLWRNORM as W_POLLWRNORM,
        };
        let came = self.watched.iter().filter(|(p, _)| p.revents != 0);
        came.map(|(p, number)| {
            let has = |bits: i16, e: u32| if p.revents & bits != 0 { e } else { 0 };
            let e = has(W_POLLRDNORM, POLLIN)
                | has(W_POLLWRNORM, POLLOUT)
                | has(W_POLLERR | W_POLLNVAL, POLLERR)
                | has(W_POLLHUP, POLLHUP);
            (p.fd, *number, e)
        })
    }
}

/// `WSAPoll`'s descriptor of a watcher.
#[cfg(windows)]
fn watched(
    fd: RawSock,
    wanted: u32,
    number: u32,
) -> (windows_sys::Win32::Networking::WinSock::WSAPOLLFD, u32) {
    use windows_sys::Win32::Networking::WinSock::{POLLRDNORM, POLLWRNORM, WSAPOLLFD};
    let has = |e: u32, bits: i16| if wanted & e != 0 { bits } else { 0 };
    let events = has(POLLIN, POLLRDNORM) | has(POLLOUT, POLLWRNORM);
    let p = WSAPOLLFD {
        fd,
        events,
        revents: 0,
    };
    (p, number)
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
            // (one read empties an eventfd; a pipe has eight bytes for each time)
            while libc::read((*w).fd, buf.as_mut_ptr() as *mut c_void, 8) == 8 {
                if cfg!(target_os = "linux") {
                    break;
                }
            }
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    unsafe fn on_time(_: *mut Timer) {}
    unsafe fn on_close(_: *mut Handle) {}
    unsafe fn on_time_and_takes_long(_: *mut Timer) {
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    /// Counts the times it's called, in the watcher's `data`.
    unsafe fn on_event(w: *mut IoWatcher, _: u32) {
        // SAFETY: the test's own counter.
        unsafe { *(*w).data.cast::<u32>() += 1 };
    }
    /// Notes what it's told, in the watcher's `data`.
    unsafe fn is_told(w: *mut IoWatcher, events: u32) {
        // SAFETY: the test's own note.
        unsafe { *(*w).data.cast::<u32>() |= events };
    }

    /// A pipe's ends, the one to read from and the one to write to.
    fn pipe() -> [c_int; 2] {
        let mut ends = [-1; 2];
        // SAFETY: room for two descriptors.
        assert_eq!(unsafe { libc::pipe(ends.as_mut_ptr()) }, 0);
        ends
    }

    /// spec 010 FR97: while the loop's thread waits, another one wakes it for a timer that is due before the wait is over, for
    /// something pending, for a handle to close and for its signals' change, and only once; not for a timer that is due
    /// later, nor for a descriptor to watch, which the system shows the wait.
    #[test]
    fn the_loop_is_woken_only_for_what_it_would_come_to_too_late() {
        // SAFETY: this thread alone uses the loop, whose handles and watchers live to the end.
        unsafe {
            let mut lp = Loop::new();
            let mut wait = Wait::new();
            let mut timers = [Timer::new(), Timer::new(), Timer::new(), Timer::new()];
            let mut watcher = IoWatcher::new(on_event);
            let mut events = 0u32;
            watcher.data = (&raw mut events).cast();
            watcher.fd = pipe()[0];
            assert!(!lp.wake(), "it doesn't wait");
            lp.timer_start(&mut timers[0], on_time, 60_000, 0);
            lp.before_wait(&mut wait);
            assert!((1..=60_000).contains(&wait.timeout), "{}", wait.timeout);
            assert!(!lp.wake(), "nothing changed");
            lp.timer_start(&mut timers[1], on_time, 90_000, 0);
            assert!(!lp.wake(), "a timer that is due later");
            lp.io_start(&mut watcher, POLLIN);
            assert!(!lp.wake(), "a descriptor to watch");
            lp.timer_start(&mut timers[2], on_time, 30_000, 0);
            assert!(lp.wake(), "a timer that is due before");
            lp.timer_start(&mut timers[3], on_time, 10, 0);
            assert!(!lp.wake(), "it's being woken already");
            lp.after_wait(&wait);
            assert!(!lp.wake(), "it doesn't wait any more");
            lp.before_wait(&mut wait);
            lp.io_feed(&mut watcher);
            assert!(lp.wake(), "something pending");
            lp.after_wait(&wait);
            assert_eq!(events, 1);
            lp.before_wait(&mut wait);
            let closed: *mut Timer = &mut timers[3];
            lp.close(closed.cast(), Some(on_close), |lp| lp.timer_stop(closed));
            assert!(lp.wake(), "a handle to close");
            lp.after_wait(&wait);
            lp.before_wait(&mut wait);
            lp.block_signal();
            assert!(lp.wake(), "a signal to block");
            lp.after_wait(&wait);
            lp.before_wait(&mut wait);
            assert!(wait.block_sigprof && !lp.wake());
        }
    }

    /// spec 010 FR97: the loop's wait is reckoned from when it begins: a callback that took 50 ms before it makes no timer late, and
    /// one that is due before the wait is over wakes the loop.
    #[test]
    fn a_callback_that_took_long_makes_no_timer_late() {
        // SAFETY: as above.
        unsafe {
            let mut lp = Loop::new();
            let mut wait = Wait::new();
            let mut timers = [Timer::new(), Timer::new(), Timer::new()];
            lp.timer_start(&mut timers[0], on_time_and_takes_long, 0, 0);
            lp.timer_start(&mut timers[1], on_time, 500, 0);
            lp.before_wait(&mut wait);
            lp.after_wait(&wait);
            lp.before_wait(&mut wait);
            assert!(wait.timeout <= 450, "{} ms from now on", wait.timeout);
            lp.update_time();
            lp.timer_start(&mut timers[2], on_time, 200, 0);
            assert!(lp.wake(), "a timer that is due before");
        }
    }

    /// spec 010 FR97: what the poller found is told to who had asked for it by then. Here a read is stopped before the loop's thread
    /// comes to it, what was there is read, and another read is asked for, while the socket waits to write all along: that one is told
    /// of what comes later, not that there's something now.
    #[test]
    fn what_came_before_is_not_told_to_who_asks_after() {
        // SAFETY: as above.
        unsafe {
            let mut lp = Loop::new();
            let mut wait = Wait::new();
            let mut ends = [-1; 2];
            let pair = libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, ends.as_mut_ptr());
            assert_eq!(pair, 0);
            let mut told = 0u32;
            let mut watcher = IoWatcher::new(is_told);
            (watcher.fd, watcher.data) = (ends[0], (&raw mut told).cast());
            lp.io_start(&mut watcher, POLLIN | POLLOUT);
            let send = || assert_eq!(libc::write(ends[1], c"x".as_ptr().cast(), 1), 1);
            send();
            lp.before_wait(&mut wait);
            wait.wait();
            let mut byte = 0u8;
            lp.io_stop(&mut watcher, POLLIN);
            assert_eq!(libc::read(ends[0], (&raw mut byte).cast(), 1), 1);
            lp.io_start(&mut watcher, POLLIN);
            lp.after_wait(&wait);
            assert_eq!(told, POLLOUT);
            send();
            lp.before_wait(&mut wait);
            wait.wait();
            lp.after_wait(&wait);
            assert_eq!(told, POLLIN | POLLOUT);
        }
    }

    /// spec 010 FR97: what came for a descriptor is nobody's once that was closed, though another file has its number now, is
    /// watched, and has nothing to read.
    #[test]
    fn what_came_for_a_closed_descriptor_is_nobodys() {
        // SAFETY: as above; the descriptors are this test's own.
        unsafe {
            let mut lp = Loop::new();
            let mut wait = Wait::new();
            let ([first, to_first], [second, to_second]) = (pipe(), pipe());
            let mut events = [0u32; 2];
            let mut watchers = [IoWatcher::new(on_event), IoWatcher::new(on_event)];
            for (w, n) in watchers.iter_mut().zip(&mut events) {
                (w.fd, w.data) = (first, (&raw mut *n).cast());
            }
            lp.io_start(&mut watchers[0], POLLIN);
            assert_eq!(libc::write(to_first, c"x".as_ptr().cast(), 1), 1);
            lp.before_wait(&mut wait);
            wait.wait();
            assert_eq!(wait.events().count(), 1);
            // another thread, before the loop's has the lock again
            lp.io_close(&mut watchers[0]);
            // (one call closes it and gives its number to the other file: between two, a test beside this one may be opening a file by that number)
            assert_eq!(libc::dup2(second, first), first);
            lp.io_start(&mut watchers[1], POLLIN);
            lp.after_wait(&wait);
            assert_eq!(events, [0, 0]);
            // and what comes for the other file is its own
            assert_eq!(libc::write(to_second, c"x".as_ptr().cast(), 1), 1);
            lp.before_wait(&mut wait);
            wait.wait();
            lp.after_wait(&wait);
            assert_eq!(events, [0, 1]);
        }
    }
}
