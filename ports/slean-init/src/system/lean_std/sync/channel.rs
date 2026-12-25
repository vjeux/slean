//! `Std.Sync.Channel` (src/Std/Sync/Channel.lean): multi-producer multi-consumer FIFO channels.
//!
//! A `Channel` is its `CloseableChannel` (a structure of one field), a `Flavors` value: `unbounded`
//! (tag 0), `zero` (tag 1) or `bounded` (tag 2), each holding its `Mutex` of state (`Unbounded`,
//! `Zero` and `Bounded` are structures of one field). The objects are laid out as compiled Lean lays
//! them out, so the module's other functions, compiled where the original is linked, read them:
//! - `Unbounded.State`: `values`, `consumers` (two `Std.Queue`s), `closed` (a byte).
//! - `Zero.State`: `producers` (a queue of `(α × IO.Promise Bool)`), `consumers`, `closed`.
//! - `Bounded.State`: `producers` (a queue of `IO.Promise Bool`), `consumers` (a queue of
//!   `Bounded.Consumer`), `capacity`, `buf` (an array of `IO.Ref (Option α)`), `bufCount`,
//!   `sendIdx`, `recvIdx` (the proofs erased), `closed`.
//! - `Consumer`: `normal promise` (tag 0) or `select waiter` (tag 1); `Bounded.Consumer`:
//!   `promise`, `waiter?`.
//!
//! `Mutex.atomically` holds the base mutex while it reads and writes the state's reference.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LTask, Nat, Obj, Value as _};
use lean_types::init::prelude::Inhabited;
use lean_types::init::system::st::Ref;
use lean_types::lean_std::sync::channel::{Channel, ChannelApi as _};
use lean_types::prelude::*;

lean_obj::import! {
    /// `Task.map f t prio sync`.
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
}

// ----- objects

fn none() -> Obj {
    Obj::boxed(0)
}

pub(super) fn some(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

pub(super) fn option(o: &Obj) -> Option<Obj> {
    o.ctor().map(|c| c.field(0).clone())
}

/// `Except.ok v`.
pub(super) fn ok(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

/// `Except.error e`.
fn error(e: Obj) -> Obj {
    Obj::new_ctor(0, [e], 0).finish()
}

/// `CloseableChannel.Error.closed` (an enumeration, boxed in an `Except`).
fn closed_error() -> Obj {
    Obj::boxed(0)
}

/// A boxed `Bool`.
pub(super) fn bool_of(o: &Obj) -> bool {
    o.unbox() == Some(1)
}

// ----- `Std.Queue` (src/Init/Data/Queue.lean): `eList` (enqueued, newest first), `dList` (to
// dequeue, oldest first).

pub(super) fn queue_empty() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish()
}

fn cons(h: Obj, t: Obj) -> Obj {
    Obj::new_ctor(1, [h, t], 0).finish()
}

/// A list's elements, in order.
fn list_items(mut l: &Obj) -> Vec<Obj> {
    let mut v = Vec::new();
    while let Some(c) = l.ctor() {
        v.push(c.field(0).clone());
        l = c.field(1);
    }
    v
}

/// A list of `items`, in order.
fn list_of(items: Vec<Obj>) -> Obj {
    items
        .into_iter()
        .rev()
        .fold(Obj::boxed(0), |t, h| cons(h, t))
}

/// `q.enqueue v`: `{ q with eList := v :: q.eList }`.
fn enqueue(q: &Obj, v: Obj) -> Obj {
    let c = q.ctor().expect("a Queue");
    Obj::new_ctor(0, [cons(v, c.field(0).clone()), c.field(1).clone()], 0).finish()
}

/// `q.dequeue?`: the head of `dList`, else of `eList.reverse` (whose rest becomes the `dList`).
pub(super) fn dequeue(q: &Obj) -> Option<(Obj, Obj)> {
    let c = q.ctor().expect("a Queue");
    if let Some(d) = c.field(1).ctor() {
        let rest = Obj::new_ctor(0, [c.field(0).clone(), d.field(1).clone()], 0).finish();
        return Some((d.field(0).clone(), rest));
    }
    let mut e = list_items(c.field(0));
    if e.is_empty() {
        return None;
    }
    e.reverse();
    let head = e.remove(0);
    let rest = Obj::new_ctor(0, [Obj::boxed(0), list_of(e)], 0).finish();
    Some((head, rest))
}

// ----- `Mutex.atomically`

/// `m.atomically f`: `f` run on the state's reference with the base mutex held.
pub(super) fn atomically<R>(m: &Obj, f: impl FnOnce(&Ref<Obj, Obj>) -> R) -> R {
    let c = m.ctor().expect("a Mutex");
    let (r, base) = (Ref::<Obj, Obj>::cast_ref(c.field(0)), c.field(1));
    lean_types::externs::lean_std::sync::mutex::lock(base);
    struct Unlock<'a>(&'a Obj);
    impl Drop for Unlock<'_> {
        fn drop(&mut self) {
            lean_types::externs::lean_std::sync::mutex::unlock(self.0);
        }
    }
    let _unlock = Unlock(base);
    f(r)
}

pub(super) fn get(r: &Ref<Obj, Obj>) -> Obj {
    lean_types::externs::init::system::st::r_ref_get_(r)
}

pub(super) fn set(r: &Ref<Obj, Obj>, v: Obj) {
    let _ = lean_types::externs::init::system::st::r_ref_swap(r, v);
}

fn mk_ref(v: Obj) -> Obj {
    lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(v).into_obj()
}

// ----- promises and tasks

fn promise_new() -> Obj {
    lean_types::externs::init::system::promise::new::<Obj>().into_obj()
}

lean_obj::import! {
    /// `IO.Promise.resolve` as Lean code calls it, which this module stands for (spec 043 FR19).
    fn resolve(value: Obj, promise: &Obj) -> Obj = "lean_io_promise_resolve";
}

pub(super) fn promise_resolve(p: &Obj, v: Obj) {
    resolve(v, p);
}

/// `promise.result?`: a task of `some v` once the promise is resolved, `none` if it is dropped.
fn promise_result(p: &Obj) -> Obj {
    use lean_types::init::system::promise::Promise;
    lean_types::externs::init::system::promise::result_q(Promise::<Obj>::cast_ref(p)).into_obj()
}

/// `Task.pure v`.
fn task_pure(v: Obj) -> Obj {
    LTask::pure(v).into_obj()
}

/// `t.map (sync := true) f`.
fn task_map_sync(t: Obj, f: impl Fn(Obj) -> Obj + Send + Sync + 'static) -> Obj {
    let f = Closure::from_fn(1, move |mut a| f(a.pop().expect("the value")));
    task_map_core(f.into_obj(), t, 0, 1, 0)
}

/// `BaseIO.bindTask t f prio sync`: `f` (a `BaseIO (Task β)` of `t`'s value) run once `t` is done,
/// over the Lean values `caps` it uses.
fn bind_task(
    t: Obj,
    prio: Nat,
    sync: bool,
    caps: Vec<Obj>,
    f: impl Fn(&mut [Obj], Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    // a `BaseIO` closure: the value, then the world
    let f = Closure::from_fn_with(caps, 2, move |caps, mut a| {
        let _world = a.pop();
        f(caps, a.pop().expect("the value"))
    });
    lean_types::externs::init::system::io::base_io_bind_task::<Obj, Obj>(
        lean_types::Task::from_obj(t),
        f.into_obj(),
        prio,
        sync,
    )
    .into_obj()
}

// ----- `Waiter` (src/Std/Async/Select.lean): `finished : IO.Ref Bool`, `promise`.

/// `waiter.race lose win`: the waiter's promise when this call wins the race (`finished` was false,
/// and is now set), `None` when it loses.
pub(super) fn race(waiter: &Obj) -> Option<Obj> {
    let c = waiter.ctor().expect("a Waiter");
    let finished = Ref::<Obj, Obj>::cast_ref(c.field(0));
    // `finished.modifyGet fun s => (s == false, true)`
    let was = lean_types::externs::init::system::st::r_ref_swap(finished, Obj::boxed(1));
    (!bool_of(&was)).then(|| c.field(1).clone())
}

/// `Consumer.resolve c x` (unbounded and zero channels): a normal consumer's promise resolved to
/// `x`; a selecting consumer's waiter raced, and its promise resolved to `.ok x` if this call wins.
/// Whether the value was taken.
fn consumer_resolve(c: &Obj, x: Obj) -> bool {
    let ctor = c.ctor().expect("a Consumer");
    if ctor.tag() == 0 {
        promise_resolve(ctor.field(0), x);
        true
    } else if let Some(promise) = race(ctor.field(0)) {
        promise_resolve(&promise, ok(x));
        true
    } else {
        false
    }
}

// ----- the states

/// An unbounded or zero channel's state: its two queues and `closed`.
fn state3(a: Obj, b: Obj, closed: bool) -> Obj {
    Obj::new_ctor(0, [a, b], 1).u8(0, closed as u8).finish()
}

fn fields3(st: &Obj) -> (Obj, Obj, bool) {
    let c = st.ctor().expect("a channel state");
    (c.field(0).clone(), c.field(1).clone(), c.u8(0) != 0)
}

/// A bounded channel's state.
struct BoundedState {
    producers: Obj,
    consumers: Obj,
    capacity: Obj,
    buf: Obj,
    buf_count: usize,
    send_idx: usize,
    recv_idx: usize,
    closed: bool,
}

impl BoundedState {
    fn read(st: &Obj) -> BoundedState {
        let c = st.ctor().expect("a Bounded.State");
        let n = |o: &Obj| o.unbox().expect("a small Nat");
        BoundedState {
            producers: c.field(0).clone(),
            consumers: c.field(1).clone(),
            capacity: c.field(2).clone(),
            buf: c.field(3).clone(),
            buf_count: n(c.field(4)),
            send_idx: n(c.field(5)),
            recv_idx: n(c.field(6)),
            closed: c.u8(0) != 0,
        }
    }

    fn write(self) -> Obj {
        Obj::new_ctor(
            0,
            [
                self.producers,
                self.consumers,
                self.capacity,
                self.buf,
                Obj::boxed(self.buf_count),
                Obj::boxed(self.send_idx),
                Obj::boxed(self.recv_idx),
            ],
            1,
        )
        .u8(0, self.closed as u8)
        .finish()
    }

    fn cap(&self) -> usize {
        self.capacity.unbox().expect("a small capacity")
    }

    fn slot(&self, i: usize) -> Ref<Obj, Obj> {
        Ref::from_obj(LArray::<Obj>::cast_ref(&self.buf).as_slice()[i].clone())
    }
}

/// `incMod idx cap`.
fn inc_mod(idx: usize, cap: usize) -> usize {
    if idx + 1 == cap { 0 } else { idx + 1 }
}

// ----- `CloseableChannel.new`

fn mutex_new(st: Obj) -> Obj {
    crate::system::lean_std::sync::mutex::mutex_new(st).into_obj()
}

fn new_flavor(capacity: Option<usize>) -> Obj {
    match capacity {
        // `Unbounded.new`
        None => Obj::new_ctor(
            0,
            [mutex_new(state3(queue_empty(), queue_empty(), false))],
            0,
        )
        .finish(),
        // `Zero.new`
        Some(0) => Obj::new_ctor(
            1,
            [mutex_new(state3(queue_empty(), queue_empty(), false))],
            0,
        )
        .finish(),
        // `Bounded.new`: one reference per slot, each `none`
        Some(cap) => {
            let buf: Vec<Obj> = (0..cap).map(|_| mk_ref(none())).collect();
            let st = BoundedState {
                producers: queue_empty(),
                consumers: queue_empty(),
                capacity: Obj::boxed(cap),
                buf: LArray::from_vec(buf).into_obj(),
                buf_count: 0,
                send_idx: 0,
                recv_idx: 0,
                closed: false,
            };
            Obj::new_ctor(2, [mutex_new(st.write())], 0).finish()
        }
    }
}

/// The flavor's tag and its mutex.
fn flavor(ch: &Obj) -> (u8, Obj) {
    let c = ch.ctor().expect("a CloseableChannel");
    (c.tag(), c.field(0).clone())
}

// ----- `send`

/// `Unbounded.trySend ch v` (the state's lock held): `v` handed to the first consumer that takes
/// it, else enqueued; `false` when closed.
fn unbounded_try_send(r: &Ref<Obj, Obj>, v: &Obj) -> bool {
    let (values, mut consumers, closed) = fields3(&get(r));
    if closed {
        return false;
    }
    loop {
        if let Some((consumer, rest)) = dequeue(&consumers) {
            consumers = rest;
            let success = consumer_resolve(&consumer, some(v.clone()));
            set(r, state3(values.clone(), consumers.clone(), false));
            if success {
                return true;
            }
        } else {
            set(r, state3(enqueue(&values, v.clone()), consumers, false));
            return true;
        }
    }
}

/// `Zero.trySend' v`: the value handed to the first consumer that takes it; `false` when none does.
fn zero_try_send(r: &Ref<Obj, Obj>, v: &Obj) -> bool {
    loop {
        let (producers, consumers, closed) = fields3(&get(r));
        let Some((consumer, rest)) = dequeue(&consumers) else {
            return false;
        };
        let success = consumer_resolve(&consumer, some(v.clone()));
        set(r, state3(producers, rest, closed));
        if success {
            return true;
        }
    }
}

/// `Bounded.trySend' v`: the value put in the next free slot, a waiting consumer woken; `false`
/// when the buffer is full.
fn bounded_try_send(r: &Ref<Obj, Obj>, v: &Obj) -> bool {
    let mut st = BoundedState::read(&get(r));
    if st.buf_count == st.cap() {
        return false;
    }
    set(&st.slot(st.send_idx), some(v.clone()));
    st.buf_count += 1;
    st.send_idx = inc_mod(st.send_idx, st.cap());
    if let Some((consumer, rest)) = dequeue(&st.consumers) {
        // `Bounded.Consumer.resolve consumer true`
        promise_resolve(
            consumer.ctor().expect("a Bounded.Consumer").field(0),
            Obj::boxed(1),
        );
        st.consumers = rest;
    }
    set(r, st.write());
    true
}

/// `CloseableChannel.send ch v`: a task of `.ok ()` once sent, `.error .closed` if the channel is
/// closed first.
fn closeable_send(ch: Obj, v: Obj) -> Obj {
    let (tag, m) = flavor(&ch);
    match tag {
        0 => {
            let sent = atomically(&m, |r| unbounded_try_send(r, &v));
            task_pure(if sent {
                ok(Obj::boxed(0))
            } else {
                error(closed_error())
            })
        }
        1 => atomically(&m, |r| {
            if fields3(&get(r)).2 {
                return task_pure(error(closed_error()));
            }
            if zero_try_send(r, &v) {
                return task_pure(ok(Obj::boxed(0)));
            }
            let promise = promise_new();
            let (producers, consumers, closed) = fields3(&get(r));
            let pair = Obj::new_ctor(0, [v.clone(), promise.clone()], 0).finish();
            set(r, state3(enqueue(&producers, pair), consumers, closed));
            task_map_sync(promise_result(&promise), |res| match option(&res) {
                Some(b) if bool_of(&b) => ok(Obj::boxed(0)),
                _ => error(closed_error()),
            })
        }),
        _ => bounded_send(ch, m, v),
    }
}

/// `Bounded.send ch v`: a waiting producer when the buffer is full, which tries again once a
/// consumer frees a slot.
fn bounded_send(ch: Obj, m: Obj, v: Obj) -> Obj {
    let m2 = m.clone();
    atomically(&m2, |r| {
        if BoundedState::read(&get(r)).closed {
            return task_pure(error(closed_error()));
        }
        if bounded_try_send(r, &v) {
            return task_pure(ok(Obj::boxed(0)));
        }
        let promise = promise_new();
        let mut st = BoundedState::read(&get(r));
        st.producers = enqueue(&st.producers, promise.clone());
        set(r, st.write());
        let caps = vec![ch.clone(), m.clone(), v.clone()];
        bind_task(
            promise_result(&promise),
            Nat::small(0),
            false,
            caps,
            |c, res| {
                if option(&res).is_some_and(|b| bool_of(&b)) {
                    bounded_send(c[0].take(), c[1].take(), c[2].take())
                } else {
                    task_pure(error(closed_error()))
                }
            },
        )
    })
}

// ----- `recv`

/// `Unbounded.tryRecv'` / `Zero.tryRecv'` / `Bounded.tryRecv'`: the next value, if any (a zero
/// channel's producer told its value was taken; a bounded channel's slot freed and a producer
/// woken).
fn try_recv(tag: u8, r: &Ref<Obj, Obj>) -> Option<Obj> {
    match tag {
        0 => {
            let (values, consumers, closed) = fields3(&get(r));
            let (a, rest) = dequeue(&values)?;
            set(r, state3(rest, consumers, closed));
            Some(a)
        }
        1 => {
            let (producers, consumers, closed) = fields3(&get(r));
            let (pair, rest) = dequeue(&producers)?;
            set(r, state3(rest, consumers, closed));
            let c = pair.ctor().expect("a pair");
            promise_resolve(c.field(1), Obj::boxed(1));
            Some(c.field(0).clone())
        }
        _ => {
            let mut st = BoundedState::read(&get(r));
            if st.buf_count == 0 {
                return None;
            }
            let val =
                lean_types::externs::init::system::st::r_ref_swap(&st.slot(st.recv_idx), none());
            st.buf_count -= 1;
            st.recv_idx = inc_mod(st.recv_idx, st.cap());
            if let Some((producer, rest)) = dequeue(&st.producers) {
                promise_resolve(&producer, Obj::boxed(1));
                st.producers = rest;
            }
            set(r, st.write());
            option(&val)
        }
    }
}

/// `CloseableChannel.recv ch`: a task of the next value, `none` once the channel is closed and
/// drained.
fn closeable_recv(ch: Obj) -> Obj {
    let (tag, m) = flavor(&ch);
    if tag == 2 {
        return bounded_recv(ch, m);
    }
    atomically(&m, |r| {
        if let Some(v) = try_recv(tag, r) {
            return task_pure(some(v));
        }
        let (a, consumers, closed) = fields3(&get(r));
        if closed {
            return task_pure(none());
        }
        let promise = promise_new();
        let normal = Obj::new_ctor(0, [promise.clone()], 0).finish();
        set(r, state3(a, enqueue(&consumers, normal), closed));
        // `promise.result?.map (sync := true) (·.bind id)`
        task_map_sync(promise_result(&promise), |res| {
            option(&res).unwrap_or_else(none)
        })
    })
}

/// `Bounded.recv ch`: a waiting consumer when the buffer is empty, which tries again once a
/// producer fills a slot.
fn bounded_recv(ch: Obj, m: Obj) -> Obj {
    let m2 = m.clone();
    atomically(&m2, |r| {
        if let Some(v) = try_recv(2, r) {
            return task_pure(some(v));
        }
        let mut st = BoundedState::read(&get(r));
        if st.closed {
            return task_pure(none());
        }
        let promise = promise_new();
        let consumer = Obj::new_ctor(0, [promise.clone(), none()], 0).finish();
        st.consumers = enqueue(&st.consumers, consumer);
        set(r, st.write());
        let caps = vec![ch.clone(), m.clone()];
        bind_task(
            promise_result(&promise),
            Nat::small(0),
            false,
            caps,
            |c, res| {
                if option(&res).is_some_and(|b| bool_of(&b)) {
                    bounded_recv(c[0].take(), c[1].take())
                } else {
                    task_pure(none())
                }
            },
        )
    })
}

// ----- `Std.Channel`

/// `Std.Channel.new capacity` (BaseIO): `⟨← CloseableChannel.new capacity⟩`.
#[lean_obj::lean_export("Std.Channel.new", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn new(capacity: lean_types::Option<Nat>) -> Channel<Obj> {
    use lean_types::OptionApi as _;
    let cap = capacity.get().map(|n| {
        n.to_small()
            .expect("a channel's capacity fits a machine word")
    });
    Channel::mk(new_flavor(cap))
}

/// Lean's report where a `Channel` turns out to be closed, which only code that makes one by its hidden constructor can do. Both
/// callers go on with a task of the default.
fn closed(of: &str, line: u32, col: u32) {
    let report = format!(
        "PANIC at Std.Channel.{of} Std.Sync.Channel:{line}:{col}: unreachable code has been reached"
    );
    let unit = Inhabited::mk(Obj::boxed(0));
    lean_types::externs::init::prelude::panic_core(&unit, lean_obj::LString::new(&report));
}

/// `Std.Channel.send ch v` (BaseIO): a task of `()` once `v` is sent.
#[lean_obj::lean_export("Std.Channel.send", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn send(ch: Channel<Obj>, v: Obj) -> lean_types::Task<Obj> {
    let t = closeable_send(ch.inner().clone(), v);
    lean_types::Task::from_obj(bind_task(t, Nat::small(0), true, Vec::new(), |_, res| {
        if res.ctor().expect("an Except").tag() != 1 {
            closed("send", 872, 21);
        }
        task_pure(Obj::boxed(0))
    }))
}

/// `Std.Channel.recv ch` (BaseIO): a task of the next value.
#[lean_obj::lean_export("Std.Channel.recv", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn recv(inst: Inhabited<Obj>, ch: Channel<Obj>) -> lean_types::Task<Obj> {
    let t = closeable_recv(ch.inner().clone());
    let caps = vec![inst.into_obj()];
    lean_types::Task::from_obj(bind_task(t, Nat::small(0), true, caps, |caps, res| {
        task_pure(option(&res).unwrap_or_else(|| {
            closed("recv", 883, 16);
            caps[0].clone()
        }))
    }))
}

/// `Std.Channel.sync ch`: the channel itself (`Channel.Sync α := Channel α`).
#[lean_obj::lean_export("Std.Channel.sync", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn sync(ch: &Channel<Obj>) -> Obj {
    ch.as_obj().clone()
}

/// `Std.Channel.Sync.send ch v` (BaseIO): `IO.wait (← Channel.send ch v)`.
#[lean_obj::lean_export("Std.Channel.Sync.send", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn sync_send(ch: Obj, v: Obj) {
    let t = send(Channel::from_obj(ch), v);
    let _ = lean_types::externs::init::system::io::io_wait(t);
}

/// `Std.Channel.forAsync f ch prio` (BaseIO): `f` called on every value received, each after the
/// last, in tasks of priority `prio`; a task that never finishes (a `Channel` never closes).
///
/// Each step is a task that finishes once it has called `f` and started the next step (spec 002
/// FR29), not Lean's `do f v; ch.forAsync f prio`, whose step finishes with the next step's task:
/// every step stayed pending to the channel's end, a task, its state and its continuation for
/// each value received (a language server's file worker sends hundreds of messages an edit
/// through one). The task returned is a promise's that no step resolves, carried by every step so
/// that it is never dropped (a dropped promise's task finishes).
#[lean_obj::lean_export("Std.Channel.forAsync", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn for_async(
    inst: Inhabited<Obj>,
    f: Obj,
    ch: Channel<Obj>,
    prio: Nat,
) -> lean_types::Task<Obj> {
    let p = promise_new();
    let never = task_map_sync(promise_result(&p), |_| Obj::boxed(0));
    for_async_step(inst.into_obj(), f, ch.into_obj(), prio, p);
    lean_types::Task::from_obj(never)
}

/// A step of [`for_async`]: once a value is received, `f` called on it (a `BaseIO Unit`, run with
/// the world) and the next step started; the step's task (kept alive by the task manager until it
/// runs) then finishes. `p` is the loop's promise.
fn for_async_step(inst: Obj, f: Obj, ch: Obj, prio: Nat, p: Obj) {
    let t = recv(
        Inhabited::from_obj(inst.clone()),
        Channel::from_obj(ch.clone()),
    );
    let caps = vec![inst, f, ch, prio.clone().into_obj(), p];
    let _ = bind_task(t.into_obj(), prio, false, caps, |c, v| {
        let _ = Closure::cast_ref(&c[1]).apply2(v, Obj::boxed(0));
        for_async_step(
            c[0].take(),
            c[1].take(),
            c[2].take(),
            Nat::from_obj(c[3].take()),
            c[4].take(),
        );
        task_pure(Obj::boxed(0))
    });
}

// ----- `Std.CloseableChannel`'s instances: the functions Lean's compiler makes of them (spec 002 FR7)

/// `instance : ToString Error`'s `toString` (`CloseableChannel.instToStringError._lam_0`), of the
/// error's index (`closed`, `alreadyClosed`).
#[lean_obj::lean_export("Std.CloseableChannel.instToStringError._lam_0", boxed)]
pub fn inst_to_string_error_lam_0(e: u8) -> Obj {
    lean_obj::LString::new(match e {
        0 => "trying to send on an already closed channel",
        _ => "trying to close an already closed channel",
    })
    .into_obj()
}

/// `instance : MonadLift (EIO Error) IO`'s `monadLift x`
/// (`CloseableChannel.instMonadLiftEIOErrorIO._lam_0`): `EIO.toIO (.userError <| toString ·) x`,
/// run: `x`'s value, or its error as `IO.userError` of its message.
#[lean_obj::lean_export("Std.CloseableChannel.instMonadLiftEIOErrorIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_eioerror_io_lam_0(x: Obj) -> Obj {
    let r = lean_obj::closure::decode_est_out(Closure::from_obj(x).into_apply1(Obj::boxed(0)));
    lean_obj::closure::est_out(r.map_err(|e| {
        let index = e.unbox().expect("a CloseableChannel.Error") as u8;
        let msg = lean_obj::LString::from_obj(inst_to_string_error_lam_0(index));
        crate::system::init::system::io_error::user_error(msg).into_obj()
    }))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_std_closeablechannel_instmonadlifteioerrorio_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___boxed" / 3;
        pap fn p_l_std_closeablechannel_insttostringerror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_CloseableChannel_instToStringError___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.CloseableChannel.instMonadLiftEIOErrorIO", module = "Std.Sync.Channel")] pub c_l_std_closeablechannel_instmonadlifteioerrorio "Std.CloseableChannel.instMonadLiftEIOErrorIO" = { obj(p_l_std_closeablechannel_instmonadlifteioerrorio_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.CloseableChannel.instToStringError", module = "Std.Sync.Channel")] pub c_l_std_closeablechannel_insttostringerror "Std.CloseableChannel.instToStringError" = { obj(p_l_std_closeablechannel_insttostringerror_lam_0_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "channel/derived.rs"]
pub mod derived;
