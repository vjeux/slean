//! spec 015 FR90: an evaluation runs on a stack of its own, which an error can leave for good.
#![cfg(feature = "abi")]

use slean_base::scoped;
use slean_base::stack::low;
use slean_rt_core::second_stack::{evaluate, gives_up_a_try, leave, tries};
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, Ordering};

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static FRAMES: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    static WHERE: RefCell<&'static str> = const { RefCell::new("outside") };
}
static SHARED: AtomicU32 = AtomicU32::new(0);

slean_base::noted! {
    fn note { depth: cell(DEPTH), frames: stack(FRAMES) }
}

/// A frame that says when it drops.
struct Says(&'static AtomicU32);
impl Drop for Says {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[inline(never)]
fn down(n: u32, then: &dyn Fn()) -> u32 {
    let below = if n == 0 {
        then();
        0
    } else {
        down(n - 1, then)
    };
    std::hint::black_box(below) + 1
}

/// spec 015 FR90: an evaluation that returns gives what it returns, one inside another too, and a panic
/// goes on on the first stack; one that is left gives nothing, its frames never drop, and the ones
/// around it go on.
#[test]
fn an_evaluation_returns_or_is_left_for_good() {
    static DROPPED: AtomicU32 = AtomicU32::new(0);
    assert_eq!(evaluate(|| down(100, &|| ())), Some(101));
    let left = evaluate(|| {
        let _says = Says(&DROPPED);
        down(100, &|| assert!(leave()))
    });
    assert_eq!(left, None);
    assert_eq!(DROPPED.load(Ordering::Relaxed), 0);
    let outer = evaluate(|| {
        let _says = Says(&DROPPED);
        let mut n = 1;
        assert_eq!(evaluate(|| down(10, &|| assert!(leave()))), None);
        assert_eq!(evaluate(|| n += 1), Some(()));
        n
    });
    assert_eq!(outer, Some(2));
    assert_eq!(DROPPED.load(Ordering::Relaxed), 1);
    let panicked = std::panic::catch_unwind(|| evaluate(|| panic!("goes on")));
    assert!(panicked.is_err());
    assert!(!leave(), "no evaluation runs");
}

/// spec 015 FR128: what's only tried is given up where it comes to an error, also one that ends a run, and the run goes on. An evaluation inside of a try isn't given up by that, nor is
/// one that has a try inside, nor a try that holds what others wait for.
#[test]
fn a_try_is_given_up_and_the_run_goes_on() {
    static DROPPED: AtomicU32 = AtomicU32::new(0);
    static LOCK: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);
    assert_eq!(tries(|| down(100, &|| ())), Some(101));
    let given_up = tries(|| {
        let _says = Says(&DROPPED);
        down(100, &gives_up_a_try)
    });
    assert_eq!(given_up, None);
    let ended = tries(|| {
        down(10, &|| {
            slean_rt_core::object::damaged(std::path::Path::new("A.slean"), "cut short")
        })
    });
    assert_eq!(ended, None, "nobody hears of it, and nothing ends");
    // (none runs, so this does nothing)
    gives_up_a_try();
    let inside = tries(|| evaluate(|| down(10, &gives_up_a_try)));
    assert_eq!(inside, Some(Some(11)));
    let around = evaluate(|| (tries(|| down(10, &gives_up_a_try)), 7));
    assert_eq!(around, Some((None, 7)));
    let holds = tries(|| {
        let _held = LOCK.lock().unwrap();
        gives_up_a_try();
        8
    });
    assert_eq!(holds, Some(8));
    assert_eq!(DROPPED.load(Ordering::Relaxed), 0);
}

/// spec 015 FR90: what the calls of an evaluation changed for their extent is put back when it is left: a
/// noted number and stack, a replaced value and what other threads see.
#[test]
fn what_calls_changed_for_their_extent_is_put_back() {
    scoped::note_with(note);
    let state = || {
        let depth = DEPTH.get();
        let frames = FRAMES.with_borrow(Vec::clone);
        let at = WHERE.with_borrow(|w| *w);
        (depth, frames, at, SHARED.load(Ordering::Relaxed))
    };
    let changing = |then: &dyn Fn()| {
        let _depth = scoped::raise(&DEPTH);
        let _frame = scoped::push(&FRAMES, 7);
        let _at = scoped::replace(&WHERE, "inside");
        SHARED.fetch_add(1, Ordering::Relaxed);
        let _shared = scoped::if_left(|| {
            SHARED.fetch_sub(1, Ordering::Relaxed);
        });
        then();
        SHARED.fetch_sub(1, Ordering::Relaxed);
    };
    changing(&|| {
        let before = (1, vec![7], "inside", 1);
        assert_eq!(state(), before);
        let left = evaluate(|| {
            changing(&|| {
                assert_eq!(state(), (2, vec![7, 7], "inside", 2));
                assert!(leave());
            })
        });
        assert_eq!(left, None);
        assert_eq!(state(), before);
        assert_eq!(evaluate(|| changing(&|| ())), Some(()));
        assert_eq!(state(), before);
    });
    assert_eq!(state(), (0, vec![], "outside", 0));
}

/// spec 015 FR90: an evaluation isn't left while its thread holds a lock that it took in it, or makes a
/// value that others wait for; with one it held before, it is.
#[test]
fn an_evaluation_that_holds_a_lock_is_not_left() {
    static LOCK: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);
    static ONCE: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    let held = evaluate(|| {
        let _held = LOCK.lock().unwrap();
        leave()
    });
    assert_eq!(held, Some(false));
    assert_eq!(evaluate(|| *ONCE.get_or_init(leave)), Some(false));
    let _before = LOCK.lock().unwrap();
    assert_eq!(evaluate(leave), None);
    // What others wait for unseen counts the same way, counted rather than seen as held or not:
    // the event loop's thread holds one for its whole life, and a callback there that begins an
    // evaluation and takes another must not be left with it.
    let _unseen = slean_base::sync::unseen();
    assert_eq!(
        evaluate(|| {
            let _another = slean_base::sync::unseen();
            leave()
        }),
        Some(false)
    );
    assert_eq!(evaluate(leave), None);
}

/// spec 015 FR90, spec 010 FR116: an evaluation isn't left while other threads may read its frames: in a `scope`, or while it lends a
/// function. (A loan that was left stayed open, and whoever had it called into a stack that goes back with the session.) One inside such
/// an evaluation is, whose own frames nobody reads.
#[test]
fn an_evaluation_that_lends_is_not_left() {
    use slean_os::lend::lend;
    let in_a_scope = evaluate(|| slean_base::sync::scope(|_| leave()));
    assert_eq!(in_a_scope, Some(false));
    let mut loan = None;
    let lends = evaluate(|| {
        let mine = [7u64; 64];
        let f = |_: &usize| assert_eq!(mine, [7; 64]);
        lend(&f, |l| {
            loan = Some(l.clone());
            let inner = evaluate(|| down(10, &|| assert!(leave())));
            (leave(), inner)
        })
    });
    assert_eq!(lends, Some((false, None)));
    assert!(loan.expect("it was lent").enter().is_none());
    assert_eq!(evaluate(leave), None, "nothing is lent any more");
}

/// spec 015 FR90: an evaluation that can't be left changes nothing on its way to finding that out.
/// In a build that unwinds it goes on as a panic through frames that expect their own state, so a
/// thread-local that can be put back must still hold the evaluation's value where another one
/// refuses.
#[test]
fn an_evaluation_that_cant_be_left_puts_nothing_back() {
    scoped::note_with(note);
    let refused = evaluate(|| {
        DEPTH.set(9);
        FRAMES.with_borrow(|_| leave())
    });
    assert_eq!(refused, Some(false));
    assert_eq!(DEPTH.get(), 9, "nothing was put back");
    DEPTH.set(0);
}

/// spec 015 FR90: a recursion may go as deep as on one stack, whichever part of it an evaluation begins in, on the
/// thread's own stack or in another evaluation: what is left of the stack is the same on both sides of its start.
#[test]
fn an_evaluation_has_what_is_left_of_its_threads_stack() {
    let left = || {
        let here = 0u8;
        (&raw const here).addr() - low()
    };
    fn here_and_in_another(left: &dyn Fn() -> usize, depth: u32) {
        down(1000, &|| {
            let before = left();
            let inside = evaluate(left).unwrap();
            assert!(before.abs_diff(inside) < 4096, "{before} {inside}");
            if depth > 0 {
                evaluate(|| here_and_in_another(left, depth - 1)).unwrap();
            }
            assert!(left().abs_diff(before) < 4096);
        });
    }
    // (the thread's stack is noted at its start, as those of Lean's threads are)
    evaluate(|| ()).unwrap();
    here_and_in_another(&left, 3);
}

/// spec 015 FR90: every second stack is as large as the thread's own, whichever evaluation got it first: so a recursion ends by what's left of it (as Lean's end with an error), and
/// never runs over it.
#[test]
fn a_second_stack_that_is_used_again_is_as_large_as_any() {
    const SIZE: usize = 24 << 20;
    /// Goes down until `left` bytes are left, and does `then` there.
    #[inline(never)]
    fn until(left: usize, then: &dyn Fn()) -> usize {
        let frame = std::hint::black_box([left; 512]);
        let below = match slean_base::stack::left() > left {
            true => until(left, then),
            false => {
                then();
                0
            }
        };
        below + std::hint::black_box(&frame)[7] / left.max(1)
    }
    let run = || {
        let _signals = slean_base::stack::started_with(SIZE);
        let to_the_end = || assert!(evaluate(|| until(0, &|| ())).is_some());
        to_the_end();
        evaluate(|| {
            // one that begins where little is left, and is over; then one that has it all
            until(1 << 20, &|| to_the_end());
            to_the_end();
            assert_eq!(evaluate(|| until(0, &|| assert!(leave()))), None);
            to_the_end();
        })
        .unwrap();
        to_the_end();
    };
    let thread = slean_base::thread::Builder::new().stack_size(SIZE);
    thread.spawn(run).unwrap().join().unwrap();
}

/// spec 015 FR90: a thread that has evaluated gives back what it had for itself as it ends, as any other does, whether it had that before or since.
#[test]
fn a_thread_that_evaluated_ends_as_any_other() {
    static DROPPED: AtomicU32 = AtomicU32::new(0);
    thread_local! {
        static BEFORE: Says = const { Says(&DROPPED) };
        static INSIDE: Says = const { Says(&DROPPED) };
    }
    for (has_some, drops) in [(true, 2), (false, 1)] {
        let run = move || {
            if has_some {
                BEFORE.with(|_| ());
            }
            assert_eq!(evaluate(|| INSIDE.with(|_| 7)), Some(7));
            assert_eq!(evaluate(|| down(10, &|| assert!(leave()))), None);
            assert_eq!(evaluate(|| evaluate(|| 8)), Some(Some(8)));
            assert_eq!(DROPPED.load(Ordering::Relaxed), 0);
        };
        let thread = slean_base::thread::Builder::new();
        thread.spawn(run).unwrap().join().unwrap();
        assert_eq!(DROPPED.swap(0, Ordering::Relaxed), drops);
    }
}

/// spec 015 FR90: ten thousand evaluations that are left cost what their frames hold, and no more address
/// space than that: the rest of each stack goes back at once. In a process of its own, whose memory no other test's
/// threads change.
#[cfg(target_os = "linux")]
#[test]
fn stacks_that_were_left_keep_their_frames_only() {
    const NAME: &str = "stacks_that_were_left_keep_their_frames_only";
    if std::env::var_os("SLEAN_TEST_CHILD").is_none() {
        let o = child(NAME, "");
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stdout));
        return;
    }
    let status = |field: &str| -> u64 {
        let s = std::fs::read_to_string("/proc/self/status").unwrap();
        let line = s.lines().find_map(|l| l.strip_prefix(field)).unwrap();
        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    };
    let before = (status("VmRSS"), status("VmSize"));
    for _ in 0..10_000 {
        assert_eq!(evaluate(|| down(20, &|| assert!(leave()))), None);
    }
    let (rss, size) = (status("VmRSS") - before.0, status("VmSize") - before.1);
    assert!(rss < 10_000 * 32, "{rss} KiB");
    assert!(size < 10_000 * 32, "{size} KiB");
}

/// This test program with the test `name` alone, in a process that the shell's `limit` holds for.
#[cfg(target_os = "linux")]
fn child(name: &str, limit: &str) -> std::process::Output {
    std::process::Command::new("sh")
        .args(["-c", &format!("{limit} exec \"$0\" --exact {name}")])
        .arg(std::env::current_exe().unwrap())
        .env("SLEAN_TEST_CHILD", "1")
        .output()
        .unwrap()
}

/// spec 015 FR90: where address space is limited, evaluations take none for a second stack, which the next
/// thread or import would miss: they run on the thread's, and can't be left.
#[cfg(target_os = "linux")]
#[test]
fn under_an_address_space_limit_evaluations_have_no_stack_of_their_own() {
    const NAME: &str = "under_an_address_space_limit_evaluations_have_no_stack_of_their_own";
    if std::env::var_os("SLEAN_TEST_CHILD").is_some() {
        assert_eq!(evaluate(|| down(10, &|| assert!(!leave()))), Some(11));
        // (what can't be given up isn't tried: spec 015 FR128)
        assert_eq!(tries(|| down(10, &|| panic!("nobody begins it"))), None);
        return;
    }
    let o = child(NAME, "ulimit -v 16000000;");
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stdout));
    // (without the limit it can be left, unless this system counts reservations anyway)
    let counts = std::fs::read("/proc/sys/vm/overcommit_memory").unwrap();
    assert_eq!(child(NAME, "").status.success(), counts.starts_with(b"2"));
}

/// Calls `f` with a number of its own in each register that a function must leave as it was: whether each has
/// its number afterwards.
#[cfg(all(target_arch = "x86_64", unix))]
#[unsafe(naked)]
extern "C" fn leaves_the_registers(f: extern "C" fn()) -> bool {
    core::arch::naked_asm!(
        "push rbx",
        "push rbp",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 8",
        "mov ebx, 1",
        "mov ebp, 2",
        "mov r12d, 3",
        "mov r13d, 4",
        "mov r14d, 5",
        "mov r15d, 6",
        "call rdi",
        "xor eax, eax",
        "xor rbx, 1",
        "or rax, rbx",
        "xor rbp, 2",
        "or rax, rbp",
        "xor r12, 3",
        "or rax, r12",
        "xor r13, 4",
        "or rax, r13",
        "xor r14, 5",
        "or rax, r14",
        "xor r15, 6",
        "or rax, r15",
        "sete al",
        "add rsp, 8",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbp",
        "pop rbx",
        "ret",
    )
}

/// As the one before, by Windows' convention: `rdi`, `rsi` and `xmm6` to `xmm15` are to stay as they were, too.
#[cfg(all(target_arch = "x86_64", windows))]
#[unsafe(naked)]
extern "C" fn leaves_the_registers(f: extern "C" fn()) -> bool {
    core::arch::naked_asm!(
        "push rbx",
        "push rbp",
        "push rdi",
        "push rsi",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 200",
        "movaps [rsp + 32], xmm6",
        "movaps [rsp + 48], xmm7",
        "movaps [rsp + 64], xmm8",
        "movaps [rsp + 80], xmm9",
        "movaps [rsp + 96], xmm10",
        "movaps [rsp + 112], xmm11",
        "movaps [rsp + 128], xmm12",
        "movaps [rsp + 144], xmm13",
        "movaps [rsp + 160], xmm14",
        "movaps [rsp + 176], xmm15",
        "mov ebx, 1",
        "mov ebp, 2",
        "mov edi, 3",
        "mov esi, 4",
        "mov r12d, 5",
        "mov r13d, 6",
        "mov r14d, 7",
        "mov r15d, 8",
        "movq xmm6, rbx",
        "movq xmm7, rbp",
        "movq xmm8, rdi",
        "movq xmm9, rsi",
        "movq xmm10, r12",
        "movq xmm11, r13",
        "movq xmm12, r14",
        "movq xmm13, r15",
        "movq xmm14, rbx",
        "movq xmm15, rbp",
        "call rcx",
        "xor eax, eax",
        "movq rdx, xmm6",
        "xor rdx, 1",
        "or rax, rdx",
        "movq rdx, xmm7",
        "xor rdx, 2",
        "or rax, rdx",
        "movq rdx, xmm8",
        "xor rdx, 3",
        "or rax, rdx",
        "movq rdx, xmm9",
        "xor rdx, 4",
        "or rax, rdx",
        "movq rdx, xmm10",
        "xor rdx, 5",
        "or rax, rdx",
        "movq rdx, xmm11",
        "xor rdx, 6",
        "or rax, rdx",
        "movq rdx, xmm12",
        "xor rdx, 7",
        "or rax, rdx",
        "movq rdx, xmm13",
        "xor rdx, 8",
        "or rax, rdx",
        "movq rdx, xmm14",
        "xor rdx, 1",
        "or rax, rdx",
        "movq rdx, xmm15",
        "xor rdx, 2",
        "or rax, rdx",
        "xor rbx, 1",
        "or rax, rbx",
        "xor rbp, 2",
        "or rax, rbp",
        "xor rdi, 3",
        "or rax, rdi",
        "xor rsi, 4",
        "or rax, rsi",
        "xor r12, 5",
        "or rax, r12",
        "xor r13, 6",
        "or rax, r13",
        "xor r14, 7",
        "or rax, r14",
        "xor r15, 8",
        "or rax, r15",
        "sete al",
        "movaps xmm6, [rsp + 32]",
        "movaps xmm7, [rsp + 48]",
        "movaps xmm8, [rsp + 64]",
        "movaps xmm9, [rsp + 80]",
        "movaps xmm10, [rsp + 96]",
        "movaps xmm11, [rsp + 112]",
        "movaps xmm12, [rsp + 128]",
        "movaps xmm13, [rsp + 144]",
        "movaps xmm14, [rsp + 160]",
        "movaps xmm15, [rsp + 176]",
        "add rsp, 200",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rsi",
        "pop rdi",
        "pop rbp",
        "pop rbx",
        "ret",
    )
}

/// As the one for x86-64.
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
extern "C" fn leaves_the_registers(f: extern "C" fn()) -> bool {
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-160]!",
        "stp x19, x20, [sp, #16]",
        "stp x21, x22, [sp, #32]",
        "stp x23, x24, [sp, #48]",
        "stp x25, x26, [sp, #64]",
        "stp x27, x28, [sp, #80]",
        "stp d8, d9, [sp, #96]",
        "stp d10, d11, [sp, #112]",
        "stp d12, d13, [sp, #128]",
        "stp d14, d15, [sp, #144]",
        "mov x19, #1",
        "mov x20, #2",
        "mov x21, #3",
        "mov x22, #4",
        "mov x23, #5",
        "mov x24, #6",
        "mov x25, #7",
        "mov x26, #8",
        "mov x27, #9",
        "mov x28, #10",
        "fmov d8, x21",
        "fmov d9, x22",
        "fmov d10, x23",
        "fmov d11, x24",
        "fmov d12, x25",
        "fmov d13, x26",
        "fmov d14, x27",
        "fmov d15, x28",
        "blr x0",
        "cmp x19, #1",
        "ccmp x20, #2, #0, eq",
        "ccmp x21, #3, #0, eq",
        "ccmp x22, #4, #0, eq",
        "ccmp x23, #5, #0, eq",
        "ccmp x24, #6, #0, eq",
        "ccmp x25, #7, #0, eq",
        "ccmp x26, #8, #0, eq",
        "ccmp x27, #9, #0, eq",
        "ccmp x28, #10, #0, eq",
        "fmov x9, d8",
        "ccmp x9, #3, #0, eq",
        "fmov x9, d9",
        "ccmp x9, #4, #0, eq",
        "fmov x9, d10",
        "ccmp x9, #5, #0, eq",
        "fmov x9, d11",
        "ccmp x9, #6, #0, eq",
        "fmov x9, d12",
        "ccmp x9, #7, #0, eq",
        "fmov x9, d13",
        "ccmp x9, #8, #0, eq",
        "fmov x9, d14",
        "ccmp x9, #9, #0, eq",
        "fmov x9, d15",
        "ccmp x9, #10, #0, eq",
        "cset w0, eq",
        "ldp x19, x20, [sp, #16]",
        "ldp x21, x22, [sp, #32]",
        "ldp x23, x24, [sp, #48]",
        "ldp x25, x26, [sp, #64]",
        "ldp x27, x28, [sp, #80]",
        "ldp d8, d9, [sp, #96]",
        "ldp d10, d11, [sp, #112]",
        "ldp d12, d13, [sp, #128]",
        "ldp d14, d15, [sp, #144]",
        "ldp x29, x30, [sp], #160",
        "ret",
    )
}

/// spec 015 FR90: whoever asks for an evaluation finds its registers as they were, however the evaluation
/// ended: the compiler keeps values in them over a call.
#[test]
fn an_evaluation_leaves_the_registers_as_they_were() {
    extern "C" fn spoils() {
        extern "C" fn nothing() {}
        // (it puts numbers of its own there)
        assert!(leaves_the_registers(nothing));
    }
    extern "C" fn returns() {
        assert_eq!(evaluate(|| spoils()), Some(()));
    }
    extern "C" fn is_left() {
        extern "C" fn leaves() {
            assert!(leave());
        }
        assert_eq!(evaluate(|| leaves_the_registers(leaves)), None);
    }
    assert!(leaves_the_registers(returns));
    assert!(leaves_the_registers(is_left));
}
