//! The monad-generic traversals of slean-lean's data structures (`PersistentArray.mapM`,
//! `PersistentHashMap.mapM`, `Html.rewritePostM`, `TaggedText.mapM` and `rewriteM`), run through a
//! monad's dictionary as code generic over its monad runs them.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{BEq, BEqApi, Hashable, HashableApi, Monad};
use lean_types::lean::data::html::basic::{Html, HtmlApi};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi, TaggedTextView};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_init::core_data::init::control::{except, state};
use slean_lean::data::data::{html, json, persistent_array, persistent_hash_map};
use slean_lean::server::widget::tagged_text;

type TT = TaggedText<Obj>;

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

fn as_u64(o: &Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small Nat")
}

fn fun(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Obj {
    Closure::from_fn(arity, f).into_obj()
}

/// `ExceptT Nat (StateM (Array Nat))`: a program is a function of the log.
fn monad() -> Monad<Obj> {
    let id = slean_init::lean_globals::init::control::id::INST_MONAD.get();
    except::inst_monad(state::inst_monad(id.clone()))
}

/// `modify (·.push 1); pure (f x)`, or `throw 99` once the log holds `stop` numbers; `x` is the
/// argument `at` of `arity`.
fn step(arity: usize, at: usize, f: fn(Obj) -> Obj, stop: usize) -> Obj {
    fun(arity + 1, move |mut a| {
        let log = LArray::<Obj>::from_obj(a.pop().expect("the log"));
        let ctor = |tag, x| Obj::new_ctor(tag, [x], 0).finish();
        if log.len() == stop {
            return Prod::<Obj, Obj>::new(ctor(0, nat(99)), log.into_obj()).into_obj();
        }
        let x = f(a.swap_remove(at));
        Prod::<Obj, Obj>::new(ctor(1, x), log.push(nat(1)).into_obj()).into_obj()
    })
}

fn beq() -> BEq<Obj> {
    BEq::mk(fun(2, |a| {
        Obj::boxed((as_u64(&a[0]) == as_u64(&a[1])) as usize)
    }))
}

fn hashable() -> Hashable<Obj> {
    Hashable::mk(fun(1, |a| Boxed::new(as_u64(&a[0])).into_obj()))
}

fn numbers<'a>(xs: impl Iterator<Item = &'a Obj>) -> String {
    let mut xs: Vec<u64> = xs.map(as_u64).collect();
    xs.sort();
    format!("{xs:?}")
}

fn show_tagged(t: &TT) -> String {
    match t.view() {
        TaggedTextView::Text { a0 } => format!("{:?}", a0.as_str()),
        TaggedTextView::Append { a0 } => {
            let parts: Vec<String> = a0.iter().map(show_tagged).collect();
            format!("[{}]", parts.join(", "))
        }
        TaggedTextView::Tag { a0, a1 } => format!("<{}: {}>", as_u64(a0), show_tagged(a1)),
        _ => unreachable!(),
    }
}

/// One traversal: its input, the traversal with a step stopping at a log of so many numbers, the
/// steps it takes, and its input and result as text.
struct Traversal {
    name: &'static str,
    input: Obj,
    run: fn(Obj, usize) -> Obj,
    steps: usize,
    show: fn(&Obj) -> String,
    result: String,
}

fn traversals() -> Vec<Traversal> {
    fn succ(x: Obj) -> Obj {
        nat(as_u64(&x) + 1)
    }
    // 40 elements: a full leaf below the root, and a tail.
    let array = (1..=40).fold(persistent_array::empty(), |t, n| {
        persistent_array::push(t, nat(n))
    });
    let map = (1..=40).fold(persistent_hash_map::empty(&beq(), &hashable()), |m, n| {
        persistent_hash_map::insert(beq(), hashable(), m, nat(n), nat(n))
    });
    let text = |s: &str| Html::text(LString::new(s));
    let page = Html::seq(LArray::from_vec(vec![
        text("a"),
        Html::element(
            LString::new("p"),
            LArray::new(),
            Html::seq(LArray::from_vec(vec![text("b"), text("c")])),
        ),
    ]));
    let tagged = |s: &str| TT::text(LString::new(s));
    let message = || {
        TT::append(LArray::from_vec(vec![
            TT::tag(
                nat(1),
                TT::append(LArray::from_vec(vec![
                    tagged("a"),
                    TT::tag(nat(2), tagged("b")),
                ])),
            ),
            tagged("c"),
            TT::tag(nat(3), tagged("d")),
        ]))
    };
    let up_to = |from: u64, to: u64| format!("{:?}", (from..=to).collect::<Vec<u64>>());
    let show_message = |o: &Obj| show_tagged(TT::cast_ref(o));
    vec![
        Traversal {
            name: "PersistentArray.mapM",
            input: array.clone().into_obj(),
            run: |t, stop| {
                let t = PersistentArray::from_obj(t);
                persistent_array::map_m(monad(), step(1, 0, succ, stop), t)
            },
            steps: 40,
            show: |t| {
                let xs = persistent_array::to_array(PersistentArray::<Obj>::cast_ref(t));
                numbers(xs.iter())
            },
            result: up_to(2, 41),
        },
        Traversal {
            name: "PersistentArray.mapMAux",
            input: array.root().clone().into_obj(),
            run: |n, stop| {
                let f = step(1, 0, succ, stop);
                persistent_array::map_m_aux(monad(), f, lean_obj::Value::from_obj(n))
            },
            steps: 32,
            show: |n| {
                let xs = fun(2, |mut a| {
                    let x = a.pop().expect("x");
                    LArray::<Obj>::from_obj(a.remove(0)).push(x).into_obj()
                });
                let id = slean_init::lean_globals::init::control::id::INST_MONAD.get();
                let n = lean_obj::Value::from_obj(n.clone());
                let xs = persistent_array::foldl_m_aux(
                    id.clone(),
                    xs,
                    n,
                    LArray::<Obj>::new().into_obj(),
                );
                numbers(LArray::<Obj>::from_obj(xs).iter())
            },
            result: up_to(2, 33),
        },
        Traversal {
            name: "PersistentHashMap.mapM",
            input: map.into_obj(),
            run: |m, stop| {
                let m = lean_obj::Value::from_obj(m);
                persistent_hash_map::map_m(monad(), &beq(), &hashable(), m, step(1, 0, succ, stop))
            },
            steps: 40,
            show: |m| {
                let m = lean_obj::Value::from_obj(m.clone());
                let kvs = persistent_hash_map::to_array::<Obj, Obj>(&beq(), &hashable(), m);
                numbers(kvs.iter().map(|kv| kv.snd()))
            },
            result: up_to(2, 41),
        },
        Traversal {
            name: "Html.rewritePostM",
            input: page.into_obj(),
            run: |h, stop| {
                // `.seq #[h]` of every node
                let wrap = |h| Html::seq(LArray::from_vec(vec![Html::from_obj(h)])).into_obj();
                html::rewrite_post_m(monad(), step(1, 0, wrap, stop), Html::from_obj(h))
            },
            steps: 6,
            show: |h| {
                json::compress(html::to_json_to(Html::cast_ref(h).clone()))
                    .as_str()
                    .into()
            },
            result: r#"[[["a"],[{"a":[],"c":[[["b"],["c"]]],"t":"p"}]]]"#.into(),
        },
        Traversal {
            name: "TaggedText.mapM",
            input: message().into_obj(),
            run: |t, stop| {
                let t = TT::from_obj(t);
                tagged_text::map_m(monad(), step(1, 0, succ, stop), t)
            },
            steps: 3,
            show: show_message,
            result: r#"[<2: ["a", <3: "b">]>, "c", <4: "d">]"#.into(),
        },
        Traversal {
            name: "TaggedText.rewriteM",
            input: message().into_obj(),
            run: |t, stop| {
                // a tag's text alone
                let t = TT::from_obj(t);
                tagged_text::rewrite_m(monad(), step(2, 1, |t| t, stop), t)
            },
            steps: 2,
            show: show_message,
            result: r#"[["a", <2: "b">], "c", "d"]"#.into(),
        },
    ]
}

/// spec 002 FR34: the traversals carry the log, and what they have mapped, in place, and leave an
/// input something else holds as it was; one that a step stops, and one run again, give every
/// reference back once.
#[test]
fn traversals_of_data_structures_hand_their_values_on() {
    // (40 steps nest deeper in a debug build than a test's 2 MiB of stack)
    let run = std::thread::Builder::new().stack_size(64 << 20);
    run.spawn(check_traversals).unwrap().join().unwrap();
}

fn check_traversals() {
    for t in traversals() {
        let name = t.name;
        let before = (t.show)(&t.input);
        let held_once = |what: &str, o: &Obj| {
            assert_eq!(
                o.rc(),
                1,
                "{name}: {what}: a reference kept or given back twice"
            );
        };
        let log = || LArray::<Obj>::with_capacity(64).into_obj();
        for stop in [usize::MAX, 0, 1] {
            let program = (t.run)(t.input.clone(), stop);
            for _ in 0..2 {
                let l = log();
                let at = l.addr();
                let r = Closure::from_obj(program.clone()).into_apply1(l);
                let r = Prod::<Obj, Obj>::from_obj(r);
                let (v, l) = (r.fst().clone(), r.snd().clone());
                drop(r);
                assert_eq!(l.addr(), at, "{name}: the log was copied");
                held_once("the log", &l);
                let steps = LArray::<Obj>::cast_ref(&l).len();
                let ok = v.ctor().expect("an Except").tag() == 1;
                let x = v.ctor().expect("an Except").field(0).clone();
                drop(v);
                if stop == usize::MAX {
                    assert_eq!((ok, steps), (true, t.steps), "{name}");
                    assert_eq!((t.show)(&x), t.result, "{name}");
                    held_once("the result", &x);
                } else {
                    assert_eq!((ok, as_u64(&x), steps), (false, 99, stop), "{name}");
                }
            }
            drop(program);
            held_once("the input", &t.input);
            assert_eq!((t.show)(&t.input), before, "{name}: the input changed");
        }
    }
}

/// The bytes this thread's heap has handed out and not got back.
fn live() -> usize {
    let stats = slean_rt::alloc::heap_stats();
    stats
        .heaps
        .iter()
        .find(|h| h.mine)
        .map_or(0, |h| h.usage.live)
}

/// spec 002 FR34: a traversal keeps one list of what it has mapped, however many steps it takes. In a
/// monad that runs each step inside the one before (`Id`), one that copied it at every step held all
/// the copies until the last, 8 bytes for each pair of elements.
#[test]
fn traversals_of_data_structures_keep_one_accumulator() {
    let run = std::thread::Builder::new().stack_size(1 << 30);
    run.spawn(check_accumulators).unwrap().join().unwrap();
}

fn check_accumulators() {
    thread_local! {
        /// The steps taken, and what `live` says at the last.
        static STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        static AT_LAST: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }
    /// A step of `Id`, its argument the last of `arity`, that notes the memory in use at step `last`.
    fn noting(arity: usize, last: usize) -> Obj {
        fun(arity, move |mut a| {
            STEPS.set(STEPS.get() + 1);
            if STEPS.get() == last {
                AT_LAST.set(live());
            }
            a.pop().expect("the argument")
        })
    }
    let id = || {
        slean_init::lean_globals::init::control::id::INST_MONAD
            .get()
            .clone()
    };
    const N: usize = 400;
    let array = (0..N as u64).fold(persistent_array::empty(), |t, n| {
        persistent_array::push(t, nat(n))
    });
    let map = (0..N as u64).fold(persistent_hash_map::empty(&beq(), &hashable()), |m, n| {
        persistent_hash_map::insert(beq(), hashable(), m, nat(n), nat(n))
    });
    let page = Html::seq(LArray::from_vec(
        (0..N - 1).map(|_| Html::text(LString::new("a"))).collect(),
    ));
    let message = TT::append(LArray::from_vec(
        (0..N as u64)
            .map(|n| TT::tag(nat(n), TT::text(LString::new("a"))))
            .collect(),
    ));
    type Run<'a> = Box<dyn Fn() -> Obj + 'a>;
    // (the root holds the elements before the last 16, which are the tail)
    let root = N - 16;
    let programs: [(&str, usize, Run<'_>); 6] = [
        (
            "PersistentArray.mapM",
            N,
            Box::new(|| persistent_array::map_m(id(), noting(1, N), array.clone())),
        ),
        (
            "PersistentArray.mapMAux",
            root,
            Box::new(|| persistent_array::map_m_aux(id(), noting(1, root), array.root().clone())),
        ),
        (
            "PersistentHashMap.mapM",
            N,
            Box::new(|| {
                let m = lean_obj::Value::from_obj(map.clone().into_obj());
                persistent_hash_map::map_m(id(), &beq(), &hashable(), m, noting(1, N))
            }),
        ),
        (
            "Html.rewritePostM",
            N,
            Box::new(|| html::rewrite_post_m(id(), noting(1, N), page.clone())),
        ),
        (
            "TaggedText.mapM",
            N,
            Box::new(|| tagged_text::map_m(id(), noting(1, N), message.clone())),
        ),
        (
            "TaggedText.rewriteM",
            N,
            Box::new(|| tagged_text::rewrite_m(id(), noting(2, N), message.clone())),
        ),
    ];
    let mut over = vec![];
    for (name, steps, program) in programs {
        STEPS.set(0);
        let before = live();
        drop(program());
        assert_eq!(STEPS.get(), steps, "{name}");
        let each = AT_LAST.replace(0).saturating_sub(before) / steps;
        println!("{name}: {each} bytes a step");
        if each > 400 {
            over.push(format!("{name}: {each} bytes a step"));
        }
    }
    assert!(over.is_empty(), "{over:#?}");
}
