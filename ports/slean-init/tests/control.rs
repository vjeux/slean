//! `Init.Control`'s ports (slean-init's system lane): `StateT`'s operations over an inner
//! monad's dictionary, run through their closures as compiled generic code runs them.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::{
    Applicative, ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, Monad,
    MonadApi as _, Pure, PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _, SeqRight,
    SeqRightApi as _,
};
use lean_types::{Prod, ProdApi as _};
use slean_init::system::init::control::state;

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

fn as_u64(o: &Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small Nat")
}

/// The identity monad's dictionary, for the tests: `pure x := x`, `bind x f := f x`,
/// `map f x := f x` (its other methods are not called here).
fn id_monad() -> Monad<Obj> {
    let m = |arity: usize, f: fn(&[Obj]) -> Obj| {
        Closure::from_fn_with(vec![], arity, move |_, a| f(&a)).into_obj()
    };
    let map = m(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone()));
    let pure = m(2, |a| a[1].clone());
    let bind = m(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone()));
    let unused = m(4, |_| unreachable!("not used by these tests"));
    Monad::mk(
        Applicative::mk(
            Functor::mk(map, unused.clone()),
            Pure::mk(pure),
            Seq::mk(unused.clone()),
            SeqLeft::mk(unused.clone()),
            SeqRight::mk(unused),
        ),
        Bind::mk(bind),
    )
}

/// spec 002 FR29: `StateT.bind`, `get` and `set` over the identity monad: `get >>= fun s => set
/// (s + 1)` run from 5 ends with state 6; `modifyGet` returns its value with the new state;
/// `pure`, `map` and `lift` pair their values with the state.
#[test]
fn state_operations_thread_their_state() {
    let idm = id_monad();
    // `StateT.get`, a value of `StateT Nat Id Nat`: a closure of the state
    let get = Closure::from_fn_with(vec![idm.as_obj().clone()], 1, |c, a| {
        state::get(Monad::cast_ref(&c[0]).clone(), a[0].clone())
    })
    .into_obj();
    // `fun s => set (s + 1)`: a closure of the value and the state
    let f = Closure::from_fn_with(vec![idm.as_obj().clone()], 2, |c, a| {
        let s1 = nat(as_u64(&a[0]) + 1);
        state::set(Monad::cast_ref(&c[0]).clone(), s1, &a[1])
    })
    .into_obj();
    let r = state::state_bind(idm.clone(), get, f, nat(5));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!(p.fst().unbox(), Some(0));
    assert_eq!(as_u64(p.snd()), 6);

    let double = Closure::from_fn_with(vec![], 1, |_, a| {
        let n = as_u64(&a[0]);
        Prod::<Obj, Obj>::new(nat(n), nat(2 * n)).into_obj()
    })
    .into_obj();
    let r = state::modify_get(idm.clone(), double, nat(21));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (21, 42));

    let r = state::state_pure(idm.clone(), nat(1), nat(2));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (1, 2));

    let succ = Closure::from_fn_with(vec![], 1, |_, a| nat(as_u64(&a[0]) + 1)).into_obj();
    let x = Closure::from_fn_with(vec![], 1, |_, a| {
        Prod::<Obj, Obj>::new(nat(10), a[0].clone()).into_obj()
    })
    .into_obj();
    let r = state::state_map(idm.clone(), succ, x, nat(3));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (11, 3));

    let r = state::lift(idm, nat(9), nat(4));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (9, 4));
}

/// spec 002 FR29: `StateT.run'`: the value without the final state, through the inner monad's
/// `map`.
#[test]
fn state_run_prime_drops_the_state() {
    let idm = id_monad();
    let x = Closure::from_fn_with(vec![], 1, |_, a| {
        Prod::<Obj, Obj>::new(nat(7), a[0].clone()).into_obj()
    })
    .into_obj();
    let functor = idm.to_applicative().to_functor().clone();
    assert_eq!(as_u64(&state::run_prime(functor, x, nat(0))), 7);
}

// ---- A step's values are its own (spec 002 FR34): what the ports of the monads hand on. ----

use lean_obj::LArray;
use lean_types::externs::init::system::st;
use lean_types::init::control::basic::Alternative;
use lean_types::init::control::except::MonadFinally;
use lean_types::init::prelude::MonadExceptOf;
use lean_types::init::system::st::Ref;
use slean_init::core_data::init::control::{except, option, reader, state as state_t, state_ref};
use slean_init::core_data::init::data::array::basic as array;
use slean_init::core_data::init::data::list::control as list;
use slean_init::core_data::init::prelude;

/// An erased type argument, and `()`.
fn unit() -> Obj {
    Obj::boxed(0)
}

fn pair(a: Obj, b: Obj) -> Obj {
    Prod::<Obj, Obj>::new(a, b).into_obj()
}

fn ctor1(tag: u8, a: Obj) -> Obj {
    Obj::new_ctor(tag, [a], 0).finish()
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a constructor").field(i).clone()
}

fn fun(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Obj {
    Closure::from_fn(arity, f).into_obj()
}

fn apply(f: Obj, args: Vec<Obj>) -> Obj {
    Closure::from_obj(f).into_apply(args)
}

/// Every program here carries a log, an array of numbers.
fn log(ns: &[u64], room: usize) -> Obj {
    let empty = LArray::<Obj>::with_capacity(ns.len() + room);
    ns.iter().fold(empty, |l, &n| l.push(nat(n))).into_obj()
}

fn numbers(l: &Obj) -> Vec<u64> {
    LArray::<Obj>::cast_ref(l).iter().map(as_u64).collect()
}

thread_local! {
    /// The pushes of this thread that copied their array.
    static COPIES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The array with `n` pushed. A push that copies is counted where it happens: the copies of a whole
/// program can end at the address they started from, a freed array's place used again.
fn pushed(l: Obj, n: u64) -> Obj {
    let at = l.addr();
    let l = LArray::<Obj>::from_obj(l).push(nat(n)).into_obj();
    COPIES.set(COPIES.get() + (l.addr() != at) as u64);
    l
}

/// The copies made by `run`.
fn copies<T>(run: impl FnOnce() -> T) -> (u64, T) {
    let before = COPIES.get();
    let r = run();
    (COPIES.get() - before, r)
}

/// A monad whose programs carry a log: its dictionary, how a program runs from a log (its value,
/// `None` when it stopped early, and the log it leaves, `None` when stopping drops it), its programs
/// "push `n` and return it" and "stop with 99", and, where it has them, its `tryCatch`, its
/// `tryFinally'`, its `MonadControl` (with the `pure` of the monad under it) and its `<|>`.
struct Carrier {
    name: &'static str,
    monad: Obj,
    run: fn(Obj, Obj) -> (Option<Obj>, Option<Obj>),
    push: fn(u64) -> Obj,
    stop: Option<fn() -> Obj>,
    except: Option<Obj>,
    finally: Option<Obj>,
    control: Option<(Obj, Obj)>,
    alternative: Option<Obj>,
}

/// The `pure` of a monad.
fn pure_of(m: Monad<Obj>) -> Obj {
    field(&field(m.as_obj(), 0), 1)
}

/// `Id`'s `MonadFinally`.
fn id_finally() -> MonadFinally<Obj> {
    MonadFinally::from_obj(fun(4, |mut a| {
        let h = a.pop().expect("h");
        except::id_finally_lam_0(a.pop().expect("x"), h)
    }))
}

/// `EStateM`'s `throw` and `tryCatch`, for `StateRefT'`'s over it.
fn estate_except() -> MonadExceptOf<Obj> {
    let throw = fun(3, |mut a| {
        let s = a.pop().expect("s");
        Obj::new_ctor(1, [a.pop().expect("e"), s], 0).finish()
    });
    let try_catch = fun(4, |mut a| {
        let s = a.pop().expect("s");
        let h = a.pop().expect("h");
        let r = apply(a.pop().expect("x"), vec![s]);
        if r.ctor().expect("a Result").tag() == 0 {
            return r;
        }
        let (e, s) = (field(&r, 0), field(&r, 1));
        drop(r);
        apply(h, vec![e, s])
    });
    MonadExceptOf::from_obj(Obj::new_ctor(0, [throw, try_catch], 0).finish())
}

fn id() -> Monad<Obj> {
    slean_init::lean_globals::init::control::id::INST_MONAD
        .get()
        .clone()
}

/// `(value, log)` of a pair of an `Except` or `Option` (its value at the tag `ok`) and a log.
fn stopped(r: Obj, ok: u8) -> (Option<Obj>, Option<Obj>) {
    let v = field(&r, 0);
    let value = v
        .ctor()
        .filter(|c| c.tag() == ok)
        .map(|c| c.field(0).clone());
    (value, Some(field(&r, 1)))
}

fn carriers() -> Vec<Carrier> {
    let state = || state_t::inst_monad(id());
    vec![
        Carrier {
            name: "StateT over Id",
            monad: state().into_obj(),
            run: |p, l| {
                let r = apply(p, vec![l]);
                (Some(field(&r, 0)), Some(field(&r, 1)))
            },
            push: |n| fun(1, move |mut a| pair(nat(n), pushed(a.remove(0), n))),
            stop: None,
            except: None,
            finally: Some(state_t::try_finally(id_finally(), id()).into_obj()),
            control: Some((state_t::monad_control(id()).into_obj(), pure_of(id()))),
            alternative: None,
        },
        Carrier {
            name: "ReaderT over StateT",
            monad: prelude::reader_t_inst_monad(state()).into_obj(),
            run: |p, l| {
                let r = apply(p, vec![nat(5), l]);
                (Some(field(&r, 0)), Some(field(&r, 1)))
            },
            push: |n| fun(2, move |mut a| pair(nat(n), pushed(a.remove(1), n))),
            stop: None,
            except: None,
            finally: None,
            control: None,
            alternative: None,
        },
        Carrier {
            name: "ExceptT over StateT",
            monad: except::inst_monad(state()).into_obj(),
            run: |p, l| stopped(apply(p, vec![l]), 1),
            push: |n| {
                fun(1, move |mut a| {
                    pair(ctor1(1, nat(n)), pushed(a.remove(0), n))
                })
            },
            stop: Some(|| fun(1, |mut a| pair(ctor1(0, nat(99)), a.remove(0)))),
            except: Some(except::inst_monad_except_of_except_t_of_monad(state()).into_obj()),
            finally: Some(
                except::finally(state_t::try_finally(id_finally(), id()), state()).into_obj(),
            ),
            control: Some((
                except::inst_monad_control_except_t_of_monad(state()).into_obj(),
                pure_of(state()),
            )),
            alternative: None,
        },
        Carrier {
            name: "OptionT over StateT",
            monad: option::inst_monad(state()).into_obj(),
            run: |p, l| stopped(apply(p, vec![l]), 1),
            push: |n| {
                fun(1, move |mut a| {
                    pair(ctor1(1, nat(n)), pushed(a.remove(0), n))
                })
            },
            stop: Some(|| fun(1, |mut a| pair(unit(), a.remove(0)))),
            except: Some(option::inst_monad_except_of_punit(state()).into_obj()),
            finally: None,
            control: Some((
                option::inst_monad_control_option_t_of_monad(state()).into_obj(),
                pure_of(state()),
            )),
            alternative: Some(option::inst_alternative(state()).into_obj()),
        },
        Carrier {
            name: "ReaderT over OptionT",
            monad: prelude::reader_t_inst_monad(option::inst_monad(state())).into_obj(),
            run: |p, l| stopped(apply(p, vec![nat(5), l]), 1),
            push: |n| {
                fun(2, move |mut a| {
                    pair(ctor1(1, nat(n)), pushed(a.remove(1), n))
                })
            },
            stop: Some(|| fun(2, |mut a| pair(unit(), a.remove(1)))),
            except: None,
            finally: None,
            control: None,
            alternative: Some(
                reader::reader_t_inst_alternative_of_monad(
                    option::inst_alternative(state()),
                    option::inst_monad(state()),
                )
                .into_obj(),
            ),
        },
        Carrier {
            name: "StateT over OptionT",
            monad: state_t::inst_monad(option::inst_monad(id())).into_obj(),
            run: |p, l| {
                let r = apply(p, vec![l]);
                match r.ctor() {
                    None => (None, None),
                    Some(c) => (Some(field(c.field(0), 0)), Some(field(c.field(0), 1))),
                }
            },
            push: |n| {
                fun(1, move |mut a| {
                    ctor1(1, pair(nat(n), pushed(a.remove(0), n)))
                })
            },
            stop: Some(|| fun(1, |_| unit())),
            except: None,
            finally: None,
            control: Some((
                state_t::monad_control(option::inst_monad(id())).into_obj(),
                pure_of(option::inst_monad(id())),
            )),
            alternative: Some(
                state_t::inst_alternative(option::inst_monad(id()), option::inst_alternative(id()))
                    .into_obj(),
            ),
        },
        Carrier {
            // the log is in the reference
            name: "StateRefT' over EStateM",
            monad: slean_init::system::init::control::state_ref::inst_monad(
                prelude::e_state_m_inst_monad(),
            )
            .into_obj(),
            run: |p, l| {
                let r = st::prim_mk_ref::<Obj, Obj>(l).into_obj();
                let out = apply(p, vec![r.clone(), unit()]);
                let ok = out.ctor().expect("a Result").tag() == 0;
                assert_eq!(r.rc(), 1, "the reference is kept, or given back twice");
                let l = st::r_ref_get_(Ref::<Obj, Obj>::cast_ref(&r));
                (ok.then(|| field(&out, 0)), Some(l))
            },
            push: |n| {
                fun(2, move |mut a| {
                    let world = a.pop().expect("the world");
                    let r = Ref::<Obj, Obj>::from_obj(a.pop().expect("the reference"));
                    let l = pushed(st::r_ref_take(&r), n);
                    let _ = st::r_ref_put_(&r, l);
                    Obj::new_ctor(0, [nat(n), world], 0).finish()
                })
            },
            stop: Some(|| {
                fun(2, |mut a| {
                    Obj::new_ctor(1, [nat(99), a.remove(1)], 0).finish()
                })
            }),
            except: Some(state_ref::inst_monad_except_of(estate_except()).into_obj()),
            finally: None,
            control: Some((
                state_ref::inst_monad_control_state_ref_t().into_obj(),
                pure_of(prelude::e_state_m_inst_monad()),
            )),
            alternative: None,
        },
        Carrier {
            name: "StateT over ExceptT",
            monad: state_t::inst_monad(except::inst_monad(id())).into_obj(),
            run: |p, l| {
                let r = apply(p, vec![l]);
                match r.ctor().expect("an Except") {
                    c if c.tag() == 0 => (None, None),
                    c => (Some(field(c.field(0), 0)), Some(field(c.field(0), 1))),
                }
            },
            push: |n| {
                fun(1, move |mut a| {
                    ctor1(1, pair(nat(n), pushed(a.remove(0), n)))
                })
            },
            stop: Some(|| fun(1, |_| ctor1(0, nat(99)))),
            except: Some(
                state_t::inst_monad_except_of(
                    except::inst_monad(id()),
                    except::inst_monad_except_of_except_t_of_monad(id()),
                )
                .into_obj(),
            ),
            finally: Some(
                state_t::try_finally(
                    except::finally(id_finally(), id()),
                    except::inst_monad(id()),
                )
                .into_obj(),
            ),
            control: Some((
                state_t::monad_control(except::inst_monad(id())).into_obj(),
                pure_of(except::inst_monad(id())),
            )),
            alternative: None,
        },
        Carrier {
            name: "EStateM",
            monad: prelude::e_state_m_inst_monad().into_obj(),
            run: |p, l| {
                let r = apply(p, vec![l]);
                let ok = r.ctor().expect("a Result").tag() == 0;
                (ok.then(|| field(&r, 0)), Some(field(&r, 1)))
            },
            push: |n| {
                fun(1, move |mut a| {
                    Obj::new_ctor(0, [nat(n), pushed(a.remove(0), n)], 0).finish()
                })
            },
            stop: Some(|| {
                fun(1, |mut a| {
                    Obj::new_ctor(1, [nat(99), a.remove(0)], 0).finish()
                })
            }),
            except: None,
            finally: None,
            control: None,
            alternative: None,
        },
    ]
}

/// A dictionary's operations, applied as compiled generic code applies them (erased types first,
/// every argument owned).
impl Carrier {
    /// Field `i` of the `Applicative` (`map` and `mapConst` in its field 0, the `Functor`).
    fn op(&self, i: usize, args: Vec<Obj>) -> Obj {
        apply(field(&field(&self.monad, 0), i), args)
    }
    fn functor(&self, i: usize, a: Obj, x: Obj) -> Obj {
        let f = field(&field(&field(&self.monad, 0), 0), i);
        apply(f, vec![unit(), unit(), a, x])
    }
    fn bind(&self, x: Obj, k: Obj) -> Obj {
        apply(field(&self.monad, 1), vec![unit(), unit(), x, k])
    }
    fn catch(&self, x: Obj, handler: Obj) -> Obj {
        let e = self.except.as_ref().expect("a MonadExceptOf");
        apply(field(e, 1), vec![unit(), x, handler])
    }
    /// `fun _ => push n`.
    fn then_push(&self, n: u64) -> Obj {
        let push = self.push;
        fun(1, move |_| push(n))
    }
    /// A program of all the dictionary's operations: it pushes 1, 11, 2, 3 and 4 and returns 7.
    fn program(&self) -> Obj {
        let push = self.push;
        let x = self.bind((self.push)(1), fun(1, move |a| push(as_u64(&a[0]) + 10)));
        let x = self.functor(0, fun(1, |a| nat(as_u64(&a[0]) + 100)), x);
        let x = self.op(4, vec![unit(), unit(), x, self.then_push(2)]);
        let x = self.op(3, vec![unit(), unit(), x, self.then_push(3)]);
        let add = fun(2, |a| nat(as_u64(&a[0]) * 1000 + as_u64(&a[1])));
        let f = self.functor(0, add, x);
        let x = self.op(2, vec![unit(), unit(), f, self.then_push(4)]);
        let checked = fun(1, |mut a| {
            assert_eq!(as_u64(&a[0]), 2004);
            a.remove(0)
        });
        self.functor(1, nat(7), self.functor(0, checked, x))
    }
}

/// `v` is held by the test alone: nothing the runs did still holds it, or let go of it twice.
fn held_once(what: &str, vs: &[&Obj]) {
    for v in vs {
        assert_eq!(v.rc(), 1, "{what}: a reference kept or given back twice");
    }
}

/// spec 002 FR34: a program run through a monad's dictionary (as `#eval` and `lean --run` run code
/// generic over its monad) updates the state it carries in place when nothing else holds it, and
/// leaves one that something else holds as it was; the program itself, held and run again, does the
/// same again, and every reference is given back once.
#[test]
fn a_state_held_alone_is_updated_in_place() {
    for c in carriers() {
        let name = c.name;
        let program = c.program();
        for _ in 0..2 {
            let (n, (v, l)) = copies(|| (c.run)(program.clone(), log(&[], 8)));
            let (v, l) = (v.expect("a value"), l.expect("a log"));
            assert_eq!(
                (as_u64(&v), numbers(&l)),
                (7, vec![1, 11, 2, 3, 4]),
                "{name}"
            );
            assert_eq!(n, 0, "{name}: the log was copied");
            held_once(name, &[&l, &program]);
        }
        let held = log(&[8, 9], 8);
        let (n, (_, l)) = copies(|| (c.run)(program.clone(), held.clone()));
        let l = l.expect("a log");
        assert_eq!(numbers(&l), [8, 9, 1, 11, 2, 3, 4], "{name}");
        assert_eq!(n, 1, "{name}: only the first push copies a held log");
        assert_eq!(
            numbers(&held),
            [8, 9],
            "{name}: a log someone else holds changed"
        );
        held_once(name, &[&held, &l, &program]);
    }
}

/// spec 002 FR34: a program that stops early gives every reference back once, wherever it stops: in
/// a bind, a map, or a step of a traversal; what stopped is caught with the log the monad says (the
/// one at the stop, or for a state above the exceptions the one at the `try`), which the steps
/// before the stop left as it was.
#[test]
fn a_program_that_stops_early_gives_its_values_back() {
    for c in carriers() {
        let Some(stop) = c.stop else { continue };
        let name = c.name;
        let after = c.bind(c.program(), fun(1, move |_| stop()));
        let after = c.functor(0, fun(1, |_| unreachable!("the program stopped")), after);
        let after = c.op(4, vec![unit(), unit(), after, c.then_push(5)]);
        for _ in 0..2 {
            let held = log(&[8], 8);
            let (v, l) = (c.run)(after.clone(), held.clone());
            assert!(v.is_none(), "{name}");
            assert_eq!(numbers(&held), [8], "{name}");
            if let Some(l) = &l {
                assert_eq!(numbers(l), [8, 1, 11, 2, 3, 4], "{name}");
                held_once(name, &[l]);
            }
            held_once(name, &[&held, &after]);
        }
        if c.except.is_none() {
            continue;
        }
        let push = c.push;
        let caught = c.catch(after.clone(), fun(1, move |_| push(6)));
        // A handler that a program with no error never runs.
        let fine = c.catch(c.program(), fun(1, |_| unreachable!("no error")));
        for _ in 0..2 {
            let alone = log(&[8], 8);
            let (v, l) = (c.run)(caught.clone(), alone);
            let l = l.expect("a log");
            let rolls_back = name == "StateT over ExceptT";
            let expected: &[u64] = if rolls_back {
                &[8, 6]
            } else {
                &[8, 1, 11, 2, 3, 4, 6]
            };
            assert_eq!(as_u64(&v.expect("the handler's value")), 6, "{name}");
            assert_eq!(numbers(&l), expected, "{name}");
            held_once(name, &[&l, &caught]);
            let (v, l) = (c.run)(fine.clone(), log(&[8], 8));
            assert_eq!(as_u64(&v.expect("a value")), 7, "{name}");
            assert_eq!(numbers(&l.expect("a log")), [8, 1, 11, 2, 3, 4], "{name}");
            held_once(name, &[&fine]);
        }
        drop(caught);
        held_once(name, &[&after]);
    }
}

/// The monad-generic traversals of arrays and lists: `(name, run)`, where `run c xs step` is the
/// program that does `step x` for each `x` of `xs`, collecting the numbers it returns.
type Traverse = fn(&Carrier, LArray<Obj>, Obj) -> Obj;
fn traversals() -> Vec<(&'static str, Traverse)> {
    fn monad(c: &Carrier) -> Monad<Obj> {
        Monad::from_obj(c.monad.clone())
    }
    /// `fun acc x => step x >>= fun y => pure (wrap (acc.push y))`.
    fn collect(c: &Carrier, step: Obj, wrap: fn(Obj) -> Obj, acc_first: bool) -> Obj {
        let caps = vec![c.monad.clone(), step];
        let arity = if acc_first { 2 } else { 3 };
        Closure::from_fn_with(caps, arity, move |c, mut a| {
            let acc = if acc_first {
                a.remove(0)
            } else {
                a.pop().expect("acc")
            };
            let x = apply(c[1].clone(), vec![a.remove(0)]);
            let k = Closure::from_fn_with(vec![c[0].clone(), acc], 1, move |c, mut y| {
                let acc = LArray::<Obj>::from_obj(c[1].take()).push(y.remove(0));
                apply(
                    field(&field(&c[0], 0), 1),
                    vec![unit(), wrap(acc.into_obj())],
                )
            });
            apply(field(&c[0], 1), vec![unit(), unit(), x, k.into_obj()])
        })
        .into_obj()
    }
    vec![
        ("Array.mapM", |c, xs, step| {
            array::array_map_m_unsafe(monad(c), step, xs)
        }),
        ("Array.zipWithM", |c, xs, step| {
            let g = Closure::from_fn_with(vec![step], 2, |c, mut a| {
                assert!(a[0].ptr_eq(&a[1]) || as_u64(&a[0]) == as_u64(&a[1]));
                apply(c[0].clone(), vec![a.remove(0)])
            });
            array::array_zip_with_m(monad(c), g.into_obj(), xs.clone(), xs)
        }),
        ("Array.foldlM", |c, xs, step| {
            let (n, acc) = (xs.len(), log(&[], 8));
            let f = collect(c, step, |acc| acc, true);
            array::array_foldl_m_unsafe_fold(monad(c), f, xs, 0, n, acc)
        }),
        ("Array.forIn'", |c, xs, step| {
            let f = collect(c, step, |acc| ctor1(1, acc), false);
            array::array_for_in_prime_unsafe(monad(c), xs, log(&[], 8), f)
        }),
        ("List.forIn'", |c, xs, step| {
            let f = collect(c, step, |acc| ctor1(1, acc), false);
            let l: lean_types::List<Obj> =
                lean_types::ListApi::from_vec(xs.iter().cloned().collect());
            list::list_for_in_prime_loop(monad(c), &l, f, &l, log(&[], 8))
        }),
        ("Array.filterM", |c, xs, step| {
            // keeps what `step` maps to itself plus one: everything
            let g = Closure::from_fn_with(vec![c.monad.clone(), step], 1, |c, mut a| {
                let x = apply(c[1].clone(), vec![a.remove(0)]);
                let yes = fun(1, |_| Obj::boxed(1));
                apply(
                    field(&field(&field(&c[0], 0), 0), 0),
                    vec![unit(), unit(), yes, x],
                )
            });
            let n = Nat::small(xs.len());
            array::array_filter_m(monad(c), g.into_obj(), xs, &Nat::small(0), &n)
        }),
    ]
}

/// spec 002 FR34: the monad-generic traversals build their result, and carry the log, in place when
/// nothing else holds them; an array someone else holds is left as it was; a traversal that a step
/// stops, and one run again, give every reference back once.
#[test]
fn traversals_hand_their_arrays_on() {
    for c in carriers() {
        for (what, traverse) in traversals() {
            let name = format!("{what} in {}", c.name);
            let push = c.push;
            let xs = LArray::<Obj>::from_obj(log(&[1, 2, 3, 4], 0));
            let step = fun(1, move |a| push(as_u64(&a[0])));
            let program = traverse(&c, xs.clone(), step.clone());
            for _ in 0..2 {
                let (n, (v, l)) = copies(|| (c.run)(program.clone(), log(&[], 8)));
                let (v, l) = (v.expect("a value"), l.expect("a log"));
                assert_eq!(numbers(&v), [1, 2, 3, 4], "{name}");
                assert_eq!(numbers(&l), [1, 2, 3, 4], "{name}");
                assert_eq!(n, 0, "{name}: the log was copied");
                held_once(&name, &[&v, &l, &program]);
            }
            assert_eq!(numbers(xs.as_obj()), [1, 2, 3, 4], "{name}");
            drop(program);
            held_once(&name, &[xs.as_obj(), &step]);
            // An array held by nothing else is mapped in its own place.
            if what == "Array.mapM" {
                let at = xs.as_obj().addr();
                let program = traverse(&c, xs, step.clone());
                let (v, _) = (c.run)(program, log(&[], 8));
                assert_eq!(
                    v.expect("a value").addr(),
                    at,
                    "{name}: the array was copied"
                );
            }
            let Some(stop) = c.stop else { continue };
            let xs = LArray::<Obj>::from_obj(log(&[1, 2, 3, 4], 0));
            let until = fun(1, move |a| match as_u64(&a[0]) {
                3 => stop(),
                n => push(n),
            });
            let program = traverse(&c, xs.clone(), until.clone());
            for _ in 0..2 {
                let (v, l) = (c.run)(program.clone(), log(&[8], 8));
                assert!(v.is_none(), "{name}");
                if let Some(l) = l {
                    assert_eq!(numbers(&l), [8, 1, 2], "{name}");
                    held_once(&name, &[&l]);
                }
                held_once(&name, &[&program]);
            }
            drop(program);
            assert_eq!(numbers(xs.as_obj()), [1, 2, 3, 4], "{name}");
            held_once(&name, &[xs.as_obj(), &until]);
        }
    }
}

/// The monad-generic traversals of lists and maps: `(name, run)`, where `run c xs step held` is the
/// program that runs `step x` for each `x` of a container of `xs`, and whether something else holds
/// the container while it does.
type Visit = fn(&Carrier, Vec<Obj>, Obj, bool) -> (Obj, Option<Obj>);
fn visits() -> Vec<(&'static str, Visit)> {
    use lean_types::{List, ListApi as _};
    use slean_init::core_data::lean_std::data::{
        d_hash_map::internal::assoc_list::basic as assoc_list, d_tree_map::internal::queries,
    };
    fn monad(c: &Carrier) -> Monad<Obj> {
        Monad::from_obj(c.monad.clone())
    }
    fn kept(o: &Obj, held: bool) -> Option<Obj> {
        held.then(|| o.clone())
    }
    /// `fun x => step x >>= fun _ => pure r`, `x` the argument `at` of `arity`.
    fn then(c: &Carrier, step: Obj, arity: usize, at: usize, r: Obj) -> Obj {
        let map = field(&field(&field(&c.monad, 0), 0), 0);
        Closure::from_fn_with(vec![step, map, r], arity, move |c, mut a| {
            let x = apply(c[0].clone(), vec![a.swap_remove(at)]);
            let r = Closure::from_fn_with(vec![c[2].clone()], 1, |c, _| c[0].take());
            apply(c[1].clone(), vec![unit(), unit(), r.into_obj(), x])
        })
        .into_obj()
    }
    vec![
        ("List.forM", |c, xs, step, held| {
            let l = List::<Obj>::from_vec(xs);
            let kept = kept(l.as_obj(), held);
            (list::list_for_m(monad(c), l, step), kept)
        }),
        ("List.anyM", |c, xs, step, held| {
            let l = List::<Obj>::from_vec(xs);
            let kept = kept(l.as_obj(), held);
            let p = then(c, step, 1, 0, Obj::boxed(0));
            (list::list_any_m(monad(c), p, l), kept)
        }),
        ("List.mapM", |c, xs, step, held| {
            let l = List::<Obj>::from_vec(xs);
            let kept = kept(l.as_obj(), held);
            (list::list_map_m_loop(monad(c), step, l, List::nil()), kept)
        }),
        ("AssocList.foldlM", |c, xs, step, held| {
            let nil = Obj::boxed(0);
            let cons = |l, x| Obj::new_ctor(1, [unit(), x, l], 0).finish();
            let l = xs.into_iter().rev().fold(nil, cons);
            let kept = kept(&l, held);
            let f = then(c, step, 3, 2, unit());
            let l = lean_obj::Value::from_obj(l);
            (assoc_list::assoc_list_foldl_m(monad(c), f, unit(), l), kept)
        }),
        ("DTreeMap.forInStep", |c, xs, step, held| {
            // a tree of the values in order, leaning right
            let leaf = Obj::boxed(1);
            let node = |r, x| Obj::new_ctor(0, [nat(1), unit(), x, Obj::boxed(1), r], 0).finish();
            let t = xs.into_iter().rev().fold(leaf, node);
            let kept = kept(&t, held);
            let f = then(c, step, 3, 1, ctor1(1, unit()));
            let t = lean_obj::Value::from_obj(t);
            (queries::impl_for_in_step(monad(c), f, unit(), t), kept)
        }),
    ]
}

/// spec 002 FR34: a traversal of a list or a map lets go of each cell before it runs the step, so a
/// step updates in place an element nothing else holds, and copies one the container is still held
/// for; every reference is given back once.
#[test]
fn traversals_hand_their_elements_on() {
    for c in carriers() {
        for (what, visit) in visits() {
            let name = format!("{what} in {}", c.name);
            let push = c.push;
            // Pushes 9 onto an element, and 1 onto the log when that updated it in place, else 0.
            let step = fun(1, move |mut a| {
                let at = a[0].addr();
                push((pushed(a.remove(0), 9).addr() == at) as u64)
            });
            for held in [false, true] {
                let xs: Vec<Obj> = (1..=3).map(|n| log(&[n], 4)).collect();
                let (program, kept) = visit(&c, xs, step.clone(), held);
                let (v, l) = (c.run)(program, log(&[], 8));
                let (_, l) = (v.expect("a value"), l.expect("a log"));
                assert_eq!(numbers(&l), [!held as u64; 3], "{name}, held: {held}");
                held_once(&name, &[&l, &step]);
                if let Some(container) = kept {
                    held_once(&name, &[&container]);
                }
            }
        }
    }
}

/// spec 002 FR34: `tryFinally'`, `controlAt` and `<|>` hand the log on too: a program of five pushes
/// under one of them copies it only where the operator's definition keeps it (`StateT`'s state for
/// the other branch, or read before the program runs with it; under `tryFinally'`, also in the
/// result the finalizer runs beside); one that stops runs its finalizer or its alternative; every
/// reference is given back once.
#[test]
fn control_operators_hand_their_state_on() {
    let ran = [1, 11, 2, 3, 4];
    let with = |n: u64| -> Vec<u64> { ran.iter().copied().chain([n]).collect() };
    for c in carriers() {
        // (operator, program, its value, what it pushes: `None` when stopping drops the log)
        let mut programs: Vec<(&str, Obj, Option<u64>, Option<Vec<u64>>)> = Vec::new();
        let stopping = c
            .stop
            .map(|stop| c.bind(c.program(), fun(1, move |_| stop())));
        let drops_log = c.name.starts_with("StateT over");
        if let Some(f) = &c.finally {
            let finally = |x: Obj| {
                let x = apply(f.clone(), vec![unit(), unit(), x, c.then_push(5)]);
                c.functor(0, fun(1, |a| field(&a[0], 0)), x)
            };
            programs.push(("tryFinally'", finally(c.program()), Some(7), Some(with(5))));
            if let Some(x) = &stopping {
                let log = (!drops_log).then(|| with(5));
                programs.push(("tryFinally' of a stop", finally(x.clone()), None, log));
            }
        }
        if let Some((control, pure)) = &c.control {
            // `controlAt fun run => run x`: `liftWith (fun run => run x) >>= restoreM ∘ pure`
            let control_at = |x: Obj| {
                let f = Closure::from_fn_with(vec![x], 1, |c, mut a| {
                    apply(a.remove(0), vec![unit(), c[0].take()])
                });
                let st = apply(field(control, 0), vec![unit(), f.into_obj()]);
                let caps = vec![field(control, 1), pure.clone()];
                let restore = Closure::from_fn_with(caps, 1, |c, mut a| {
                    let st = apply(c[1].clone(), vec![unit(), a.remove(0)]);
                    apply(c[0].clone(), vec![unit(), st])
                });
                c.bind(st, restore.into_obj())
            };
            programs.push((
                "controlAt",
                control_at(c.program()),
                Some(7),
                Some(ran.into()),
            ));
            if let Some(x) = &stopping {
                let log = (!drops_log).then(|| ran.into());
                programs.push(("controlAt of a stop", control_at(x.clone()), None, log));
            }
        }
        if let Some(alternative) = &c.alternative {
            let _ = Alternative::<Obj>::cast_ref(alternative);
            let or_else = |x| apply(field(alternative, 2), vec![unit(), x, c.then_push(6)]);
            programs.push(("<|>", or_else(c.program()), Some(7), Some(ran.into())));
            let x = stopping.clone().expect("an Alternative's program can stop");
            let log = if drops_log { vec![6] } else { with(6) };
            programs.push(("<|> of a stop", or_else(x), Some(6), Some(log)));
        }
        drop(stopping);
        for (operator, program, value, pushes) in programs {
            let name = format!("{operator} in {}", c.name);
            for _ in 0..2 {
                let (n, (v, l)) = copies(|| (c.run)(program.clone(), log(&[], 8)));
                assert_eq!(v.as_ref().map(as_u64), value, "{name}");
                assert_eq!(l.as_ref().map(numbers), pushes, "{name}");
                let kept = if operator.starts_with("tryFinally'") {
                    2
                } else {
                    1
                };
                assert!(n <= kept, "{name}: {n} copies of the log");
                let held = log(&[8], 8);
                let (m, (_, l2)) = copies(|| (c.run)(program.clone(), held.clone()));
                assert_eq!(numbers(&held), [8], "{name}");
                assert!(m <= n + 1, "{name}: {m} copies of a held log");
                held_once(&name, &[&held, &program]);
                for l in l.iter().chain(&l2) {
                    held_once(&name, &[l]);
                }
            }
        }
    }
}
