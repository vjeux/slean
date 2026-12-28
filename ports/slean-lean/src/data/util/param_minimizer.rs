//! Port of `Lean.Util.ParamMinimizer` (`src/Lean/Util/ParamMinimizer.lean`, Copyright (c) 2025
//! Amazon.com, Inc. or its affiliates, Apache 2.0): a minimizer of parameter bitmasks against
//! a monotonic predicate, over the caller's `Monad` dictionary. Its program is one of
//! `M m := ReaderT Context (ExceptT Unit (StateT State m))`, put together here from the
//! transformers' instances, so that a program's monad sees each step that Lean's `do` blocks ask for.

use crate::data::monad::{Dict, done, go_on, state, state_parts};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{
    Except, ExceptView, Monad, MonadState, MonadStateOf, MonadStateOfApi,
};
use lean_types::lean::util::param_minimizer::{Result as PmResult, ResultApi as _, Status};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_init::core_data::init::control::{except, state as state_t};
use slean_init::core_data::init::prelude::{
    modify, monad_state_of_monad_state_of_red_arg, reader_t_inst_monad,
};

type Mask = LArray<Boxed<bool>>;

fn unit() -> Obj {
    Obj::boxed(0)
}

/// `Context`: the first mask, `test` and the number of calls that are allowed (0: any).
fn context(initial_mask: Mask, test: Obj, max_calls: Nat) -> Obj {
    let fields = [initial_mask.into_obj(), test, max_calls.into_obj()];
    Obj::new_ctor(0, fields, 0).finish()
}
fn part(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `State`: the current mask, the parameters that `init` added, the number of calls and whether a solution was found.
struct State {
    cur: Mask,
    added: LArray<Nat>,
    num_calls: Nat,
    found: bool,
}

impl State {
    fn into_obj(self) -> Obj {
        let fields = [
            self.cur.into_obj(),
            self.added.into_obj(),
            self.num_calls.into_obj(),
        ];
        Obj::new_ctor(0, fields, 1).u8(0, self.found as u8).finish()
    }
    fn of(o: &Obj) -> State {
        State {
            cur: Mask::from_obj(part(o, 0).clone()),
            added: LArray::from_obj(part(o, 1).clone()),
            num_calls: Nat::from_obj(part(o, 2).clone()),
            found: o.ctor().expect("a State").u8(0) != 0,
        }
    }
    /// `{ s with cur := s.cur.set! i bit }`
    fn with_bit(mut self, i: usize, bit: bool) -> State {
        if i < self.cur.len() {
            self.cur.make_mut().set(i, Boxed::new(bit));
        }
        self
    }
}

/// `StateT State m`'s `Monad`, and `M m`'s (`inst`: `m`'s).
fn state_monad(inst: &Obj) -> Monad<Obj> {
    state_t::inst_monad(Monad::from_obj(inst.clone()))
}
fn below_reader(inst: &Obj) -> Monad<Obj> {
    except::inst_monad(state_monad(inst))
}
fn program(inst: &Obj) -> Dict {
    Dict::new(&reader_t_inst_monad(below_reader(inst)))
}

/// `x : StateT State m α` in `M m`.
fn of_state(inst: &Obj, x: Obj) -> Obj {
    let x = except::lift(state_monad(inst), x);
    Closure::from_fn_with([x], 1, |c, _| c[0].take()).into_obj()
}
fn state_ops(inst: &Obj) -> MonadStateOf<Obj> {
    state_t::inst_monad_state_of_state_t_of_monad(Monad::from_obj(inst.clone()))
}
/// `read`
fn read(inst: &Obj) -> Obj {
    let read = Closure::from_fn_with([inst.clone()], 1, |c, mut ctx| {
        Dict::new(&below_reader(&c[0])).pure(ctx[0].take())
    });
    read.into_obj()
}
/// `get`
fn get(inst: &Obj) -> Obj {
    of_state(inst, state_ops(inst).get().clone())
}
/// The step of `M m` that changes the state by `f`, given the parameter `i`.
fn change(inst: &Obj, i: usize, f: fn(State, usize) -> State) -> Obj {
    let f = Closure::from_fn_with([], 1, move |_, s| f(State::of(&s[0]), i).into_obj());
    let state = monad_state_of_monad_state_of_red_arg(state_ops(inst).into_obj());
    of_state(inst, modify(MonadState::from_obj(state), f.into_obj()))
}
/// `throw ()`
fn throw(inst: &Obj) -> Obj {
    let thrown = Except::<Obj, Obj>::error(unit()).into_obj();
    let thrown = Dict::new(&state_monad(inst)).pure(thrown);
    Closure::from_fn_with([thrown], 1, |c, _| c[0].take()).into_obj()
}
/// `x : m α` in `M m`.
fn lift(inst: &Obj, x: Obj) -> Obj {
    let x = Closure::from_fn_with([inst.clone(), x], 1, |c, mut s| {
        let inst = Monad::from_obj(c[0].take());
        slean_init::system::init::control::state::lift(inst, c[1].take(), s[0].take())
    });
    of_state(inst, x.into_obj())
}

/// `tryCur`: out of budget, `throw ()`; else one more `test` of the current mask.
fn try_cur(inst: &Obj) -> Obj {
    let d = program(inst);
    d.bind_with(read(inst), vec![inst.clone()], |c, ctx| {
        program(&c[0]).bind_with(get(&c[0]), vec![c[0].clone(), ctx], |c, s| {
            let max_calls = Nat::cast_ref(part(&c[1], 2));
            if !max_calls.is_zero() && State::of(&s).num_calls >= *max_calls {
                return throw(&c[0]);
            }
            let counted = change(&c[0], 0, |s, _| State {
                num_calls: s.num_calls.add(&Nat::small(1)),
                ..s
            });
            program(&c[0]).bind_with(counted, vec![c[0].clone()], |c, _| test_cur(&c[0]))
        })
    })
}

/// `if (← (← read).test (← get).cur) then markFound; return true else return false`
fn test_cur(inst: &Obj) -> Obj {
    program(inst).bind_with(read(inst), vec![inst.clone()], |c, ctx| {
        program(&c[0]).bind_with(get(&c[0]), vec![c[0].clone(), ctx], |c, s| {
            let test = Closure::cast_ref(part(&c[1], 1));
            let tested = lift(&c[0], test.apply1(State::of(&s).cur.into_obj()));
            program(&c[0]).bind_with(tested, vec![c[0].clone()], |c, b| {
                let d = program(&c[0]);
                if b.unbox() != Some(1) {
                    return d.pure(Boxed::new(false).into_obj());
                }
                let found = change(&c[0], 0, |s, _| State { found: true, ..s });
                d.bind_with(found, vec![c[0].clone()], |c, _| {
                    program(&c[0]).pure(Boxed::new(true).into_obj())
                })
            })
        })
    })
}

/// `init`: each parameter that isn't there yet added, until `tryCur` succeeds.
fn init(inst: &Obj) -> Obj {
    program(inst).bind_with(read(inst), vec![inst.clone()], |c, ctx| {
        let d = program(&c[0]);
        let mask = part(&ctx, 0).clone();
        let n = Mask::cast_ref(&mask).len();
        let each = d.rounds(
            0,
            n,
            state(None, unit()),
            vec![c[0].clone(), mask],
            |d, c, i, _| {
                let go = |c: &[Obj]| {
                    program(&c[0]).bind_with(try_cur(&c[0]), vec![c[0].clone()], |c, b| {
                        program(&c[0]).pure(match b.unbox() {
                            Some(1) => done(state(Some(unit()), unit())),
                            _ => go_on(state(None, unit())),
                        })
                    })
                };
                if Mask::cast_ref(&c[1]).as_slice()[i].get() {
                    return go(c);
                }
                let add = change(&c[0], i, |s, i| {
                    let added = s.added.push(Nat::small(i));
                    State {
                        cur: s.cur,
                        added,
                        ..s
                    }
                    .with_bit(i, true)
                });
                d.bind_with(add, vec![c[0].clone()], move |c, _| go(c))
            },
        );
        d.bind_with(each, vec![c[0].clone()], |c, s| {
            program(&c[0]).pure(state_parts(s).0.unwrap_or_else(unit))
        })
    })
}

/// `prune`: each parameter that was added but the last, in reverse, taken out unless `tryCur` fails without it.
fn prune(inst: &Obj) -> Obj {
    program(inst).bind_with(get(inst), vec![inst.clone()], |c, s| {
        let d = program(&c[0]);
        let k = Nat::small(State::of(&s).added.len().saturating_sub(1)).into_obj();
        let each = d.repeat(0, k, vec![c[0].clone()], |d, c, _, k| {
            let Some(k) = Nat::cast_ref(&k).to_small().and_then(|k| k.checked_sub(1)) else {
                return d.pure(done(k));
            };
            d.bind_with(get(&c[0]), vec![c[0].clone()], move |c, s| {
                let i = State::of(&s).added.as_slice()[k]
                    .to_small()
                    .expect("a parameter");
                let erased = change(&c[0], i, |s, i| s.with_bit(i, false));
                program(&c[0]).bind_with(erased, vec![c[0].clone()], move |c, _| {
                    let next = move || go_on(Nat::small(k).into_obj());
                    program(&c[0]).bind_with(try_cur(&c[0]), vec![c[0].clone()], move |c, b| {
                        let d = program(&c[0]);
                        if b.unbox() == Some(1) {
                            return d.pure(next());
                        }
                        let restored = change(&c[0], i, |s, i| s.with_bit(i, true));
                        d.bind_with(restored, vec![c[0].clone()], move |c, _| {
                            program(&c[0]).pure(next())
                        })
                    })
                })
            })
        });
        d.bind_with(each, vec![c[0].clone()], |c, _| program(&c[0]).pure(unit()))
    })
}

/// `main`: `init`, then `prune` if a solution was found.
fn main(inst: &Obj) -> Obj {
    program(inst).bind_with(init(inst), vec![inst.clone()], |c, _| {
        program(&c[0]).bind_with(get(&c[0]), vec![c[0].clone()], |c, s| {
            match State::of(&s).found {
                true => prune(&c[0]),
                false => program(&c[0]).pure(unit()),
            }
        })
    })
}

/// `Lean.Util.ParamMinimizer.search initialMask test maxCalls`: `.precise` when `initialMask`
/// passes; else `init` then `prune`, `.approx` when the budget ran out after a solution was
/// found and `.missing` when none was.
#[lean_obj::lean_export("Lean.Util.ParamMinimizer.search", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn search(inst: Monad<Obj>, initial_mask: Mask, test: Obj, max_calls: Nat) -> Obj {
    let d = Dict::new(&inst);
    let tested = Closure::cast_ref(&test).apply1(initial_mask.clone().into_obj());
    let caps = vec![d.inst(), context(initial_mask, test, max_calls)];
    d.bind_with(tested, caps, |c, b| {
        let initial = Mask::cast_ref(part(&c[1], 0)).clone();
        let d = Dict::of(&c[0]);
        if b.unbox() == Some(1) {
            return d.pure(PmResult::mk(Status::Precise, initial, Nat::small(1)).into_obj());
        }
        let first = State {
            cur: initial,
            added: LArray::new(),
            num_calls: Nat::small(1),
            found: false,
        };
        let run = Closure::from_obj(main(&c[0])).into_apply1(c[1].take());
        let run = Closure::from_obj(run).into_apply1(first.into_obj());
        d.bind_with(run, vec![d.inst()], |c, r| {
            let (r, s) = Prod::<Except<Obj, Obj>, Obj>::from_obj(r).into_pair();
            let s = State::of(&s);
            let status = match (s.found, r.view()) {
                (false, _) => Status::Missing,
                (true, ExceptView::Ok { .. }) => Status::Precise,
                (true, _) => Status::Approx,
            };
            Dict::of(&c[0]).pure(PmResult::mk(status, s.cur, s.num_calls).into_obj())
        })
    })
}
