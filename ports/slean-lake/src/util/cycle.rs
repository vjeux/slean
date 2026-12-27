//! Port of Lake's `Lake.Util.Cycle` (`src/lake/Lake/Util/Cycle.lean`): printing a dependency
//! cycle. The call-stack and cycle classes' instances are the original's. Lake code is not under
//! a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi;
use lean_types::init::data::to_string::basic::ToString as LToString;

/// `Lake.formatCycle cycle`: each element indented by two spaces, one per line; `ToString` has
/// one method, so its instance is that method's closure.
#[lean_obj::lean_export("Lake.formatCycle", erased = [0], red_arg(x1, x2))]
pub fn format_cycle(to_string: LToString<Obj>, cycle: Obj) -> LString {
    let f = Closure::from_obj(to_string.into_obj());
    let cycle = List::<Obj>::from_obj(cycle);
    let lines: Vec<String> = cycle
        .iter()
        .map(|k| {
            format!(
                "  {}",
                LString::from_obj(f.clone().into_apply1(k.clone())).as_str()
            )
        })
        .collect();
    LString::new(&lines.join("\n"))
}

// ----- `guardCycle` and the `Inhabited` instance over `MonadCycle` (fields: the call-stack
// instance, `getCallStack` and `withCallStack`, and `throwCycle`)

lean_obj::import! {
    pap fn guard_k1_pap(beq: Obj, key: Obj, with_stack: Obj, act: Obj, throw_cycle: Obj) -> Closure = "l_Lake_guardCycle___redArg___lam__1" / 6;
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

/// The elements of a Lean list, in order.
fn list_items(l: &Obj) -> Vec<Obj> {
    let mut out = Vec::new();
    let mut cur = l.clone();
    while let Some(c) = cur.ctor() {
        out.push(c.field(0).clone());
        let next = c.field(1).clone();
        cur = next;
    }
    out
}

/// A Lean list of the elements, in order.
fn list_of(items: Vec<Obj>) -> Obj {
    items.into_iter().rev().fold(Obj::boxed(0), |tl, hd| {
        Obj::new_ctor(1, [hd, tl], 0).finish()
    })
}

/// `Lake.guardCycle key act`: `throwCycle` with the cycle if `key` is on the call stack, else
/// `act` with `key` pushed on it.
#[lean_obj::lean_export("Lake.guardCycle", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn guard_cycle(
    beq: lean_types::init::prelude::BEq<Obj>,
    monad: lean_types::init::prelude::Monad<Obj>,
    cycle: Obj,
    key: Obj,
    act: Obj,
) -> Obj {
    let (beq, monad) = (beq.into_obj(), monad.into_obj());
    let stack = field(&cycle, 0);
    let (get_stack, with_stack) = (field(&stack, 0), field(&stack, 1));
    let k = guard_k1_pap(beq, key, with_stack, act, field(&cycle, 1)).into_obj();
    Closure::cast_ref(&field(&monad, 1)).apply(vec![Obj::boxed(0), Obj::boxed(0), get_stack, k])
}

/// `Lake.guardCycle._redArg._lam_1`: the check on the call stack `parents`.
#[lean_obj::lean_export("Lake.guardCycle._redArg._lam_1")]
pub fn guard_cycle_lam_1(
    beq: Obj,
    key: Obj,
    with_stack: Obj,
    act: Obj,
    throw_cycle: Obj,
    parents: Obj,
) -> Obj {
    // (the user's own equality, which needn't be symmetric: `contains` asks `key == a`, the partition `a != key`)
    let eq =
        |a: &Obj, b: &Obj| Closure::cast_ref(&beq).apply2(a.clone(), b.clone()).unbox() == Some(1);
    let items = list_items(&parents);
    if !items.iter().any(|a| eq(&key, a)) {
        let stack = Obj::new_ctor(1, [key, parents], 0).finish();
        return Closure::from_obj(with_stack).into_apply(vec![Obj::boxed(0), stack, act]);
    }
    // `key :: (parents.partition (· != key)).1 ++ [key]`
    let mut path: Vec<Obj> = vec![key.clone()];
    path.extend(items.into_iter().filter(|a| !eq(a, &key)));
    path.push(key);
    Closure::from_obj(throw_cycle).into_apply(vec![Obj::boxed(0), list_of(path)])
}

/// `Lake.guardCycle._redArg._lam_0`: the partition's predicate `(· != key)`.
#[lean_obj::lean_export("Lake.guardCycle._redArg._lam_0", boxed)]
pub fn guard_cycle_lam_0(beq: Obj, key: Obj, t: u8, a: Obj) -> u8 {
    if Closure::from_obj(beq).into_apply2(a, key).unbox() == Some(1) {
        0
    } else {
        t
    }
}

/// `Lake.inhabitedOfMonadCycle`: `⟨throwCycle []⟩`.
#[lean_obj::lean_export("Lake.inhabitedOfMonadCycle", erased = [0, 1, 2], red_arg(x3))]
pub fn inhabited_of_monad_cycle(cycle: Obj) -> Obj {
    Closure::cast_ref(&field(&cycle, 1)).apply(vec![Obj::boxed(0), Obj::boxed(0)])
}

// ----- The call-stack and cycle instances (built from paps of their lambdas, as compiled)

lean_obj::import! {
    pap fn cs_with_pap(with_cs: Obj) -> Closure = "l_Lake_instMonadCallStackOfMonadCallStackOf___redArg___lam__0" / 4;
    pap fn lift_with_inner_pap(with_cs: Obj, s: Obj) -> Closure = "l_Lake_instMonadCallStackOfOfMonadLiftOfMonadFunctor___redArg___lam__0" / 4;
    pap fn lift_with_pap(with_cs: Obj, functor: Obj) -> Closure = "l_Lake_instMonadCallStackOfOfMonadLiftOfMonadFunctor___redArg___lam__1" / 5;
    pap fn cycle_throw_pap(throw_cycle: Obj) -> Closure = "l_Lake_instMonadCycleOfMonadCycleOf___redArg___lam__0" / 3;
    pap fn lift_throw_pap(throw_cycle: Obj, lift: Obj) -> Closure = "l_Lake_instMonadCycleOfOfMonadLiftOfMonadFunctor___redArg___lam__0" / 4;
    pap fn call_stack_t_with_pap() -> Closure = "l_Lake_instMonadCallStackOfCallStackTOfMonad___redArg___lam__0___boxed" / 4;
    pap fn reader_read_pap(e1: Obj, e2: Obj, monad: Obj) -> Closure = "l_ReaderT_read___boxed" / 4;
    pap fn cycle_t_throw_pap(monad: Obj) -> Closure = "l_Lake_instMonadCycleOfCycleTOfMonad___redArg___lam__0___boxed" / 4;
    fn except_t_inst_monad(monad: Obj) -> Obj = "l_ExceptT_instMonad___redArg";
}

fn fld(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// `instance [MonadCallStackOf κ m] : MonadCallStack κ m`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfMonadCallStackOf", erased = [0, 1], red_arg(x2))]
pub fn inst_call_stack_of_call_stack_of(inst: Obj) -> Obj {
    pair(fld(&inst, 0), cs_with_pap(fld(&inst, 1)).into_obj())
}

/// Its `withCallStack s x`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfMonadCallStackOf._redArg._lam_0", erased = [1])]
pub fn inst_call_stack_of_call_stack_of_lam_0(with_cs: Obj, s: Obj, x: Obj) -> Obj {
    app(&with_cs, vec![Obj::boxed(0), s, x])
}

/// `instance [MonadLift m n] [MonadFunctor m n] [MonadCallStackOf κ m] : MonadCallStackOf κ n`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfOfMonadLiftOfMonadFunctor", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn inst_call_stack_of_lift(
    lift: lean_types::init::prelude::MonadLift<Obj>,
    functor: lean_types::init::prelude::MonadFunctor<Obj>,
    inst: Obj,
) -> Obj {
    call_stack_of_lift(lift.into_obj(), functor.into_obj(), inst)
}

fn call_stack_of_lift(lift: Obj, functor: Obj, inst: Obj) -> Obj {
    let get = app(&lift, vec![Obj::boxed(0), fld(&inst, 0)]);
    pair(get, lift_with_pap(fld(&inst, 1), functor).into_obj())
}

/// `(withCallStack s ·)`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfOfMonadLiftOfMonadFunctor._redArg._lam_0", erased = [2])]
pub fn inst_call_stack_of_lift_lam_0(with_cs: Obj, s: Obj, x: Obj) -> Obj {
    app(&with_cs, vec![Obj::boxed(0), s, x])
}

/// Its `withCallStack s x`: `monadMap (withCallStack s ·) x`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfOfMonadLiftOfMonadFunctor._redArg._lam_1", erased = [2])]
pub fn inst_call_stack_of_lift_lam_1(with_cs: Obj, functor: Obj, s: Obj, x: Obj) -> Obj {
    let f = lift_with_inner_pap(with_cs, s).into_obj();
    app(&functor, vec![Obj::boxed(0), f, x])
}

/// `instance [MonadCycleOf κ m] : MonadCycle κ m`.
#[lean_obj::lean_export("Lake.instMonadCycleOfMonadCycleOf", erased = [0, 1], red_arg(x2))]
pub fn inst_cycle_of_cycle_of(inst: Obj) -> Obj {
    let cs = inst_call_stack_of_call_stack_of(fld(&inst, 0));
    pair(cs, cycle_throw_pap(fld(&inst, 1)).into_obj())
}

/// Its `throwCycle cycle`.
#[lean_obj::lean_export("Lake.instMonadCycleOfMonadCycleOf._redArg._lam_0", erased = [1])]
pub fn inst_cycle_of_cycle_of_lam_0(throw_cycle: Obj, cycle: Obj) -> Obj {
    app(&throw_cycle, vec![Obj::boxed(0), cycle])
}

/// `instance [MonadLift m n] [MonadFunctor m n] [MonadCycleOf κ m] : MonadCycleOf κ n`.
#[lean_obj::lean_export("Lake.instMonadCycleOfOfMonadLiftOfMonadFunctor", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn inst_cycle_of_lift(
    lift: lean_types::init::prelude::MonadLift<Obj>,
    functor: lean_types::init::prelude::MonadFunctor<Obj>,
    inst: Obj,
) -> Obj {
    let (lift, functor) = (lift.into_obj(), functor.into_obj());
    let cs = call_stack_of_lift(lift.clone(), functor, fld(&inst, 0));
    pair(cs, lift_throw_pap(fld(&inst, 1), lift).into_obj())
}

/// Its `throwCycle cycle`: `liftM (throwCycle cycle)`.
#[lean_obj::lean_export("Lake.instMonadCycleOfOfMonadLiftOfMonadFunctor._redArg._lam_0", erased = [2])]
pub fn inst_cycle_of_lift_lam_0(throw_cycle: Obj, lift: Obj, cycle: Obj) -> Obj {
    let x = app(&throw_cycle, vec![Obj::boxed(0), cycle]);
    app(&lift, vec![Obj::boxed(0), x])
}

/// `instance [Monad m] : MonadCallStackOf κ (CallStackT κ m)` (`getCallStack := read`,
/// `withCallStack s x := x s`).
#[lean_obj::lean_export("Lake.instMonadCallStackOfCallStackTOfMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_call_stack_t(monad: lean_types::init::prelude::Monad<Obj>) -> Obj {
    call_stack_t(monad.into_obj())
}

fn call_stack_t(monad: Obj) -> Obj {
    let read = reader_read_pap(Obj::boxed(0), Obj::boxed(0), monad).into_obj();
    pair(read, call_stack_t_with_pap().into_obj())
}

/// Its `withCallStack s x`, at the reader's stack: `x s`.
#[lean_obj::lean_export("Lake.instMonadCallStackOfCallStackTOfMonad._redArg._lam_0", erased = [0], boxed)]
pub fn inst_call_stack_t_lam_0(s: Obj, x: Obj, _r: &Obj) -> Obj {
    app(&x, vec![s])
}

/// `instance [Monad m] : MonadCycleOf κ (CycleT κ m)` (`throwCycle := throw`).
#[lean_obj::lean_export("Lake.instMonadCycleOfCycleTOfMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_cycle_t(monad: lean_types::init::prelude::Monad<Obj>) -> Obj {
    let monad = monad.into_obj();
    let cs = call_stack_t(except_t_inst_monad(monad.clone()));
    pair(cs, cycle_t_throw_pap(monad).into_obj())
}

/// Its `throwCycle cycle`: `pure (.error cycle)` in `m`.
#[lean_obj::lean_export("Lake.instMonadCycleOfCycleTOfMonad._redArg._lam_0", erased = [1], boxed)]
pub fn inst_cycle_t_lam_0(monad: Obj, cycle: Obj, _r: &Obj) -> Obj {
    let pure = fld(&fld(&monad, 0), 1);
    app(
        &pure,
        vec![Obj::boxed(0), Obj::new_ctor(0, [cycle], 0).finish()],
    )
}
