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
pub fn format_cycle(to_string: LToString<Obj>, cycle: Obj) -> LString {
    let f = Closure::from_obj(to_string.into_obj());
    let cycle = List::<Obj>::from_obj(cycle);
    let lines: Vec<String> = cycle
        .iter()
        .map(|k| format!("  {}", LString::from_obj(f.apply1(k.clone())).as_str()))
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
pub fn guard_cycle_lam_1(
    beq: Obj,
    key: Obj,
    with_stack: Obj,
    act: Obj,
    throw_cycle: Obj,
    parents: Obj,
) -> Obj {
    let eq = |a: &Obj| {
        Closure::cast_ref(&beq)
            .apply2(a.clone(), key.clone())
            .unbox()
            == Some(1)
    };
    let items = list_items(&parents);
    if !items.iter().any(eq) {
        let stack = Obj::new_ctor(1, [key, parents], 0).finish();
        return Closure::cast_ref(&with_stack).apply(vec![Obj::boxed(0), stack, act]);
    }
    // `key :: (parents.partition (· != key)).1 ++ [key]`
    let mut path: Vec<Obj> = vec![key.clone()];
    path.extend(items.into_iter().filter(|a| !eq(a)));
    path.push(key);
    Closure::cast_ref(&throw_cycle).apply(vec![Obj::boxed(0), list_of(path)])
}

/// `Lake.guardCycle._redArg._lam_0`: the partition's predicate `(· != key)`.
pub fn guard_cycle_lam_0(beq: Obj, key: Obj, t: u8, a: Obj) -> u8 {
    if Closure::cast_ref(&beq).apply2(a, key).unbox() == Some(1) {
        0
    } else {
        t
    }
}

/// `Lake.inhabitedOfMonadCycle`: `⟨throwCycle []⟩`.
pub fn inhabited_of_monad_cycle(cycle: Obj) -> Obj {
    Closure::cast_ref(&field(&cycle, 1)).apply(vec![Obj::boxed(0), Obj::boxed(0)])
}
