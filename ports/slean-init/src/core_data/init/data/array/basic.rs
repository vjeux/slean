//! Init/Data/Array/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use crate::core_data::init::data::format::basic::bracket_fill;
use crate::core_data::init::data::list::control::for_in_step;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::core::{ForInStep, ForInStepApi as _};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::data::repr::{Repr, ReprApi};
use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
use lean_types::{Option as LOption, OptionApi as _, Prod, ProdApi as _};

/// `Array.append as bs`: `bs` pushed onto `as`.
#[lean_obj::lean_export("Array.append", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn array_append(xs: LArray<Obj>, ys: &LArray<Obj>) -> LArray<Obj> {
    ys.iter().fold(xs, |acc, y| acc.push(y.clone()))
}

/// `Array.eraseIdxIfInBounds xs i`: `xs` without its `i`th element, when it has one.
#[lean_obj::lean_export("Array.eraseIdxIfInBounds", erased = [0], red_arg(x1, x2))]
pub fn array_erase_idx_if_in_bounds(xs: LArray<Obj>, i: Nat) -> LArray<Obj> {
    match i.to_small() {
        Some(i) if i < xs.len() => {
            let mut v: Vec<Obj> = xs.iter().cloned().collect();
            v.remove(i);
            LArray::from_vec(v)
        }
        _ => xs,
    }
}

/// `Array.repr xs`: `#[]`, or `#[a, b, ...]` in a fill group.
#[lean_obj::lean_export("Array.repr", erased = [0], red_arg(x1, x2))]
pub fn array_repr(inst: Repr<Obj>, xs: LArray<Obj>) -> Format {
    if xs.is_empty() {
        return Format::text(LString::new("#[]"));
    }
    let f = Closure::cast_ref(inst.repr_prec());
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let mut it = xs
        .iter()
        .map(|a| Format::from_obj(f.apply2(a.clone(), Nat::small(0).into_obj())));
    let first = it.next().expect("a non-empty array");
    let body = it.fold(first, |acc, x| {
        Format::append(Format::append(acc, sep.clone()), x)
    });
    bracket_fill(LString::new("#["), body, LString::new("]"))
}

// ----- The monadic loops (their `unsafe` implementations, over a `Monad` instance) -----

/// A `Monad` instance's `pure` and `bind`, called as compiled code calls them (the erased type
/// arguments boxed).
pub(crate) struct Ops {
    inst: Obj,
}

impl Ops {
    fn of(inst: Monad<Obj>) -> Ops {
        Ops {
            inst: inst.into_obj(),
        }
    }

    /// The operations of the `Monad` instance `inst`.
    pub(crate) fn from_obj(inst: Obj) -> Ops {
        Ops { inst }
    }

    /// The `Monad` instance.
    pub(crate) fn inst(&self) -> &Obj {
        &self.inst
    }

    fn monad(&self) -> &Monad<Obj> {
        Monad::cast_ref(&self.inst)
    }

    pub(crate) fn pure(&self, a: Obj) -> Obj {
        let p = self.monad().to_applicative().to_pure().pure();
        Closure::cast_ref(p).apply2(Obj::boxed(0), a)
    }

    pub(crate) fn bind(&self, x: Obj, k: Closure) -> Obj {
        let b = self.monad().to_bind().bind();
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
}

fn usize_of(o: &Obj) -> usize {
    Nat::cast_ref(o).to_small().unwrap_or(usize::MAX)
}

/// `foldlMUnsafe.fold f as i stop b`: `f` over `as[i:stop]`, each step bound to the next.
fn foldl_fold(inst: Obj, f: Obj, xs: LArray<Obj>, i: usize, stop: usize, b: Obj) -> Obj {
    let ops = Ops { inst };
    if i == stop {
        return ops.pure(b);
    }
    let x = Closure::cast_ref(&f).apply2(b, xs.as_slice()[i].clone());
    let caps = vec![
        ops.inst.clone(),
        f,
        xs.into_obj(),
        Nat::small(i + 1).into_obj(),
        Nat::small(stop).into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        foldl_fold(
            c[0].take(),
            c[1].take(),
            LArray::from_obj(c[2].take()),
            usize_of(&c[3]),
            usize_of(&c[4]),
            args.remove(0),
        )
    });
    ops.bind(x, k)
}

/// `Array.foldlMUnsafe.fold`.
#[lean_obj::lean_export("_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn array_foldl_m_unsafe_fold(
    inst: Monad<Obj>,
    f: Obj,
    xs: LArray<Obj>,
    i: usize,
    stop: usize,
    b: Obj,
) -> Obj {
    foldl_fold(inst.into_obj(), f, xs, i, stop, b)
}

/// `Array.foldlM f init as start stop` (`foldlMUnsafe`): the bounds clamped as Lean's do.
pub fn array_foldl_m(
    inst: Monad<Obj>,
    f: Obj,
    init: Obj,
    xs: LArray<Obj>,
    start: &Nat,
    stop: &Nat,
) -> Obj {
    let n = xs.len();
    let start = start.to_small().unwrap_or(usize::MAX);
    let stop = stop.to_small().unwrap_or(usize::MAX);
    if start < stop {
        if stop <= n {
            return foldl_fold(inst.into_obj(), f, xs, start, stop, init);
        } else if start < n {
            return foldl_fold(inst.into_obj(), f, xs, start, n, init);
        }
    }
    Ops::of(inst).pure(init)
}

/// `foldrMUnsafe.fold f as i stop b`: `f` over `as[stop:i]` from the right.
fn foldr_fold(inst: Obj, f: Obj, xs: LArray<Obj>, i: usize, stop: usize, b: Obj) -> Obj {
    let ops = Ops { inst };
    if i == stop {
        return ops.pure(b);
    }
    let x = Closure::cast_ref(&f).apply2(xs.as_slice()[i - 1].clone(), b);
    let caps = vec![
        ops.inst.clone(),
        f,
        xs.into_obj(),
        Nat::small(i - 1).into_obj(),
        Nat::small(stop).into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        foldr_fold(
            c[0].take(),
            c[1].take(),
            LArray::from_obj(c[2].take()),
            usize_of(&c[3]),
            usize_of(&c[4]),
            args.remove(0),
        )
    });
    ops.bind(x, k)
}

/// `Array.foldrMUnsafe.fold`.
#[lean_obj::lean_export("_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn array_foldr_m_unsafe_fold(
    inst: Monad<Obj>,
    f: Obj,
    xs: LArray<Obj>,
    i: usize,
    stop: usize,
    b: Obj,
) -> Obj {
    foldr_fold(inst.into_obj(), f, xs, i, stop, b)
}

/// `Array.foldrM f init as`: from the last element to the first.
pub fn array_foldr_m(inst: Monad<Obj>, f: Obj, init: Obj, xs: LArray<Obj>) -> Obj {
    let n = xs.len();
    foldr_fold(inst.into_obj(), f, xs, n, 0, init)
}

/// `Array.anyM p as`: `p` on each element until one is `true`.
pub fn array_any_m(inst: Monad<Obj>, p: Obj, xs: LArray<Obj>) -> Obj {
    any_from(inst.into_obj(), p, xs, 0)
}

/// `anyMUnsafe.any`, from the `i`th element on.
fn any_from(inst: Obj, p: Obj, xs: LArray<Obj>, i: usize) -> Obj {
    let ops = Ops { inst };
    let Some(a) = xs.get(i).cloned() else {
        return ops.pure(Obj::boxed(0));
    };
    let x = Closure::cast_ref(&p).apply1(a);
    let caps = vec![
        ops.inst.clone(),
        p,
        xs.into_obj(),
        Nat::small(i + 1).into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, args| {
        if args[0].unbox() == Some(1) {
            return Ops { inst: c[0].take() }.pure(Obj::boxed(1));
        }
        let (inst, p, xs) = (c[0].take(), c[1].take(), LArray::from_obj(c[2].take()));
        any_from(inst, p, xs, usize_of(&c[3]))
    });
    ops.bind(x, k)
}

/// `Array.findSomeM? f as`: `for a in as do match (← f a) with | some b => return some b | _ => pure ⟨⟩`, then `return none`.
/// The loop's state is what is returned from inside it, if anything.
pub fn array_find_some_m_q(inst: Monad<Obj>, f: Obj, xs: LArray<Obj>) -> Obj {
    let state = |r: LOption<Obj>| Prod::<Obj, Obj>::new(r.into_obj(), Obj::boxed(0)).into_obj();
    let body = Closure::from_fn_with(vec![inst.as_obj().clone(), f], 3, move |c, mut args| {
        let x = Closure::from_obj(c[1].take()).into_apply1(args[0].take());
        let k = Closure::from_fn_with(vec![c[0].clone()], 1, move |c, mut args| {
            let r = args[0].take();
            let step = match LOption::<Obj>::cast_ref(&r).get().is_some() {
                true => ForInStep::done(state(LOption::some(r))),
                false => ForInStep::r#yield(state(LOption::none())),
            };
            Ops { inst: c[0].take() }.pure(step.into_obj())
        });
        Ops { inst: c[0].take() }.bind(x, k)
    });
    let ops = Ops::of(inst.clone());
    let done = array_for_in_prime_unsafe(inst, xs, state(LOption::none()), body.into_obj());
    let k = Closure::from_fn_with(vec![ops.inst.clone()], 1, |c, args| {
        let r = LOption::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(&args[0]).fst()).get();
        Ops { inst: c[0].take() }.pure(r.cloned().unwrap_or(Obj::boxed(0)))
    });
    ops.bind(done, k)
}

/// `Array.findSomeRevM? f as`: `f` on each element from the last until one is `some`.
pub fn array_find_some_rev_m_q(inst: Monad<Obj>, f: Obj, xs: LArray<Obj>) -> Obj {
    let n = xs.len();
    find_some_rev_from(inst.into_obj(), f, xs, n)
}

/// `findSomeRevM?.find`: over the first `i` elements.
fn find_some_rev_from(inst: Obj, f: Obj, xs: LArray<Obj>, i: usize) -> Obj {
    let ops = Ops { inst };
    let Some(i) = i.checked_sub(1) else {
        return ops.pure(LOption::<Obj>::none().into_obj());
    };
    let x = Closure::cast_ref(&f).apply1(xs.as_slice()[i].clone());
    let caps = vec![ops.inst.clone(), f, xs.into_obj(), Nat::small(i).into_obj()];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        let r = args[0].take();
        if LOption::<Obj>::cast_ref(&r).get().is_some() {
            return Ops { inst: c[0].take() }.pure(r);
        }
        let (inst, f, xs) = (c[0].take(), c[1].take(), LArray::from_obj(c[2].take()));
        find_some_rev_from(inst, f, xs, usize_of(&c[3]))
    });
    ops.bind(x, k)
}

/// `Array.forM f as start stop`: `as.foldlM (fun _ => f) ⟨⟩ start stop`.
#[lean_obj::lean_export("Array.forM", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed), red_arg_boxed)]
pub fn array_for_m(inst: Monad<Obj>, f: Obj, xs: LArray<Obj>, start: &Nat, stop: &Nat) -> Obj {
    let g = Closure::from_fn_with(vec![f], 2, |c, mut args| {
        Closure::from_obj(c[0].take()).into_apply1(args.remove(1))
    });
    array_foldl_m(inst, g.into_obj(), Obj::boxed(0), xs, start, stop)
}

/// `Array.filterM p as start stop`: the elements of `as[start:stop]` whose `p` is `true`.
#[lean_obj::lean_export("Array.filterM", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed), red_arg_boxed)]
pub fn array_filter_m(inst: Monad<Obj>, p: Obj, xs: LArray<Obj>, start: &Nat, stop: &Nat) -> Obj {
    let inst_obj = inst.clone().into_obj();
    let g = Closure::from_fn_with(vec![inst_obj, p], 2, |c, mut args| {
        let a = args.remove(1);
        let acc = args.remove(0);
        let ops = Ops { inst: c[0].clone() };
        let x = Closure::from_obj(c[1].take()).into_apply1(a.clone());
        let k = Closure::from_fn_with(vec![c[0].clone(), acc, a], 1, |c, mut args| {
            let keep = args.remove(0).unbox() == Some(1);
            let acc = LArray::<Obj>::from_obj(c[1].take());
            let acc = if keep { acc.push(c[2].take()) } else { acc };
            Ops { inst: c[0].take() }.pure(acc.into_obj())
        });
        ops.bind(x, k)
    });
    array_foldl_m(
        inst,
        g.into_obj(),
        LArray::<Obj>::new().into_obj(),
        xs,
        start,
        stop,
    )
}

/// `forIn'Unsafe.loop as f sz i b`: from the `i`th element up to `sz` (the array's size, which
/// `forIn'Unsafe` reads once and the loop takes as its bound).
fn for_in_loop(inst: Obj, xs: LArray<Obj>, f: Obj, sz: usize, i: usize, b: Obj) -> Obj {
    let ops = Ops { inst };
    if i >= sz {
        return ops.pure(b);
    }
    // `as.uget i lcProof`: `sz` is the array's size for every call `forIn'Unsafe` makes.
    let a = xs.as_slice()[i].clone();
    let x = Closure::cast_ref(&f).apply3(a, Obj::boxed(0), b);
    let caps = vec![
        ops.inst.clone(),
        xs.into_obj(),
        f,
        Nat::small(sz).into_obj(),
        Nat::small(i + 1).into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        let (done, b) = for_in_step(args.remove(0));
        if done {
            Ops { inst: c[0].clone() }.pure(b)
        } else {
            for_in_loop(
                c[0].clone(),
                LArray::from_obj(c[1].take()),
                c[2].take(),
                usize_of(&c[3]),
                usize_of(&c[4]),
                b,
            )
        }
    });
    ops.bind(x, k)
}

/// `Array.forIn'Unsafe.loop` (private; compiled code's closed terms partially apply it).
#[lean_obj::lean_export("_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn array_for_in_prime_unsafe_loop(
    inst: Monad<Obj>,
    xs: LArray<Obj>,
    f: Obj,
    sz: usize,
    i: usize,
    b: Obj,
) -> Obj {
    for_in_loop(inst.into_obj(), xs, f, sz, i, b)
}

/// `Array.forIn'Unsafe as b f`.
#[lean_obj::lean_export("Array.forIn'Unsafe", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn array_for_in_prime_unsafe(inst: Monad<Obj>, xs: LArray<Obj>, b: Obj, f: Obj) -> Obj {
    let sz = xs.len();
    for_in_loop(inst.into_obj(), xs, f, sz, 0, b)
}

/// `mapMUnsafe.map f sz i bs`: `bs[i:sz]` replaced by their images.
fn map_m_map(inst: Obj, f: Obj, sz: usize, i: usize, bs: LArray<Obj>) -> Obj {
    let ops = Ops { inst };
    if i >= sz {
        return ops.pure(bs.into_obj());
    }
    let v = bs.as_slice()[i].clone();
    let bs = bs.set(i, Obj::boxed(0));
    let x = Closure::cast_ref(&f).apply1(v);
    let caps = vec![
        ops.inst.clone(),
        f,
        Nat::small(sz).into_obj(),
        Nat::small(i).into_obj(),
        bs.into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        let i = usize_of(&c[3]);
        let bs = LArray::<Obj>::from_obj(c[4].take()).set(i, args.remove(0));
        map_m_map(c[0].take(), c[1].take(), usize_of(&c[2]), i + 1, bs)
    });
    ops.bind(x, k)
}

/// `Array.mapMUnsafe.map`.
#[lean_obj::lean_export("_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6, x7), red_arg_boxed)]
pub fn array_map_m_unsafe_map(
    inst: Monad<Obj>,
    f: Obj,
    sz: usize,
    i: usize,
    bs: LArray<lean_types::init::core::NonScalar>,
) -> Obj {
    map_m_map(inst.into_obj(), f, sz, i, LArray::from_obj(bs.into_obj()))
}

/// `Array.mapMUnsafe f as`.
#[lean_obj::lean_export("Array.mapMUnsafe", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn array_map_m_unsafe(inst: Monad<Obj>, f: Obj, xs: LArray<Obj>) -> Obj {
    let sz = xs.len();
    map_m_map(inst.into_obj(), f, sz, 0, xs)
}

/// `zipWithMAux as bs f i cs`.
fn zip_with_m_aux(
    inst: Obj,
    xs: LArray<Obj>,
    ys: LArray<Obj>,
    f: Obj,
    i: usize,
    cs: LArray<Obj>,
) -> Obj {
    let ops = Ops { inst };
    if i >= xs.len() || i >= ys.len() {
        return ops.pure(cs.into_obj());
    }
    let x = Closure::cast_ref(&f).apply2(xs.as_slice()[i].clone(), ys.as_slice()[i].clone());
    let caps = vec![
        ops.inst.clone(),
        xs.into_obj(),
        ys.into_obj(),
        f,
        Nat::small(i + 1).into_obj(),
        cs.into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, mut args| {
        let cs = LArray::<Obj>::from_obj(c[5].take()).push(args.remove(0));
        zip_with_m_aux(
            c[0].take(),
            LArray::from_obj(c[1].take()),
            LArray::from_obj(c[2].take()),
            c[3].take(),
            usize_of(&c[4]),
            cs,
        )
    });
    ops.bind(x, k)
}

/// `Array.zipWithM f as bs`: `zipWithMAux as bs f 0 #[]`.
#[lean_obj::lean_export("Array.zipWithM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn array_zip_with_m(inst: Monad<Obj>, f: Obj, xs: LArray<Obj>, ys: LArray<Obj>) -> Obj {
    zip_with_m_aux(inst.into_obj(), xs, ys, f, 0, LArray::new())
}

/// `Array.instFunctor`'s `mapConst b as` (`_lam_1`): `as` with every element replaced by `b`.
#[lean_obj::lean_export("Array.instFunctor._lam_1", erased = [0, 1])]
pub fn array_inst_functor_map_const_lam(b: lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    let n = LArray::<lean_obj::Obj>::cast_ref(&a).len();
    LArray::from_vec(vec![b; n]).into_obj()
}

/// `Array.appendList as bs` (Init/Data/Array/Basic.lean: `bs.foldl (init := as) fun result b =>
/// result.push b`): `bs`'s elements pushed onto `as`, in order, in place while `as` is exclusive
/// (a copy of `as` on every call made appending in a loop quadratic: tests/elab/12676.lean).
#[lean_obj::lean_export("Array.appendList", erased = [0])]
pub fn array_append_list(xs: LArray<Obj>, bs: lean_types::List<Obj>) -> LArray<Obj> {
    use lean_types::ListApi as _;
    let mut acc = xs;
    for b in bs.iter() {
        acc = acc.push(b.clone());
    }
    acc
}

/// `List.foldl._at_.Array.appendList.spec_0._redArg acc bs`: the fold `Array.appendList` inlines into
/// its callers (Init/Data/Array/Basic.lean), `bs`'s elements pushed onto `acc` in place.
#[lean_obj::lean_export("List.foldl._at_.Array.appendList.spec_0._redArg")]
pub fn list_foldl_append_list_spec_red_arg(acc: Obj, bs: Obj) -> Obj {
    array_append_list(LArray::from_obj(acc), lean_types::List::from_obj(bs)).into_obj()
}

/// `Array.appendList._redArg as bs`.
#[lean_obj::lean_export("Array.appendList._redArg")]
pub fn array_append_list_red_arg(xs: Obj, bs: Obj) -> Obj {
    array_append_list(LArray::from_obj(xs), lean_types::List::from_obj(bs)).into_obj()
}

// ---- spec 002 FR28: Array functions slean's Rust calls ----

/// `Array.map f as`: `f` applied to each element, in order (in place when `as` is exclusive).
#[lean_obj::lean_export("Array.map", erased = [0, 1], red_arg(x2, x3))]
pub fn array_map(f: Obj, xs: LArray<Obj>) -> LArray<Obj> {
    let f = Closure::cast_ref(&f);
    let mut xs = xs;
    {
        let mut m = xs.make_mut();
        for i in 0..m.len() {
            let x = m.take(i);
            m.set(i, f.apply1(x));
        }
    }
    xs
}

/// `Array.singleton v`: `#[v]`.
#[lean_obj::lean_export("Array.singleton", erased = [0], red_arg(x1))]
pub fn array_singleton(v: Obj) -> LArray<Obj> {
    LArray::from_vec(vec![v])
}

/// `Array.isEqvAux xs ys p i`: `p xs[j] ys[j]` for every `j < i`, from `j = i - 1` down, stopping
/// at the first `false`.
#[lean_obj::lean_export("Array.isEqvAux", erased = [0, 3, 6], boxed, red_arg(x1 borrowed, x2 borrowed, x4, x5), red_arg_boxed)]
pub fn array_is_eqv_aux(xs: &LArray<Obj>, ys: &LArray<Obj>, p: Obj, i: Nat) -> bool {
    let p = Closure::cast_ref(&p);
    let i = i
        .to_small()
        .unwrap_or(usize::MAX)
        .min(xs.len())
        .min(ys.len());
    (0..i).rev().all(|j| {
        p.apply2(xs.as_slice()[j].clone(), ys.as_slice()[j].clone())
            .unbox()
            == Some(1)
    })
}

/// `Array.instBEq._redArg._lam_0 beq xs ys` (`fun xs ys => isEqv xs ys BEq.beq`): equal sizes
/// and equal elements.
#[lean_obj::lean_export("Array.instBEq._redArg._lam_0", boxed)]
pub fn array_inst_beq_lam(beq: Obj, xs: &Obj, ys: &Obj) -> u8 {
    let (xs, ys) = (LArray::<Obj>::cast_ref(xs), LArray::<Obj>::cast_ref(ys));
    (xs.len() == ys.len() && array_is_eqv_aux(xs, ys, beq, Nat::small(xs.len()))) as u8
}

lean_obj::import! {
    pap fn p_inst_beq_lam_boxed() -> Closure = "l_Array_instBEq___redArg___lam__0___boxed" / 3;
}

/// `instance [BEq α] : BEq (Array α) := ⟨fun xs ys => isEqv xs ys BEq.beq⟩` (a `BEq` is its
/// `beq`).
#[lean_obj::lean_export("Array.instBEq", erased = [0], red_arg(x1))]
pub fn array_inst_beq(
    beq: lean_types::init::prelude::BEq<Obj>,
) -> lean_types::init::prelude::BEq<LArray<Obj>> {
    lean_types::init::prelude::BEq::from_obj(p_inst_beq_lam_boxed().apply1(beq.into_obj()))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_array_instfunctor_lam_1_0() -> lean_obj::closure::Closure = "l_Array_instFunctor___lam__1" / 4;
        pap fn p_l_array_map_0() -> lean_obj::closure::Closure = "l_Array_map" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.back._auto_1", module = "Init.Data.Array.Basic")] pub c_l_array_back_auto_1 "Array.back._auto_1" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.eraseIdx._auto_1", module = "Init.Data.Array.Basic")] pub c_l_array_eraseidx_auto_1 "Array.eraseIdx._auto_1" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.insertIdx._auto_1", module = "Init.Data.Array.Basic")] pub c_l_array_insertidx_auto_1 "Array.insertIdx._auto_1" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.instFunctor", module = "Init.Data.Array.Basic")] pub c_l_array_instfunctor "Array.instFunctor" = {
        let v3_x_1 = obj(p_l_array_instfunctor_lam_1_0());
        let v3_x_2 = obj(p_l_array_map_0());
        ctor(0, [v3_x_2.clone(), v3_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.swap._auto_1", module = "Init.Data.Array.Basic")] pub c_l_array_swap_auto_1 "Array.swap._auto_1" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { pub(crate) c_l_array_swap_auto_1_closed_0 "Array.swap._auto_1._closed_0" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_array_swap_auto_1_closed_17 "Array.swap._auto_1._closed_17" = {
        let v82_x_1 = s("get_elem_tactic");
        let v69_x_1 = f_l_lean_mkatom(v82_x_1.clone());
        let v69_x_2 = c_l_array_swap_auto_1_closed_3();
        let v70_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v69_x_2.clone()).push(v69_x_1.clone()));
        let v80_x_1 = s("tacticGet_elem_tactic");
        let v70_x_2 = f_l_lean_name_mkstr1(v80_x_1.clone());
        let v70_x_3 = boxed(2);
        let v71_x_1 = ctor(1, [v70_x_3.clone(), v70_x_2.clone(), v70_x_1.clone()], 0).finish();
        let v71_x_2 = c_l_array_swap_auto_1_closed_3();
        let v72_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v71_x_2.clone()).push(v71_x_1.clone()));
        let v84_x_1 = s("null");
        let v72_x_2 = f_l_lean_name_mkstr1(v84_x_1.clone());
        let v72_x_3 = boxed(2);
        let v73_x_1 = ctor(1, [v72_x_3.clone(), v72_x_2.clone(), v72_x_1.clone()], 0).finish();
        let v73_x_2 = c_l_array_swap_auto_1_closed_3();
        let v74_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v73_x_2.clone()).push(v73_x_1.clone()));
        let v78_x_1 = s("tacticSeq1Indented");
        let v78_x_2 = c_l_array_swap_auto_1_closed_0();
        let v78_x_3 = c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_1();
        let v78_x_4 = c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_0();
        let v74_x_2 = f_l_lean_name_mkstr4(v78_x_4.clone(), v78_x_3.clone(), v78_x_2.clone(), v78_x_1.clone());
        let v74_x_3 = boxed(2);
        let v75_x_1 = ctor(1, [v74_x_3.clone(), v74_x_2.clone(), v74_x_1.clone()], 0).finish();
        let v75_x_2 = c_l_array_swap_auto_1_closed_3();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v75_x_2.clone()).push(v75_x_1.clone()));
        let v76_x_1 = s("tacticSeq");
        let v76_x_2 = c_l_array_swap_auto_1_closed_0();
        let v76_x_3 = c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_1();
        let v76_x_4 = c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v76_x_4.clone(), v76_x_3.clone(), v76_x_2.clone(), v76_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_swap_auto_1_closed_3 "Array.swap._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.swap._auto_3", module = "Init.Data.Array.Basic")] pub c_l_array_swap_auto_3 "Array.swap._auto_3" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.swapAt._auto_1", module = "Init.Data.Array.Basic")] pub c_l_array_swapat_auto_1 "Array.swapAt._auto_1" = { c_l_array_swap_auto_1_closed_17() } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_0 "«_aux_Init_Data_Array_Basic___macroRules_term#[_,]_1»._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_data_array_basic_macrorules_term_x23_x5b_x2c_x5d_1_closed_1 "«_aux_Init_Data_Array_Basic___macroRules_term#[_,]_1»._closed_1" = { s("Parser") } }
}

/// `Array.toListImpl as := as.foldr List.cons []` (`@[export lean_array_to_list_impl]`: the C
/// symbol object.cpp's `Array.toList` projection calls, the element type erased): the array's
/// elements as a list, in order.
#[lean_obj::lean_export(
    "Array.toListImpl",
    symbol = "lean_array_to_list_impl",
    erased = [0],
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn to_list_impl(xs: LArray<Obj>) -> lean_types::List<Obj> {
    use lean_types::ListApi as _;
    lean_types::List::from_vec(xs.iter().cloned().collect())
}

/// `List.toArrayImpl xs := xs.toArrayAux (Array.mkEmpty xs.length)` (Init/Data/List/ToArrayImpl.lean,
/// `@[export lean_list_to_array]`: the C symbol object.cpp's `Array.mk` constructor calls, the
/// element type erased): the list's elements as an array, in order.
#[lean_obj::lean_export(
    "List.toArrayImpl",
    symbol = "lean_list_to_array",
    erased = [0],
    red_arg(x1)
)]
pub fn list_to_array_impl(xs: lean_types::List<Obj>) -> LArray<Obj> {
    use lean_types::ListApi as _;
    LArray::from_vec(xs.iter().cloned().collect())
}
