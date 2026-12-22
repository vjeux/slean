//! Port of `Lean.Util.MonadCache` (`src/Lean/Util/MonadCache.lean`, Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0): caching the results of a computation keyed by its argument.
//! Monad-generic: plain Rust over the caller's dictionaries. `MonadCacheT` is
//! `StateRefT'` (a reader of the cache's reference) and `MonadStateCacheT` is `StateT`; their
//! instances are those monads' (`inferInstanceAs`), whose methods the compiler expands into the
//! `_aux_N` definitions ported here one by one.

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::basic::{
    Alternative, AlternativeApi as _, MonadControl, MonadControlApi as _,
};
use lean_types::init::control::except::{MonadFinally, MonadFinallyApi as _};
use lean_types::init::prelude::{
    BEq, Hashable, Monad, MonadExceptOf, MonadExceptOfApi as _, MonadLift, MonadLiftT, MonadRef,
    MonadRefApi as _, Syntax,
};
use lean_types::init::system::st::{Ref, STWorld};
use lean_types::lean::util::monad_cache::{
    MonadCache, MonadCacheApi as _, MonadHashMapCacheAdapter, MonadHashMapCacheAdapterApi as _,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;

type Cache = HashMap<Obj, Obj>;
type CacheRef = Ref<Obj, Cache>;

fn e() -> Obj {
    Obj::boxed(0)
}

fn cl(o: &Obj) -> &Closure {
    Closure::cast_ref(o)
}

fn pair(a: Obj, b: Obj) -> Obj {
    lean_types::Prod::<Obj, Obj>::new(a, b).into_obj()
}

fn fst(p: &Obj) -> Obj {
    lean_types::Prod::<Obj, Obj>::cast_ref(p).fst().clone()
}

fn snd(p: &Obj) -> Obj {
    lean_types::Prod::<Obj, Obj>::cast_ref(p).snd().clone()
}

/// A closure over `caps` (its Lean values, the closure's own fixed arguments; spec 003 FR13) and
/// one more argument (the continuation shape of `bind` and of the `Unit →` thunks).
fn k1(caps: Vec<Obj>, f: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static) -> Obj {
    Closure::from_fn_with(caps, 1, move |c, mut a| f(c, a.remove(0))).into_obj()
}

/// A closure over `caps` and `n` more arguments.
fn kn(
    caps: Vec<Obj>,
    n: usize,
    f: impl Fn(&[Obj], Vec<Obj>) -> Obj + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn_with(caps, n, f).into_obj()
}

// ## The classes' generic definitions

/// `Lean.checkCache a f`: the cached value of `a`, else `f ()` computed and cached.
#[lean_obj::lean_export("Lean.checkCache", erased = [0, 1, 2])]
pub fn check_cache(
    inst_cache: MonadCache<Obj, Obj, Obj>,
    inst_monad: Monad<Obj>,
    a: Obj,
    f: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let find = cl(inst_cache.find_cached_q()).apply1(a.clone());
    let caps = vec![d.inst(), inst_cache.into_obj(), a, f];
    d.bind_with(find, caps, |c, o| {
        let d = Dict::of(&c[0]);
        match lean_types::Option::<Obj>::cast_ref(&o).get() {
            Some(b) => d.pure(b.clone()),
            None => d.bind_with(cl(&c[3]).apply1(e()), c.to_vec(), |c, b| {
                let d = Dict::of(&c[0]);
                let inst_cache = MonadCache::<Obj, Obj, Obj>::cast_ref(&c[1]);
                let x = cl(inst_cache.cache()).apply2(c[2].clone(), b.clone());
                d.bind_with(x, vec![c[0].clone(), b], |c, _| {
                    Dict::of(&c[0]).pure(c[1].clone())
                })
            }),
        }
    })
}

/// `Lean.instMonadCacheReaderT`: the cache of `m`, ignoring the reader's context.
#[lean_obj::lean_export("Lean.instMonadCacheReaderT", erased = [0, 1, 2, 3], red_arg(x4))]
pub fn inst_monad_cache_reader_t(inst: MonadCache<Obj, Obj, Obj>) -> MonadCache<Obj, Obj, Obj> {
    let (find, cache) = (inst.find_cached_q().clone(), inst.cache().clone());
    MonadCache::mk(
        kn(vec![find], 2, |c, a| cl(&c[0]).apply1(a[0].clone())),
        kn(vec![cache], 3, |c, a| {
            cl(&c[0]).apply2(a[0].clone(), a[1].clone())
        }),
    )
}

/// `ExceptT.lift x = Except.ok <$> x` with the functor's `map`.
fn except_t_lift(map: &Obj, x: Obj) -> Obj {
    let ok = k1(vec![], |_, a| {
        lean_types::init::prelude::Except::<Obj, Obj>::ok(a).into_obj()
    });
    cl(map).apply4(e(), e(), ok, x)
}

/// `Lean.instMonadCacheExceptTOfMonad`: the cache of `m` lifted (`ExceptT.lift x = Except.ok <$>
/// x`).
#[lean_obj::lean_export("Lean.instMonadCacheExceptTOfMonad", erased = [0, 1, 2, 3])]
pub fn inst_monad_cache_except_t_of_monad(
    inst: MonadCache<Obj, Obj, Obj>,
    inst_monad: Monad<Obj>,
) -> MonadCache<Obj, Obj, Obj> {
    let map = inst_monad.to_applicative().to_functor().map().clone();
    let (find, cache) = (inst.find_cached_q().clone(), inst.cache().clone());
    MonadCache::mk(
        k1(vec![find, map.clone()], |c, a| {
            except_t_lift(&c[1], cl(&c[0]).apply1(a))
        }),
        kn(vec![cache, map], 2, |c, a| {
            except_t_lift(&c[1], cl(&c[0]).apply2(a[0].clone(), a[1].clone()))
        }),
    )
}

/// `Lean.MonadHashMapCacheAdapter.findCached? a`: `(← getCache).get? a`.
#[lean_obj::lean_export("Lean.MonadHashMapCacheAdapter.findCached?", erased = [0, 1, 2])]
pub fn find_cached_q(
    beq: BEq<Obj>,
    hashable: Hashable<Obj>,
    inst_monad: Monad<Obj>,
    inst: MonadHashMapCacheAdapter<Obj, Obj, Obj>,
    a: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let caps = vec![d.inst(), beq.into_obj(), hashable.into_obj(), a];
    d.bind_with(inst.get_cache().clone(), caps, |c, cache| {
        let r = slean_init::core_data::lean_std::data::hash_map::basic::hash_map_get_q(
            BEq::<Obj>::from_obj(c[1].clone()),
            Hashable::<Obj>::from_obj(c[2].clone()),
            Cache::cast_ref(&cache),
            c[3].clone(),
        );
        Dict::of(&c[0]).pure(r.into_obj())
    })
}

/// `Lean.MonadHashMapCacheAdapter.cache a b`: `modifyCache (·.insert a b)`.
#[lean_obj::lean_export("Lean.MonadHashMapCacheAdapter.cache", erased = [0, 1, 2])]
pub fn cache(
    beq: BEq<Obj>,
    hashable: Hashable<Obj>,
    inst: MonadHashMapCacheAdapter<Obj, Obj, Obj>,
    a: Obj,
    b: Obj,
) -> Obj {
    let f = k1(vec![beq.into_obj(), hashable.into_obj(), a, b], |c, s| {
        slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
            BEq::<Obj>::from_obj(c[0].clone()),
            Hashable::<Obj>::from_obj(c[1].clone()),
            Cache::from_obj(s),
            c[2].clone(),
            c[3].clone(),
        )
        .into_obj()
    });
    cl(inst.modify_cache()).apply1(f)
}

/// `Lean.MonadHashMapCacheAdapter.instMonadCacheOfMonad`: `findCached?` and `cache` over the
/// adapter.
#[lean_obj::lean_export("Lean.MonadHashMapCacheAdapter.instMonadCacheOfMonad", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn inst_monad_cache_of_monad(
    beq: BEq<Obj>,
    hashable: Hashable<Obj>,
    inst_monad: Monad<Obj>,
    inst: MonadHashMapCacheAdapter<Obj, Obj, Obj>,
) -> MonadCache<Obj, Obj, Obj> {
    let (b, h, i) = (beq.into_obj(), hashable.into_obj(), inst.into_obj());
    MonadCache::mk(
        k1(
            vec![b.clone(), h.clone(), inst_monad.into_obj(), i.clone()],
            |c, a| {
                find_cached_q(
                    BEq::<Obj>::from_obj(c[0].clone()),
                    Hashable::<Obj>::from_obj(c[1].clone()),
                    Monad::<Obj>::from_obj(c[2].clone()),
                    MonadHashMapCacheAdapter::<Obj, Obj, Obj>::from_obj(c[3].clone()),
                    a,
                )
            },
        ),
        kn(vec![b, h, i], 2, |c, a| {
            cache(
                BEq::<Obj>::from_obj(c[0].clone()),
                Hashable::<Obj>::from_obj(c[1].clone()),
                MonadHashMapCacheAdapter::<Obj, Obj, Obj>::from_obj(c[2].clone()),
                a[0].clone(),
                a[1].clone(),
            )
        }),
    )
}

// ## `MonadCacheT` (`StateRefT'`: the methods take the cache's reference last)

/// `Lean.MonadCacheT.instMonadHashMapCacheAdapter`: `get` and `modify` on the reference.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadHashMapCacheAdapter", erased = [0, 1, 2, 3], boxed, red_arg(x7))]
pub fn monad_cache_t_inst_monad_hash_map_cache_adapter(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _hashable: &Hashable<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
) -> MonadHashMapCacheAdapter<Obj, Obj, Obj> {
    let lift = inst_lift.into_obj();
    // `get : StateRefT' ..`: a reader of the reference.
    let get = k1(vec![lift.clone()], |c, r| {
        slean_init::system::init::control::state_ref::get(
            MonadLiftT::<Obj, Obj>::from_obj(c[0].clone()),
            Ref::cast_ref(&r),
        )
    });
    // `modify f : StateRefT' ..` = `modifyGet fun s => ((), f s)`.
    let modify = kn(vec![lift], 2, |c, a| {
        let mg = k1(vec![a[0].clone()], |c, s| pair(e(), cl(&c[0]).apply1(s)));
        slean_init::system::init::control::state_ref::modify_get(
            MonadLiftT::<Obj, Obj>::from_obj(c[0].clone()),
            mg,
            Ref::cast_ref(&a[1]),
        )
    });
    MonadHashMapCacheAdapter::mk(get, modify)
}

/// `Lean.MonadCacheT.run x`: `x.run' ∅`.
#[lean_obj::lean_export("Lean.MonadCacheT.run", erased = [0, 1, 2, 3, 9], boxed)]
pub fn monad_cache_t_run(
    _stw: STWorld<Obj>,
    beq: &BEq<Obj>,
    hashable: &Hashable<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
    inst_monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    let _ = (beq, hashable);
    slean_init::system::init::control::state_ref::run_prime(
        inst_monad,
        inst_lift,
        x,
        ::lean_obj::retype(empty_cache()),
    )
}

/// `map f x r` (`MonadCacheT.instMonad._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_1", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_map(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    x: Obj,
    r: &CacheRef,
) -> Obj {
    cl(inst.to_applicative().to_functor().map()).apply4(
        e(),
        e(),
        f,
        cl(&x).apply1(r.clone().into_obj()),
    )
}

/// `mapConst a x r` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_3", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_map_const(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    a: Obj,
    x: Obj,
    r: &CacheRef,
) -> Obj {
    cl(inst.to_applicative().to_functor().map_const()).apply4(
        e(),
        e(),
        a,
        cl(&x).apply1(r.clone().into_obj()),
    )
}

/// `pure a r` (`_aux_5`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_5", erased = [0, 1, 2, 3, 8], boxed)]
pub fn mct_pure(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    a: Obj,
    _r: &CacheRef,
) -> Obj {
    cl(inst.to_applicative().to_pure().pure()).apply2(e(), a)
}

/// `fun _ => y () r`.
fn thunk_at(y: Obj, r: Obj) -> Obj {
    k1(vec![y, r], |c, _| cl(&c[0]).apply2(e(), c[1].clone()))
}

/// `seq f y r` (`_aux_7`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_7", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_seq(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    y: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    cl(inst.to_applicative().to_seq().seq()).apply4(
        e(),
        e(),
        cl(&f).apply1(r.clone()),
        thunk_at(y, r),
    )
}

/// `seqLeft x y r` (`_aux_9`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_9", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_seq_left(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    y: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    cl(inst.to_applicative().to_seq_left().seq_left()).apply4(
        e(),
        e(),
        cl(&x).apply1(r.clone()),
        thunk_at(y, r),
    )
}

/// `seqRight x y r` (`_aux_11`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_11", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_seq_right(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    y: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    cl(inst.to_applicative().to_seq_right().seq_right()).apply4(
        e(),
        e(),
        cl(&x).apply1(r.clone()),
        thunk_at(y, r),
    )
}

/// `bind x f r` (`_aux_13`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_13", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_bind(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    f: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    let k = {
        let r = r.clone();
        k1(vec![f.clone(), r.clone()], |c, a| {
            cl(&c[0]).apply2(a, c[1].clone())
        })
    };
    cl(inst.to_bind().bind()).apply4(e(), e(), cl(&x).apply1(r), k)
}

/// `monadLift x r := x` (`MonadCacheT.instMonadLift._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadLift._aux_1", erased = [0, 1, 2, 3, 7], boxed)]
pub fn mct_lift(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    x: &Obj,
    _r: &CacheRef,
) -> Obj {
    x.clone()
}

/// `throw e` (`MonadCacheT.instMonadExceptOf._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadExceptOf._aux_1", erased = [0, 1, 2, 3, 7, 9], boxed)]
pub fn mct_throw(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: MonadExceptOf<Obj>,
    ex: Obj,
    _r: &CacheRef,
) -> Obj {
    cl(inst.throw()).apply2(e(), ex)
}

/// `tryCatch (body r) (fun e => handler e r)` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadExceptOf._aux_3", erased = [0, 1, 2, 3, 7, 9], boxed)]
pub fn mct_try_catch(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: MonadExceptOf<Obj>,
    body: Obj,
    handler: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    let h = {
        let r = r.clone();
        k1(vec![handler.clone(), r.clone()], |c, ex| {
            cl(&c[0]).apply2(ex, c[1].clone())
        })
    };
    cl(inst.try_catch()).apply3(e(), cl(&body).apply1(r), h)
}

/// `liftWith f r := f (fun x => x r)` (`MonadCacheT.instMonadControl._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadControl._aux_1", erased = [0, 1, 2, 3, 7], boxed)]
pub fn mct_lift_with(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    f: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    let run_in_base = Closure::from_fn_with(vec![r], 2, |c, a| cl(&a[1]).apply1(c[0].clone()));
    cl(&f).apply1(run_in_base.into_obj())
}

/// `restoreM x r := x` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadControl._aux_3", erased = [0, 1, 2, 3, 7], boxed)]
pub fn mct_restore_m(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    x: &Obj,
    _r: &CacheRef,
) -> Obj {
    x.clone()
}

/// `tryFinally' (x r) (fun a => f a r)` (`MonadCacheT.instMonadFinally._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadFinally._aux_1", erased = [0, 1, 2, 3, 8, 9], boxed)]
pub fn mct_try_finally(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: MonadFinally<Obj>,
    x: Obj,
    f: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    let h = {
        let r = r.clone();
        k1(vec![f.clone(), r.clone()], |c, a| {
            cl(&c[0]).apply2(a, c[1].clone())
        })
    };
    cl(inst.try_finally_prime()).apply4(e(), e(), cl(&x).apply1(r), h)
}

/// `getRef` (`MonadCacheT.instMonadRef._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadRef._aux_1", erased = [0, 1, 2, 3], boxed)]
pub fn mct_get_ref(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: &MonadRef<Obj>,
    _r: &CacheRef,
) -> Obj {
    inst.get_ref().clone()
}

/// `withRef ref (x r)` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadRef._aux_3", erased = [0, 1, 2, 3, 8], boxed)]
pub fn mct_with_ref(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: MonadRef<Obj>,
    rf: Syntax,
    x: Obj,
    r: &CacheRef,
) -> Obj {
    cl(inst.with_ref()).apply3(e(), rf.into_obj(), cl(&x).apply1(r.clone().into_obj()))
}

/// `failure` (`MonadCacheT.instAlternative._aux_1`).
#[lean_obj::lean_export("Lean.MonadCacheT.instAlternative._aux_1", erased = [0, 1, 2, 3, 8], boxed)]
pub fn mct_failure(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Alternative<Obj>,
    _r: &CacheRef,
) -> Obj {
    cl(inst.failure()).apply1(e())
}

/// `orElse (x r) (fun _ => y () r)` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadCacheT.instAlternative._aux_3", erased = [0, 1, 2, 3, 8], boxed)]
pub fn mct_or_else(
    _stw: STWorld<Obj>,
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Alternative<Obj>,
    x: Obj,
    y: Obj,
    r: &CacheRef,
) -> Obj {
    let r = r.clone().into_obj();
    cl(inst.or_else()).apply3(e(), cl(&x).apply1(r.clone()), thunk_at(y, r))
}

/// A method closure over its captured instance arguments (`caps`, the closure's own fixed
/// arguments; spec 003 FR13), awaiting the method's own arguments and the reference.
fn mct_method(
    caps: Vec<Obj>,
    n: usize,
    f: impl Fn(&[Obj], Vec<Obj>) -> Obj + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn_with(caps, n, f).into_obj()
}

/// `mct_method` over the named instance arguments, rebuilt from the captures for `body`.
macro_rules! meth {
    ($n:expr, [$($v:ident : $t:ty),* $(,)?], |$a:ident| $body:expr) => {{
        let caps: Vec<Obj> = vec![$(lean_obj::Value::into_obj($v.clone())),*];
        mct_method(caps, $n, move |c: &[Obj], $a: Vec<Obj>| {
            let mut it = c.iter();
            $(let $v: $t = <$t as lean_obj::Value>::from_obj(it.next().expect("a capture").clone());)*
            let _ = &mut it;
            $body
        })
    }};
}

/// `Lean.MonadCacheT.instMonad`: `StateRefT'`'s `Monad`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn monad_cache_t_inst_monad(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
) -> Monad<Obj> {
    use lean_types::init::prelude::{
        ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, MonadApi as _, Pure,
        PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _, SeqRight, SeqRightApi as _,
    };
    macro_rules! m {
        ($n:expr, $f:ident, $($i:expr),*) => {{
            meth!($n, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>, inst: Monad<Obj>], |a| $f(stw, &beq, &h, inst, $(a[$i].clone()),*, Ref::cast_ref(&a[$n - 1])))
        }};
    }
    let functor = Functor::mk(m!(5, mct_map, 2, 3), m!(5, mct_map_const, 2, 3));
    let applicative = lean_types::init::prelude::Applicative::mk(
        functor,
        Pure::mk(m!(3, mct_pure, 1)),
        Seq::mk(m!(5, mct_seq, 2, 3)),
        SeqLeft::mk(m!(5, mct_seq_left, 2, 3)),
        SeqRight::mk(m!(5, mct_seq_right, 2, 3)),
    );
    Monad::mk(applicative, Bind::mk(m!(5, mct_bind, 2, 3)))
}

/// `Lean.MonadCacheT.instMonadLift`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadLift", erased = [0, 1, 2, 3])]
pub fn monad_cache_t_inst_monad_lift(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
) -> MonadLift<Obj> {
    Value::from_obj(
        meth!(3, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>], |a| {
            mct_lift(stw.clone(), &beq, &h, &a[1], Ref::cast_ref(&a[2]))
        }),
    )
}

/// `Lean.MonadCacheT.instMonadExceptOf`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadExceptOf", erased = [0, 1, 2, 3, 7], red_arg(x4, x5, x6, x8))]
pub fn monad_cache_t_inst_monad_except_of(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: MonadExceptOf<Obj>,
) -> MonadExceptOf<Obj> {
    let (s1, b1, h1, i1) = (stw.clone(), beq.clone(), h.clone(), inst.clone());
    MonadExceptOf::mk(
        meth!(3, [s1: STWorld<Obj>, b1: BEq<Obj>, h1: Hashable<Obj>, i1: MonadExceptOf<Obj>], |a| {
            mct_throw(
                s1.clone(),
                &b1,
                &h1,
                i1.clone(),
                a[1].clone(),
                Ref::cast_ref(&a[2]),
            )
        }),
        meth!(4, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>, inst: MonadExceptOf<Obj>], |a| {
            mct_try_catch(
                stw.clone(),
                &beq,
                &h,
                inst.clone(),
                a[1].clone(),
                a[2].clone(),
                Ref::cast_ref(&a[3]),
            )
        }),
    )
}

/// `Lean.MonadCacheT.instMonadControl`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadControl", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn monad_cache_t_inst_monad_control(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
) -> MonadControl<Obj> {
    let (s1, b1, h1) = (stw.clone(), beq.clone(), h.clone());
    MonadControl::mk(
        meth!(3, [s1: STWorld<Obj>, b1: BEq<Obj>, h1: Hashable<Obj>], |a| {
            mct_lift_with(s1.clone(), &b1, &h1, a[1].clone(), Ref::cast_ref(&a[2]))
        }),
        meth!(3, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>], |a| {
            mct_restore_m(stw.clone(), &beq, &h, &a[1], Ref::cast_ref(&a[2]))
        }),
    )
}

/// `Lean.MonadCacheT.instMonadFinally`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadFinally", erased = [0, 1, 2, 3])]
pub fn monad_cache_t_inst_monad_finally(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: MonadFinally<Obj>,
) -> MonadFinally<Obj> {
    MonadFinally::mk(
        meth!(5, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>, inst: MonadFinally<Obj>], |a| {
            mct_try_finally(
                stw.clone(),
                &beq,
                &h,
                inst.clone(),
                a[2].clone(),
                a[3].clone(),
                Ref::cast_ref(&a[4]),
            )
        }),
    )
}

/// `Lean.MonadCacheT.instMonadRef`.
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadRef", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn monad_cache_t_inst_monad_ref(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: MonadRef<Obj>,
) -> MonadRef<Obj> {
    let (s1, b1, h1, i1) = (stw.clone(), beq.clone(), h.clone(), inst.clone());
    MonadRef::mk(
        meth!(1, [s1: STWorld<Obj>, b1: BEq<Obj>, h1: Hashable<Obj>, i1: MonadRef<Obj>], |a| {
            mct_get_ref(s1.clone(), &b1, &h1, &i1, Ref::cast_ref(&a[0]))
        }),
        meth!(4, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>, inst: MonadRef<Obj>], |a| {
            mct_with_ref(
                stw.clone(),
                &beq,
                &h,
                inst.clone(),
                Syntax::from_obj(a[1].clone()),
                a[2].clone(),
                Ref::cast_ref(&a[3]),
            )
        }),
    )
}

/// `Lean.MonadCacheT.instAlternative`: `StateRefT'`'s `Alternative`, over `instMonad`'s
/// applicative.
#[lean_obj::lean_export("Lean.MonadCacheT.instAlternative", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7, x8))]
pub fn monad_cache_t_inst_alternative(
    stw: STWorld<Obj>,
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst_monad: Monad<Obj>,
    inst: Alternative<Obj>,
) -> Alternative<Obj> {
    use lean_types::init::prelude::MonadApi as _;
    let applicative = monad_cache_t_inst_monad(stw.clone(), beq.clone(), h.clone(), inst_monad)
        .to_applicative()
        .clone();
    let (s1, b1, h1, i1) = (stw.clone(), beq.clone(), h.clone(), inst.clone());
    Alternative::mk(
        applicative,
        meth!(2, [s1: STWorld<Obj>, b1: BEq<Obj>, h1: Hashable<Obj>, i1: Alternative<Obj>], |a| {
            mct_failure(s1.clone(), &b1, &h1, i1.clone(), Ref::cast_ref(&a[1]))
        }),
        meth!(4, [stw: STWorld<Obj>, beq: BEq<Obj>, h: Hashable<Obj>, inst: Alternative<Obj>], |a| {
            mct_or_else(
                stw.clone(),
                &beq,
                &h,
                inst.clone(),
                a[1].clone(),
                a[2].clone(),
                Ref::cast_ref(&a[3]),
            )
        }),
    )
}

// ## `MonadStateCacheT` (`StateT`: the methods take the cache last and return `(a, cache)`)

/// `Lean.MonadStateCacheT.instMonadHashMapCacheAdapter`: `get` and `modify` of `StateT`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadHashMapCacheAdapter", erased = [0, 1, 2], boxed, red_arg(x5))]
pub fn monad_state_cache_t_inst_monad_hash_map_cache_adapter(
    _beq: &BEq<Obj>,
    _hashable: &Hashable<Obj>,
    inst_monad: Monad<Obj>,
) -> MonadHashMapCacheAdapter<Obj, Obj, Obj> {
    let m = inst_monad.into_obj();
    let get = k1(vec![m.clone()], |c, s| {
        slean_init::system::init::control::state::get(Monad::<Obj>::from_obj(c[0].clone()), s)
    });
    let modify = kn(vec![m], 2, |c, a| {
        let mg = k1(vec![a[0].clone()], |c, s| pair(e(), cl(&c[0]).apply1(s)));
        slean_init::system::init::control::state::modify_get(
            Monad::<Obj>::from_obj(c[0].clone()),
            mg,
            a[1].clone(),
        )
    });
    MonadHashMapCacheAdapter::mk(get, modify)
}

/// `Lean.MonadStateCacheT.run x`: `x.run' ∅`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.run", erased = [0, 1, 2, 6], boxed)]
pub fn monad_state_cache_t_run(
    beq: &BEq<Obj>,
    hashable: &Hashable<Obj>,
    inst_monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _};
    let _ = (beq, hashable);
    slean_init::system::init::control::state::run_prime(
        inst_monad.to_applicative().to_functor().clone(),
        x,
        ::lean_obj::retype(empty_cache()),
    )
}

/// `x s >>= k caps`.
fn run_bind(
    d: &Dict,
    x: &Obj,
    s: Obj,
    caps: Vec<Obj>,
    k: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    d.bind_with(cl(x).apply1(s), caps, k)
}

/// `map f x s := do let (a, s) ← x s; pure (f a, s)` (`MonadStateCacheT.instMonad._aux_1`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_1", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_map(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    x: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &x, s.into_obj(), vec![d.inst(), f], |c, p| {
        Dict::of(&c[0]).pure(pair(cl(&c[1]).apply1(fst(&p)), snd(&p)))
    })
}

/// `mapConst b x s` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_3", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_map_const(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    b: Obj,
    x: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &x, s.into_obj(), vec![d.inst(), b], |c, p| {
        Dict::of(&c[0]).pure(pair(c[1].clone(), snd(&p)))
    })
}

/// `pure a s := pure (a, s)` (`_aux_5`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_5", erased = [0, 1, 2, 6], boxed)]
pub fn msct_pure(_beq: &BEq<Obj>, _h: &Hashable<Obj>, inst: Monad<Obj>, a: Obj, s: Cache) -> Obj {
    Dict::new(&inst).pure(pair(a, s.into_obj()))
}

/// `seq f y s` (`_aux_7`): `f`, then `y ()`, then the function applied.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_7", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_seq(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    y: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &f, s.into_obj(), vec![d.inst(), y], |c, p| {
        let x = cl(&c[1]).apply2(e(), snd(&p));
        Dict::of(&c[0]).bind_with(x, vec![c[0].clone(), fst(&p)], |c, q| {
            Dict::of(&c[0]).pure(pair(cl(&c[1]).apply1(fst(&q)), snd(&q)))
        })
    })
}

/// `seqLeft x y s` (`_aux_9`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_9", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_seq_left(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    y: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &x, s.into_obj(), vec![d.inst(), y], |c, p| {
        let x = cl(&c[1]).apply2(e(), snd(&p));
        Dict::of(&c[0]).bind_with(x, vec![c[0].clone(), fst(&p)], |c, q| {
            Dict::of(&c[0]).pure(pair(c[1].clone(), snd(&q)))
        })
    })
}

/// `seqRight x y s` (`_aux_11`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_11", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_seq_right(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    y: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &x, s.into_obj(), vec![y], |c, p| {
        cl(&c[0]).apply2(e(), snd(&p))
    })
}

/// `bind x f s := do let (a, s) ← x s; f a s` (`_aux_13`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_13", erased = [0, 1, 2, 6, 7], boxed)]
pub fn msct_bind(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    f: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    run_bind(&d, &x, s.into_obj(), vec![f], |c, p| {
        cl(&c[0]).apply2(fst(&p), snd(&p))
    })
}

/// `StateT.lift x s := do let a ← x; pure (a, s)`.
fn st_lift(d: &Dict, x: Obj, s: Obj) -> Obj {
    d.bind_with(x, vec![d.inst(), s], |c, a| {
        Dict::of(&c[0]).pure(pair(a, c[1].clone()))
    })
}

/// `monadLift x s` (`MonadStateCacheT.instMonadLift._aux_1`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadLift._aux_1", erased = [0, 1, 2, 6], boxed)]
pub fn msct_lift(_beq: &BEq<Obj>, _h: &Hashable<Obj>, inst: Monad<Obj>, x: Obj, s: Cache) -> Obj {
    st_lift(&Dict::new(&inst), x, s.into_obj())
}

/// `throw e s := StateT.lift (throw e) s` (`MonadStateCacheT.instMonadExceptOf._aux_1`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadExceptOf._aux_1", erased = [0, 1, 2, 6, 8], boxed)]
pub fn msct_throw(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    inst_ex: MonadExceptOf<Obj>,
    ex: Obj,
    s: Cache,
) -> Obj {
    st_lift(
        &Dict::new(&inst),
        cl(inst_ex.throw()).apply2(e(), ex),
        s.into_obj(),
    )
}

/// `tryCatch (body s) (fun e => handler e s)` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadExceptOf._aux_3", erased = [0, 1, 2, 5, 7], boxed)]
pub fn msct_try_catch(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst_ex: MonadExceptOf<Obj>,
    body: Obj,
    handler: Obj,
    s: Cache,
) -> Obj {
    let s = s.into_obj();
    let h = k1(vec![handler, s.clone()], |c, ex| {
        cl(&c[0]).apply2(ex, c[1].clone())
    });
    cl(inst_ex.try_catch()).apply3(e(), cl(&body).apply1(s), h)
}

/// `liftWith f s := do let s ← get; liftM (f fun x => x.run s)`
/// (`MonadStateCacheT.instMonadControl._aux_1`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadControl._aux_1", erased = [0, 1, 2, 6], boxed)]
pub fn msct_lift_with(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    f: Obj,
    s: Cache,
) -> Obj {
    let s = s.into_obj();
    let run_in_base = kn(vec![s.clone()], 2, |c, a| cl(&a[1]).apply1(c[0].clone()));
    st_lift(&Dict::new(&inst), cl(&f).apply1(run_in_base), s)
}

/// `restoreM x _ := do let (a, s) ← liftM x; set s; pure a` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadControl._aux_3", erased = [0, 1, 2, 6], boxed)]
pub fn msct_restore_m(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    x: Obj,
    _s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    d.bind_with(x, vec![d.inst()], |c, p| {
        Dict::of(&c[0]).pure(pair(fst(&p), snd(&p)))
    })
}

/// `tryFinally' x h s` (`MonadStateCacheT.instMonadFinally._aux_1`): the finalizer gets the
/// result and the state reached, or `none` and the initial state.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadFinally._aux_1", erased = [0, 1, 2, 7, 8], boxed)]
pub fn msct_try_finally(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    inst_fin: MonadFinally<Obj>,
    x: Obj,
    h: Obj,
    s: Cache,
) -> Obj {
    let d = Dict::new(&inst);
    let s = s.into_obj();
    let handler = k1(
        vec![h, s.clone()],
        |c, o| match lean_types::Option::<Obj>::cast_ref(&o).get() {
            Some(p) => cl(&c[0]).apply2(lean_types::Option::some(fst(p)).into_obj(), snd(p)),
            None => cl(&c[0]).apply2(lean_types::Option::<Obj>::none().into_obj(), c[1].clone()),
        },
    );
    let r = cl(inst_fin.try_finally_prime()).apply4(e(), e(), cl(&x).apply1(s), handler);
    // `((a, _), (b, s'')) ↦ ((a, b), s'')`.
    d.bind_with(r, vec![d.inst()], |c, p| {
        let (l, rr) = (fst(&p), snd(&p));
        Dict::of(&c[0]).pure(pair(pair(fst(&l), fst(&rr)), snd(&rr)))
    })
}

/// `getRef s := StateT.lift getRef s` (`MonadStateCacheT.instMonadRef._aux_1`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadRef._aux_1", erased = [0, 1, 2], boxed)]
pub fn msct_get_ref(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst: Monad<Obj>,
    inst_ref: MonadRef<Obj>,
    s: Cache,
) -> Obj {
    st_lift(&Dict::new(&inst), inst_ref.get_ref().clone(), s.into_obj())
}

/// `withRef ref (x s)` (`_aux_3`).
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadRef._aux_3", erased = [0, 1, 2, 6], boxed)]
pub fn msct_with_ref(
    _beq: &BEq<Obj>,
    _h: &Hashable<Obj>,
    inst_ref: MonadRef<Obj>,
    rf: Syntax,
    x: Obj,
    s: Cache,
) -> Obj {
    cl(inst_ref.with_ref()).apply3(e(), rf.into_obj(), cl(&x).apply1(s.into_obj()))
}

/// `Lean.MonadStateCacheT.instMonad`: `StateT`'s `Monad`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn monad_state_cache_t_inst_monad(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
) -> Monad<Obj> {
    use lean_types::init::prelude::{
        ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, MonadApi as _, Pure,
        PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _, SeqRight, SeqRightApi as _,
    };
    macro_rules! m {
        ($n:expr, $f:ident, $($i:expr),*) => {{
            meth!($n, [beq: BEq<Obj>, h: Hashable<Obj>, inst: Monad<Obj>], |a| $f(&beq, &h, inst, $(a[$i].clone()),*, Cache::from_obj(a[$n - 1].clone())))
        }};
    }
    let functor = Functor::mk(m!(5, msct_map, 2, 3), m!(5, msct_map_const, 2, 3));
    let applicative = lean_types::init::prelude::Applicative::mk(
        functor,
        Pure::mk(m!(3, msct_pure, 1)),
        Seq::mk(m!(5, msct_seq, 2, 3)),
        SeqLeft::mk(m!(5, msct_seq_left, 2, 3)),
        SeqRight::mk(m!(5, msct_seq_right, 2, 3)),
    );
    Monad::mk(applicative, Bind::mk(m!(5, msct_bind, 2, 3)))
}

/// `Lean.MonadStateCacheT.instMonadLift`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadLift", erased = [0, 1, 2])]
pub fn monad_state_cache_t_inst_monad_lift(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
) -> MonadLift<Obj> {
    Value::from_obj(
        meth!(3, [beq: BEq<Obj>, h: Hashable<Obj>, inst: Monad<Obj>], |a| {
            msct_lift(
                &beq,
                &h,
                inst.clone(),
                a[1].clone(),
                Cache::from_obj(a[2].clone()),
            )
        }),
    )
}

/// `Lean.MonadStateCacheT.instMonadExceptOf`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadExceptOf", erased = [0, 1, 2, 6], red_arg(x3, x4, x5, x7))]
pub fn monad_state_cache_t_inst_monad_except_of(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
    inst_ex: MonadExceptOf<Obj>,
) -> MonadExceptOf<Obj> {
    let (b1, h1, i1, e1) = (beq.clone(), h.clone(), inst, inst_ex.clone());
    MonadExceptOf::mk(
        meth!(3, [b1: BEq<Obj>, h1: Hashable<Obj>, i1: Monad<Obj>, e1: MonadExceptOf<Obj>], |a| {
            msct_throw(
                &b1,
                &h1,
                i1.clone(),
                e1.clone(),
                a[1].clone(),
                Cache::from_obj(a[2].clone()),
            )
        }),
        meth!(4, [beq: BEq<Obj>, h: Hashable<Obj>, inst_ex: MonadExceptOf<Obj>], |a| {
            msct_try_catch(
                &beq,
                &h,
                inst_ex.clone(),
                a[1].clone(),
                a[2].clone(),
                Cache::from_obj(a[3].clone()),
            )
        }),
    )
}

/// `Lean.MonadStateCacheT.instMonadControl`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadControl", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn monad_state_cache_t_inst_monad_control(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
) -> MonadControl<Obj> {
    let (b1, h1, i1) = (beq.clone(), h.clone(), inst.clone());
    MonadControl::mk(
        meth!(3, [b1: BEq<Obj>, h1: Hashable<Obj>, i1: Monad<Obj>], |a| {
            msct_lift_with(
                &b1,
                &h1,
                i1.clone(),
                a[1].clone(),
                Cache::from_obj(a[2].clone()),
            )
        }),
        meth!(3, [beq: BEq<Obj>, h: Hashable<Obj>, inst: Monad<Obj>], |a| {
            msct_restore_m(
                &beq,
                &h,
                inst.clone(),
                a[1].clone(),
                Cache::from_obj(a[2].clone()),
            )
        }),
    )
}

/// `Lean.MonadStateCacheT.instMonadFinally`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadFinally", erased = [0, 1, 2])]
pub fn monad_state_cache_t_inst_monad_finally(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
    inst_fin: MonadFinally<Obj>,
) -> MonadFinally<Obj> {
    MonadFinally::mk(
        meth!(5, [beq: BEq<Obj>, h: Hashable<Obj>, inst: Monad<Obj>, inst_fin: MonadFinally<Obj>], |a| {
            msct_try_finally(
                &beq,
                &h,
                inst.clone(),
                inst_fin.clone(),
                a[2].clone(),
                a[3].clone(),
                Cache::from_obj(a[4].clone()),
            )
        }),
    )
}

/// `Lean.MonadStateCacheT.instMonadRef`.
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadRef", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn monad_state_cache_t_inst_monad_ref(
    beq: BEq<Obj>,
    h: Hashable<Obj>,
    inst: Monad<Obj>,
    inst_ref: MonadRef<Obj>,
) -> MonadRef<Obj> {
    let (b1, h1, i1, r1) = (beq.clone(), h.clone(), inst, inst_ref.clone());
    MonadRef::mk(
        meth!(1, [b1: BEq<Obj>, h1: Hashable<Obj>, i1: Monad<Obj>, r1: MonadRef<Obj>], |a| {
            msct_get_ref(
                &b1,
                &h1,
                i1.clone(),
                r1.clone(),
                Cache::from_obj(a[0].clone()),
            )
        }),
        meth!(4, [beq: BEq<Obj>, h: Hashable<Obj>, inst_ref: MonadRef<Obj>], |a| {
            msct_with_ref(
                &beq,
                &h,
                inst_ref.clone(),
                Syntax::from_obj(a[1].clone()),
                a[2].clone(),
                Cache::from_obj(a[3].clone()),
            )
        }),
    )
}

/// `∅ : Std.HashMap α β` (`emptyWithCapacity 8`): a closed term, built once.
fn empty_cache() -> Cache {
    static EMPTY: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| slean_rt::containers::hash_map::raw::empty(8));
    Cache::from_obj(EMPTY.get().clone())
}

// ## The compiler's `_redArg` forms without an automatic `red_arg` entry: the unused instance
// arguments dropped, raw objects.

fn stw0() -> STWorld<Obj> {
    Value::from_obj(e())
}
fn beq0() -> BEq<Obj> {
    Value::from_obj(e())
}
fn h0() -> Hashable<Obj> {
    Value::from_obj(e())
}
fn rf(r: &Obj) -> &CacheRef {
    Ref::cast_ref(r)
}

#[lean_obj::lean_export("Lean.checkCache._redArg")]
pub fn check_cache_red_arg(inst: Obj, m: Obj, a: Obj, f: Obj) -> Obj {
    check_cache(Value::from_obj(inst), Value::from_obj(m), a, f)
}
#[lean_obj::lean_export("Lean.instMonadCacheExceptTOfMonad._redArg")]
pub fn inst_monad_cache_except_t_of_monad_red_arg(inst: Obj, m: Obj) -> Obj {
    inst_monad_cache_except_t_of_monad(Value::from_obj(inst), Value::from_obj(m)).into_obj()
}
#[lean_obj::lean_export("Lean.MonadHashMapCacheAdapter.findCached?._redArg")]
pub fn find_cached_q_red_arg(beq: Obj, h: Obj, m: Obj, inst: Obj, a: Obj) -> Obj {
    find_cached_q(
        Value::from_obj(beq),
        Value::from_obj(h),
        Value::from_obj(m),
        Value::from_obj(inst),
        a,
    )
}
#[lean_obj::lean_export("Lean.MonadHashMapCacheAdapter.cache._redArg")]
pub fn cache_red_arg(beq: Obj, h: Obj, inst: Obj, a: Obj, b: Obj) -> Obj {
    cache(
        Value::from_obj(beq),
        Value::from_obj(h),
        Value::from_obj(inst),
        a,
        b,
    )
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_1._redArg", boxed)]
pub fn mct_map_red_arg(m: Obj, f: Obj, x: Obj, r: &Obj) -> Obj {
    mct_map(stw0(), &beq0(), &h0(), Value::from_obj(m), f, x, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_3._redArg", boxed)]
pub fn mct_map_const_red_arg(m: Obj, a: Obj, x: Obj, r: &Obj) -> Obj {
    mct_map_const(stw0(), &beq0(), &h0(), Value::from_obj(m), a, x, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_5._redArg")]
pub fn mct_pure_red_arg(m: Obj, a: Obj) -> Obj {
    cl(Monad::<Obj>::cast_ref(&m).to_applicative().to_pure().pure()).apply2(e(), a)
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_7._redArg", boxed)]
pub fn mct_seq_red_arg(m: Obj, f: Obj, y: Obj, r: &Obj) -> Obj {
    mct_seq(stw0(), &beq0(), &h0(), Value::from_obj(m), f, y, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_9._redArg", boxed)]
pub fn mct_seq_left_red_arg(m: Obj, x: Obj, y: Obj, r: &Obj) -> Obj {
    mct_seq_left(stw0(), &beq0(), &h0(), Value::from_obj(m), x, y, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_11._redArg", boxed)]
pub fn mct_seq_right_red_arg(m: Obj, x: Obj, y: Obj, r: &Obj) -> Obj {
    mct_seq_right(stw0(), &beq0(), &h0(), Value::from_obj(m), x, y, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonad._aux_13._redArg", boxed)]
pub fn mct_bind_red_arg(m: Obj, x: Obj, f: Obj, r: &Obj) -> Obj {
    mct_bind(stw0(), &beq0(), &h0(), Value::from_obj(m), x, f, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadLift._aux_1._redArg", boxed)]
pub fn mct_lift_red_arg(x: &Obj) -> Obj {
    x.clone()
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadExceptOf._aux_1._redArg")]
pub fn mct_throw_red_arg(inst: Obj, ex: Obj) -> Obj {
    cl(MonadExceptOf::<Obj>::cast_ref(&inst).throw()).apply2(e(), ex)
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadExceptOf._aux_3._redArg", boxed)]
pub fn mct_try_catch_red_arg(inst: Obj, body: Obj, handler: Obj, r: &Obj) -> Obj {
    mct_try_catch(
        stw0(),
        &beq0(),
        &h0(),
        Value::from_obj(inst),
        body,
        handler,
        rf(r),
    )
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadControl._aux_1._redArg", boxed)]
pub fn mct_lift_with_red_arg(f: Obj, r: &Obj) -> Obj {
    mct_lift_with(stw0(), &beq0(), &h0(), f, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadControl._aux_3._redArg", boxed)]
pub fn mct_restore_m_red_arg(x: &Obj) -> Obj {
    x.clone()
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadFinally._aux_1._redArg", boxed)]
pub fn mct_try_finally_red_arg(inst: Obj, x: Obj, f: Obj, r: &Obj) -> Obj {
    mct_try_finally(stw0(), &beq0(), &h0(), Value::from_obj(inst), x, f, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadRef._aux_1._redArg", boxed)]
pub fn mct_get_ref_red_arg(inst: &Obj) -> Obj {
    MonadRef::<Obj>::cast_ref(inst).get_ref().clone()
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadRef._aux_3._redArg", boxed)]
pub fn mct_with_ref_red_arg(inst: Obj, r0: Obj, x: Obj, r: &Obj) -> Obj {
    mct_with_ref(
        stw0(),
        &beq0(),
        &h0(),
        Value::from_obj(inst),
        Syntax::from_obj(r0),
        x,
        rf(r),
    )
}
#[lean_obj::lean_export("Lean.MonadCacheT.instAlternative._aux_1._redArg")]
pub fn mct_failure_red_arg(inst: Obj) -> Obj {
    cl(Alternative::<Obj>::cast_ref(&inst).failure()).apply1(e())
}
#[lean_obj::lean_export("Lean.MonadCacheT.instAlternative._aux_3._redArg", boxed)]
pub fn mct_or_else_red_arg(inst: Obj, x: Obj, y: Obj, r: &Obj) -> Obj {
    mct_or_else(stw0(), &beq0(), &h0(), Value::from_obj(inst), x, y, rf(r))
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadFinally._redArg")]
pub fn monad_cache_t_inst_monad_finally_red_arg(stw: Obj, beq: Obj, h: Obj, inst: Obj) -> Obj {
    monad_cache_t_inst_monad_finally(
        Value::from_obj(stw),
        Value::from_obj(beq),
        Value::from_obj(h),
        Value::from_obj(inst),
    )
    .into_obj()
}
#[lean_obj::lean_export("Lean.MonadCacheT.instMonadLift._redArg")]
pub fn monad_cache_t_inst_monad_lift_red_arg(stw: Obj, beq: Obj, h: Obj) -> Obj {
    monad_cache_t_inst_monad_lift(
        Value::from_obj(stw),
        Value::from_obj(beq),
        Value::from_obj(h),
    )
    .into_obj()
}
#[lean_obj::lean_export("Lean.MonadCacheT.run._redArg")]
pub fn monad_cache_t_run_red_arg(lift: Obj, m: Obj, x: Obj) -> Obj {
    slean_init::system::init::control::state_ref::run_prime(
        Value::from_obj(m),
        Value::from_obj(lift),
        x,
        ::lean_obj::retype(empty_cache()),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_1._redArg")]
pub fn msct_map_red_arg(m: Obj, f: Obj, x: Obj, s: Obj) -> Obj {
    msct_map(&beq0(), &h0(), Value::from_obj(m), f, x, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_3._redArg")]
pub fn msct_map_const_red_arg(m: Obj, b: Obj, x: Obj, s: Obj) -> Obj {
    msct_map_const(&beq0(), &h0(), Value::from_obj(m), b, x, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_5._redArg")]
pub fn msct_pure_red_arg(m: Obj, a: Obj, s: Obj) -> Obj {
    msct_pure(&beq0(), &h0(), Value::from_obj(m), a, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_7._redArg")]
pub fn msct_seq_red_arg(m: Obj, f: Obj, y: Obj, s: Obj) -> Obj {
    msct_seq(&beq0(), &h0(), Value::from_obj(m), f, y, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_9._redArg")]
pub fn msct_seq_left_red_arg(m: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    msct_seq_left(&beq0(), &h0(), Value::from_obj(m), x, y, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_11._redArg")]
pub fn msct_seq_right_red_arg(m: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    msct_seq_right(&beq0(), &h0(), Value::from_obj(m), x, y, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonad._aux_13._redArg")]
pub fn msct_bind_red_arg(m: Obj, x: Obj, f: Obj, s: Obj) -> Obj {
    msct_bind(&beq0(), &h0(), Value::from_obj(m), x, f, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadLift._aux_1._redArg")]
pub fn msct_lift_red_arg(m: Obj, x: Obj, s: Obj) -> Obj {
    msct_lift(&beq0(), &h0(), Value::from_obj(m), x, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadExceptOf._aux_1._redArg")]
pub fn msct_throw_red_arg(m: Obj, inst: Obj, ex: Obj, s: Obj) -> Obj {
    msct_throw(
        &beq0(),
        &h0(),
        Value::from_obj(m),
        Value::from_obj(inst),
        ex,
        Cache::from_obj(s),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadExceptOf._aux_3._redArg")]
pub fn msct_try_catch_red_arg(inst: Obj, body: Obj, handler: Obj, s: Obj) -> Obj {
    msct_try_catch(
        &beq0(),
        &h0(),
        Value::from_obj(inst),
        body,
        handler,
        Cache::from_obj(s),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadControl._aux_1._redArg")]
pub fn msct_lift_with_red_arg(m: Obj, f: Obj, s: Obj) -> Obj {
    msct_lift_with(&beq0(), &h0(), Value::from_obj(m), f, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadControl._aux_3._redArg")]
pub fn msct_restore_m_red_arg(m: Obj, x: Obj, s: Obj) -> Obj {
    msct_restore_m(&beq0(), &h0(), Value::from_obj(m), x, Cache::from_obj(s))
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadFinally._aux_1._redArg")]
pub fn msct_try_finally_red_arg(m: Obj, inst: Obj, x: Obj, h: Obj, s: Obj) -> Obj {
    msct_try_finally(
        &beq0(),
        &h0(),
        Value::from_obj(m),
        Value::from_obj(inst),
        x,
        h,
        Cache::from_obj(s),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadRef._aux_1._redArg")]
pub fn msct_get_ref_red_arg(m: Obj, inst: Obj, s: Obj) -> Obj {
    msct_get_ref(
        &beq0(),
        &h0(),
        Value::from_obj(m),
        Value::from_obj(inst),
        Cache::from_obj(s),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadRef._aux_3._redArg")]
pub fn msct_with_ref_red_arg(inst: Obj, r0: Obj, x: Obj, s: Obj) -> Obj {
    msct_with_ref(
        &beq0(),
        &h0(),
        Value::from_obj(inst),
        Syntax::from_obj(r0),
        x,
        Cache::from_obj(s),
    )
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadFinally._redArg")]
pub fn monad_state_cache_t_inst_monad_finally_red_arg(beq: Obj, h: Obj, m: Obj, inst: Obj) -> Obj {
    monad_state_cache_t_inst_monad_finally(
        Value::from_obj(beq),
        Value::from_obj(h),
        Value::from_obj(m),
        Value::from_obj(inst),
    )
    .into_obj()
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.instMonadLift._redArg")]
pub fn monad_state_cache_t_inst_monad_lift_red_arg(beq: Obj, h: Obj, m: Obj) -> Obj {
    monad_state_cache_t_inst_monad_lift(
        Value::from_obj(beq),
        Value::from_obj(h),
        Value::from_obj(m),
    )
    .into_obj()
}
#[lean_obj::lean_export("Lean.MonadStateCacheT.run._redArg")]
pub fn monad_state_cache_t_run_red_arg(m: Obj, x: Obj) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _};
    slean_init::system::init::control::state::run_prime(
        Monad::<Obj>::cast_ref(&m)
            .to_applicative()
            .to_functor()
            .clone(),
        x,
        ::lean_obj::retype(empty_cache()),
    )
}
