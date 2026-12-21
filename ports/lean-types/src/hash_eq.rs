//! `Hash`/`Eq` of the key types' handles from Lean's own `Hashable`/`BEq` instances (spec 016
//! FR8), through lean-obj's `HashEq`: a Lean hash map shared with compiled code must place keys
//! where Lean does.

use crate::ProdApi;
use crate::init::prelude::{Name, NameApi, kinds as prelude_kinds};
use crate::lean::expr::{ExprApi, kinds as expr_kinds};
use crate::lean::level::{LevelApi, kinds as level_kinds};
use lean_obj::{HashEq, LString, Lean, Nat, Obj, Value};

impl HashEq for prelude_kinds::Name {
    fn lean_hash(o: &Obj) -> u64 {
        // `instance : Hashable Name := ⟨Name.hash⟩`: the cached hash (anonymous hashes to 1723).
        match o.unbox() {
            Some(_) => 1723,
            None => Name::cast_ref(o).hash(),
        }
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        // The same object first, then the runtime's `lean_name_eq` (the extern of `Name.beq`):
        // its raw walk costs fewer instructions than a walk over lean-obj's checked views.
        a.ptr_eq(b) || lean_glue::instances::lean_name_eq(a, b)
    }
}

/// `Lean.FVarId`, `Lean.MVarId` and `Lean.LevelMVarId`: one-field structures over a `Name`, which
/// Lean represents as the name itself, with derived `BEq` (`lean_name_eq` on the names) and
/// `Hashable` (`mixHash 0 (hash name)`), as their compiled instances compute them; native here
/// instead of calling those instances through lean-glue (1.35% of compiling Lean.Elab.App went to
/// the calls).
macro_rules! name_id_hash_eq {
    ($($k:ty),*) => {$(
        impl HashEq for $k {
            // The name's cached hash read in place (the anonymous name, `box(0)`, hashes to 1723).
            #[inline]
            fn lean_hash(o: &Obj) -> u64 {
                o.ctor().map_or(1723, |c| c.u64(0))
            }
            // The same object first, then the runtime's `lean_name_eq`, as `Name`'s own `HashEq`.
            #[inline]
            fn lean_beq(a: &Obj, b: &Obj) -> bool {
                a.ptr_eq(b) || lean_glue::instances::lean_name_eq(a, b)
            }
        }
    )*};
}

name_id_hash_eq!(
    expr_kinds::FVarId,
    expr_kinds::MVarId,
    level_kinds::LevelMVarId
);

impl HashEq for level_kinds::Level {
    fn lean_hash(o: &Obj) -> u64 {
        // `Level.hash u = u.data.hash`, the low 32 bits of the cached data.
        Lean::<level_kinds::Level>::cast_ref(o).data() as u32 as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        lean_glue::instances::lean_level_eq(a, b)
    }
}

impl HashEq for expr_kinds::Expr {
    fn lean_hash(o: &Obj) -> u64 {
        // `Expr.hash e = e.data.hash`.
        Lean::<expr_kinds::Expr>::cast_ref(o).data() as u32 as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        // the same object first (the extern's own first test, without the call)
        a.ptr_eq(b) || lean_glue::instances::lean_expr_eqv(a, b)
    }
}

/// `Lean.ExprStructEq` (Lean/Expr.lean), represented by its expression: `ExprStructEq.hash` is
/// `e.hash`, `ExprStructEq.beq` is `Expr.equal` (the same object first, as the extern does).
impl HashEq for expr_kinds::ExprStructEq {
    fn lean_hash(o: &Obj) -> u64 {
        Lean::<expr_kinds::Expr>::cast_ref(o).data() as u32 as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b) || lean_glue::instances::lean_expr_equal(a, b)
    }
}

/// `Lean.Meta.Sym.ExprPtr` (Lean/Meta/Sym/ExprPtr.lean), represented by its expression:
/// `hash a = (ptrAddrUnsafe a.expr >>> 3).toUInt64` and `a == b` is pointer equality, ported
/// (an address computation; containers' unit tests use it without Lean's compiled code).
impl HashEq for crate::lean::meta::sym::expr_ptr::kinds::ExprPtr {
    fn lean_hash(o: &Obj) -> u64 {
        (o.addr() >> 3) as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

/// `Lean.Meta.Sym.ObjectPtr` (Lean/Meta/Sym/ObjectPtr.lean, new in v4.37), represented by its
/// value: `hash k = (ptrAddrUnsafe k.value >>> 3).toUInt64` and `k₁ == k₂` is `ptrEq` of the
/// values, ported as [`ExprPtr`](crate::lean::meta::sym::expr_ptr::ExprPtr)'s.
impl HashEq for crate::lean::meta::sym::object_ptr::kinds::ObjectPtr {
    fn lean_hash(o: &Obj) -> u64 {
        (o.addr() >> 3) as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

#[allow(dead_code)]
fn _uses(_: &LString, _: &Nat) {}

/// `lean_uint64_mix_hash` (Lean's `mixHash`): slean-hash's.
pub use slean_base::hash::mix_hash;

/// `instance : Hashable Int` (Init/Data/Hashable.lean): `ofNat n ↦ UInt64.ofNat (2 * n)`,
/// `negSucc n ↦ UInt64.ofNat (2 * n + 1)`.
pub fn int_hash(i: &lean_obj::Int) -> u64 {
    let n = i.nat_abs();
    let low = match n.to_u64() {
        Some(n) => n,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    };
    if *i < lean_obj::Int::from_i64(0) {
        (low.wrapping_sub(1) << 1) | 1
    } else {
        low << 1
    }
}

/// `Expr × Int` (grind cutsat's `divMod : PHashSet (Expr × Int)`): `instHashableProd`
/// (`mixHash (hash a) (hash b)`) over `Expr.hash` and `Hashable Int`, and the derived `BEq`.
impl HashEq for crate::containers::kinds::Prod<crate::lean::expr::Expr, lean_obj::Int> {
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<crate::lean::expr::Expr, lean_obj::Int>::cast_ref(o);
        mix_hash(
            <expr_kinds::Expr as HashEq>::lean_hash(p.fst().obj()),
            int_hash(p.snd()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<crate::lean::expr::Expr, lean_obj::Int>::cast_ref(a);
        let b = crate::Prod::<crate::lean::expr::Expr, lean_obj::Int>::cast_ref(b);
        <expr_kinds::Expr as HashEq>::lean_beq(a.fst().obj(), b.fst().obj()) && a.snd() == b.snd()
    }
}

/// `ExprPtr × ExprPtr` (`Sym.State.defEqI : PHashMap (ExprPtr × ExprPtr) Bool`):
/// `instHashableProd` (`mixHash (hash a) (hash b)`) over `ExprPtr`'s address hash, and the
/// derived `BEq` (pointer equality of both components).
impl HashEq
    for crate::containers::kinds::Prod<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::lean::meta::sym::expr_ptr::ExprPtr,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        type P = crate::Prod<
            crate::lean::meta::sym::expr_ptr::ExprPtr,
            crate::lean::meta::sym::expr_ptr::ExprPtr,
        >;
        let p = P::cast_ref(o);
        mix_hash(
            <crate::lean::meta::sym::expr_ptr::kinds::ExprPtr as HashEq>::lean_hash(p.fst().obj()),
            <crate::lean::meta::sym::expr_ptr::kinds::ExprPtr as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        type P = crate::Prod<
            crate::lean::meta::sym::expr_ptr::ExprPtr,
            crate::lean::meta::sym::expr_ptr::ExprPtr,
        >;
        let (a, b) = (P::cast_ref(a), P::cast_ref(b));
        a.fst().obj().ptr_eq(b.fst().obj()) && a.snd().obj().ptr_eq(b.snd().obj())
    }
}

/// `Expr × Expr` (grind's `split.argPosMap : Std.HashMap (Expr × Expr) (List Nat)`):
/// `instHashableProd` (`mixHash (hash a) (hash b)`) over `Expr.hash`, and the derived `BEq`.
impl HashEq for crate::containers::kinds::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr> {
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<crate::lean::expr::Expr, crate::lean::expr::Expr>::cast_ref(o);
        mix_hash(
            <expr_kinds::Expr as HashEq>::lean_hash(p.fst().obj()),
            <expr_kinds::Expr as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<crate::lean::expr::Expr, crate::lean::expr::Expr>::cast_ref(a);
        let b = crate::Prod::<crate::lean::expr::Expr, crate::lean::expr::Expr>::cast_ref(b);
        <expr_kinds::Expr as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && <expr_kinds::Expr as HashEq>::lean_beq(a.snd().obj(), b.snd().obj())
    }
}

/// `Name × Array Expr` (`FunInd.SeenCalls.seen : Std.HashSet (Name × Array Expr)`):
/// `instHashableProd` over `Name.hash` and `Hashable (Array α)` (`as.foldl (fun r a => mixHash r
/// (hash a)) 7`), and the derived `BEq` (`Name.beq`, then `Array.isEqv` with `Expr.eqv`).
impl HashEq
    for crate::containers::kinds::Prod<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::expr::Expr>,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        type P = crate::Prod<crate::init::prelude::Name, lean_obj::LArray<crate::lean::expr::Expr>>;
        let p = P::cast_ref(o);
        let arr = p.snd().iter().fold(7u64, |r, a| {
            mix_hash(r, <expr_kinds::Expr as HashEq>::lean_hash(a.obj()))
        });
        mix_hash(
            <prelude_kinds::Name as HashEq>::lean_hash(p.fst().obj()),
            arr,
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        type P = crate::Prod<crate::init::prelude::Name, lean_obj::LArray<crate::lean::expr::Expr>>;
        let (a, b) = (P::cast_ref(a), P::cast_ref(b));
        <prelude_kinds::Name as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && a.snd().len() == b.snd().len()
            && a.snd()
                .iter()
                .zip(b.snd().iter())
                .all(|(x, y)| <expr_kinds::Expr as HashEq>::lean_beq(x.obj(), y.obj()))
    }
}

/// The low 64 bits of a natural number (`UInt64.ofNat`, `instance : Hashable Nat`).
fn nat_low_bits(n: &lean_obj::Nat) -> u64 {
    match n.to_u64() {
        Some(n) => n,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `Nat × Nat` (grind order's `cnstrsOf : PHashMap (NodeId × NodeId) …`): `instHashableProd`
/// (`mixHash (hash a) (hash b)`) over `Hashable Nat`, and the derived `BEq`.
impl HashEq for crate::containers::kinds::Prod<lean_obj::Nat, lean_obj::Nat> {
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<lean_obj::Nat, lean_obj::Nat>::cast_ref(o);
        mix_hash(nat_low_bits(p.fst()), nat_low_bits(p.snd()))
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<lean_obj::Nat, lean_obj::Nat>::cast_ref(a);
        let b = crate::Prod::<lean_obj::Nat, lean_obj::Nat>::cast_ref(b);
        a.fst() == b.fst() && a.snd() == b.snd()
    }
}

/// `Expr × Nat` (grind's `split.argsAt : PHashMap (Expr × Nat) (List SplitArg)`):
/// `instHashableProd` (`mixHash (hash a) (hash b)`) over `Expr.hash` and `Hashable Nat`, and the
/// derived `BEq`.
impl HashEq for crate::containers::kinds::Prod<crate::lean::expr::Expr, lean_obj::Nat> {
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<crate::lean::expr::Expr, lean_obj::Nat>::cast_ref(o);
        mix_hash(
            <expr_kinds::Expr as HashEq>::lean_hash(p.fst().obj()),
            nat_low_bits(p.snd()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<crate::lean::expr::Expr, lean_obj::Nat>::cast_ref(a);
        let b = crate::Prod::<crate::lean::expr::Expr, lean_obj::Nat>::cast_ref(b);
        <expr_kinds::Expr as HashEq>::lean_beq(a.fst().obj(), b.fst().obj()) && a.snd() == b.snd()
    }
}

/// `ExprPtr × Nat` (vcgen's `latticeBackwardRuleCache`/`frameBackwardRuleCache` keys):
/// `instHashableProd` (`mixHash (hash a) (hash b)`) over `ExprPtr`'s address hash and `Hashable Nat`,
/// and the derived `BEq` (pointer equality, then `Nat` equality).
impl HashEq
    for crate::containers::kinds::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>
{
    fn lean_hash(o: &Obj) -> u64 {
        let p =
            crate::Prod::<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>::cast_ref(o);
        mix_hash(
            <crate::lean::meta::sym::expr_ptr::kinds::ExprPtr as HashEq>::lean_hash(p.fst().obj()),
            nat_low_bits(p.snd()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a =
            crate::Prod::<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>::cast_ref(a);
        let b =
            crate::Prod::<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>::cast_ref(b);
        a.fst().obj().ptr_eq(b.fst().obj()) && a.snd() == b.snd()
    }
}

/// `Bool × ExprPtr × Nat` (inner pair of vcgen's `assertionSplitBackwardRuleCache` key).
impl HashEq
    for crate::containers::kinds::Prod<
        crate::Boxed<bool>,
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<
            crate::Boxed<bool>,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >::cast_ref(o);
        mix_hash(
            <crate::containers::kinds::Boxed<bool> as HashEq>::lean_hash(p.fst().obj()),
            <crate::containers::kinds::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                lean_obj::Nat,
            > as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<
            crate::Boxed<bool>,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >::cast_ref(a);
        let b = crate::Prod::<
            crate::Boxed<bool>,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >::cast_ref(b);
        <crate::containers::kinds::Boxed<bool> as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && <crate::containers::kinds::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                lean_obj::Nat,
            > as HashEq>::lean_beq(a.snd().obj(), b.snd().obj())
    }
}

/// `Name × Bool × ExprPtr × Nat` (vcgen's `assertionSplitBackwardRuleCache` key).
impl HashEq
    for crate::containers::kinds::Prod<
        crate::init::prelude::Name,
        crate::Prod<
            crate::Boxed<bool>,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        let p = crate::Prod::<
            crate::init::prelude::Name,
            crate::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            >,
        >::cast_ref(o);
        mix_hash(
            <crate::init::prelude::kinds::Name as HashEq>::lean_hash(p.fst().obj()),
            <crate::containers::kinds::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            > as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        let a = crate::Prod::<
            crate::init::prelude::Name,
            crate::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            >,
        >::cast_ref(a);
        let b = crate::Prod::<
            crate::init::prelude::Name,
            crate::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            >,
        >::cast_ref(b);
        <crate::init::prelude::kinds::Name as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && <crate::containers::kinds::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            > as HashEq>::lean_beq(a.snd().obj(), b.snd().obj())
    }
}

/// `Name × ExprPtr × Nat` (vcgen's `specBackwardRuleCache`/`splitBackwardRuleCache` keys):
/// `instHashableProd` over `Name.hash` and the `ExprPtr × Nat` hash, and the derived `BEq`.
impl HashEq
    for crate::containers::kinds::Prod<
        crate::init::prelude::Name,
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        type P = crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >;
        let p = P::cast_ref(o);
        mix_hash(
            <prelude_kinds::Name as HashEq>::lean_hash(p.fst().obj()),
            <crate::containers::kinds::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                lean_obj::Nat,
            > as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        type P = crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >;
        let (a, b) = (P::cast_ref(a), P::cast_ref(b));
        <prelude_kinds::Name as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && <crate::containers::kinds::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                lean_obj::Nat,
            > as HashEq>::lean_beq(a.snd().obj(), b.snd().obj())
    }
}

/// `Name × EMatchTheoremKind` (`Try.Collector`'s `libSearchResults`, an `OrdSet`):
/// `instHashableProd` (`mixHash (hash a) (hash b)`) over `Name.hash` and the derived
/// `Hashable EMatchTheoremKind`, and the derived `BEq`s.
impl HashEq
    for crate::containers::kinds::Prod<
        crate::init::prelude::Name,
        crate::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    >
{
    fn lean_hash(o: &Obj) -> u64 {
        type P = crate::Prod<
            crate::init::prelude::Name,
            crate::lean::meta::tactic::grind::extension::EMatchTheoremKind,
        >;
        let p = P::cast_ref(o);
        mix_hash(
            <prelude_kinds::Name as HashEq>::lean_hash(p.fst().obj()),
            crate::derive::Hashable::hash(p.snd()),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        type P = crate::Prod<
            crate::init::prelude::Name,
            crate::lean::meta::tactic::grind::extension::EMatchTheoremKind,
        >;
        let (a, b) = (P::cast_ref(a), P::cast_ref(b));
        <prelude_kinds::Name as HashEq>::lean_beq(a.fst().obj(), b.fst().obj())
            && crate::derive::BEq::beq(a.snd(), b.snd())
    }
}

/// `Hash`/`Eq` of the Meta caches' keys (`inferType`'s and `whnf`'s `ExprConfigCacheKey`, the
/// function-information cache's `InfoCacheKey`, `isDefEq`'s `DefEqCacheKey`) and of
/// `DiscrTree.Key`, through lean-types' derive traits: their Lean instances are derived (lean-derive)
/// or hand-written (derive_hand.rs), so a probe reads the fields in place instead of calling the
/// instances' C entries (spec 016: the same hashes and equalities).
macro_rules! native_hash_eq {
    ($($kind:ty => $handle:ty),* $(,)?) => {$(
        impl HashEq for $kind {
            fn lean_hash(o: &Obj) -> u64 {
                crate::derive::Hashable::hash(<$handle>::cast_ref(o))
            }
            fn lean_beq(a: &Obj, b: &Obj) -> bool {
                crate::derive::BEq::beq(<$handle>::cast_ref(a), <$handle>::cast_ref(b))
            }
        }
    )*};
}
native_hash_eq! {
    crate::lean::meta::basic::kinds::ExprConfigCacheKey => crate::lean::meta::basic::ExprConfigCacheKey,
    crate::lean::meta::basic::kinds::InfoCacheKey => crate::lean::meta::basic::InfoCacheKey,
    crate::lean::meta::basic::kinds::DefEqCacheKey => crate::lean::meta::basic::DefEqCacheKey,
    crate::lean::meta::discr_tree::types::kinds::Key => crate::lean::meta::discr_tree::types::Key,
    crate::lean::meta::tactic::simp::simp_theorems::kinds::Origin => crate::lean::meta::tactic::simp::simp_theorems::Origin,
    crate::lean::meta::tactic::grind::arith::cutsat::proof::kinds::CtxKey => crate::lean::meta::tactic::grind::arith::cutsat::proof::CtxKey,
}

/// `Lean.Meta.Grind.HoistKey` (Lean/Meta/Tactic/Grind/Types.lean, new in v4.37), `deriving BEq,
/// Hashable`: Lean's derived `Hashable` mixes the constructor's index with each field's hash
/// (`ptr obj ↦ mixHash 0 (hash obj)`, `ctx atoms ↦ mixHash 1 (hash atoms)`, an array hashing as
/// `as.foldl (fun r a => mixHash r (hash a)) 7`), and its derived `BEq` compares the same
/// constructor's fields (`ObjectPtr`'s pointer equality, `Array.isEqv` with `Expr.eqv`), ported
/// here over the fields' own `HashEq`.
impl HashEq for crate::lean::meta::tactic::grind::types::kinds::HoistKey {
    fn lean_hash(o: &Obj) -> u64 {
        use crate::lean::meta::sym::object_ptr::kinds::ObjectPtr;
        use crate::lean::meta::tactic::grind::types::{HoistKey, HoistKeyView};
        match HoistKey::cast_ref(o).view() {
            HoistKeyView::Ptr { obj_ } => mix_hash(0, <ObjectPtr as HashEq>::lean_hash(obj_.obj())),
            HoistKeyView::Ctx { atoms } => mix_hash(
                1,
                atoms.iter().fold(7u64, |r, a| {
                    mix_hash(r, <expr_kinds::Expr as HashEq>::lean_hash(a.obj()))
                }),
            ),
        }
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        use crate::lean::meta::sym::object_ptr::kinds::ObjectPtr;
        use crate::lean::meta::tactic::grind::types::{HoistKey, HoistKeyView};
        match (HoistKey::cast_ref(a).view(), HoistKey::cast_ref(b).view()) {
            (HoistKeyView::Ptr { obj_: x }, HoistKeyView::Ptr { obj_: y }) => {
                <ObjectPtr as HashEq>::lean_beq(x.obj(), y.obj())
            }
            (HoistKeyView::Ctx { atoms: x }, HoistKeyView::Ctx { atoms: y }) => {
                x.len() == y.len()
                    && x.iter()
                        .zip(y.iter())
                        .all(|(p, q)| <expr_kinds::Expr as HashEq>::lean_beq(p.obj(), q.obj()))
            }
            _ => false,
        }
    }
}

/// `Lean.Meta.Tactic.BVDecide.EPR.SortId` (new in v4.37, `deriving Hashable, DecidableEq`): a
/// one-field structure over its index, its derived hash, and the indices' equality.
impl HashEq for crate::lean::meta::tactic::bv_decide::epr::basic::kinds::SortId {
    fn lean_hash(o: &Obj) -> u64 {
        crate::derive::Hashable::hash(
            crate::lean::meta::tactic::bv_decide::epr::basic::SortId::cast_ref(o),
        )
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        use crate::lean::meta::tactic::bv_decide::epr::basic::{SortId, SortIdApi};
        SortId::cast_ref(a).idx() == SortId::cast_ref(b).idx()
    }
}
