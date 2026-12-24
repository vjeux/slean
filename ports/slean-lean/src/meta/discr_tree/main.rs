//! `src/Lean/Meta/DiscrTree/Main.lean` (Lean v4.37.0, Copyright Microsoft Corporation, Apache 2.0) on Lean's terms: the keys
//! of a pattern (`mkPath`) and the lookups (`getMatch`, `getMatchWithExtra`, `getMatchLiberal`, `getUnify`), each a call of
//! the one source, `slean_meta_arena::discr` and [`super::lookup`].

#![forbid(unsafe_code)]

use super::lookup::{self, KeyObjects, key_obj};
use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::form::MetaObjects;
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key};
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::discr;

impl<'a> KeyObjects for MetaObjects<'a, '_, '_> {
    fn name_obj(&mut self, n: &'a Name) -> Name {
        n.clone()
    }

    fn name_hash(&self, n: &'a Name) -> u64 {
        n.hash()
    }

    fn fvar_obj(&mut self, x: &'a Name) -> FVarId {
        FVarId::mk(x.clone())
    }

    fn index_obj(&mut self, i: &'a Nat) -> Nat {
        i.clone()
    }

    fn nat_obj(&mut self, n: &'a Nat) -> Nat {
        n.clone()
    }

    fn str_obj(&mut self, s: &'a LString) -> LString {
        s.clone()
    }
}

/// `reduceDT e root`
pub fn reduce_dt(m: &mut MetaM<'_>, e: Expr, root: bool) -> MetaResult<Expr> {
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m);
    Ok(discr::reduce_dt(&mut m, Term(&e), root)?.0.clone())
}

/// `mkPath e noIndexAtArgs`
///
/// spec 001 FR5: Lean's loop allocates 16 to 22 small objects per key (the key, `getKeyArgs`'s arrays, `pushArgs`'s
/// closures, the steps of `todo` and `keys`), measured on sums, pairs and list literals, and this one 1 to 9: each key
/// charges 10 more, under Lean's counts.
pub fn mk_path(m: &mut MetaM<'_>, e: Expr, no_index_at_args: bool) -> MetaResult<LArray<Key>> {
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m);
    let keys = discr::mk_path(&mut m, Term(&e), no_index_at_args)?;
    lean_obj::charge(10 * keys.len() as u64);
    let keys = keys.iter().map(|k| key_obj(&mut m, k));
    Ok(LArray::from_vec(keys.collect()))
}

/// `getMatch d e`
pub fn get_match<V: Value>(m: &mut MetaM<'_>, d: &DiscrTree<V>, e: Expr) -> MetaResult<LArray<V>> {
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m);
    lookup::matches(&mut m, d, Term(&e)).map(LArray::from_vec)
}

/// `getMatchWithExtra d e`
pub fn get_match_with_extra<V: Value>(
    m: &mut MetaM<'_>,
    d: &DiscrTree<V>,
    e: Expr,
) -> MetaResult<LArray<Prod<V, Nat>>> {
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m);
    let r = lookup::matches_with_extra(&mut m, d, Term(&e))?;
    let r = r.into_iter().map(|(v, n)| Prod::new(v, Nat::small(n)));
    Ok(LArray::from_vec(r.collect()))
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (by its `#[lean_export]` attributes).
pub mod exports {

    use super::*;

    /// `getMatch d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatch", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match(m: &mut MetaM<'_>, d: &DiscrTree<Obj>, e: Expr) -> MetaResult<LArray<Obj>> {
        super::get_match(m, d, e)
    }

    /// `getUnify d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getUnify", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_unify(m: &mut MetaM<'_>, d: DiscrTree<Obj>, e: Expr) -> MetaResult<LArray<Obj>> {
        // spec 001 FR5: a lookup allocates 26 to 58 small objects in Lean, measured on the instances' tree, and 6 or 7 here.
        lean_obj::charge(18);
        let mut kept = Kept::default();
        let mut m = MetaObjects::new(&mut kept, m);
        lookup::unifiers(&mut m, &d, Term(&e)).map(LArray::from_vec)
    }

    /// `getMatchWithExtra d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatchWithExtra", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match_with_extra(
        m: &mut MetaM<'_>,
        d: &DiscrTree<Obj>,
        e: Expr,
    ) -> MetaResult<LArray<Prod<Obj, Nat>>> {
        super::get_match_with_extra(m, d, e)
    }

    /// `getMatchLiberal d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatchLiberal", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match_liberal(
        m: &mut MetaM<'_>,
        d: &DiscrTree<Obj>,
        e: Expr,
    ) -> MetaResult<Prod<LArray<Obj>, Nat>> {
        let mut kept = Kept::default();
        let mut m = MetaObjects::new(&mut kept, m);
        let (vs, n) = lookup::matches_liberal(&mut m, d, Term(&e))?;
        Ok(Prod::new(LArray::from_vec(vs), Nat::small(n)))
    }

    /// `mkPath e noIndexAtArgs`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.mkPath", boxed)]
    pub fn mk_path(m: &mut MetaM<'_>, e: Expr, no_index_at_args: bool) -> MetaResult<LArray<Key>> {
        super::mk_path(m, e, no_index_at_args)
    }

    /// `reduce e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.reduce", boxed)]
    pub fn reduce(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::reduce_dt(m, e, false)
    }

    /// `reduceDT e root`.
    pub fn reduce_dt(m: &mut MetaM<'_>, e: Expr, root: bool) -> MetaResult<Expr> {
        super::reduce_dt(m, e, root)
    }
}
