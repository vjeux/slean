//! Port of Lean v4.36.0's `src/Lean/Meta/Iterator.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `Meta.Iterator`, a lazy sequence of results each with the `MetaM` state
//! it was found in (`solve_by_elim`'s search). An iterator is a trivial structure: its value is
//! its `next` action, a closure.

#![forbid(unsafe_code)]

#[allow(unused_imports)]
use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::Prod;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::basic::SavedState;
use lean_types::monad::MetaFamily;

type R<T> = MetaResult<T>;

/// `it.next`: the next element and its state, if any.
fn next(m: &mut MetaM<'_>, it: &Obj) -> R<Option<(Obj, SavedState)>> {
    let r = Closure::from_obj(it.clone())
        .call(m, Vec::new())
        .map_err(Exception::from_obj)?;
    let o: lean_types::Option<Prod<Obj, SavedState>> = Value::from_obj(r);
    Ok(o.get().map(|p| (p.fst().clone(), p.snd().clone())))
}

fn some_pair(v: Obj, s: SavedState) -> Obj {
    lean_types::Option::some(Prod::new(v, s)).into_obj()
}

fn none() -> Obj {
    lean_types::Option::<Prod<Obj, SavedState>>::none().into_obj()
}

/// `Iterator.ofList l`: `next` restores the saved state and pops the list's head from an
/// `IO.Ref` shared by every copy of the iterator. The saved state and the reference are the
/// closure's captures (spec 003 FR13).
pub fn of_list(m: &mut MetaM<'_>, l: Vec<Obj>) -> R<Obj> {
    let s = crate::meta::basic_state::exports::save_state(m)?;
    let r: lean_types::init::system::st::Ref<Obj, lean_types::List<Obj>> =
        lean_types::externs::init::system::st::prim_mk_ref(lean_types::List::from_vec(l));
    let next = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![s.into_obj(), r.into_obj()],
        0,
        |m, caps, _| {
            let run = |m: &mut MetaM<'_>| -> R<Obj> {
                crate::meta::basic_state::exports::saved_state_restore(
                    m,
                    SavedState::cast_ref(&caps[0]).clone(),
                )?;
                let r = lean_types::init::system::st::Ref::<Obj, lean_types::List<Obj>>::cast_ref(
                    &caps[1],
                );
                let l: lean_types::List<Obj> = lean_types::externs::init::system::st::r_ref_get_(r);
                match l.view() {
                    lean_types::containers::ListView::Nil => Ok(none()),
                    lean_types::containers::ListView::Cons { head, tail } => {
                        let (head, tail) = (head.clone(), tail.clone());
                        let _ = lean_types::externs::init::system::st::r_ref_put_(r, tail);
                        let s2 = crate::meta::basic_state::exports::save_state(m)?;
                        Ok(some_pair(head, s2))
                    }
                }
            };
            run(m).map_err(|e| e.into_obj())
        },
    );
    Ok(next.into_obj())
}

/// `L.filterMapM f`: the iterator and `f` are the closure's captures (spec 003 FR13).
pub fn filter_map_m(l: Obj, f: Obj) -> Obj {
    let next = Closure::from_monadic_fn_with::<MetaFamily>(vec![l, f], 0, |m, caps, _| {
        filter_map_m_next(m, &caps[1], &caps[0]).map_err(|e| e.into_obj())
    });
    next.into_obj()
}

/// `filterMapM`'s private `next` (`filterMapM._next f L`, Iterator.lean): `L`'s next values,
/// each run from its saved state, until `f` maps one to `some`, then that value with the state
/// after it.
pub fn filter_map_m_next(m: &mut MetaM<'_>, f: &Obj, l: &Obj) -> R<Obj> {
    loop {
        let Some((v, s)) = next(m, l)? else {
            return Ok(none());
        };
        crate::meta::basic_state::exports::saved_state_restore(m, s)?;
        let r = Closure::cast_ref(f)
            .clone()
            .call(m, vec![v])
            .map_err(Exception::from_obj)?;
        let r: lean_types::Option<Obj> = Value::from_obj(r);
        if let Some(r) = r.get().cloned() {
            let s2 = crate::meta::basic_state::exports::save_state(m)?;
            return Ok(some_pair(r, s2));
        }
    }
}

/// `L.head`.
pub fn head(m: &mut MetaM<'_>, l: &Obj) -> R<Obj> {
    match next(m, l)? {
        None => crate::meta::imports::throw_error_meta(m, crate::m!("failed")),
        Some((x, s)) => {
            crate::meta::basic_state::exports::saved_state_restore(m, s)?;
            Ok(x)
        }
    }
}

/// `L.firstM f`.
pub fn first_m(m: &mut MetaM<'_>, l: Obj, f: Obj) -> R<Obj> {
    let it = filter_map_m(l, f);
    head(m, &it)
}

/// The compiled entries (the element types are boxed objects).
pub mod exports {
    use super::*;
    type It = lean_types::lean::meta::iterator::Iterator<Obj>;

    #[lean_obj::lean_export("Lean.Meta.Iterator.ofList", erased = [0], boxed, red_arg(x1, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn of_list(m: &mut MetaM<'_>, l: lean_types::List<Obj>) -> R<It> {
        Ok(It::from_obj(super::of_list(
            m,
            l.iter().cloned().collect(),
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.Iterator.filterMapM", erased = [0, 1], red_arg(x2, x3))]
    pub fn filter_map_m(f: Obj, l: It) -> It {
        It::from_obj(super::filter_map_m(l.into_obj(), f))
    }
    /// `_private.Lean.Meta.Iterator.0.Lean.Meta.Iterator.filterMapM._next f L` (a symbol compiled
    /// code outside Lean core builds closures of).
    #[lean_obj::lean_export("_private.Lean.Meta.Iterator.0.Lean.Meta.Iterator.filterMapM._next", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn filter_map_m_next(m: &mut MetaM<'_>, f: Obj, l: It) -> R<Obj> {
        super::filter_map_m_next(m, &f, &l.into_obj())
    }
    #[lean_obj::lean_export("Lean.Meta.Iterator.head", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn head(m: &mut MetaM<'_>, l: It) -> R<Obj> {
        super::head(m, &l.into_obj())
    }
    #[lean_obj::lean_export("Lean.Meta.Iterator.firstM", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn first_m(m: &mut MetaM<'_>, l: It, f: Obj) -> R<Obj> {
        super::first_m(m, l.into_obj(), f)
    }
}
