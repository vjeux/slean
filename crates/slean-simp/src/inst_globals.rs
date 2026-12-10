//! The hand-written instances of Lean v4.36.0's Simp modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16):
//! `Lean/Meta/Tactic/Simp/SimpTheorems.lean`'s `ToFormat SimpTheorem` and `LT Origin`,
//! `Lean/Meta/Tactic/Simp/Simproc.lean`'s `ToFormat SimprocEntry` and
//! `Lean/Meta/Tactic/Simp/Types.lean`'s `AndThen Simproc`/`AndThen DSimproc`. Derived instances
//! are lean-derive's (PORTING.md), never built here.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::monad::MetaSimpFamily;
use slean_core::rt::views::*;

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}

/// `instance : ToFormat SimpTheorem`: `format s.origin.key ++ f!":{s.priority}" ++ perm`, the
/// last `":perm"` for a permutation theorem.
pub fn inst_to_format_simp_theorem() -> Closure {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{SimpTheorem, SimpTheoremApi as _};
    Closure::from_fn(1, |mut args| {
        let s = SimpTheorem::from_obj(args.remove(0));
        let perm = Format::text(LString::new(if s.perm() { ":perm" } else { "" }));
        let name = name_format(&crate::simp_theorems::origin_key(s.origin()));
        let prio = Format::append(
            Format::append(
                Format::text(LString::new(":")),
                Format::text(lean_calls::init::data::repr::repr_fast(
                    s.priority().clone(),
                )),
            ),
            Format::text(LString::new("")),
        );
        Format::append(Format::append(name, prio), perm).into_obj()
    })
}

/// `instance : LT Origin`: its only field is a proposition, so the object is the erased `box 0`.
pub fn inst_lt_origin() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat SimprocEntry`: `format e.declName`.
pub fn inst_to_format_simproc_entry() -> Closure {
    use lean_types::lean::meta::tactic::simp::types::{
        SimprocEntry, SimprocEntryApi as _, SimprocOLeanEntryApi as _,
    };
    Closure::from_fn(1, |mut args| {
        let e = SimprocEntry::from_obj(args.remove(0));
        name_format(e.to_simproc_o_lean_entry().decl_name()).into_obj()
    })
}

/// `instance : AndThen Simproc`: `andThen s₁ s₂ := andThen s₁ (s₂ ())`, the second simproc forced
/// when the instance is applied, as in Lean.
pub fn inst_and_then_simproc() -> Closure {
    Closure::from_fn(2, |mut args| {
        let s1 = args.remove(0);
        let s2 = Closure::from_obj(args.remove(0)).apply(vec![Obj::boxed(0)]);
        Closure::from_monadic_fn::<MetaSimpFamily>(1, move |m, mut a| {
            let e = Expr::from_obj(a.remove(0));
            lc::meta::tactic::simp::types::and_then(m, s1.clone(), s2.clone(), e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        })
        .into_obj()
    })
}

/// `instance : AndThen DSimproc`: `andThen s₁ s₂ := dandThen s₁ (s₂ ())`.
pub fn inst_and_then_dsimproc() -> Closure {
    Closure::from_fn(2, |mut args| {
        let s1 = args.remove(0);
        let s2 = Closure::from_obj(args.remove(0)).apply(vec![Obj::boxed(0)]);
        Closure::from_monadic_fn::<MetaSimpFamily>(1, move |m, mut a| {
            let e = Expr::from_obj(a.remove(0));
            lc::meta::tactic::simp::types::dand_then(m, s1.clone(), s2.clone(), e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        })
        .into_obj()
    })
}
