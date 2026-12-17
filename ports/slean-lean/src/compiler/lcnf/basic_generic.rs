//! Basic.lean's monad-generic declarations (`src/Lean/Compiler/LCNF/Basic.lean`, Copyright Lean
//! FRO, Apache 2.0): each builds a monadic value from its `Monad m` dictionary and the
//! caller's closures, through [`crate::compiler::lcnf::monad_dict`], and never runs it. Also the pure
//! `DeclValue.mapCode` and `Purity.withAssertPurity`.

use crate::compiler::lcnf::monad_dict::{bind, boxed, erased, pure, then};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, Monad};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Code, CodeView, DeclValue, DeclValueView, Purity,
};
use lean_types::prelude::*;

/// `alt.getCode`.
fn alt_code(alt: &Alt) -> Code {
    match alt.view() {
        AltView::Alt { code, .. } | AltView::Default { code } | AltView::CtorAlt { code, .. } => {
            code.clone()
        }
        _ => unreachable!("Alt: an alternative"),
    }
}

/// `Purity.withAssertPurity is should k`: `k` applied to the (erased) proof of `is = should`, or
/// the panic and the `Inhabited` default.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Purity.withAssertPurity", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4), red_arg_boxed, repr(x2 = u8, x3 = u8))]
pub fn purity_with_assert_purity(
    inhabited: &Inhabited<Obj>,
    is: Purity,
    should: Purity,
    k: Obj,
) -> Obj {
    if is == should {
        return Closure::cast_ref(&k).apply1(erased());
    }
    let name = |p: Purity| match p {
        Purity::Pure => "pure",
        Purity::Impure => "impure",
    };
    crate::compiler::panic_at(
        inhabited.as_obj().clone(),
        "Lean.Compiler.LCNF.Purity.withAssertPurity",
        "Lean.Compiler.LCNF.Basic",
        61,
        4,
        &format!(
            "Purity should be {} but is {}, this is a bug",
            name(should),
            name(is)
        ),
    )
}

/// `Alt.forCodeM alt f`: `f` on the alternative's code.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt.forCodeM", erased = [0], boxed, red_arg(x3, x4), repr(x1 = u8))]
pub fn alt_for_code_m(_pu: Purity, _monad: &Monad<Obj>, alt: Alt, f: Obj) -> Obj {
    Closure::cast_ref(&f).apply1(alt_code(&alt).into_obj())
}

/// `Alt.mapCodeM alt f`: `return alt.updateCode (← f alt.getCode)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt.mapCodeM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn alt_map_code_m(_pu: Purity, monad: Monad<Obj>, alt: Alt, f: Obj) -> Obj {
    let monad = monad.into_obj();
    let x = Closure::cast_ref(&f).apply1(alt_code(&alt).into_obj());
    let k = Closure::from_fn_with(vec![monad.clone(), alt.into_obj()], 1, |caps, args| {
        let alt = Alt::cast_ref(&caps[1]);
        let k = Code::from_obj(args[0].clone());
        pure(
            &caps[0],
            crate::compiler::lcnf::basic::alt_update_code(alt, k).into_obj(),
        )
    });
    bind(&monad, x, k.into_obj())
}

/// `Code.forM c f`: `go c`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.forM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn code_for_m(pu: Purity, monad: Monad<Obj>, c: Code, f: Obj) -> Obj {
    code_for_m_go(pu, monad, f, c)
}

/// `Code.forM.go c`: `f c`, then the codes `c` continues with, in order.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.forM.go", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn code_for_m_go(_pu: Purity, monad: Monad<Obj>, f: Obj, c: Code) -> Obj {
    go(&monad.into_obj(), &f, &c)
}

fn go(monad: &Obj, f: &Obj, c: &Code) -> Obj {
    let first = Closure::cast_ref(f).apply1(c.clone().into_obj());
    then(
        monad,
        first,
        vec![monad.clone(), f.clone(), c.clone().into_obj()],
        |caps| rest(&caps[0], &caps[1], Code::cast_ref(&caps[2])),
    )
}

/// The `match` of `Code.forM.go` after `f c`.
fn rest(monad: &Obj, f: &Obj, c: &Code) -> Obj {
    match c.view() {
        CodeView::Let { k, .. }
        | CodeView::Oset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Del { k, .. } => go(monad, f, k),
        CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => then(
            monad,
            go(monad, f, decl.value()),
            vec![monad.clone(), f.clone(), k.clone().into_obj()],
            |caps| go(&caps[0], &caps[1], Code::cast_ref(&caps[2])),
        ),
        // `c.alts.forM fun alt => go alt.getCode`.
        CodeView::Cases { cases } => alts_from(monad, f, cases.alts().clone().into_obj(), 0),
        CodeView::Unreach { .. } | CodeView::Return { .. } | CodeView::Jmp { .. } => {
            pure(monad, boxed(0))
        }
        _ => unreachable!("Code: a constructor"),
    }
}

/// `go` on each alternative's code from index `i` on, then `()`.
fn alts_from(monad: &Obj, f: &Obj, alts: Obj, i: usize) -> Obj {
    let arr = lean_obj::LArray::<Alt>::cast_ref(&alts);
    let Some(alt) = arr.get(i) else {
        return pure(monad, boxed(0));
    };
    let x = go(monad, f, &alt_code(alt));
    then(
        monad,
        x,
        vec![monad.clone(), f.clone(), alts.clone(), Obj::boxed(i + 1)],
        |caps| {
            let i = caps[3].unbox().expect("an index");
            alts_from(&caps[0], &caps[1], caps[2].clone(), i)
        },
    )
}

/// `DeclValue.mapCode f v`: `f` on the code, an extern value as it is.
#[lean_obj::lean_export("Lean.Compiler.LCNF.DeclValue.mapCode", boxed, red_arg(x1, x2), repr(x0 = u8))]
pub fn decl_value_map_code(_pu: Purity, f: Obj, v: DeclValue) -> DeclValue {
    match v.view() {
        DeclValueView::Code { code } => {
            let c = Closure::cast_ref(&f).apply1(code.clone().into_obj());
            DeclValue::code(Code::from_obj(c))
        }
        _ => v,
    }
}

/// `DeclValue.mapCodeM f v`: `return .code (← f c)` for code, `return v` for an extern value.
#[lean_obj::lean_export("Lean.Compiler.LCNF.DeclValue.mapCodeM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn decl_value_map_code_m(_pu: Purity, monad: Monad<Obj>, f: Obj, v: DeclValue) -> Obj {
    let monad = monad.into_obj();
    match v.view() {
        DeclValueView::Code { code } => {
            let x = Closure::cast_ref(&f).apply1(code.clone().into_obj());
            let k = Closure::from_fn_with(vec![monad.clone()], 1, |caps, args| {
                let c = Code::from_obj(args[0].clone());
                pure(&caps[0], DeclValue::code(c).into_obj())
            });
            bind(&monad, x, k.into_obj())
        }
        _ => pure(&monad, v.into_obj()),
    }
}

/// `DeclValue.forCodeM f v`: `f` on the code, `return ()` for an extern value.
#[lean_obj::lean_export("Lean.Compiler.LCNF.DeclValue.forCodeM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn decl_value_for_code_m(_pu: Purity, monad: Monad<Obj>, f: Obj, v: DeclValue) -> Obj {
    match v.view() {
        DeclValueView::Code { code } => Closure::cast_ref(&f).apply1(code.clone().into_obj()),
        _ => pure(&monad.into_obj(), boxed(0)),
    }
}

/// `DeclValue.isCodeAndM v f`: `f` on the code, `pure false` for an extern value.
#[lean_obj::lean_export("Lean.Compiler.LCNF.DeclValue.isCodeAndM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
pub fn decl_value_is_code_and_m(_pu: Purity, monad: Monad<Obj>, v: DeclValue, f: Obj) -> Obj {
    match v.view() {
        DeclValueView::Code { code } => Closure::cast_ref(&f).apply1(code.clone().into_obj()),
        _ => pure(&monad.into_obj(), boxed(0)),
    }
}
