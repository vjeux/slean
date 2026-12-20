//! Lean/SubExpr.lean: expression positions (`SubExpr.Pos`, a path of child indices in base 4
//! under a leading 1), their pushes, depth, conversions and string forms, and the binder steps of
//! `SubExpr`. The generic folds (`foldl`, `foldr`, `all`), JSON instances and
//! `Expr.traverseAppWithPos` stay Lean's.

use lean_obj::{LArray, LString, Nat};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::sub_expr::{SubExpr, SubExprApi};

/// `panic! msg` in `decl` at `line:col` of Lean/SubExpr.lean (`panicWithPosWithDecl`): the message
/// reported, `default` returned.
fn panic_at<T: lean_obj::Value>(default: T, decl: &str, line: usize, col: usize, msg: &str) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.SubExpr"),
        &LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &LString::new(msg),
    );
    let inst: lean_types::init::prelude::Inhabited<T> =
        lean_obj::Value::from_obj(default.into_obj());
    lean_types::externs::init::prelude::panic_core(&inst, msg)
}

const MAX_CHILDREN: usize = 4;
fn four() -> Nat {
    Nat::small(MAX_CHILDREN)
}
fn is_root_u(p: &Nat) -> bool {
    *p < four()
}
/// `p.head` on a non-root position.
fn head_u(p: &Nat) -> Nat {
    p.modulo(&four())
}
/// `p.tail` on a non-root position.
fn tail_u(p: &Nat) -> Nat {
    p.sub(&head_u(p)).div(&four())
}
/// The coordinates from the root, outermost first.
fn coords(p: &Nat) -> Vec<Nat> {
    let mut v = Vec::new();
    let mut p = p.clone();
    while !is_root_u(&p) {
        v.push(head_u(&p));
        p = tail_u(&p);
    }
    v.reverse();
    v
}
fn push_u(p: &Nat, c: usize) -> Nat {
    p.mul(&four()).add(&Nat::small(c))
}

/// `SubExpr.Pos.asNat p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.asNat", boxed)]
pub fn as_nat(p: &Nat) -> Nat {
    p.clone()
}
/// `SubExpr.Pos.root`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.root", module = "Lean.SubExpr")]
pub fn root() -> Nat {
    Nat::small(1)
}
/// `SubExpr.Pos.isRoot p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.isRoot", boxed)]
pub fn is_root(p: &Nat) -> bool {
    is_root_u(p)
}
/// `SubExpr.Pos.head p`; the root panics as the original does.
#[lean_obj::lean_export("Lean.SubExpr.Pos.head", boxed)]
pub fn head(p: &Nat) -> Nat {
    if is_root_u(p) {
        panic_at(
            Nat::small(0),
            "Lean.SubExpr.Pos.head",
            46,
            19,
            "already at top",
        )
    } else {
        head_u(p)
    }
}
/// `SubExpr.Pos.tail p`; the root panics as the original does.
#[lean_obj::lean_export("Lean.SubExpr.Pos.tail", boxed)]
pub fn tail(p: &Nat) -> Nat {
    if is_root_u(p) {
        panic_at(
            Nat::small(0),
            "Lean.SubExpr.Pos.tail",
            50,
            19,
            "already at top",
        )
    } else {
        tail_u(p)
    }
}
/// `SubExpr.Pos.push p c`; a coordinate of 4 or more panics as the original does.
pub fn push(p: &Nat, c: Nat) -> Nat {
    push_export(p, &c)
}

#[lean_obj::lean_export("Lean.SubExpr.Pos.push", boxed)]
pub fn push_export(p: &Nat, c: &Nat) -> Nat {
    match c.to_u64() {
        Some(c) if (c as usize) < MAX_CHILDREN => push_u(p, c as usize),
        _ => panic_at(
            Nat::small(0),
            "Lean.SubExpr.Pos.push",
            54,
            27,
            &format!("invalid coordinate {c}"),
        ),
    }
}
/// `SubExpr.Pos.depth p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.depth")]
pub fn depth(p: Nat) -> Nat {
    Nat::small(coords(&p).len())
}
/// `SubExpr.Pos.append p q`: `q`'s coordinates pushed onto `p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.append", boxed)]
pub fn append(p: &Nat, q: &Nat) -> Nat {
    coords(q)
        .into_iter()
        .fold(p.clone(), |acc, c| push(&acc, c))
}
/// `SubExpr.Pos.ofArray ps`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.ofArray", boxed)]
pub fn of_array(ps: &LArray<Nat>) -> Nat {
    ps.iter().fold(root(), |acc, c| push(&acc, c.clone()))
}
/// `SubExpr.Pos.toArray p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.toArray", boxed)]
pub fn to_array(p: &Nat) -> LArray<Nat> {
    LArray::from_vec(coords(p))
}
macro_rules! pushes {
    ($($(#[$m:meta])* $name:ident => $c:expr;)*) => {$(
        $(#[$m])*
        pub fn $name(p: &Nat) -> Nat {
            push_u(p, $c)
        }
    )*};
}
pushes! {
    /// `SubExpr.Pos.pushBindingDomain p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushBindingDomain", boxed)] push_binding_domain => 0;
    /// `SubExpr.Pos.pushBindingBody p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushBindingBody", boxed)] push_binding_body => 1;
    /// `SubExpr.Pos.pushLetVarType p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushLetVarType", boxed)] push_let_var_type => 0;
    /// `SubExpr.Pos.pushLetValue p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushLetValue", boxed)] push_let_value => 1;
    /// `SubExpr.Pos.pushLetBody p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushLetBody", boxed)] push_let_body => 2;
    /// `SubExpr.Pos.pushAppFn p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushAppFn", boxed)] push_app_fn => 0;
    /// `SubExpr.Pos.pushAppArg p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushAppArg", boxed)] push_app_arg => 1;
    /// `SubExpr.Pos.pushProj p`.
    #[lean_obj::lean_export("Lean.SubExpr.Pos.pushProj", boxed)] push_proj => 0;
}
/// `SubExpr.Pos.pushType p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.pushType", boxed)]
pub fn push_type(p: &Nat) -> Nat {
    push_u(p, MAX_CHILDREN - 1)
}
fn pow4(n: &Nat) -> Nat {
    // `maxChildren ^ n` by squaring.
    let mut result = Nat::small(1);
    let mut base = four();
    let mut e = n.clone();
    let two = Nat::small(2);
    while !e.is_zero() {
        if !e.modulo(&two).is_zero() {
            result = result.mul(&base);
        }
        base = base.mul(&base);
        e = e.div(&two);
    }
    result
}
/// `SubExpr.Pos.pushNaryFn numArgs p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.pushNaryFn", boxed)]
pub fn push_nary_fn(num_args: &Nat, p: &Nat) -> Nat {
    p.mul(&pow4(num_args))
}
/// `SubExpr.Pos.pushNaryArg numArgs argIdx p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.pushNaryArg", boxed)]
pub fn push_nary_arg(num_args: &Nat, arg_idx: &Nat, p: &Nat) -> Nat {
    p.mul(&pow4(&num_args.sub(arg_idx))).add(&Nat::small(1))
}
/// `SubExpr.Pos.pushNthBindingDomain binderIdx p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.pushNthBindingDomain")]
pub fn push_nth_binding_domain(binder_idx: Nat, p: Nat) -> Nat {
    let mut p = p;
    let mut n = binder_idx;
    while !n.is_zero() {
        p = push_u(&p, 1);
        n = n.sub(&Nat::small(1));
    }
    push_u(&p, 0)
}
/// `SubExpr.Pos.pushNthBindingBody numBinders p`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.pushNthBindingBody")]
pub fn push_nth_binding_body(num_binders: Nat, p: Nat) -> Nat {
    let mut p = p;
    let mut n = num_binders;
    while !n.is_zero() {
        p = push_u(&p, 1);
        n = n.sub(&Nat::small(1));
    }
    p
}
/// `SubExpr.Pos.toString p`: `/` then the coordinates separated by `/`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.toString", boxed)]
pub fn to_string(p: &Nat) -> LString {
    let cs: Vec<String> = coords(p).iter().map(|c| c.to_string()).collect();
    LString::new(&format!("/{}", cs.join("/")))
}
/// `SubExpr.mkRoot e`.
#[lean_obj::lean_export("Lean.SubExpr.mkRoot")]
pub fn mk_root(e: Expr) -> SubExpr {
    SubExpr::mk(e, root())
}
/// `SubExpr.isRoot s`.
#[lean_obj::lean_export("Lean.SubExpr.isRoot", boxed)]
pub fn sub_expr_is_root(s: &SubExpr) -> bool {
    is_root_u(s.pos())
}
/// `SubExpr.bindingBody! s`; a non-binder panics as the original does.
#[lean_obj::lean_export("Lean.SubExpr.bindingBody!")]
pub fn binding_body_bang(s: SubExpr) -> SubExpr {
    match s.expr().view() {
        ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => {
            SubExpr::mk(body.clone(), push_u(s.pos(), 1))
        }
        _ => panic_at(
            ::lean_types::lean::sub_expr::lean_inst_inhabited_sub_expr_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.SubExpr.bindingBody!",
            179,
            9,
            "subexpr is not a binder",
        ),
    }
}
/// `SubExpr.bindingDomain! s`; a non-binder panics as the original does.
#[lean_obj::lean_export("Lean.SubExpr.bindingDomain!")]
pub fn binding_domain_bang(s: SubExpr) -> SubExpr {
    match s.expr().view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            SubExpr::mk(binder_type.clone(), push_u(s.pos(), 0))
        }
        _ => panic_at(
            ::lean_types::lean::sub_expr::lean_inst_inhabited_sub_expr_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.SubExpr.bindingDomain!",
            184,
            9,
            "subexpr is not a binder",
        ),
    }
}

// ----- Folds and parsing (`Pos.foldl`, `Pos.foldr`, `Pos.all`, `Pos.fromString?`) -----

use lean_obj::{Obj, Value};

/// `Pos.foldl f init p`: from the root's coordinate down.
#[lean_obj::lean_export("Lean.SubExpr.Pos.foldl", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn pos_foldl(f: Obj, init: &Obj, p: &Nat) -> Obj {
    let f = lean_obj::closure::Closure::from_obj(f);
    coords(p)
        .into_iter()
        .fold(init.clone(), |acc, c| f.apply2(acc, c.into_obj()))
}
/// `Pos.foldr f p init`: from the last coordinate up.
#[lean_obj::lean_export("Lean.SubExpr.Pos.foldr", erased = [0], red_arg(x1, x2, x3))]
pub fn pos_foldr(f: Obj, p: Nat, init: Obj) -> Obj {
    let f = lean_obj::closure::Closure::from_obj(f);
    coords(&p)
        .into_iter()
        .rev()
        .fold(init, |acc, c| f.apply2(c.into_obj(), acc))
}
/// `Pos.all pred p`: `pred` holds at every coordinate.
#[lean_obj::lean_export("Lean.SubExpr.Pos.all", boxed)]
pub fn pos_all(pred: Obj, p: Nat) -> bool {
    let pred = lean_obj::closure::Closure::from_obj(pred);
    coords(&p)
        .into_iter()
        .rev()
        .all(|c| pred.apply1(c.into_obj()).unbox() != Some(0))
}
/// `Pos.ofStringCoord s`.
#[lean_obj::lean_export("_private.Lean.SubExpr.0.Lean.SubExpr.Pos.ofStringCoord", boxed)]
pub fn of_string_coord(s: &LString) -> lean_types::init::prelude::Except<LString, Nat> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match s.as_str() {
        "0" => Except::ok(Nat::small(0)),
        "1" => Except::ok(Nat::small(1)),
        "2" => Except::ok(Nat::small(2)),
        "3" => Except::ok(Nat::small(3)),
        c => Except::error(LString::new(&format!("Invalid coordinate {c}"))),
    }
}
/// `Pos.fromString? s`: `/` is the root, else `/`-separated coordinates after a leading `/`.
#[lean_obj::lean_export("Lean.SubExpr.Pos.fromString?")]
pub fn from_string_q(s: LString) -> lean_types::init::prelude::Except<LString, Nat> {
    use lean_types::init::prelude::{Except, ExceptApi};
    if s.as_str() == "/" {
        return Except::ok(root());
    }
    let parts: Vec<&str> = s.as_str().split('/').collect();
    if parts.first() != Some(&"") {
        return Except::error(LString::new(&format!("malformed [{}]", parts.join(", "))));
    }
    let mut p = root();
    for c in &parts[1..] {
        let n = match *c {
            "0" => 0,
            "1" => 1,
            "2" => 2,
            "3" => 3,
            c => return Except::error(LString::new(&format!("Invalid coordinate {c}"))),
        };
        p = push(&p, Nat::small(n));
    }
    Except::ok(p)
}

/// `def maxChildren := 4` (SubExpr.lean:29): a module constant, given its Rust value so the
/// module's initializer runs without the compiled original (spec 016).
#[lean_obj::lean_export("Lean.SubExpr.Pos.maxChildren", module = "Lean.SubExpr")]
pub fn max_children() -> lean_obj::Nat {
    lean_obj::Nat::small(4)
}

/// `def typeCoord : Nat := maxChildren - 1` (SubExpr.lean:33).
#[lean_obj::lean_export("Lean.SubExpr.Pos.typeCoord", module = "Lean.SubExpr")]
pub fn type_coord() -> lean_obj::Nat {
    lean_obj::Nat::small(3)
}

/// `instance : Inhabited Pos := ⟨root⟩` (SubExpr.lean:40): `Inhabited` is a one-field
/// structure, so the instance is `root` itself.
#[lean_obj::lean_export("Lean.SubExpr.Pos.instInhabited", module = "Lean.SubExpr")]
pub fn inst_inhabited() -> lean_obj::Nat {
    root()
}

/// `instance : EmptyCollection Pos := ⟨root⟩`: the instance is `root` itself, as above.
#[lean_obj::lean_export("Lean.SubExpr.Pos.instEmptyCollection", module = "Lean.SubExpr")]
pub fn inst_empty_collection() -> lean_obj::Nat {
    root()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_function_comp_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Function_comp" / 6;
        pap fn p_l_instordnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instOrdNat___lam__0___boxed" / 2;
        pap fn p_l_lean_subexpr_instfromjsonfvarid_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_instFromJsonFVarId___lam__0" / 1;
        pap fn p_l_lean_subexpr_insttojsonfvarid_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_instToJsonFVarId___lam__0" / 1;
        pap fn p_l_lean_subexpr_pos_instfromjson_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_Pos_instFromJson___lam__0" / 1;
        pap fn p_l_lean_subexpr_pos_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_Pos_instRepr___lam__0___boxed" / 2;
        pap fn p_l_lean_subexpr_pos_insttojson_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_Pos_instToJson___lam__0" / 1;
        pap fn p_l_lean_subexpr_pos_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SubExpr_Pos_toString___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.instFromJsonFVarId", module = "Lean.SubExpr")] pub c_l_lean_subexpr_instfromjsonfvarid "Lean.SubExpr.instFromJsonFVarId" = { c_l_lean_subexpr_instfromjsonfvarid_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_subexpr_instfromjsonfvarid_closed_0 "Lean.SubExpr.instFromJsonFVarId._closed_0" = { obj(p_l_lean_subexpr_instfromjsonfvarid_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.instFromJsonMVarId", module = "Lean.SubExpr")] pub c_l_lean_subexpr_instfromjsonmvarid "Lean.SubExpr.instFromJsonMVarId" = { c_l_lean_subexpr_instfromjsonfvarid_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.instToJsonFVarId", module = "Lean.SubExpr")] pub c_l_lean_subexpr_insttojsonfvarid "Lean.SubExpr.instToJsonFVarId" = { c_l_lean_subexpr_insttojsonfvarid_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_subexpr_insttojsonfvarid_closed_0 "Lean.SubExpr.instToJsonFVarId._closed_0" = { obj(p_l_lean_subexpr_insttojsonfvarid_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.instToJsonMVarId", module = "Lean.SubExpr")] pub c_l_lean_subexpr_insttojsonmvarid "Lean.SubExpr.instToJsonMVarId" = { c_l_lean_subexpr_insttojsonfvarid_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.Pos.instFromJson", module = "Lean.SubExpr")] pub c_l_lean_subexpr_pos_instfromjson "Lean.SubExpr.Pos.instFromJson" = { obj(p_l_lean_subexpr_pos_instfromjson_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.Pos.instOrd", module = "Lean.SubExpr")] pub c_l_lean_subexpr_pos_instord "Lean.SubExpr.Pos.instOrd" = { obj(p_l_instordnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.Pos.instRepr", module = "Lean.SubExpr")] pub c_l_lean_subexpr_pos_instrepr "Lean.SubExpr.Pos.instRepr" = { obj(p_l_lean_subexpr_pos_instrepr_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.Pos.instToJson", module = "Lean.SubExpr")] pub c_l_lean_subexpr_pos_insttojson "Lean.SubExpr.Pos.instToJson" = {
        let v1733_x_1 = c_l_lean_subexpr_pos_insttostring_closed_0();
        let v1733_x_2 = obj(p_l_lean_subexpr_pos_insttojson_lam_0_0());
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v1733_x_2.clone(), v1733_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.SubExpr.Pos.instToString", module = "Lean.SubExpr")] pub c_l_lean_subexpr_pos_insttostring "Lean.SubExpr.Pos.instToString" = { c_l_lean_subexpr_pos_insttostring_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_subexpr_pos_insttostring_closed_0 "Lean.SubExpr.Pos.instToString._closed_0" = { obj(p_l_lean_subexpr_pos_tostring_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "sub_expr/derived.rs"]
pub mod derived;
