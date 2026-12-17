//! Port of `Lean.Compiler.LCNF.Probing` (`src/Lean/Compiler/LCNF/Probing.lean`): probes that
//! collect data about the declarations a pass sees (`Probe α β := Array α → CompilerM (Array
//! β)`), and the pass that traces a probe's result (`Probe.toPass`).

use crate::compiler::lcnf::basic::alt_code;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Cases, Code, CodeView, Decl, DeclApi, DeclValueView, FunDecl, LetDecl, LetValue, Purity,
};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Array.qsort as lt lo hi`.
    fn array_qsort(as_: Obj, lt: Obj, lo: Obj, hi: Obj) -> Obj = "l_Array_qsort___redArg";
    /// `Std.HashMap.emptyWithCapacity capacity`.
    fn hash_map_empty_with_capacity(capacity: &Obj) -> Obj = "l_Std_HashMap_emptyWithCapacity___redArg";
    /// `Std.DHashMap.Internal.Raw₀.Const.get? m a` over `BEq` and `Hashable` instances.
    fn hash_map_get_q(beq: Obj, hash: Obj, m: &Obj, a: Obj) -> Obj = "l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg";
    /// `Std.DHashMap.Internal.Raw₀.insert m a b` over `BEq` and `Hashable` instances.
    fn hash_map_insert(beq: Obj, hash: Obj, m: Obj, a: Obj, b: Obj) -> Obj = "l_Std_DHashMap_Internal_Raw_u2080_insert___redArg";
    /// `Std.HashMap.toArray m`.
    fn hash_map_to_array(m: Obj) -> Obj = "l_Std_HashMap_toArray___redArg";
    /// `List.toString` over a `ToString` instance.
    fn list_to_string(inst: Obj, l: Obj) -> Obj = "l_List_toString___redArg";
}

fn call(m: &mut CompilerM<'_>, f: &Obj, args: Vec<Obj>) -> Res<Obj> {
    Closure::from_obj(f.clone())
        .call(m, args)
        .map_err(Exception::from_obj)
}

fn call_bool(m: &mut CompilerM<'_>, f: &Obj, args: Vec<Obj>) -> Res<bool> {
    Ok(call(m, f, args)?.unbox() == Some(1))
}

/// `Probe.map f`: `data.mapM f`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.map", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn map(m: &mut CompilerM<'_>, f: Obj, data: LArray<Obj>) -> Res<LArray<Obj>> {
    let mut out = Vec::with_capacity(data.len());
    for x in data.iter() {
        out.push(call(m, &f, vec![x.clone()])?);
    }
    Ok(LArray::from_vec(out))
}

/// `Probe.filter f`: `data.filterM f`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filter", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn filter(m: &mut CompilerM<'_>, f: Obj, data: LArray<Obj>) -> Res<LArray<Obj>> {
    let mut out = Vec::new();
    for x in data.iter() {
        if call_bool(m, &f, vec![x.clone()])? {
            out.push(x.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

/// `Array.qsort as lt` with its default bounds `0` and `as.size - 1`.
fn qsort(data: Obj, lt: Obj) -> Obj {
    let n = LArray::<Obj>::cast_ref(&data).len() as u64;
    array_qsort(
        data,
        lt,
        Nat::from_u64(0).into_obj(),
        Nat::from_u64(n.saturating_sub(1)).into_obj(),
    )
}

/// `Probe.sorted`: `data.qsort (· < ·)`, the `DecidableLT` instance deciding `<`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.sorted", erased = [0], boxed, red_arg(x3, x4, void), red_arg_boxed, types(x1 = "&lean_types::init::prelude::Inhabited<lean_obj::Obj>", x2 = "lean_types::init::prelude::LT<lean_obj::Obj>"))]
pub fn sorted(
    _m: &mut CompilerM<'_>,
    _inh: &impl Value,
    _lt: impl Value,
    dec_lt: Obj,
    data: LArray<Obj>,
) -> Res<LArray<Obj>> {
    Ok(LArray::from_obj(qsort(data.into_obj(), dec_lt)))
}

/// `Probe.sortedBySize pu`: each declaration with its size, by size and then by name. The order
/// is total on declarations of distinct names, so any sort gives Lean's.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.sortedBySize", boxed, red_arg(x0, x1, void), red_arg_boxed, repr(x0 = u8))]
pub fn sorted_by_size(
    _m: &mut CompilerM<'_>,
    _pu: Purity,
    decls: LArray<Decl>,
) -> Res<LArray<Prod<Nat, Decl>>> {
    let mut v: Vec<(Nat, Decl)> = decls
        .iter()
        .map(|d| {
            (
                crate::compiler::lcnf::basic_ports::entries::decl_size(_pu, d),
                d.clone(),
            )
        })
        .collect();
    v.sort_by(|(s1, d1), (s2, d2)| {
        if s1 == s2 {
            if crate::data::data::name::lt(d1.to_signature().name(), d2.to_signature().name()) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::lt(
                d2.to_signature().name(),
                d1.to_signature().name(),
            ) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        } else if s1 < s2 {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        }
    });
    Ok(LArray::from_vec(
        v.into_iter().map(|(s, d)| Prod::new(s, d)).collect(),
    ))
}

/// `Probe.countUnique`: each distinct value with its number of occurrences, in the order of the
/// `Std.HashMap` that counts them (its `toArray`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.countUnique", erased = [0], boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, types(x1 = "&lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>", x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::Hashable<lean_obj::Obj>"))]
pub fn count_unique(
    _m: &mut CompilerM<'_>,
    _to_string: &impl Value,
    beq: impl Value,
    hash: impl Value,
    data: LArray<Obj>,
) -> Res<LArray<Prod<Obj, Nat>>> {
    let (beq, hash) = (beq.into_obj(), hash.into_obj());
    let mut map = hash_map_empty_with_capacity(&Nat::from_u64(data.len() as u64).into_obj());
    for d in data.iter() {
        let count = match hash_map_get_q(beq.clone(), hash.clone(), &map, d.clone()).ctor() {
            Some(c) => Nat::cast_ref(c.field(0)).add(&Nat::from_u64(1)),
            None => Nat::from_u64(1),
        };
        map = hash_map_insert(beq.clone(), hash.clone(), map, d.clone(), count.into_obj());
    }
    Ok(LArray::from_obj(hash_map_to_array(map)))
}

/// `Probe.countUniqueSorted`: `countUnique`, sorted by the counts (Lean's `qsort`, whose order
/// of equal counts this keeps).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.countUniqueSorted", erased = [0], boxed, red_arg(x2, x3, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, types(x1 = "&lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>", x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::Hashable<lean_obj::Obj>", x4 = "&lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn count_unique_sorted(
    m: &mut CompilerM<'_>,
    to_string: &impl Value,
    beq: impl Value,
    hash: impl Value,
    _inh: &impl Value,
    data: LArray<Obj>,
) -> Res<LArray<Prod<Obj, Nat>>> {
    let counted = count_unique(m, to_string, beq, hash, data)?;
    let lt = Closure::from_fn(2, |a| {
        let snd = |o: &Obj| Nat::cast_ref(o.ctor().expect("a pair").field(1)).clone();
        Obj::boxed(usize::from(snd(&a[0]) < snd(&a[1])))
    })
    .into_obj();
    Ok(LArray::from_obj(qsort(counted.into_obj(), lt)))
}

/// `k`, the continuation of a code that has one (`let`, `fun`, `jp` and the impure updates).
fn cont<'a>(c: &'a CodeView<'a>) -> Option<&'a Code> {
    match c {
        CodeView::Let { k, .. }
        | CodeView::Fun { k, .. }
        | CodeView::Jp { k, .. }
        | CodeView::Oset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Del { k, .. } => Some(k),
        _ => None,
    }
}

/// `getLetValues.go`: the values of `code`'s `let`s, in order.
fn let_values(code: &Code, out: &mut Vec<LetValue>) {
    let mut code = code.clone();
    loop {
        let next = match code.view() {
            CodeView::Let { decl, k } => {
                out.push(decl.value().clone());
                k.clone()
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                let_values(decl.value(), out);
                k.clone()
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    let_values(alt_code(alt), out);
                }
                return;
            }
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => return,
            v => cont(&v).expect("an update with a continuation").clone(),
        };
        code = next;
    }
}

/// `getJps.go`: `code`'s join points, each before those in its body.
fn jps(code: &Code, out: &mut Vec<FunDecl>) {
    let mut code = code.clone();
    loop {
        let next = match code.view() {
            CodeView::Let { k, .. } => k.clone(),
            CodeView::Fun { decl, k } => {
                jps(decl.value(), out);
                k.clone()
            }
            CodeView::Jp { decl, k } => {
                out.push(decl.clone());
                jps(decl.value(), out);
                k.clone()
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    jps(alt_code(alt), out);
                }
                return;
            }
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => return,
            v => cont(&v).expect("an update with a continuation").clone(),
        };
        code = next;
    }
}

/// `decl.value.forCodeM f` over the declarations.
fn for_codes(decls: &LArray<Decl>, mut f: impl FnMut(&Code)) {
    for d in decls.iter() {
        if let DeclValueView::Code { code } = d.value().view() {
            f(code);
        }
    }
}

/// `Probe.getLetValues pu`: the values of every `let` of the declarations, in order.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.getLetValues", boxed, repr(x0 = u8))]
pub fn get_let_values(
    _m: &mut CompilerM<'_>,
    _pu: Purity,
    decls: &LArray<Decl>,
) -> Res<LArray<LetValue>> {
    let mut out = Vec::new();
    for_codes(decls, |c| let_values(c, &mut out));
    Ok(LArray::from_vec(out))
}

/// `Probe.getJps pu`: every join point of the declarations.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.getJps", boxed, repr(x0 = u8))]
pub fn get_jps(_m: &mut CompilerM<'_>, _pu: Purity, decls: &LArray<Decl>) -> Res<LArray<FunDecl>> {
    let mut out = Vec::new();
    for_codes(decls, |c| jps(c, &mut out));
    Ok(LArray::from_vec(out))
}

/// What a `filterBy*` probe's `go` tests at each kind of code; `None` descends as the others do.
enum Hit<'a> {
    Let(&'a LetDecl),
    Fun(&'a FunDecl),
    Jp(&'a FunDecl),
    Cases(&'a Cases),
    Jmp(
        &'a FVarId,
        &'a LArray<lean_types::lean::compiler::lcnf::basic::Arg>,
    ),
    Return(&'a FVarId),
    Unreach(&'a Expr),
}

/// The kinds of code a probe's `f` is called at.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Let,
    Fun,
    Jp,
    FunDecl,
    Cases,
    Jmp,
    Return,
    Unreach,
}

/// `filterBy<kind>.go f code`: whether `f` holds at some code of that kind in `code`, the
/// first ones first: `f` at the code itself, then a local function's body, then the
/// continuation; the alternatives of `cases` left to right (`anyM`).
fn go(kind: Kind, f: &Obj, code: &Code, m: &mut CompilerM<'_>) -> Res<bool> {
    let mut code = code.clone();
    loop {
        let v = code.view();
        let hit = match &v {
            CodeView::Let { decl, .. } if kind == Kind::Let => Some(Hit::Let(decl)),
            CodeView::Fun { decl, .. } if kind == Kind::Fun || kind == Kind::FunDecl => {
                Some(Hit::Fun(decl))
            }
            CodeView::Jp { decl, .. } if kind == Kind::Jp || kind == Kind::FunDecl => {
                Some(Hit::Jp(decl))
            }
            CodeView::Cases { cases } if kind == Kind::Cases => Some(Hit::Cases(cases)),
            CodeView::Jmp { fvar_id, args } if kind == Kind::Jmp => Some(Hit::Jmp(fvar_id, args)),
            CodeView::Return { fvar_id } if kind == Kind::Return => Some(Hit::Return(fvar_id)),
            CodeView::Unreach { r#type } if kind == Kind::Unreach => Some(Hit::Unreach(r#type)),
            _ => None,
        };
        let found = match hit {
            Some(Hit::Let(d)) => call_bool(m, f, vec![d.clone().into_obj()])?,
            Some(Hit::Fun(d) | Hit::Jp(d)) => call_bool(m, f, vec![d.clone().into_obj()])?,
            Some(Hit::Cases(cs)) => call_bool(m, f, vec![cs.clone().into_obj()])?,
            Some(Hit::Jmp(fv, args)) => {
                return call_bool(m, f, vec![fv.clone().into_obj(), args.clone().into_obj()]);
            }
            Some(Hit::Return(fv)) => return call_bool(m, f, vec![fv.clone().into_obj()]),
            Some(Hit::Unreach(t)) => return call_bool(m, f, vec![t.clone().into_obj()]),
            None => false,
        };
        if found {
            return Ok(true);
        }
        let next = match v {
            CodeView::Jp { k, .. } if kind == Kind::Fun => k.clone(),
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                if go(kind, f, decl.value(), m)? {
                    return Ok(true);
                }
                k.clone()
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    if go(kind, f, alt_code(alt), m)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => {
                return Ok(false);
            }
            v => cont(&v).expect("a code with a continuation").clone(),
        };
        code = next;
    }
}

/// `filter (·.value.isCodeAndM go)`.
fn filter_by(
    kind: Kind,
    f: &Obj,
    decls: &LArray<Decl>,
    m: &mut CompilerM<'_>,
) -> Res<LArray<Decl>> {
    let mut out = Vec::new();
    for d in decls.iter() {
        let keep = match d.value().view() {
            DeclValueView::Code { code } => go(kind, f, code, m)?,
            DeclValueView::Extern { .. } => false,
        };
        if keep {
            out.push(d.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

macro_rules! filter_by {
    ($(#[$probe_lean:meta])* $probe:ident, $(#[$go_lean:meta])* $go:ident, $kind:ident, $doc:literal) => {
        #[doc = concat!("`Probe.", $doc, " pu f`: the declarations with code where `f` holds somewhere.")]
        $(#[$probe_lean])* pub fn $probe(m: &mut CompilerM<'_>, _pu: Purity, f: Obj, decls: &LArray<Decl>) -> Res<LArray<Decl>> {
            filter_by(Kind::$kind, &f, decls, m)
        }

        #[doc = concat!("`Probe.", $doc, ".go f code`.")]
        $(#[$go_lean])* pub fn $go(m: &mut CompilerM<'_>, _pu: Purity, f: Obj, code: Code) -> Res<bool> {
            go(Kind::$kind, &f, &code, m)
        }
    };
}

filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByLet", boxed, repr(x0 = u8))]
    filter_by_let,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByLet.go", boxed, repr(x0 = u8))]
    filter_by_let_go,
    Let,
    "filterByLet"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByFun", boxed, repr(x0 = u8))]
    filter_by_fun,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByFun.go", boxed, repr(x0 = u8))]
    filter_by_fun_go,
    Fun,
    "filterByFun"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByJp", boxed, repr(x0 = u8))]
    filter_by_jp,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByJp.go", boxed, repr(x0 = u8))]
    filter_by_jp_go,
    Jp,
    "filterByJp"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByFunDecl", boxed, repr(x0 = u8))]
    filter_by_fun_decl,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByFunDecl.go", boxed, repr(x0 = u8))]
    filter_by_fun_decl_go,
    FunDecl,
    "filterByFunDecl"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByCases", boxed, repr(x0 = u8))]
    filter_by_cases,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByCases.go", boxed, repr(x0 = u8))]
    filter_by_cases_go,
    Cases,
    "filterByCases"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByJmp", boxed, repr(x0 = u8))]
    filter_by_jmp,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByJmp.go", boxed, repr(x0 = u8))]
    filter_by_jmp_go,
    Jmp,
    "filterByJmp"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByReturn", boxed, repr(x0 = u8))]
    filter_by_return,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByReturn.go", boxed, repr(x0 = u8))]
    filter_by_return_go,
    Return,
    "filterByReturn"
);
filter_by!(
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.filterByUnreach", boxed, repr(x0 = u8))]
    filter_by_unreach,
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.filterByUnreach.go", boxed, repr(x0 = u8))]
    filter_by_unreach_go,
    Unreach,
    "filterByUnreach"
);

/// `Probe.declNames pu`: the declarations' names.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.declNames", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn decl_names(_m: &mut CompilerM<'_>, _pu: Purity, decls: LArray<Decl>) -> Res<LArray<Name>> {
    Ok(LArray::from_vec(
        decls
            .iter()
            .map(|d| d.to_signature().name().clone())
            .collect(),
    ))
}

/// `Probe.toString`: each value through the `ToString` instance.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.toString", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(x1 = "lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>"))]
pub fn to_string(
    _m: &mut CompilerM<'_>,
    inst: impl Value,
    data: LArray<Obj>,
) -> Res<LArray<LString>> {
    let f = Closure::from_obj(inst.into_obj());
    Ok(LArray::from_vec(
        data.iter()
            .map(|x| LString::from_obj(f.apply1(x.clone())))
            .collect(),
    ))
}

/// `Probe.count`: `#[data.size]`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.count", erased = [0], boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn count(_m: &mut CompilerM<'_>, data: &LArray<Obj>) -> Res<LArray<Nat>> {
    Ok(LArray::from_vec(vec![Nat::from_u64(data.len() as u64)]))
}

/// `Probe.sum`: `#[data.foldl (· + ·) 0]`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Probe.sum",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn sum(_m: &mut CompilerM<'_>, data: LArray<Nat>) -> Res<LArray<Nat>> {
    Ok(LArray::from_vec(vec![
        data.iter().fold(Nat::from_u64(0), |a, b| a.add(b)),
    ]))
}

/// `data[lo...hi]` (`Array.extract`, the bounds clamped to the size).
fn extract(data: &LArray<Obj>, lo: usize, hi: usize) -> LArray<Obj> {
    let hi = hi.min(data.len());
    LArray::from_vec(
        data.iter()
            .skip(lo)
            .take(hi.saturating_sub(lo))
            .cloned()
            .collect(),
    )
}

fn to_usize(n: &Nat) -> usize {
    n.to_u64()
        .map_or(usize::MAX, |v| usize::try_from(v).unwrap_or(usize::MAX))
}

/// `Probe.tail n`: `data[(data.size - n)...*]`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.tail", erased = [0], boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
pub fn tail(_m: &mut CompilerM<'_>, n: &Nat, data: LArray<Obj>) -> Res<LArray<Obj>> {
    let lo = data.len().saturating_sub(to_usize(n));
    Ok(extract(&data, lo, data.len()))
}

/// `Probe.head n`: `data[*...n]`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.head", erased = [0], boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn head(_m: &mut CompilerM<'_>, n: Nat, data: LArray<Obj>) -> Res<LArray<Obj>> {
    Ok(extract(&data, 0, to_usize(&n)))
}

lean_obj::import! {
    /// `Probe.toPass`'s `run` (its lambda, over the probe and the `ToString` instance; the other
    /// fixed arguments are the compiled code's monad instances, which the port does not use).
    pap fn to_pass_run_pap(probe: Obj, a: Obj, inst: Obj, b: Obj, c: Obj, d: Obj, e: Obj) -> Closure = "l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed" / 13;
}

/// `Probe.toPass phase probe`: the pass `probe` at `phase`, which runs the probe on the
/// declarations, traces its result (`trace[Compiler.probe] s!"{res}"`) and keeps them.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Probe.toPass", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed, repr(x2 = u8), types(x1 = "lean_types::init::data::to_string::basic::ToString<lean_obj::Obj>"))]
pub fn to_pass(inst: impl Value, phase: Phase, probe: Obj) -> Pass {
    let b = || Obj::boxed(0);
    let run = to_pass_run_pap(probe, b(), inst.into_obj(), b(), b(), b(), b()).into_obj();
    let name = Name::str(Name::anonymous(), LString::new("probe"));
    Pass::mk(Nat::from_u64(0), phase, phase, false, name, run)
}

/// `Probe.toPass`'s `run decls`: the probe's result traced under `Compiler.probe` (`s!"{res}"`:
/// `#` and the list's `toString`), then the declarations unchanged.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Probe.toPass._redArg._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn to_pass_run(
    m: &mut CompilerM<'_>,
    probe: Obj,
    _a: Obj,
    inst: Obj,
    _b: Obj,
    _c: Obj,
    _d: Obj,
    _e: Obj,
    decls: Obj,
) -> Res<Obj> {
    let res = call(m, &probe, vec![decls.clone()])?;
    let cls = Name::str(
        Name::str(Name::anonymous(), LString::new("Compiler")),
        LString::new("probe"),
    );
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &cls) {
        let list = slean_rt_std::array::array_to_list(LArray::<Obj>::from_obj(res));
        let s = LString::from_obj(list_to_string(inst, list.into_obj()));
        let text = LString::new(&format!("#{}", s.as_str()));
        let msg = crate::core::rt::message::of_format(
            lean_types::init::data::format::basic::Format::text(text),
        );
        crate::core::rt::trace::add_trace(
            &mut crate::compiler::lcnf::compiler_m::CompilerTrace(m),
            &cls,
            msg,
        )?;
    }
    Ok(decls)
}

lean_obj::import! {
    fn st_ref_take(r: &Obj) -> Obj = "lean_st_ref_take";
    fn st_ref_put(r: &Obj, v: Obj) -> Obj = "lean_st_ref_put";
}

type StRef<T> = lean_types::init::system::st::Ref<Obj, T>;

/// Appends what `f` collects to the array in the cell (`StateRefT (Array α) CompilerM`).
fn push_all<T: Value>(st: &StRef<LArray<T>>, f: impl FnOnce(&mut Vec<T>)) {
    let mut out: Vec<T> = LArray::<T>::from_obj(st_ref_take(st.as_obj()))
        .iter()
        .cloned()
        .collect();
    f(&mut out);
    st_ref_put(st.as_obj(), LArray::from_vec(out).into_obj());
}

/// `getLetValues.go code`: the values of `code`'s `let`s appended to the state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.getLetValues.go", io, boxed, repr(x0 = u8), types(x3 = "&lean_types::lean::compiler::lcnf::compiler_m::Context", x4 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::compiler::lcnf::compiler_m::State>", x5 = "&lean_types::lean::core_m::Context", x6 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::core_m::State>"))]
pub fn get_let_values_go(
    _pu: Purity,
    code: Code,
    st: &StRef<LArray<LetValue>>,
    _c: &impl Value,
    _s: &impl Value,
    _cc: &impl Value,
    _cs: &impl Value,
) -> Res<()> {
    push_all(st, |out| let_values(&code, out));
    Ok(())
}

/// `getLetValues.start decls`: `go` on each declaration's code.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.getLetValues.start", io, boxed, repr(x0 = u8), types(x3 = "&lean_types::lean::compiler::lcnf::compiler_m::Context", x4 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::compiler::lcnf::compiler_m::State>", x5 = "&lean_types::lean::core_m::Context", x6 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::core_m::State>"))]
pub fn get_let_values_start(
    _pu: Purity,
    decls: &LArray<Decl>,
    st: &StRef<LArray<LetValue>>,
    _c: &impl Value,
    _s: &impl Value,
    _cc: &impl Value,
    _cs: &impl Value,
) -> Res<()> {
    push_all(st, |out| for_codes(decls, |c| let_values(c, out)));
    Ok(())
}

/// `getJps.go code`: `code`'s join points appended to the state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.getJps.go", io, boxed, repr(x0 = u8), types(x3 = "&lean_types::lean::compiler::lcnf::compiler_m::Context", x4 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::compiler::lcnf::compiler_m::State>", x5 = "&lean_types::lean::core_m::Context", x6 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::core_m::State>"))]
pub fn get_jps_go(
    _pu: Purity,
    code: Code,
    st: &StRef<LArray<FunDecl>>,
    _c: &impl Value,
    _s: &impl Value,
    _cc: &impl Value,
    _cs: &impl Value,
) -> Res<()> {
    push_all(st, |out| jps(&code, out));
    Ok(())
}

/// `getJps.start decls`: `go` on each declaration's code.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Probing.0.Lean.Compiler.LCNF.Probe.getJps.start", io, boxed, repr(x0 = u8), types(x3 = "&lean_types::lean::compiler::lcnf::compiler_m::Context", x4 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::compiler::lcnf::compiler_m::State>", x5 = "&lean_types::lean::core_m::Context", x6 = "&lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::core_m::State>"))]
pub fn get_jps_start(
    _pu: Purity,
    decls: &LArray<Decl>,
    st: &StRef<LArray<FunDecl>>,
    _c: &impl Value,
    _s: &impl Value,
    _cc: &impl Value,
    _cs: &impl Value,
) -> Res<()> {
    push_all(st, |out| for_codes(decls, |c| jps(c, out)));
    Ok(())
}
