//! spec 015 FR24: which borrowed parameters of the functions a module compiles never escape the call:
//! the callee only reads the object (projections, `case`, scalar reads) or passes it on to
//! parameters that themselves never let it escape; it never `inc`s it, returns it, stores it in a
//! constructor, a partial application or another object, or hands it to an unknown closure or
//! function. An object passed only to such parameters is dead once the calls return, so its caller
//! may allocate it in its own stack frame (spec 015 FR25).
//!
//! The analysis is a greatest fixpoint over the functions compiled together: every borrowed
//! parameter starts out non-escaping and loses it at the first escaping use, until nothing
//! changes, so mutual recursion keeps what it can. A callee outside the set counts only if it is a
//! runtime primitive of the audited table [`PRIMITIVES`]; any other (another module's function, a
//! ported one whose code is Rust's, an extern) is taken to let every argument escape.

use crate::code::FxMap;
use std::sync::Arc;

use crate::name::Name;
use crate::types::{
    Arg, Callable, Decl, Expr, ExternEntry, FnBody, Instr, Signature, Terminal, VarId,
};

/// Runtime primitives (C names) whose borrowed object arguments never escape: they read them and
/// build any result anew (spec 015 FR24's audit: each is a `b_lean_obj_arg` in `lean.h` or
/// slean-rt-core, and its implementation neither retains nor stores it). Not `lean_array_get`:
/// out of bounds it returns its default value (its first argument, given a reference), so a
/// default value allocated in its caller's frame came back as a pointer into that frame, once
/// freed (alloc-proof's bug IR-1).
pub(super) const PRIMITIVES: &[&str] = &[
    "lean_nat_dec_eq",
    "lean_nat_dec_lt",
    "lean_nat_dec_le",
    "lean_nat_add",
    "lean_nat_sub",
    "lean_nat_mul",
    "lean_nat_div",
    "lean_nat_mod",
    "lean_nat_land",
    "lean_nat_lor",
    "lean_nat_lxor",
    "lean_nat_shiftl",
    "lean_nat_shiftr",
    "lean_nat_pow",
    "lean_nat_log2",
    "lean_int_dec_eq",
    "lean_int_dec_lt",
    "lean_int_dec_le",
    "lean_int_add",
    "lean_int_sub",
    "lean_int_mul",
    "lean_int_div",
    "lean_int_mod",
    "lean_string_dec_eq",
    "lean_string_dec_lt",
    "lean_string_hash",
    "lean_string_length",
    "lean_string_utf8_byte_size",
    "lean_string_utf8_get",
    "lean_string_utf8_at_end",
    "lean_array_get_size",
    "lean_array_size",
    "lean_array_fget",
    "lean_byte_array_size",
    "lean_byte_array_get",
    "lean_name_eq",
    "lean_usize_of_nat",
    "lean_uint64_of_nat",
    "lean_uint32_of_nat",
];

/// Per function compiled together, per parameter: whether it is borrowed and never escapes.
pub(crate) type Summary = FxMap<Name, Vec<bool>>;

/// The summary of `fns` (the functions compiled together); `callee` gives the signature of any
/// other function a body calls, for its extern names.
pub(crate) fn analyze(fns: &[Arc<Decl>], callee: &dyn Fn(&Name) -> Option<Signature>) -> Summary {
    let mut s: Summary = fns
        .iter()
        .filter_map(|d| match &**d {
            Decl::Fdecl { name, params, .. } => Some((
                name.clone(),
                params.iter().map(|p| p.borrow && p.ty.is_obj()).collect(),
            )),
            Decl::Extern { .. } => None,
        })
        .collect();
    loop {
        let mut changed = false;
        for d in fns {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            for (i, p) in params.iter().enumerate() {
                if s[name][i] && escapes(body, p.x, &s, callee) {
                    s.get_mut(name).unwrap()[i] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return s;
        }
    }
}

/// Whether argument `j` of a call of `f` may escape it.
pub(crate) fn arg_escapes(
    f: &Name,
    j: usize,
    s: &Summary,
    callee: &dyn Fn(&Name) -> Option<Signature>,
) -> bool {
    if let Some(ps) = s.get(f) {
        return !ps.get(j).copied().unwrap_or(false);
    }
    let Some(d) = callee(f) else {
        return true;
    };
    let Some(ext) = d.ext() else {
        return true;
    };
    if !d.params().get(j).is_some_and(|p| p.borrow) {
        return true;
    }
    let c = ext.iter().find_map(|e| match e {
        ExternEntry::Standard(_, c) | ExternEntry::Inline(_, c) => Some(c.as_str()),
        _ => None,
    });
    !c.is_some_and(|c| PRIMITIVES.contains(&c))
}

/// Whether `b` lets the variable `x` escape.
fn escapes(b: &FnBody, x: VarId, s: &Summary, callee: &dyn Fn(&Name) -> Option<Signature>) -> bool {
    let is_x = |a: &Arg| *a == Arg::Var(x);
    for i in &b.instrs {
        let esc = match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Fap(f, args) => args
                    .iter()
                    .enumerate()
                    .any(|(j, a)| is_x(a) && arg_escapes(f, j, s, callee)),
                Expr::Ctor(_, args) | Expr::Pap(_, args) => args.iter().any(is_x),
                Expr::Reuse(y, _, _, args) | Expr::Ap(y, args) => *y == x || args.iter().any(is_x),
                Expr::Reset(_, y) | Expr::Box(_, y) => *y == x,
                // an object in its caller's frame has no count (its header's 0, as a persistent
                // object's): `isShared` would read it shared where the heap object was not
                Expr::IsShared(y) => *y == x,
                Expr::Proj(..)
                | Expr::UProj(..)
                | Expr::SProj(..)
                | Expr::Unbox(_)
                | Expr::Lit(..) => false,
            },
            Instr::Jdecl(_, _, jb) => escapes(jb, x, s, callee),
            Instr::Set(y, _, a) => *y == x || is_x(a),
            Instr::SetTag(y, _)
            | Instr::Del(y)
            | Instr::Inc { x: y, .. }
            | Instr::Dec { x: y, .. }
            | Instr::USet(y, ..)
            | Instr::SSet(y, ..) => *y == x,
        };
        if esc {
            return true;
        }
    }
    match &b.term {
        Terminal::Case { alts, .. } => alts.iter().any(|a| escapes(a.body(), x, s, callee)),
        Terminal::Ret(a) => is_x(a),
        Terminal::Jmp(_, args) => args.iter().any(is_x),
        Terminal::Unreachable => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo, IrType, Param};

    fn f(name: &str, borrow: bool, instrs: Vec<Instr>, term: Terminal) -> Arc<Decl> {
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(name),
            params: vec![Param {
                x: 1,
                borrow,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        })
    }

    fn ok(s: &Summary, name: &str) -> bool {
        s[&Name::from_dotted(name)][0]
    }

    /// spec 015 FR24: reading a borrowed parameter (a projection, a `case`) keeps it non-escaping;
    /// an `inc`, a return, a constructor's field, a partial application, a closure call and an
    /// owned parameter do not.
    #[test]
    fn direct_uses_decide_escape() {
        let proj = Instr::Vdecl(2, IrType::Object, Expr::Proj(0, 1));
        let inc2 = Instr::Inc {
            x: 2,
            n: 1,
            check: true,
            persistent: false,
        };
        let ret2 = Terminal::Ret(Arg::Var(2));
        let fns = vec![
            // Returns a field it took (the field escapes, not the parameter).
            f(
                "M.read",
                true,
                vec![proj.clone(), inc2.clone()],
                ret2.clone(),
            ),
            f(
                "M.inc",
                true,
                vec![Instr::Inc {
                    x: 1,
                    n: 1,
                    check: true,
                    persistent: false,
                }],
                Terminal::Ret(Arg::Var(1)),
            ),
            f(
                "M.store",
                true,
                vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ctor(
                        CtorInfo {
                            name: Name::from_dotted("Box.mk"),
                            cidx: 0,
                            size: 1,
                            usize: 0,
                            ssize: 0,
                        },
                        vec![Arg::Var(1)],
                    ),
                )],
                ret2.clone(),
            ),
            f(
                "M.pap",
                true,
                vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Pap(Name::from_dotted("M.read"), vec![Arg::Var(1)]),
                )],
                ret2.clone(),
            ),
            f(
                "M.apply",
                true,
                vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ap(1, vec![Arg::Erased]),
                )],
                ret2.clone(),
            ),
            f("M.owned", false, vec![proj], ret2),
        ];
        let s = analyze(&fns, &|_: &Name| None);
        assert!(ok(&s, "M.read"));
        for n in ["M.inc", "M.store", "M.pap", "M.apply", "M.owned"] {
            assert!(!ok(&s, n), "{n}");
        }
    }

    /// spec 015 FR24: passing a parameter on keeps it non-escaping only if the callee's parameter
    /// does not escape (transitively, through mutual recursion), and never through an unknown
    /// function.
    #[test]
    fn calls_pass_escape_on() {
        let call = |g: &str| {
            Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted(g), vec![Arg::Var(1)]),
            )
        };
        let ret2 = Terminal::Ret(Arg::Var(2));
        let fns = vec![
            f("M.a", true, vec![call("M.b")], ret2.clone()),
            f("M.b", true, vec![call("M.a")], ret2.clone()),
            f("M.c", true, vec![call("M.d")], ret2.clone()),
            f(
                "M.d",
                true,
                vec![Instr::Inc {
                    x: 1,
                    n: 1,
                    check: true,
                    persistent: false,
                }],
                Terminal::Ret(Arg::Var(1)),
            ),
            f("M.e", true, vec![call("Other.f")], ret2),
        ];
        let s = analyze(&fns, &|_: &Name| None);
        assert!(
            ok(&s, "M.a") && ok(&s, "M.b"),
            "mutual recursion that only reads"
        );
        assert!(!ok(&s, "M.c"), "transitive inc");
        assert!(!ok(&s, "M.e"), "an unknown callee");
    }

    /// spec 015 FR24: the default value given to `Array.get!` (`lean_array_get`, which returns it
    /// out of bounds) and a variable `isShared` reads escape, so neither is allocated in its
    /// caller's frame; an array given to `lean_array_fget`, a primitive, does not (alloc-proof's
    /// bug IR-1: a default value in the caller's frame came back to it as a dangling pointer, and
    /// `isShared` read a frame's object as shared).
    #[test]
    fn array_get_defaults_and_is_shared_reads_escape() {
        let ext = |name: &str, c: &str| {
            Signature::new(Arc::new(Decl::Extern {
                name: Name::from_dotted(name),
                params: (0..3)
                    .map(|i| Param {
                        x: 10 + i,
                        borrow: true,
                        ty: IrType::Object,
                    })
                    .collect(),
                ty: IrType::Object,
                ext: vec![ExternEntry::Standard(Name::from_dotted("all"), c.into())],
            }))
        };
        let callee = move |n: &Name| match n.to_string().as_str() {
            "Array.get!Internal" => Some(ext("Array.get!Internal", "lean_array_get")),
            "Array.get" => Some(ext("Array.get", "lean_array_fget")),
            _ => None,
        };
        let call = |g: &str| {
            Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(
                    Name::from_dotted(g),
                    vec![Arg::Var(1), Arg::Erased, Arg::Erased],
                ),
            )
        };
        let ret2 = Terminal::Ret(Arg::Var(2));
        let fns = vec![
            f(
                "M.getD",
                true,
                vec![call("Array.get!Internal")],
                ret2.clone(),
            ),
            f("M.fget", true, vec![call("Array.get")], ret2.clone()),
            f(
                "M.shared",
                true,
                vec![Instr::Vdecl(2, IrType::UInt8, Expr::IsShared(1))],
                ret2,
            ),
        ];
        let s = analyze(&fns, &callee);
        assert!(
            !ok(&s, "M.getD"),
            "the default value lean_array_get returns"
        );
        assert!(!ok(&s, "M.shared"), "a variable isShared reads");
        assert!(ok(&s, "M.fget"), "an array lean_array_fget reads");
    }
}
