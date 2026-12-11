//! Port of `Lean.Compiler.IR.Format` (`src/Lean/Compiler/IR/Format.lean`): the IR's text form
//! (`trace.compiler.ir.*`, `toString` of declarations and bodies), as `Std.Format` trees built as
//! Lean builds them and pretty-printed by Lean's `Format.pretty`. The `ToFormat`/`ToString`
//! instances stay Lean's (they close over these functions).

use crate::compiler::ir::basic::{jp_idx, var_idx};
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::ir::basic::{
    Alt, AltView, Arg, ArgView, CtorInfo, Decl, DeclView, Expr, ExprView, FnBody, FnBodyView,
    IRType, IRTypeView, JoinPointId, LitVal, LitValView, Param, VarId,
};

/// `Std.Format.text s` (a string coerced to a format).
fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

/// `f ++ g` on formats.
fn app(f: Format, g: Format) -> Format {
    Format::append(f, g)
}

/// `a ++ b ++ ...` from the left.
fn cat(fs: impl IntoIterator<Item = Format>) -> Format {
    let mut it = fs.into_iter();
    let first = it.next().unwrap_or_else(Format::nil);
    it.fold(first, app)
}

/// `Format.nest n f`.
fn nest(n: &Nat, f: Format) -> Format {
    Format::nest(n.to_int(), f)
}

/// `format (x : VarId)`: `x_<idx>`.
pub fn format_var_id(x: &VarId) -> Format {
    text(&format!("x_{}", var_idx(x)))
}

/// `format (j : JoinPointId)`: `block_<idx>`.
pub fn format_jp(j: &JoinPointId) -> Format {
    text(&format!("block_{}", jp_idx(j)))
}

/// `format (n : Nat)`.
fn format_nat(n: &Nat) -> Format {
    text(&n.to_string())
}

/// `format (n : Name)`: `n.toString`.
fn format_name(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}

/// `Lean.IR.formatArg` (private).
pub fn format_arg(a: &Arg) -> Format {
    match a.view() {
        ArgView::Var { id } => format_var_id(id),
        ArgView::Erased => text("◾"),
        ArgView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatArg` (owned argument).
pub fn format_arg_entry(a: Arg) -> Format {
    format_arg(&a)
}

/// `Lean.IR.formatArray` at `Arg`: ` a₁ a₂ ...`.
pub fn format_args(args: &LArray<Arg>) -> Format {
    args.iter()
        .fold(Format::nil(), |r, a| app(app(r, text(" ")), format_arg(a)))
}

/// `Lean.IR.formatLitVal` (private).
pub fn format_lit_val(v: &LitVal) -> Format {
    match v.view() {
        LitValView::Num { v } => format_nat(v),
        LitValView::Str { v } => {
            Format::text(lean_calls::init::data::repr::string_quote(v.clone()))
        }
        LitValView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatLitVal` (owned value).
pub fn format_lit_val_entry(v: LitVal) -> Format {
    format_lit_val(&v)
}

/// `Lean.IR.formatCtorInfo` (private): `ctor_<cidx>[.<usize>.<ssize>][[<name>]]`.
pub fn format_ctor_info(info: &CtorInfo) -> Format {
    let v = info.view();
    let mut r = app(text("ctor_"), format_nat(v.cidx));
    if !v.usize.is_zero() || !v.ssize.is_zero() {
        r = cat([
            r,
            text("."),
            format_nat(v.usize),
            text("."),
            format_nat(v.ssize),
        ]);
    }
    if !matches!(v.name.view(), NameView::Anonymous) {
        r = cat([r, text("["), format_name(v.name), text("]")]);
    }
    r
}

/// `Lean.IR.formatCtorInfo` (owned value).
pub fn format_ctor_info_entry(info: CtorInfo) -> Format {
    format_ctor_info(&info)
}

/// `Lean.IR.formatExpr` (private).
pub fn format_expr(e: &Expr) -> Format {
    match e.view() {
        ExprView::Ctor { i, ys } => app(format_ctor_info(i), format_args(ys)),
        ExprView::Reset { n, x } => {
            cat([text("reset["), format_nat(n), text("] "), format_var_id(x)])
        }
        ExprView::Reuse {
            x,
            i,
            updt_header,
            ys,
        } => cat([
            text("reuse"),
            text(if updt_header { "!" } else { "" }),
            text(" "),
            format_var_id(x),
            text(" in "),
            format_ctor_info(i),
            format_args(ys),
        ]),
        ExprView::Proj { i, x } => {
            cat([text("proj["), format_nat(i), text("] "), format_var_id(x)])
        }
        ExprView::Uproj { i, x } => {
            cat([text("uproj["), format_nat(i), text("] "), format_var_id(x)])
        }
        ExprView::Sproj { n, offset, x } => cat([
            text("sproj["),
            format_nat(n),
            text(", "),
            format_nat(offset),
            text("] "),
            format_var_id(x),
        ]),
        ExprView::Fap { c, ys } => app(format_name(c), format_args(ys)),
        ExprView::Pap { c, ys } => cat([text("pap "), format_name(c), format_args(ys)]),
        ExprView::Ap { x, ys } => cat([text("app "), format_var_id(x), format_args(ys)]),
        ExprView::Box { x, .. } => app(text("box "), format_var_id(x)),
        ExprView::Unbox { x } => app(text("unbox "), format_var_id(x)),
        ExprView::Lit { v } => format_lit_val(v),
        ExprView::IsShared { x } => app(text("isShared "), format_var_id(x)),
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatExpr` (owned expression).
pub fn format_expr_entry(e: Expr) -> Format {
    format_expr(&e)
}

/// `Format.joinSep tys.toList ", "` at `IRType` (a left fold: `a₁ ++ sep ++ a₂ ++ ...`).
fn join_sep_types(tys: &LArray<IRType>) -> Format {
    let mut r: Option<Format> = None;
    for t in tys.iter() {
        r = Some(match r {
            None => format_ir_type(t),
            Some(acc) => app(app(acc, text(", ")), format_ir_type(t)),
        });
    }
    r.unwrap_or_else(Format::nil)
}

/// `Lean.IR.formatIRType` (private).
pub fn format_ir_type(t: &IRType) -> Format {
    match t.view() {
        IRTypeView::Float => text("float"),
        IRTypeView::Float32 => text("float32"),
        IRTypeView::Uint8 => text("u8"),
        IRTypeView::Uint16 => text("u16"),
        IRTypeView::Uint32 => text("u32"),
        IRTypeView::Uint64 => text("u64"),
        IRTypeView::Usize => text("usize"),
        IRTypeView::Erased => text("◾"),
        IRTypeView::Void => text("void"),
        IRTypeView::Object => text("obj"),
        IRTypeView::Tagged => text("tagged"),
        IRTypeView::Tobject => text("tobj"),
        IRTypeView::Struct { types, .. } => app(
            text("struct "),
            lean_calls::init::data::format::basic::bracket(
                LString::new("{"),
                join_sep_types(types),
                LString::new("}"),
            ),
        ),
        IRTypeView::Union { types, .. } => app(
            text("union "),
            lean_calls::init::data::format::basic::bracket(
                LString::new("{"),
                join_sep_types(types),
                LString::new("}"),
            ),
        ),
        IRTypeView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatIRType` (owned type).
pub fn format_ir_type_entry(t: IRType) -> Format {
    format_ir_type(&t)
}

/// `Lean.IR.formatParam` (private): `(x : [@& ]ty)`.
pub fn format_param(p: &Param) -> Format {
    let v = p.view();
    cat([
        text("("),
        format_var_id(v.x),
        text(" : "),
        text(if v.borrow { "@& " } else { "" }),
        format_ir_type(v.ty),
        text(")"),
    ])
}

/// `Lean.IR.formatParam` (owned parameter).
pub fn format_param_entry(p: Param) -> Format {
    format_param(&p)
}

/// `Lean.IR.formatAlt` with a Rust body formatter.
fn format_alt_with(fmt: &mut dyn FnMut(&FnBody) -> Format, indent: &Nat, a: &Alt) -> Format {
    match a.view() {
        AltView::Ctor { info, b } => cat([
            format_name(info.view().name),
            text(" →"),
            nest(indent, app(Format::line(), fmt(b))),
        ]),
        AltView::Default { b } => app(text("default →"), nest(indent, app(Format::line(), fmt(b)))),
        AltView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatAlt`.
pub fn format_alt(fmt: Obj, indent: Nat, a: Alt) -> Format {
    let f = Closure::cast_ref(&fmt);
    format_alt_with(
        &mut |b| Format::from_obj(f.apply1(b.clone().into_obj())),
        &indent,
        &a,
    )
}

/// `Lean.IR.formatParams`.
pub fn format_params(ps: &LArray<Param>) -> Format {
    ps.iter().fold(Format::nil(), |r, p| {
        app(app(r, text(" ")), format_param(p))
    })
}

/// `"inc"`/`"dec"` and the count when it is not 1.
fn rc_head(op: &str, n: &Nat) -> Format {
    let count = if *n != Nat::small(1) {
        lean_calls::init::data::format::basic::sbracket(format_nat(n))
    } else {
        text("")
    };
    app(text(op), count)
}

/// `Lean.IR.formatFnBodyHead`: the instruction alone.
pub fn format_fn_body_head(b: &FnBody) -> Format {
    match b.view() {
        FnBodyView::Vdecl { x, ty, e, .. } => cat([
            text("let "),
            format_var_id(x),
            text(" : "),
            format_ir_type(ty),
            text(" := "),
            format_expr(e),
        ]),
        FnBodyView::Jdecl { j, xs, .. } => cat([format_jp(j), format_params(xs), text(" := ...")]),
        FnBodyView::Set { x, i, y, .. } => cat([
            text("set "),
            format_var_id(x),
            text("["),
            format_nat(i),
            text("] := "),
            format_arg(y),
        ]),
        FnBodyView::Uset { x, i, y, .. } => cat([
            text("uset "),
            format_var_id(x),
            text("["),
            format_nat(i),
            text("] := "),
            format_var_id(y),
        ]),
        FnBodyView::Sset {
            x,
            i,
            offset,
            y,
            ty,
            ..
        } => cat([
            text("sset "),
            format_var_id(x),
            text("["),
            format_nat(i),
            text(", "),
            format_nat(offset),
            text("] : "),
            format_ir_type(ty),
            text(" := "),
            format_var_id(y),
        ]),
        FnBodyView::SetTag { x, cidx, .. } => cat([
            text("setTag "),
            format_var_id(x),
            text(" := "),
            format_nat(cidx),
        ]),
        FnBodyView::Inc { x, n, .. } => cat([rc_head("inc", n), text(" "), format_var_id(x)]),
        FnBodyView::Dec { x, n, .. } => cat([rc_head("dec", n), text(" "), format_var_id(x)]),
        FnBodyView::Del { x, .. } => app(text("del "), format_var_id(x)),
        FnBodyView::Case { x, .. } => cat([text("case "), format_var_id(x), text(" of ...")]),
        FnBodyView::Jmp { j, ys } => cat([text("jmp "), format_jp(j), format_args(ys)]),
        FnBodyView::Ret { x } => app(text("ret "), format_arg(x)),
        FnBodyView::Unreachable => text("⊥"),
        FnBodyView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatFnBodyHead` (owned body).
pub fn format_fn_body_head_entry(b: FnBody) -> Format {
    format_fn_body_head(&b)
}

/// `Format.pretty f` with its defaults (width 120, no indentation, column 0).
pub fn pretty(f: Format) -> LString {
    lean_calls::init::data::format::basic::pretty(f, &Nat::small(120), Nat::small(0), Nat::small(0))
}

/// `Lean.IR.formatFnBodyHead'` (private, `@[export lean_ir_format_fn_body_head]`).
pub fn format_fn_body_head_prime(b: FnBody) -> LString {
    pretty(format_fn_body_head(&b))
}

/// `Lean.IR.formatFnBody.loop`: an instruction's format and its continuation's, as
/// `prefix ++ loop b`; built from the terminal back, so long bodies do not recurse.
fn format_fn_body_loop(indent: &Nat, b: &FnBody) -> Format {
    let mut prefixes: Vec<Format> = Vec::new();
    let mut b = b;
    let term = loop {
        let line_end = |f: Format| app(app(f, text(";")), Format::line());
        match b.view() {
            FnBodyView::Vdecl { x, ty, e, b: k } => {
                prefixes.push(line_end(cat([
                    text("let "),
                    format_var_id(x),
                    text(" : "),
                    format_ir_type(ty),
                    text(" := "),
                    format_expr(e),
                ])));
                b = k;
            }
            FnBodyView::Jdecl { j, xs, v, b: k } => {
                prefixes.push(line_end(cat([
                    format_jp(j),
                    format_params(xs),
                    text(" :="),
                    nest(indent, app(Format::line(), format_fn_body_loop(indent, v))),
                ])));
                b = k;
            }
            FnBodyView::Set { x, i, y, b: k } => {
                prefixes.push(line_end(cat([
                    text("set "),
                    format_var_id(x),
                    text("["),
                    format_nat(i),
                    text("] := "),
                    format_arg(y),
                ])));
                b = k;
            }
            FnBodyView::Uset { x, i, y, b: k } => {
                prefixes.push(line_end(cat([
                    text("uset "),
                    format_var_id(x),
                    text("["),
                    format_nat(i),
                    text("] := "),
                    format_var_id(y),
                ])));
                b = k;
            }
            FnBodyView::Sset {
                x,
                i,
                offset,
                y,
                ty,
                b: k,
            } => {
                prefixes.push(line_end(cat([
                    text("sset "),
                    format_var_id(x),
                    text("["),
                    format_nat(i),
                    text(", "),
                    format_nat(offset),
                    text("] : "),
                    format_ir_type(ty),
                    text(" := "),
                    format_var_id(y),
                ])));
                b = k;
            }
            FnBodyView::SetTag { x, cidx, b: k } => {
                prefixes.push(line_end(cat([
                    text("setTag "),
                    format_var_id(x),
                    text(" := "),
                    format_nat(cidx),
                ])));
                b = k;
            }
            FnBodyView::Inc { x, n, b: k, .. } => {
                prefixes.push(line_end(cat([
                    rc_head("inc", n),
                    text(" "),
                    format_var_id(x),
                ])));
                b = k;
            }
            FnBodyView::Dec { x, n, b: k, .. } => {
                prefixes.push(line_end(cat([
                    rc_head("dec", n),
                    text(" "),
                    format_var_id(x),
                ])));
                b = k;
            }
            FnBodyView::Del { x, b: k } => {
                prefixes.push(line_end(app(text("del "), format_var_id(x))));
                b = k;
            }
            FnBodyView::Case { x, x_type, cs, .. } => {
                let head = cat([
                    text("case "),
                    format_var_id(x),
                    text(" : "),
                    format_ir_type(x_type),
                    text(" of"),
                ]);
                break cs.iter().fold(head, |r, c| {
                    app(
                        app(r, Format::line()),
                        format_alt_with(&mut |b| format_fn_body_loop(indent, b), indent, c),
                    )
                });
            }
            FnBodyView::Jmp { j, ys } => break cat([text("jmp "), format_jp(j), format_args(ys)]),
            FnBodyView::Ret { x } => break app(text("ret "), format_arg(x)),
            FnBodyView::Unreachable => break text("⊥"),
            FnBodyView::_Phantom(..) => unreachable!(),
        }
    };
    prefixes.into_iter().rev().fold(term, |acc, p| app(p, acc))
}

/// `Lean.IR.formatFnBody`.
pub fn format_fn_body(fn_body: FnBody, indent: Nat) -> Format {
    format_fn_body_loop(&indent, &fn_body)
}

/// `Lean.IR.formatFnBody.loop` (private).
pub fn format_fn_body_loop_entry(indent: Nat, b: FnBody) -> Format {
    format_fn_body_loop(&indent, &b)
}

/// `Lean.IR.formatDecl`.
pub fn format_decl_ref(decl: &Decl, indent: &Nat) -> Format {
    match decl.view() {
        DeclView::Fdecl {
            f,
            xs,
            r#type,
            body,
            ..
        } => cat([
            text("def "),
            format_name(f),
            format_params(xs),
            text(" : "),
            format_ir_type(r#type),
            text(" :="),
            nest(
                indent,
                app(Format::line(), format_fn_body_loop(indent, body)),
            ),
        ]),
        DeclView::Extern { f, xs, r#type, .. } => cat([
            text("extern "),
            format_name(f),
            format_params(xs),
            text(" : "),
            format_ir_type(r#type),
        ]),
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.formatDecl`.
pub fn format_decl(decl: Decl, indent: Nat) -> Format {
    format_decl_ref(&decl, &indent)
}

/// `Lean.IR.declToString`: `(format d).pretty`.
pub fn decl_to_string(d: Decl) -> LString {
    pretty(format_decl_ref(&d, &Nat::small(2)))
}

#[allow(dead_code)]
fn _int(_: Int) {}
