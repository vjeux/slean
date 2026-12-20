//! Textual IR, identical to Lean's `toString` on IR declarations (port of
//! `src/Lean/Compiler/IR/Format.lean`, Lean v4.37.0).

use std::fmt::{self, Display, Write};

use crate::types::*;

impl Display for IrType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            IrType::Float => "float",
            IrType::Float32 => "float32",
            IrType::UInt8 => "u8",
            IrType::UInt16 => "u16",
            IrType::UInt32 => "u32",
            IrType::UInt64 => "u64",
            IrType::USize => "usize",
            IrType::Erased => "◾",
            IrType::Void => "void",
            IrType::Object => "obj",
            IrType::Tagged => "tagged",
            IrType::TObject => "tobj",
            IrType::Struct(_, tys) | IrType::Union(_, tys) => {
                f.write_str(if matches!(self, IrType::Struct(..)) {
                    "struct {"
                } else {
                    "union {"
                })?;
                for (i, t) in tys.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{t}")?;
                }
                return f.write_str("}");
            }
        };
        f.write_str(s)
    }
}

impl Display for Arg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Arg::Var(x) => write!(f, "x_{x}"),
            Arg::Erased => f.write_str("◾"),
        }
    }
}

/// `String.quote`.
pub fn quote(s: &str) -> String {
    let mut r = String::with_capacity(s.len() + 2);
    r.push('"');
    for c in s.chars() {
        match c {
            '\n' => r.push_str("\\n"),
            '\t' => r.push_str("\\t"),
            '\\' => r.push_str("\\\\"),
            '"' => r.push_str("\\\""),
            c if (c as u32) <= 31 || c == '\x7f' => {
                let _ = write!(r, "\\x{:02x}", c as u32);
            }
            c => r.push(c),
        }
    }
    r.push('"');
    r
}

impl Display for LitVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LitVal::Num(n) => write!(f, "{n}"),
            LitVal::Str(s) => f.write_str(&quote(s)),
            LitVal::ByteArray(b) => {
                f.write_str("b\"")?;
                for &x in b {
                    write!(f, "{x:02x}")?;
                }
                f.write_str("\"")
            }
        }
    }
}

impl Display for CtorInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ctor_{}", self.cidx)?;
        if self.usize > 0 || self.ssize > 0 {
            write!(f, ".{}.{}", self.usize, self.ssize)?;
        }
        if !self.name.is_anonymous() {
            write!(f, "[{}]", self.name)?;
        }
        Ok(())
    }
}

struct Args<'a>(&'a [Arg]);

impl Display for Args<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for a in self.0 {
            write!(f, " {a}")?;
        }
        Ok(())
    }
}

impl Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expr::Ctor(i, ys) => write!(f, "{i}{}", Args(ys)),
            Expr::Reset(n, x) => write!(f, "reset[{n}] x_{x}"),
            Expr::Reuse(x, i, u, ys) => {
                write!(
                    f,
                    "reuse{} x_{x} in {i}{}",
                    if *u { "!" } else { "" },
                    Args(ys)
                )
            }
            Expr::Proj(i, x) => write!(f, "proj[{i}] x_{x}"),
            Expr::UProj(i, x) => write!(f, "uproj[{i}] x_{x}"),
            Expr::SProj(n, o, x) => write!(f, "sproj[{n}, {o}] x_{x}"),
            Expr::Fap(c, ys) => write!(f, "{c}{}", Args(ys)),
            Expr::Pap(c, ys) => write!(f, "pap {c}{}", Args(ys)),
            Expr::Ap(x, ys) => write!(f, "app x_{x}{}", Args(ys)),
            Expr::Box(_, x) => write!(f, "box x_{x}"),
            Expr::Unbox(x) => write!(f, "unbox x_{x}"),
            Expr::Lit(v, _) => write!(f, "{v}"),
            Expr::IsShared(x) => write!(f, "isShared x_{x}"),
        }
    }
}

impl Display for Param {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "(x_{} : {}{})",
            self.x,
            if self.borrow { "@& " } else { "" },
            self.ty
        )
    }
}

fn params(ps: &[Param]) -> String {
    let mut s = String::new();
    for p in ps {
        let _ = write!(s, " {p}");
    }
    s
}

fn newline(out: &mut String, indent: usize) {
    out.push('\n');
    for _ in 0..indent {
        out.push(' ');
    }
}

fn rc_count(n: u32) -> String {
    if n != 1 {
        format!("[{n}]")
    } else {
        String::new()
    }
}

/// `formatFnBody` with indentation step 2, starting at column `indent`.
pub fn write_body(out: &mut String, b: &FnBody, indent: usize) {
    for instr in &b.instrs {
        match instr {
            Instr::Vdecl(x, ty, e) => {
                let _ = write!(out, "let x_{x} : {ty} := {e};");
            }
            Instr::Jdecl(j, xs, v) => {
                let _ = write!(out, "block_{j}{} :=", params(xs));
                newline(out, indent + 2);
                write_body(out, v, indent + 2);
                out.push(';');
            }
            Instr::Set(x, i, y) => {
                let _ = write!(out, "set x_{x}[{i}] := {y};");
            }
            Instr::USet(x, i, y) => {
                let _ = write!(out, "uset x_{x}[{i}] := x_{y};");
            }
            Instr::SSet(x, i, o, y, ty) => {
                let _ = write!(out, "sset x_{x}[{i}, {o}] : {ty} := x_{y};");
            }
            Instr::SetTag(x, c) => {
                let _ = write!(out, "setTag x_{x} := {c};");
            }
            Instr::Inc { x, n, .. } => {
                let _ = write!(out, "inc{} x_{x};", rc_count(*n));
            }
            Instr::Dec { x, n, .. } => {
                let _ = write!(out, "dec{} x_{x};", rc_count(*n));
            }
            Instr::Del(x) => {
                let _ = write!(out, "del x_{x};");
            }
        }
        newline(out, indent);
    }
    match &b.term {
        Terminal::Case { x, x_ty, alts, .. } => {
            let _ = write!(out, "case x_{x} : {x_ty} of");
            for alt in alts {
                newline(out, indent);
                match alt {
                    Alt::Ctor(i, b) => {
                        let _ = write!(out, "{} →", i.name);
                        newline(out, indent + 2);
                        write_body(out, b, indent + 2);
                    }
                    Alt::Default(b) => {
                        out.push_str("default →");
                        newline(out, indent + 2);
                        write_body(out, b, indent + 2);
                    }
                }
            }
        }
        Terminal::Jmp(j, ys) => {
            let _ = write!(out, "jmp block_{j}{}", Args(ys));
        }
        Terminal::Ret(x) => {
            let _ = write!(out, "ret {x}");
        }
        Terminal::Unreachable => out.push('⊥'),
    }
}

impl Display for FnBody {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = String::new();
        write_body(&mut s, self, 0);
        f.write_str(&s)
    }
}

impl Display for Decl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Decl::Fdecl {
                name,
                params: ps,
                ty,
                body,
                ..
            } => {
                let mut s = format!("def {name}{} : {ty} :=", params(ps));
                newline(&mut s, 2);
                write_body(&mut s, body, 2);
                f.write_str(&s)
            }
            Decl::Extern {
                name,
                params: ps,
                ty,
                ..
            } => write!(f, "extern {name}{} : {ty}", params(ps)),
        }
    }
}
