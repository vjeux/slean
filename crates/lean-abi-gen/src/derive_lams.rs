//! The lambdas of derived `Inhabited` defaults with function fields (spec 002 FR17).
//!
//! lean-derive's kernel-term translation (derive_default.rs) has no closures: such a default
//! (`TagAttribute`'s, whose extension's `addImportedFn` is `fun _ => throw default`) is left out
//! and named in its crate's `derived-left-out.txt`, from which spec 016 FR46 generates its closed
//! term, closures over the compiled lambdas `<default>._lam_N` included. This module writes each
//! such lambda as a Rust function from its IR, when its body is straight-line: constructors,
//! literals, boxed scalars, constants and parameters, returned.
//!
//! A closed term (`…._closed_N`) the body reads is built here too, once (a `LeanLazy` static
//! from its own straight-line IR): compiled code's closed terms of a ported declaration are
//! globals nothing defines once their module is Rust's. Other constants are read from their
//! globals, which their modules' initializers define.

use slean_ir::name::Name;
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Terminal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

/// The Rust type of a value of IR type `ty`, `None` for a type a lambda's function can't have.
fn rust_ty(ty: &IrType) -> Option<&'static str> {
    Some(match ty {
        IrType::Object | IrType::TObject | IrType::Tagged => "lean_obj::Obj",
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        _ => return None,
    })
}

fn is_obj(ty: &IrType) -> bool {
    matches!(ty, IrType::Object | IrType::TObject | IrType::Tagged)
}

/// How a variable of a body is held: an owned object, a borrowed parameter, or a scalar.
#[derive(Clone, Copy, PartialEq)]
enum Held {
    Owned,
    Borrowed,
    Scalar,
}

/// The static a closed constant's C symbol is read through.
pub fn global_ident(sym: &str) -> String {
    format!("G_{}", sym.to_ascii_uppercase())
}

/// The static a closed term built here is held in.
fn closed_ident(sym: &str) -> String {
    format!("K_{}", sym.to_ascii_uppercase())
}

/// Whether `c` is a closed term compiled code extracted (`f._closed_N`, `f._lam_0._closed_N`).
fn is_closed(c: &Name) -> bool {
    c.to_string()
        .rsplit('.')
        .next()
        .is_some_and(|l| l.starts_with("_closed_"))
}

/// Whether the variable `v` is read by a statement other than the `skip`th, or by `ret`.
fn uses(lines: &[String], ret: &str, v: &str, skip: usize) -> bool {
    lines
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != skip)
        .map(|(_, l)| l.as_str())
        .chain(std::iter::once(ret))
        .any(|l| {
            l.match_indices(v).any(|(i, _)| {
                !l[i + v.len()..].starts_with(|c: char| c.is_ascii_digit())
                    && !l[..i].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
            })
        })
}

/// The lambdas of one crate: their functions, the globals they read and the closed terms they
/// build. `lookup` gives a declaration's IR by name (a closed term may be another module's).
pub struct Lams<'a> {
    lookup: &'a dyn Fn(&Name) -> Option<Decl>,
    /// Whether a name is an environment constant (its module's initializer sets its global); a
    /// nullary declaration that is not (`f._closed_N`, `f._redArg`) is built here.
    is_constant: &'a dyn Fn(&Name) -> bool,
    /// The closures built over compiled functions: their `lean_obj::import!` `pap` lines.
    pub paps: BTreeMap<String, String>,
    /// How deep calls are inlined now (a bound: straight-line bodies only call further down).
    depth: u32,
    /// The C symbols read through `lean_obj::global!` statics.
    pub globals: BTreeSet<String>,
    /// The closed terms built here: C symbol -> their `LeanLazy` static.
    pub statics: BTreeMap<String, String>,
}

impl<'a> Lams<'a> {
    pub fn new(
        lookup: &'a dyn Fn(&Name) -> Option<Decl>,
        is_constant: &'a dyn Fn(&Name) -> bool,
    ) -> Self {
        Lams {
            lookup,
            is_constant,
            paps: BTreeMap::new(),
            depth: 0,
            globals: BTreeSet::new(),
            statics: BTreeMap::new(),
        }
    }

    /// The Rust function `f` for `decl`, a lambda's IR declaration, or why its body (or a closed
    /// term it reads) is not one this module writes; on failure nothing is recorded.
    pub fn lambda_fn(&mut self, decl: &Decl, f: &str, typed: bool) -> Result<String, String> {
        let saved = (
            self.globals.clone(),
            self.statics.clone(),
            self.paps.clone(),
        );
        let r = self.lambda_fn_inner(decl, f, typed);
        if r.is_err() {
            (self.globals, self.statics, self.paps) = saved;
        }
        r
    }

    /// [`Self::lambda_fn`]'s work. A `typed` function is an environment constant's (an instance
    /// of a parametric type, its default): the glue gives it typed views, so its object
    /// parameters are generic over `lean_obj::Value` (its result is an object, which the glue
    /// converts).
    fn lambda_fn_inner(&mut self, decl: &Decl, f: &str, typed: bool) -> Result<String, String> {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            ..
        } = decl
        else {
            return Err("not a function declaration".into());
        };
        let ret_ty = rust_ty(ty)
            .ok_or_else(|| format!("{name}: returns a {ty:?}"))?
            .to_string();
        let mut held: HashMap<u32, Held> = HashMap::new();
        let mut sig = Vec::new();
        let mut generics = Vec::new();
        let mut views = Vec::new();
        for p in params {
            // The world token and erased arguments have no Rust parameter.
            if matches!(p.ty, IrType::Void | IrType::Erased) {
                continue;
            }
            let t = rust_ty(&p.ty).ok_or_else(|| format!("{name}: a {:?} parameter", p.ty))?;
            let t = if typed && is_obj(&p.ty) {
                let g = format!("A{}", p.x);
                views.push(if p.borrow {
                    format!(
                        "let x_{0}: &lean_obj::Obj = lean_obj::Value::as_obj(x_{0});",
                        p.x
                    )
                } else {
                    format!(
                        "let x_{0}: lean_obj::Obj = lean_obj::Value::into_obj(x_{0});",
                        p.x
                    )
                });
                generics.push(format!("{g}: lean_obj::Value"));
                g
            } else {
                t.to_string()
            };
            let (h, t) = match (is_obj(&p.ty), p.borrow) {
                (true, true) => (Held::Borrowed, format!("&{t}")),
                (true, false) => (Held::Owned, t),
                (false, _) => (Held::Scalar, t),
            };
            held.insert(p.x, h);
            sig.push(format!("x_{}: {t}", p.x));
        }
        let (mut lines, ret) = self.body(name, body, held)?;
        // A parameter the body never reads is `_x_N` (a closure ignores most of its own), with
        // no view.
        let used = |s: &str| {
            uses(
                &lines,
                &ret,
                s.split(':').next().unwrap_or_default(),
                usize::MAX,
            )
        };
        let views: Vec<String> = views
            .into_iter()
            .filter(|l| used(l.strip_prefix("let ").unwrap_or_default()))
            .collect();
        let sig: Vec<String> = sig
            .into_iter()
            .map(|s| if used(&s) { s } else { format!("_{s}") })
            .collect();
        lines.splice(0..0, views);
        let mut src = String::new();
        let what = if typed {
            "a derived instance of a parametric type"
        } else {
            "a derived default's closure"
        };
        let _ = writeln!(src, "/// `{name}`: {what} (its IR, straight-line).");
        let generics = if generics.is_empty() {
            String::new()
        } else {
            format!("<{}>", generics.join(", "))
        };
        let _ = writeln!(
            src,
            "pub fn {f}{generics}({}) -> {ret_ty} {{",
            sig.join(", ")
        );
        for l in &lines {
            let _ = writeln!(src, "    {l}");
        }
        let _ = writeln!(src, "    {ret}\n}}");
        Ok(src)
    }

    /// The Rust expression of the nullary declaration `c` (a closed term, a `_redArg` of
    /// erased arguments only): a `LeanLazy` static built from its IR.
    fn closed(&mut self, c: &Name) -> Result<String, String> {
        let sym = c.mangle("l_");
        let k = closed_ident(&sym);
        if !self.statics.contains_key(&sym) {
            let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
            let Decl::Fdecl {
                params, ty, body, ..
            } = &d
            else {
                return Err(format!("{c}: not a definition"));
            };
            if params.iter().any(|p| p.ty != IrType::Erased) || !is_obj(ty) {
                return Err(format!("{c}: not an object constant"));
            }
            // Erased arguments only (`f._redArg ◾`): the value is closed all the same.
            let held = params.iter().map(|p| (p.x, Held::Owned)).collect();
            let (mut lines, ret) = self.body(c, body, held)?;
            let erased: Vec<String> = params
                .iter()
                .map(|p| format!("x_{}", p.x))
                .filter(|v| uses(&lines, &ret, v, usize::MAX))
                .map(|v| format!("let {v}: lean_obj::Obj = lean_obj::Obj::boxed(0);"))
                .collect();
            lines.splice(0..0, erased);
            let mut s = String::new();
            let _ = writeln!(s, "/// `{c}`, a closed term the lambdas read, built once.");
            let _ = writeln!(
                s,
                "static {k}: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {{"
            );
            for l in &lines {
                let _ = writeln!(s, "    {l}");
            }
            let _ = writeln!(s, "    {ret}\n}});");
            self.statics.insert(sym, s);
        }
        Ok(format!("{k}.get().clone()"))
    }

    /// The Rust expression of the call `c args` of an auxiliary declaration: its straight-line
    /// body in a block, its parameters bound to the arguments.
    fn inline(
        &mut self,
        c: &Name,
        args: &[Arg],
        caller: &HashMap<u32, Held>,
    ) -> Result<String, String> {
        let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
        let Decl::Fdecl { params, body, .. } = &d else {
            return Err(format!("{c}: not a definition"));
        };
        if params.len() != args.len() || self.depth > 8 {
            return Err(format!("{c}: a call not inlined"));
        }
        let mut held = HashMap::new();
        let mut binds = Vec::new();
        for (p, a) in params.iter().zip(args) {
            let t = rust_ty(&p.ty).unwrap_or("lean_obj::Obj");
            let v = match a {
                Arg::Erased => "lean_obj::Obj::boxed(0)".to_string(),
                Arg::Var(x) => match caller.get(x) {
                    Some(Held::Owned | Held::Borrowed) if is_obj(&p.ty) => format!("x_{x}.clone()"),
                    Some(Held::Scalar) if !is_obj(&p.ty) => format!("x_{x}"),
                    _ => return Err(format!("{c}: argument x_{x}")),
                },
            };
            let h = if is_obj(&p.ty) || matches!(p.ty, IrType::Erased) {
                Held::Owned
            } else {
                Held::Scalar
            };
            held.insert(p.x, h);
            binds.push((format!("x_{}", p.x), t, v));
        }
        self.depth += 1;
        let r = self.body(c, body, held);
        self.depth -= 1;
        let (lines, ret) = r?;
        let used: Vec<_> = binds
            .into_iter()
            .filter(|(v, _, _)| uses(&lines, &ret, v, usize::MAX))
            .collect();
        let bind = if used.is_empty() {
            String::new()
        } else {
            let vs: Vec<&str> = used.iter().map(|(v, _, _)| v.as_str()).collect();
            let ts: Vec<&str> = used.iter().map(|(_, t, _)| *t).collect();
            let es: Vec<&str> = used.iter().map(|(_, _, e)| e.as_str()).collect();
            // A tuple, so that every argument is read before a parameter shadows it.
            format!(
                "let ({},): ({},) = ({},); ",
                vs.join(", "),
                ts.join(", "),
                es.join(", ")
            )
        };
        Ok(format!("{{ {bind}{} {ret} }}", lines.join(" ")))
    }

    /// A straight-line body's statements and its returned expression.
    fn body(
        &mut self,
        name: &Name,
        body: &FnBody,
        mut held: HashMap<u32, Held>,
    ) -> Result<(Vec<String>, String), String> {
        // The object fields of each constructor the body allocates (`sset`'s offsets count them).
        let mut ctor_objs: HashMap<u32, u32> = HashMap::new();
        let mut lines = Vec::new();
        let obj = |x: u32, held: &HashMap<u32, Held>| -> Result<String, String> {
            match held.get(&x) {
                Some(Held::Owned | Held::Borrowed) => Ok(format!("x_{x}.clone()")),
                Some(Held::Scalar) => Err(format!("x_{x}: a scalar where an object goes")),
                None => Err(format!("x_{x}: not in scope")),
            }
        };
        let arg = |a: &Arg, held: &HashMap<u32, Held>| match a {
            Arg::Var(x) => obj(*x, held),
            Arg::Erased => Ok("lean_obj::Obj::boxed(0)".to_string()),
        };
        for i in &body.instrs {
            match i {
                Instr::Vdecl(x, ty, e) => {
                    let t = rust_ty(ty).ok_or_else(|| format!("{name}: a {ty:?} variable"))?;
                    let v = match e {
                        Expr::Ctor(info, _) if !info.is_ref() => {
                            format!("lean_obj::Obj::boxed({})", info.cidx)
                        }
                        Expr::Ctor(info, args) => {
                            if args.len() != info.size as usize {
                                return Err(format!(
                                    "{name}: {} built from other fields",
                                    info.name
                                ));
                            }
                            let fs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            ctor_objs.insert(*x, info.size);
                            format!(
                                "lean_obj::Obj::new_ctor({}, [{}], {}).finish()",
                                info.cidx,
                                fs.join(", "),
                                8 * info.usize + info.ssize
                            )
                        }
                        Expr::Lit(LitVal::Num(n), _) => {
                            let n = n
                                .to_u64()
                                .ok_or_else(|| format!("{name}: a big number literal"))?;
                            match ty {
                                IrType::Tagged => format!("lean_obj::Obj::boxed({n})"),
                                IrType::Object | IrType::TObject => format!(
                                    "lean_obj::Value::into_obj(lean_obj::Nat::from_u64({n}))"
                                ),
                                _ => format!("{n}{t}"),
                            }
                        }
                        Expr::Lit(LitVal::Str(s), _) => {
                            format!("lean_obj::Value::into_obj(lean_obj::LString::new({s:?}))")
                        }
                        // A closed term or another nullary auxiliary declaration, built here;
                        // an environment constant is a global its module's initializer sets (an
                        // instance, a default).
                        Expr::Fap(c, args) if args.is_empty() => {
                            if is_closed(c) || !(self.is_constant)(c) {
                                self.closed(c)?
                            } else {
                                let sym = c.mangle("l_");
                                let v = format!("{}.get().clone()", global_ident(&sym));
                                self.globals.insert(sym);
                                v
                            }
                        }
                        // A closure over a compiled function (its boxed version when it has
                        // one, as compiled code allocates it), over the arguments given.
                        Expr::Pap(c, args) => {
                            let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
                            let Decl::Fdecl { params, ty, .. } = &d else {
                                return Err(format!("{c}: not a definition"));
                            };
                            let sym = c.mangle("l_");
                            let boxed = params.len() > 16
                                || (!params.is_empty()
                                    && (!is_obj(ty)
                                        || params.iter().any(|p| p.borrow || !is_obj(&p.ty))));
                            let target = if boxed { format!("{sym}___boxed") } else { sym };
                            // Snake case: one underscore between words.
                            let words: Vec<String> = target
                                .to_ascii_lowercase()
                                .split('_')
                                .filter(|w| !w.is_empty())
                                .map(str::to_string)
                                .collect();
                            let ident = format!("pap_{}_{}", words.join("_"), args.len());
                            let ps: Vec<String> = (0..args.len())
                                .map(|i| format!("a{i}: lean_obj::Obj"))
                                .collect();
                            self.paps.insert(
                                ident.clone(),
                                format!(
                                    "    pap fn {ident}({}) -> lean_obj::closure::Closure = {target:?} / {};\n",
                                    ps.join(", "),
                                    params.len()
                                ),
                            );
                            let vs: Vec<String> = args
                                .iter()
                                .map(|a| arg(a, &held))
                                .collect::<Result<_, _>>()?;
                            format!("lean_obj::Value::into_obj({ident}({}))", vs.join(", "))
                        }
                        // A call of an auxiliary declaration (`default._redArg inst`), not an
                        // environment constant: closed when its arguments are all erased, else
                        // its straight-line body inline over the arguments.
                        Expr::Fap(c, args) if !(self.is_constant)(c) => {
                            let closed = if args.iter().all(|a| matches!(a, Arg::Erased)) {
                                self.closed(c).ok()
                            } else {
                                None
                            };
                            match closed {
                                Some(v) => v,
                                None => self.inline(c, args, &held)?,
                            }
                        }
                        // `#[]` of any capacity (`Array.mkEmpty ◾ 0`).
                        Expr::Fap(c, args)
                            if matches!(
                                c.to_string().as_str(),
                                "Array.mkEmpty" | "Array.emptyWithCapacity"
                            ) && args.len() == 2 =>
                        {
                            "lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new())"
                                .to_string()
                        }
                        Expr::Box(_, y) if held.get(y) == Some(&Held::Scalar) => {
                            format!("lean_obj::Obj::boxed(x_{y} as usize)")
                        }
                        e => return Err(format!("{name}: {e:?}")),
                    };
                    let h = if is_obj(ty) {
                        Held::Owned
                    } else {
                        Held::Scalar
                    };
                    held.insert(*x, h);
                    let m = if body
                        .instrs
                        .iter()
                        .any(|i| matches!(i, Instr::SSet(y, ..) if y == x))
                    {
                        "mut "
                    } else {
                        ""
                    };
                    lines.push(format!("let {m}x_{x}: {t} = {v};"));
                }
                Instr::SSet(x, n, off, y, ty) => {
                    let objs = *ctor_objs
                        .get(x)
                        .ok_or_else(|| format!("{name}: sset on a value not built here"))?;
                    let set = match ty {
                        IrType::UInt8 => "set_u8",
                        IrType::UInt16 => "set_u16",
                        IrType::UInt32 => "set_u32",
                        IrType::UInt64 => "set_u64",
                        IrType::Float => "set_f64",
                        IrType::Float32 => "set_f32",
                        _ => return Err(format!("{name}: sset of a {ty:?}")),
                    };
                    let at = 8 * (n - objs) + off;
                    lines.push(format!(
                        "x_{x}.make_mut().expect(\"a new constructor\").{set}({at}, x_{y});"
                    ));
                }
                // Reference counts are Rust's: every use above clones.
                Instr::Inc { .. } | Instr::Dec { .. } => {}
                i => return Err(format!("{name}: {i:?}")),
            }
        }
        let ret = match &body.term {
            Terminal::Ret(Arg::Var(x)) => match held.get(x) {
                Some(Held::Owned) | Some(Held::Scalar) => format!("x_{x}"),
                Some(Held::Borrowed) => format!("x_{x}.clone()"),
                None => return Err(format!("{name}: returns x_{x}, not in scope")),
            },
            Terminal::Ret(Arg::Erased) => "lean_obj::Obj::boxed(0)".into(),
            t => return Err(format!("{name}: ends in {t:?}")),
        };
        // A local nothing reads (`#[]`'s capacity) is `_x_N`.
        let lines = lines
            .iter()
            .enumerate()
            .map(|(i, l)| {
                let decl = l
                    .strip_prefix("let ")
                    .map(|r| r.strip_prefix("mut ").unwrap_or(r));
                match decl.and_then(|r| r.split(':').next()) {
                    Some(v) if !uses(&lines, &ret, v, i) => l.replacen(v, &format!("_{v}"), 1),
                    _ => l.clone(),
                }
            })
            .collect();
        Ok((lines, ret))
    }

    /// The statics of the crate's lambdas: the closed terms built here and the
    /// `lean_obj::global!` reads of the other constants.
    pub fn statics_block(&self) -> String {
        let mut s: String = self.statics.values().cloned().collect();
        if !self.paps.is_empty() {
            s.push_str("lean_obj::import! {\n");
            for p in self.paps.values() {
                s.push_str(p);
            }
            s.push_str("}\n");
        }
        if !self.globals.is_empty() {
            s.push_str("lean_obj::global! {\n");
            for sym in &self.globals {
                let _ = writeln!(
                    s,
                    "    /// The constant `{sym}`.\n    pub static {}: lean_obj::Obj = {sym:?};",
                    global_ident(sym)
                );
            }
            s.push_str("}\n");
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_ir::types::{CtorInfo, DeclInfo, FnBody, LitObj, Param};

    fn fdecl(name: &str, params: Vec<Param>, instrs: Vec<Instr>, term: Terminal) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty: IrType::Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        }
    }

    fn decl(params: Vec<Param>, instrs: Vec<Instr>, term: Terminal) -> Decl {
        fdecl("Lean.instInhabitedX.default._lam_0", params, instrs, term)
    }

    fn p(x: u32, borrow: bool, ty: IrType) -> Param {
        Param { x, borrow, ty }
    }

    fn ctor(name: &str, cidx: u32, size: u32, ssize: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize,
        }
    }

    /// spec 002 FR17: a derived default's closure `fun _ _ => throw default` in `EIO` is its IR:
    /// `EST.Out.error` of its closed `IO.userError`, which is built here from its own IR (a
    /// string literal under a constructor), not read from a global no module defines; the world
    /// parameter is dropped, the unread ones are `_x_N`.
    #[test]
    fn closure_returning_an_error_of_a_closed_term() {
        let closed1 = fdecl(
            "Lean.instInhabitedX.default._lam_0._closed_1",
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedX.default._lam_0._closed_0"),
                        vec![],
                    ),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ctor(ctor("IO.Error.userError", 18, 1, 0), vec![Arg::Var(1)]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        let closed0 = fdecl(
            "Lean.instInhabitedX.default._lam_0._closed_0",
            vec![],
            vec![Instr::Vdecl(
                1,
                IrType::Object,
                Expr::Lit(LitVal::Str("oops".into()), LitObj(0)),
            )],
            Terminal::Ret(Arg::Var(1)),
        );
        let lookup = move |n: &Name| {
            [closed0.clone(), closed1.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![
                p(1, true, IrType::Object),
                p(2, true, IrType::Object),
                p(3, false, IrType::Void),
            ],
            vec![
                Instr::Vdecl(
                    4,
                    IrType::TObject,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedX.default._lam_0._closed_1"),
                        vec![],
                    ),
                ),
                Instr::Inc {
                    x: 4,
                    n: 1,
                    check: true,
                    persistent: false,
                },
                Instr::Vdecl(
                    5,
                    IrType::Object,
                    Expr::Ctor(ctor("EST.Out.error", 1, 1, 0), vec![Arg::Var(4)]),
                ),
            ],
            Terminal::Ret(Arg::Var(5)),
        );
        let src = lams.lambda_fn(&d, "x_lam_0", false).expect("straight-line");
        assert!(src.contains(
            "pub fn x_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {"
        ));
        assert!(src.contains(
            "let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDX_DEFAULT___LAM__0___CLOSED__1.get().clone();"
        ));
        assert!(src.contains(
            "let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();"
        ));
        assert!(lams.globals.is_empty());
        let statics = lams.statics_block();
        assert!(statics.contains("static K_L_LEAN_INSTINHABITEDX_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj>"));
        assert!(statics.contains("lean_obj::LString::new(\"oops\")"));
        assert!(statics.contains("lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish()"));
    }

    /// spec 002 FR17: a structure with a scalar field (`Simp.Result`'s `cache := true`) is built,
    /// then its scalar set at the IR's offset past the object fields; a borrowed parameter that
    /// is returned is cloned; a constant that is no closed term is read from its global.
    #[test]
    fn closure_building_a_structure_with_a_scalar() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![p(1, false, IrType::Object)],
            vec![
                Instr::Vdecl(
                    2,
                    IrType::UInt8,
                    Expr::Lit(LitVal::Num(slean_ir::types::Nat::Small(1)), LitObj(0)),
                ),
                Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Ctor(
                        ctor("Lean.Meta.Simp.Result.mk", 0, 2, 1),
                        vec![Arg::Var(1), Arg::Erased],
                    ),
                ),
                Instr::SSet(3, 2, 0, 2, IrType::UInt8),
                Instr::Vdecl(
                    4,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Lean.instInhabitedMessageData.default"),
                        vec![],
                    ),
                ),
            ],
            Terminal::Ret(Arg::Var(3)),
        );
        let src = lams.lambda_fn(&d, "f", false).expect("straight-line");
        assert!(src.contains("let x_2: u8 = 1u8;"));
        assert!(src.contains("let mut x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), lean_obj::Obj::boxed(0)], 1).finish();"));
        assert!(src.contains("x_3.make_mut().expect(\"a new constructor\").set_u8(0, x_2);"));
        assert_eq!(
            lams.globals.iter().cloned().collect::<Vec<_>>(),
            ["l_Lean_instInhabitedMessageData_default"]
        );
        let identity = decl(
            vec![p(1, true, IrType::TObject), p(2, true, IrType::TObject)],
            vec![],
            Terminal::Ret(Arg::Var(1)),
        );
        let src = lams
            .lambda_fn(&identity, "g", false)
            .expect("straight-line");
        assert!(src.contains("    x_1.clone()\n}"));
    }

    /// spec 002 FR17: a derived instance of a parametric type (`instInhabitedEnvExtension (σ)`)
    /// is its IR: its erased parameter has no Rust parameter, its result is generic for the
    /// glue's typed view, and the closed term it reads (over `default._redArg`, a nullary
    /// auxiliary declaration, not a constant) is built here, closures over compiled lambdas
    /// included (`pap` of the boxed version a world-token lambda has).
    #[test]
    fn parametric_instance_with_a_closure_field() {
        let lam = Decl::Fdecl {
            name: Name::from_dotted("Lean.instX.default._redArg._lam_0"),
            params: vec![p(1, false, IrType::Void)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Erased),
            },
            info: DeclInfo::default(),
        };
        let red = fdecl(
            "Lean.instX.default._redArg",
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Pap(
                        Name::from_dotted("Lean.instX.default._redArg._lam_0"),
                        vec![],
                    ),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Ctor(ctor("Lean.X.mk", 0, 1, 0), vec![Arg::Var(1)]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        let closed = fdecl(
            "Lean.instX.default._closed_0",
            vec![],
            vec![Instr::Vdecl(
                1,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.instX.default._redArg"), vec![]),
            )],
            Terminal::Ret(Arg::Var(1)),
        );
        let lookup = move |n: &Name| {
            [lam.clone(), red.clone(), closed.clone()]
                .into_iter()
                .find(|d| matches!(d, Decl::Fdecl { name, .. } if name == n))
        };
        let constant = |n: &Name| !n.to_string().contains("_redArg");
        let mut lams = Lams::new(&lookup, &constant);
        let inst = fdecl(
            "Lean.instX",
            vec![p(1, false, IrType::Erased)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.instX.default._closed_0"), vec![]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        let src = lams
            .lambda_fn(&inst, "inst_x", true)
            .expect("straight-line");
        assert!(src.contains("pub fn inst_x() -> lean_obj::Obj {"));
        let statics = lams.statics_block();
        assert!(statics.contains("static K_L_LEAN_INSTX_DEFAULT___REDARG:"));
        assert!(statics.contains("K_L_LEAN_INSTX_DEFAULT___REDARG.get().clone()"));
        assert!(statics.contains(
            "pap fn pap_l_lean_instx_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = \"l_Lean_instX_default___redArg___lam__0___boxed\" / 1;"
        ));
        assert!(lams.globals.is_empty());
    }

    /// spec 002 FR17: a body with a call, or reading a closed term with no IR, is refused (its
    /// lambda stays compiled) and records nothing.
    #[test]
    fn closure_with_a_call_is_refused() {
        let lookup = |_: &Name| None;
        let constant = |_: &Name| true;
        let mut lams = Lams::new(&lookup, &constant);
        let d = decl(
            vec![p(1, false, IrType::Object)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.f"), vec![Arg::Var(1)]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        assert!(lams.lambda_fn(&d, "f", false).is_err());
        let d = decl(
            vec![],
            vec![
                Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Lean.g"), vec![]),
                ),
                Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Lean.f._closed_0"), vec![]),
                ),
            ],
            Terminal::Ret(Arg::Var(2)),
        );
        assert!(lams.lambda_fn(&d, "h", false).is_err());
        assert!(lams.globals.is_empty() && lams.statics.is_empty());
    }
}
