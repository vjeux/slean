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

/// The lambdas of one crate: their functions, the globals they read and the closed terms they
/// build. `lookup` gives a declaration's IR by name (a closed term may be another module's).
pub struct Lams<'a> {
    lookup: &'a dyn Fn(&Name) -> Option<Decl>,
    /// The C symbols read through `lean_obj::global!` statics.
    pub globals: BTreeSet<String>,
    /// The closed terms built here: C symbol -> their `LeanLazy` static.
    pub statics: BTreeMap<String, String>,
}

impl<'a> Lams<'a> {
    pub fn new(lookup: &'a dyn Fn(&Name) -> Option<Decl>) -> Self {
        Lams {
            lookup,
            globals: BTreeSet::new(),
            statics: BTreeMap::new(),
        }
    }

    /// The Rust function `f` for `decl`, a lambda's IR declaration, or why its body (or a closed
    /// term it reads) is not one this module writes; on failure nothing is recorded.
    pub fn lambda_fn(&mut self, decl: &Decl, f: &str) -> Result<String, String> {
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
        let ret_ty = rust_ty(ty).ok_or_else(|| format!("{name}: returns a {ty:?}"))?;
        let mut held: HashMap<u32, Held> = HashMap::new();
        let mut sig = Vec::new();
        for p in params {
            if p.ty == IrType::Void {
                continue;
            }
            let t = rust_ty(&p.ty).ok_or_else(|| format!("{name}: a {:?} parameter", p.ty))?;
            let (h, t) = match (is_obj(&p.ty), p.borrow) {
                (true, true) => (Held::Borrowed, format!("&{t}")),
                (true, false) => (Held::Owned, t.to_string()),
                (false, _) => (Held::Scalar, t.to_string()),
            };
            held.insert(p.x, h);
            sig.push(format!("x_{}: {t}", p.x));
        }
        let (mut globals, mut statics) = (self.globals.clone(), self.statics.clone());
        let (lines, ret) = self.body(name, body, held, &mut globals, &mut statics)?;
        (self.globals, self.statics) = (globals, statics);
        // A parameter the body never reads is `_x_N` (a closure ignores most of its own).
        let body_text = format!("{} {ret}", lines.join(" "));
        let sig: Vec<String> = sig
            .into_iter()
            .map(|s| {
                let v = s.split(':').next().unwrap_or_default().to_string();
                let used = body_text.match_indices(v.as_str()).any(|(i, _)| {
                    !body_text[i + v.len()..].starts_with(|c: char| c.is_ascii_digit())
                });
                if used { s } else { format!("_{s}") }
            })
            .collect();
        let mut src = String::new();
        let _ = writeln!(
            src,
            "/// `{name}`: a derived default's closure (its IR, straight-line)."
        );
        let _ = writeln!(src, "pub fn {f}({}) -> {ret_ty} {{", sig.join(", "));
        for l in &lines {
            let _ = writeln!(src, "    {l}");
        }
        let _ = writeln!(src, "    {ret}\n}}");
        Ok(src)
    }

    /// The Rust expression of the closed term `c`: a `LeanLazy` static built from its IR.
    fn closed(
        &self,
        c: &Name,
        globals: &mut BTreeSet<String>,
        statics: &mut BTreeMap<String, String>,
    ) -> Result<String, String> {
        let sym = c.mangle("l_");
        let k = closed_ident(&sym);
        if !statics.contains_key(&sym) {
            let d = (self.lookup)(c).ok_or_else(|| format!("{c}: no IR"))?;
            let Decl::Fdecl {
                params, ty, body, ..
            } = &d
            else {
                return Err(format!("{c}: not a definition"));
            };
            if !params.is_empty() || !is_obj(ty) {
                return Err(format!("{c}: not an object constant"));
            }
            let (lines, ret) = self.body(c, body, HashMap::new(), globals, statics)?;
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
            statics.insert(sym, s);
        }
        Ok(format!("{k}.get().clone()"))
    }

    /// A straight-line body's statements and its returned expression.
    fn body(
        &self,
        name: &Name,
        body: &FnBody,
        mut held: HashMap<u32, Held>,
        globals: &mut BTreeSet<String>,
        statics: &mut BTreeMap<String, String>,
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
                        // A closed term, built here; another constant without parameters is a
                        // global its module's initializer sets (an instance, a default).
                        Expr::Fap(c, args) if args.is_empty() => {
                            if is_closed(c) {
                                self.closed(c, globals, statics)?
                            } else {
                                let sym = c.mangle("l_");
                                let v = format!("{}.get().clone()", global_ident(&sym));
                                globals.insert(sym);
                                v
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
        let uses = |v: &str, skip: usize| {
            lines
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .map(|(_, l)| l.as_str())
                .chain(std::iter::once(ret.as_str()))
                .any(|l| {
                    l.match_indices(v).any(|(i, _)| {
                        !l[i + v.len()..].starts_with(|c: char| c.is_ascii_digit())
                            && !l[..i].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
                    })
                })
        };
        let lines = lines
            .iter()
            .enumerate()
            .map(|(i, l)| {
                let decl = l
                    .strip_prefix("let ")
                    .map(|r| r.strip_prefix("mut ").unwrap_or(r));
                match decl.and_then(|r| r.split(':').next()) {
                    Some(v) if !uses(v, i) => l.replacen(v, &format!("_{v}"), 1),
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
        let mut lams = Lams::new(&lookup);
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
        let src = lams.lambda_fn(&d, "x_lam_0").expect("straight-line");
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
        let mut lams = Lams::new(&lookup);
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
        let src = lams.lambda_fn(&d, "f").expect("straight-line");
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
        let src = lams.lambda_fn(&identity, "g").expect("straight-line");
        assert!(src.contains("    x_1.clone()\n}"));
    }

    /// spec 002 FR17: a body with a call, or reading a closed term with no IR, is refused (its
    /// lambda stays compiled) and records nothing.
    #[test]
    fn closure_with_a_call_is_refused() {
        let lookup = |_: &Name| None;
        let mut lams = Lams::new(&lookup);
        let d = decl(
            vec![p(1, false, IrType::Object)],
            vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("Lean.f"), vec![Arg::Var(1)]),
            )],
            Terminal::Ret(Arg::Var(2)),
        );
        assert!(lams.lambda_fn(&d, "f").is_err());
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
        assert!(lams.lambda_fn(&d, "h").is_err());
        assert!(lams.globals.is_empty() && lams.statics.is_empty());
    }
}
