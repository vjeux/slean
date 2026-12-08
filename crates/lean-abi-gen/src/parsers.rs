//! Built-in parser modules (runtime track): the generated half of a Lean parser module's port,
//! from its IR (PORT-DESIGN.md: "the built-in parser data (values, formatter/parenthesizer, ...)
//! is generated"). That is the module's parsers (closed `Parser` values, built by the combinators
//! in the order Lean's initializer builds them), their formatters and parenthesizers, the closed
//! terms and helpers they use, their `_boxed` forms, its `[init]` actions and its initializer.
//! Declarations other modules call are exported under their C names through `entry!` (Lean's
//! original runs while the port is off); closed terms are persistent statics set by the
//! initializer in dependency order. The functions the hand-written port defines (ported from the
//! source) are referenced by symbol; the built-in registrations come from [`crate::builtins`].

use slean_ir::fileenv::FileEnv;
use slean_ir::name::Name;
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Param, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The generated code of a module.
pub struct ParserModule {
    /// The Rust source (a module body).
    pub code: String,
    /// The exported declarations generated (Lean names).
    pub generated: Vec<String>,
    /// The module's globals in initialization order (C symbols).
    pub globals: Vec<String>,
    /// Required declarations the generator leaves to the hand-written port, with the reason.
    pub unsupported: Vec<(String, String)>,
}

fn cty(ty: &IrType) -> &'static str {
    match ty {
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        _ => "O",
    }
}

fn var(x: u32) -> String {
    format!("x_{x}")
}

/// Whether the variable `v` occurs in `code` other than at `skip` (a whole identifier).
fn occurs(code: &str, v: &str, skip: usize) -> bool {
    code.match_indices(v).any(|(i, _)| {
        let before = code[..i].chars().next_back();
        let after = code[i + v.len()..].chars().next();
        i != skip
            && !before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
            && !after.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}

/// `let x_N` bindings whose variable the code never reads become `let _x_N` (a call kept for its
/// effect, such as `ST.Prim.Ref.put`).
fn prefix_unused_lets(code: &str) -> String {
    let mut out = code.to_string();
    let mut i = 0;
    while let Some(j) = out[i..].find("let x_") {
        let at = i + j + 4;
        let len = out[at..]
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(0);
        let v = out[at..at + len].to_string();
        if !occurs(&out, &v, at) {
            out.insert(at, '_');
        }
        i = at + len;
    }
    out
}

/// The C function implementing an `@[extern]` declaration (its standard entry for the C backend),
/// when it has one.
fn extern_c_name(d: &Decl) -> Option<String> {
    let Decl::Extern { ext, .. } = d else {
        return None;
    };
    ext.iter().find_map(|e| match e {
        slean_ir::types::ExternEntry::Standard(backend, name)
            if matches!(backend.to_string().as_str(), "c" | "all") =>
        {
            Some(name.clone())
        }
        _ => None,
    })
}

fn params_of(d: &Decl) -> (&[Param], &IrType) {
    match d {
        Decl::Fdecl { params, ty, .. } | Decl::Extern { params, ty, .. } => (params, ty),
    }
}

struct Ctx<'a> {
    env: &'a FileEnv,
    module_decls: &'a BTreeMap<String, Decl>,
    /// Declarations the hand-written port defines (Lean names).
    hand: &'a BTreeSet<String>,
    /// The declarations other code calls (Lean names): exported, through `entry!`, which runs Lean's
    /// original while the port is off; the others are private to the generated code.
    exported: BTreeSet<String>,
    externs: BTreeMap<String, String>,
    /// Module declarations translated (or being translated): Lean name -> C symbol.
    done: BTreeMap<String, String>,
    /// Statics of the closed terms and globals, in initialization order: (symbol, init code).
    statics: Vec<(String, bool, String)>,
    in_progress: BTreeSet<String>,
    fns: String,
    /// The result type of the function being translated (for its join points).
    ret_ty: &'static str,
}

impl Ctx<'_> {
    fn decl(&self, f: &Name) -> Result<Decl, String> {
        if let Some(d) = self.module_decls.get(&f.to_string()) {
            return Ok(d.clone());
        }
        match self.env.decl(f) {
            Some(Ok(d)) => Ok(d),
            Some(Err(e)) => Err(e),
            None => Err(format!("unknown declaration {f}")),
        }
    }

    fn is_local(&self, f: &Name) -> bool {
        self.module_decls.contains_key(&f.to_string())
    }

    /// The C signature of `f` (void parameters dropped), its parameters unused in `code` named `_x_N`.
    fn signature(sym: &str, d: &Decl, code: &str) -> String {
        let (params, ty) = params_of(d);
        let used = |x: u32| {
            let v = var(x);
            code.match_indices(&v).any(|(i, _)| {
                let next = code[i + v.len()..].chars().next();
                !next.is_some_and(|c| c.is_ascii_digit())
            })
        };
        let ps: Vec<String> = params
            .iter()
            .filter(|p| p.ty != IrType::Void)
            .map(|p| {
                format!(
                    "{}{}: {}",
                    if used(p.x) { "" } else { "_" },
                    var(p.x),
                    cty(&p.ty)
                )
            })
            .collect();
        format!("fn {sym}({}) -> {}", ps.join(", "), cty(ty))
    }

    fn declare_extern_fn(&mut self, f: &Name, d: &Decl) -> String {
        let sym = f.mangle("l_");
        let (params, ty) = params_of(d);
        let ps: Vec<String> = params
            .iter()
            .filter(|p| p.ty != IrType::Void)
            .enumerate()
            .map(|(i, p)| format!("a{i}: {}", cty(&p.ty)))
            .collect();
        self.externs
            .entry(sym.clone())
            .or_insert_with(|| format!("    fn {sym}({}) -> {};", ps.join(", "), cty(ty)));
        sym
    }

    fn declare_extern_static(&mut self, f: &Name) -> String {
        let sym = f.mangle("l_");
        self.externs
            .entry(sym.clone())
            .or_insert_with(|| format!("    static {sym}: O;"));
        sym
    }

    /// The symbol of a function of the module, translating it (and what it uses) first.
    fn local_fn(&mut self, f: &Name, d: &Decl) -> Result<String, String> {
        let key = f.to_string();
        if let Some(s) = self.done.get(&key) {
            return Ok(s.clone());
        }
        let sym = f.mangle("l_");
        if self.hand.contains(&key) {
            // defined by the hand-written port
            return Ok(self.declare_extern_fn(f, d));
        }
        let Decl::Fdecl { body, ty, .. } = d else {
            return Ok(self.declare_extern_fn(f, d));
        };
        self.done.insert(key.clone(), sym.clone());
        let saved = std::mem::replace(&mut self.ret_ty, cty(ty));
        let code = self.body(body);
        self.ret_ty = saved;
        let code = code?;
        let code = prefix_unused_lets(&code);
        if self.exported.contains(&key) {
            let (params, ty) = params_of(d);
            let ps: Vec<String> = params
                .iter()
                .filter(|p| p.ty != IrType::Void)
                .map(|p| format!("{}: {}", var(p.x), cty(&p.ty)))
                .collect();
            let owned: Vec<String> = params
                .iter()
                .filter(|p| !p.borrow && !matches!(p.ty, IrType::Void) && cty(&p.ty) == "O")
                .map(|p| var(p.x))
                .collect();
            let _ = writeln!(
                self.fns,
                "slean_leanobj::entry!(MODULE, \"{f}\", fn {sym}({}) -> {}, owned [{}], {{\n{code}    }});\n",
                ps.join(", "),
                cty(ty),
                owned.join(", ")
            );
        } else {
            let _ = writeln!(
                self.fns,
                "/// `{f}`\nunsafe extern \"C\" {} {{\n    unsafe {{\n{code}    }}\n}}\n",
                Self::signature(&sym, d, &code)
            );
        }
        Ok(sym)
    }

    /// The static of a nullary declaration of the module (a closed term or a global), set up in
    /// dependency order.
    fn local_static(&mut self, f: &Name, d: &Decl) -> Result<String, String> {
        let key = f.to_string();
        if let Some(s) = self.done.get(&key) {
            return Ok(s.clone());
        }
        if self.hand.contains(&key) {
            return Ok(self.declare_extern_static(f));
        }
        if !self.in_progress.insert(key.clone()) {
            return Err(format!("cyclic initialization of {f}"));
        }
        let Decl::Fdecl { body, ty, .. } = d else {
            return Err(format!("{f} is extern"));
        };
        let closed = key.contains("._closed_");
        let sym = f.mangle("l_");
        let saved = std::mem::replace(&mut self.ret_ty, cty(ty));
        let code = self.body(body);
        self.ret_ty = saved;
        let code = code?;
        self.in_progress.remove(&key);
        let code = prefix_unused_lets(&code);
        let scalar = !matches!(
            ty,
            IrType::Object | IrType::TObject | IrType::Tagged | IrType::Erased
        );
        if scalar {
            return Err(format!("{f}: scalar global of type {ty:?}"));
        }
        self.statics.push((sym.clone(), !closed, code));
        self.done.insert(key, sym.clone());
        Ok(sym)
    }

    fn arg(a: &Arg) -> String {
        match a {
            Arg::Var(x) => var(*x),
            Arg::Erased => "lean_box(0)".into(),
        }
    }

    fn expr(&mut self, ty: &IrType, e: &Expr) -> Result<String, String> {
        Ok(match e {
            Expr::Fap(f, args) => {
                let d = self.decl(f)?;
                let (params, _) = params_of(&d);
                if params.is_empty() && args.is_empty() {
                    if self.is_local(f) {
                        self.local_static(f, &d)?
                    } else {
                        self.declare_extern_static(f)
                    }
                } else if let Some(c) = extern_c_name(&d) {
                    // an `@[extern]` function: its C implementation (slean-rt's), irrelevant
                    // arguments dropped
                    let xs: Vec<String> = params
                        .iter()
                        .zip(args)
                        .filter(|(p, _)| !matches!(p.ty, IrType::Void | IrType::Erased))
                        .map(|(_, a)| Self::arg(a))
                        .collect();
                    format!("{c}({})", xs.join(", "))
                } else {
                    let params = params.to_vec();
                    let sym = if self.is_local(f) {
                        self.local_fn(f, &d)?
                    } else {
                        self.declare_extern_fn(f, &d)
                    };
                    let xs: Vec<String> = params
                        .iter()
                        .zip(args)
                        .filter(|(p, _)| p.ty != IrType::Void)
                        .map(|(_, a)| Self::arg(a))
                        .collect();
                    format!("{sym}({})", xs.join(", "))
                }
            }
            Expr::Pap(f, args) => {
                let d = self.decl(f)?;
                let arity = params_of(&d).0.len();
                let sym = if self.is_local(f) {
                    self.local_fn(f, &d)?
                } else {
                    self.declare_extern_fn(f, &d)
                };
                let mut s = format!(
                    "{{ let c = lean_alloc_closure({sym} as *mut core::ffi::c_void, {arity}, {});",
                    args.len()
                );
                for (i, a) in args.iter().enumerate() {
                    let _ = write!(s, " lean_closure_set(c, {i}, {});", Self::arg(a));
                }
                s.push_str(" c }");
                s
            }
            Expr::Ap(x, args) => {
                let xs: Vec<String> = args.iter().map(Self::arg).collect();
                if args.len() <= 16 {
                    format!("lean_apply_{}({}, {})", args.len(), var(*x), xs.join(", "))
                } else {
                    return Err(format!("application to {} arguments", args.len()));
                }
            }
            Expr::Ctor(info, args) => {
                if !info.is_ref() {
                    format!("lean_box({})", info.cidx)
                } else {
                    let mut s = format!(
                        "{{ let o = lean_alloc_ctor({}, {}, {});",
                        info.cidx,
                        info.size,
                        info.usize as usize * 8 + info.ssize as usize
                    );
                    for (i, a) in args.iter().enumerate() {
                        let _ = write!(s, " lean_ctor_set(o, {i}, {});", Self::arg(a));
                    }
                    s.push_str(" o }");
                    s
                }
            }
            Expr::Lit(LitVal::Str(st), _) => {
                format!(
                    "lean_mk_string_from_bytes({st:?}.as_ptr() as *const core::ffi::c_char, {})",
                    st.len()
                )
            }
            Expr::Lit(LitVal::Num(n), _) => match (ty, n.to_u64()) {
                (
                    IrType::UInt8
                    | IrType::UInt16
                    | IrType::UInt32
                    | IrType::UInt64
                    | IrType::USize,
                    Some(v),
                ) => {
                    format!("{v}{}", cty(ty))
                }
                (_, Some(v)) if v < (1 << 62) => format!("lean_box({v})"),
                (_, Some(v)) => format!("lean_uint64_to_nat({v})"),
                (_, None) => format!("lean_cstr_to_nat(c\"{}\".as_ptr())", n.to_decimal()),
            },
            Expr::Proj(i, x) => format!("lean_ctor_get({}, {i})", var(*x)),
            Expr::UProj(i, x) => format!("lean_ctor_get_usize({}, {i})", var(*x)),
            Expr::SProj(n, off, x) => {
                let getter = match ty {
                    IrType::UInt8 => "lean_ctor_get_uint8",
                    IrType::UInt16 => "lean_ctor_get_uint16",
                    IrType::UInt32 => "lean_ctor_get_uint32",
                    IrType::UInt64 => "lean_ctor_get_uint64",
                    IrType::Float => "lean_ctor_get_float",
                    _ => return Err(format!("sproj of {ty:?}")),
                };
                format!("{getter}({}, {n} * 8 + {off})", var(*x))
            }
            Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, x) => {
                format!("lean_box({} as usize)", var(*x))
            }
            Expr::Box(IrType::UInt64, x) => format!("lean_box_uint64({})", var(*x)),
            Expr::Box(IrType::USize, x) => format!("lean_box_usize({})", var(*x)),
            Expr::Box(IrType::Float, x) => format!("lean_box_float({})", var(*x)),
            Expr::Unbox(x) => match ty {
                IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                    format!("lean_unbox({}) as {}", var(*x), cty(ty))
                }
                IrType::USize => format!("lean_unbox_usize({})", var(*x)),
                IrType::UInt64 => format!("lean_unbox_uint64({})", var(*x)),
                IrType::Float => format!("lean_unbox_float({})", var(*x)),
                _ => return Err(format!("unbox to {ty:?}")),
            },
            Expr::IsShared(x) => format!("(!lean_is_exclusive({})) as u8", var(*x)),
            other => return Err(format!("expression {other:?}")),
        })
    }

    fn body(&mut self, b: &FnBody) -> Result<String, String> {
        let mut s = String::new();
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, ty, e) => {
                    let _ = writeln!(
                        s,
                        "        let {}: {} = {};",
                        var(*x),
                        cty(ty),
                        self.expr(ty, e)?
                    );
                }
                Instr::Inc { x, n, check, .. } => {
                    if *check {
                        let _ = writeln!(s, "        lean_inc_n({}, {n});", var(*x));
                    } else {
                        let _ = writeln!(s, "        lean_inc_ref_n({}, {n});", var(*x));
                    }
                }
                Instr::Dec { x, check, .. } => {
                    if *check {
                        let _ = writeln!(s, "        lean_dec({});", var(*x));
                    } else {
                        let _ = writeln!(s, "        lean_dec_ref({});", var(*x));
                    }
                }
                Instr::Del(x) => {
                    let _ = writeln!(s, "        lean_free_object({});", var(*x));
                }
                Instr::SetTag(x, t) => {
                    let _ = writeln!(s, "        lean_ctor_set_tag({}, {t});", var(*x));
                }
                Instr::USet(x, i, y) => {
                    let _ = writeln!(
                        s,
                        "        lean_ctor_set_usize({}, {i}, {});",
                        var(*x),
                        var(*y)
                    );
                }
                Instr::SSet(x, n, off, y, ty) => {
                    let setter = match ty {
                        IrType::UInt8 => "lean_ctor_set_uint8",
                        IrType::UInt16 => "lean_ctor_set_uint16",
                        IrType::UInt32 => "lean_ctor_set_uint32",
                        IrType::UInt64 => "lean_ctor_set_uint64",
                        IrType::Float => "lean_ctor_set_float",
                        _ => return Err(format!("sset of {ty:?}")),
                    };
                    let _ = writeln!(
                        s,
                        "        {setter}({}, {n} * 8 + {off}, {});",
                        var(*x),
                        var(*y)
                    );
                }
                Instr::Set(x, i, a) => {
                    let _ = writeln!(
                        s,
                        "        lean_ctor_set({}, {i}, {});",
                        var(*x),
                        Self::arg(a)
                    );
                }
                Instr::Jdecl(j, ps, jb) => {
                    let params: Vec<String> = ps
                        .iter()
                        .map(|p| format!("{}: {}", var(p.x), cty(&p.ty)))
                        .collect();
                    let code = self.body(jb)?;
                    let _ = writeln!(
                        s,
                        "        let jp_{} = move |{}| -> {} {{\n{code}        }};",
                        j,
                        params.join(", "),
                        self.ret_ty
                    );
                }
            }
        }
        match &b.term {
            Terminal::Ret(a) => {
                let _ = writeln!(s, "        return {};", Self::arg(a));
            }
            Terminal::Unreachable => {
                let _ = writeln!(s, "        lean_internal_panic_unreachable()");
            }
            Terminal::Jmp(j, args) => {
                let xs: Vec<String> = args.iter().map(Self::arg).collect();
                let _ = writeln!(s, "        return jp_{}({});", j, xs.join(", "));
            }
            Terminal::Case { x, x_ty, alts, .. } => {
                let scrutinee = match x_ty {
                    IrType::UInt8
                    | IrType::UInt16
                    | IrType::UInt32
                    | IrType::UInt64
                    | IrType::USize => var(*x),
                    _ => format!("lean_obj_tag({})", var(*x)),
                };
                let _ = writeln!(s, "        match {scrutinee} {{");
                let mut has_default = false;
                for a in alts {
                    let pat = match a {
                        slean_ir::types::Alt::Ctor(info, _) => format!("{}", info.cidx),
                        slean_ir::types::Alt::Default(_) => {
                            has_default = true;
                            "_".to_string()
                        }
                    };
                    let code = self.body(a.body())?;
                    let _ = writeln!(s, "        {pat} => {{\n{code}        }}");
                }
                if !has_default {
                    let _ = writeln!(s, "        _ => lean_internal_panic_unreachable(),");
                }
                let _ = writeln!(s, "        }}");
            }
        }
        Ok(s)
    }
}

/// What [`translate`] reads: the module (`module`, its IR, its imports, its initializers in
/// order) and the declarations to generate (`required`, Lean names; `hand` are defined by the
/// hand-written port). `abi_path` is the module's path in lean-abi (its registrations).
pub struct Input<'a> {
    pub env: &'a FileEnv,
    pub module: &'a str,
    pub module_ir: &'a slean_ir::load::ModuleIr,
    pub imports: &'a [String],
    pub inits: &'a [crate::calls::InitEntry],
    pub required: &'a [Name],
    pub hand: &'a BTreeSet<String>,
    pub abi_path: &'a str,
}

/// Generates the module's code.
pub fn translate(input: &Input) -> ParserModule {
    let Input {
        env,
        module,
        module_ir,
        imports,
        inits,
        required,
        hand,
        abi_path,
    } = *input;
    let module_decls: BTreeMap<String, Decl> = module_ir
        .decls
        .iter()
        .map(|d| (d.name().to_string(), d.clone()))
        .collect();
    let mut ctx = Ctx {
        env,
        module_decls: &module_decls,
        hand,
        exported: required.iter().map(|n| n.to_string()).collect(),
        externs: BTreeMap::new(),
        done: BTreeMap::new(),
        statics: Vec::new(),
        in_progress: BTreeSet::new(),
        fns: String::new(),
        ret_ty: "O",
    };
    let mut generated = Vec::new();
    let mut unsupported = Vec::new();
    for n in required {
        let key = n.to_string();
        if hand.contains(&key) {
            continue;
        }
        let Some(d) = module_decls.get(&key).cloned() else {
            unsupported.push((key, "no IR declaration".into()));
            continue;
        };
        let nullary = params_of(&d).0.is_empty();
        let r = if nullary {
            ctx.local_static(n, &d)
        } else {
            ctx.local_fn(n, &d)
        };
        match r {
            Ok(_) => generated.push(key),
            Err(e) => {
                ctx.in_progress.clear();
                unsupported.push((key, e))
            }
        }
    }
    // The initializers: registrations (lean-abi's, numbered in this order) and the other `[init]`
    // and `[builtin_init]` actions, translated here.
    let mut init_calls = String::new();
    let mut nreg = 0;
    for e in inits {
        let guard = match (e.builtin, e.meta) {
            (true, true) => "builtin && meta",
            (true, false) => "builtin && !meta",
            (false, true) => "meta",
            (false, false) => "!meta",
        };
        if crate::builtins::is_registration(&e.decl) {
            let _ = writeln!(
                init_calls,
                "        if {guard} {{ if let Some(e) = check(lean_abi::{abi_path}::registrations::reg_{nreg}()) {{ return Some(e); }} }}"
            );
            nreg += 1;
            continue;
        }
        let action = e.init_fn.clone().unwrap_or_else(|| e.decl.clone());
        let Some(d) = module_decls.get(&action.to_string()).cloned() else {
            unsupported.push((action.to_string(), "initializer without IR".into()));
            continue;
        };
        match ctx.local_fn(&action, &d) {
            Ok(sym) => match &e.init_fn {
                None => {
                    let _ = writeln!(
                        init_calls,
                        "        if {guard} {{ if let Some(e) = check({sym}()) {{ return Some(e); }} }}"
                    );
                }
                Some(_) => {
                    let g = e.decl.mangle("l_");
                    let _ = writeln!(
                        init_calls,
                        "        if {guard} {{ let r = {sym}(); if !lean_io_result_is_ok(r) {{ return Some(r); }} {g} = lean_io_result_get_value(r); lean_inc({g}); lean_dec(r); lean_mark_persistent({g}); }}"
                    );
                    ctx.statics.push((g, true, String::new()));
                }
            },
            Err(err) => unsupported.push((action.to_string(), err)),
        }
    }
    let mut code = String::new();
    let _ = writeln!(
        code,
        "use slean_rt::lean::*;\n\ntype O = *mut lean_object;\n\nconst MODULE: &str = \"{module}\";\n"
    );
    if !ctx.externs.is_empty() {
        code.push_str("unsafe extern \"C\" {\n");
        for e in ctx.externs.values() {
            code.push_str(e);
            code.push('\n');
        }
        code.push_str("}\n\n");
    }
    let mut globals = Vec::new();
    for (sym, exported, _) in &ctx.statics {
        if *exported {
            let _ = writeln!(
                code,
                "#[unsafe(no_mangle)]\npub static mut {sym}: O = core::ptr::null_mut();"
            );
            globals.push(sym.clone());
        } else {
            let _ = writeln!(code, "static mut {sym}: O = core::ptr::null_mut();");
        }
    }
    code.push('\n');
    code.push_str(&ctx.fns);
    code.push_str("/// Sets up the closed terms and globals, in dependency order.\npub unsafe fn init_globals() {\n    unsafe {\n");
    for (sym, _, init) in &ctx.statics {
        if init.is_empty() {
            continue; // set by its `[init]` function in `run_inits`
        }
        let _ = writeln!(
            code,
            "        {sym} = (|| -> O {{\n{init}        }})();\n        lean_mark_persistent({sym});"
        );
    }
    code.push_str("    }\n}\n\n");
    code.push_str("/// Runs the module's initializers in Lean's order (`builtin`: the built-in ones too; `meta`: the\n/// comptime initializer's), the first failure as `Some`.\npub unsafe fn run_inits(builtin: bool, meta: bool) -> Option<O> {\n    let _ = (builtin, meta);\n    unsafe fn check(r: O) -> Option<O> {\n        unsafe { if lean_io_result_is_ok(r) { lean_dec(r); None } else { Some(r) } }\n    }\n    unsafe {\n");
    code.push_str(&init_calls);
    code.push_str("        None\n    }\n}\n\n");
    // The initializers: the hand-written port's `init_hand` (its own statics) first, then the
    // closed terms and globals, then the module's initializers in Lean's order.
    let us = |m: &str| m.replace('.', "_");
    let _ = writeln!(
        code,
        "slean_leanobj::module_init! {{\n    module: \"{module}\",\n    names: runtime_initialize_{m}, meta_initialize_{m}, initialize_{m};\n    imports: [",
        m = us(module)
    );
    for i in imports {
        let _ = writeln!(
            code,
            "        {m}: runtime_initialize_{m}, initialize_{m},",
            m = us(i)
        );
    }
    code.push_str("    ];\n    globals: [\n");
    for g in &globals {
        let _ = writeln!(code, "        {g},");
    }
    code.push_str(
        "    ];\n    aliases: [];\n    runtime: |builtin| unsafe {\n        super::init_hand();\n        init_globals();\n        run_inits(builtin != 0, false)\n    };\n    meta: |builtin| unsafe { run_inits(builtin != 0, true) };\n}\n\n",
    );
    let _ = writeln!(
        code,
        "/// The exported symbols, referenced from the binary so the linker keeps them.\npub fn entry_points() -> Vec<*const ()> {{\n    vec!["
    );
    for g in &globals {
        let _ = writeln!(code, "        &raw const {g} as *const (),");
    }
    for (name, sym) in &ctx.done {
        if ctx.exported.contains(name) && !ctx.statics.iter().any(|(s, _, _)| s == sym) {
            let _ = writeln!(code, "        {sym} as *const (),");
        }
    }
    code.push_str("    ]\n}\n");
    ParserModule {
        code,
        generated,
        globals,
        unsupported,
    }
}
