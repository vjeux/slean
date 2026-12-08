//! Built-in registrations (frontend track): Rust versions of a module's
//! `<f>._regBuiltin.<f>_N` declarations (and their `declRange_N`/`docString_N` companions), which
//! its runtime initializer runs to register built-in elaborators, macros, tactics, parsers,
//! simprocs, docstrings and declaration ranges (PORT-DESIGN.md section 3: "Registration of
//! built-ins through each module's initializer, in Lean's order").
//!
//! A swapped module's compiled registrations would close over the renamed original functions, so
//! a ported module registers through these instead: each is its IR body translated to Rust (the
//! bodies are straight-line: constants, `Name` closed terms, a closure over `f._boxed`, a
//! registrar call), and refers to `l_f___boxed` by name, which is the Rust export once the module
//! is swapped. The order is the initializer's ([`crate::calls::init_order`]).

use slean_ir::fileenv::FileEnv;
use slean_ir::name::Name;
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The Rust code of a module's registrations.
pub struct Registrations {
    /// One function per registration, `reg_<k>`, plus the helpers they use.
    pub code: String,
    /// The registrations translated, in initialization order (their IR names).
    pub translated: Vec<String>,
    /// Registrations that use something the translator does not handle, with the reason.
    pub unsupported: Vec<(String, String)>,
    /// The registration functions (`reg_<symbol>`), in initialization order.
    pub reg_fns: Vec<String>,
}

/// Whether `n` is a registration declaration (`<parent>._regBuiltin.<...>_N`, not a helper).
pub fn is_registration(n: &Name) -> bool {
    let s = n.to_string();
    let Some((_, rest)) = s.split_once("._regBuiltin.") else {
        return false;
    };
    !(rest.contains("._closed_") || rest.contains("._lam_") || rest.ends_with("._boxed"))
}

struct Ctx<'a> {
    env: &'a FileEnv,
    module_decls: &'a BTreeMap<String, Decl>,
    /// C declarations of the symbols used: symbol -> Rust `extern` item.
    externs: BTreeMap<String, String>,
    /// Closed terms of the module, translated: name -> function identifier.
    closed: BTreeMap<String, String>,
    closed_code: String,
    in_progress: BTreeSet<String>,
    next_closed: usize,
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
        _ => "*mut lean_object",
    }
}

fn var(x: u32) -> String {
    format!("x_{x}")
}

impl Ctx<'_> {
    /// The C symbol of `f`: its `@[export]` name, else its mangled name (with its package's
    /// prefix), as EmitC's `toCName`.
    fn c_name(&self, f: &Name) -> String {
        use slean_ir::interp::Env;
        self.env
            .export_name(f)
            .unwrap_or_else(|| self.env.symbol_stem(f))
    }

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

    fn params_of(d: &Decl) -> (&[slean_ir::types::Param], &IrType) {
        match d {
            Decl::Fdecl { params, ty, .. } | Decl::Extern { params, ty, .. } => (params, ty),
        }
    }

    /// Declares the C function of `f` (its unboxed signature: void parameters dropped).
    fn declare_fn(&mut self, f: &Name, d: &Decl) -> String {
        let sym = self.c_name(f);
        let (params, ty) = Self::params_of(d);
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

    /// Declares the global holding constant `f` (of type `ty`: an object or a scalar).
    fn declare_static(&mut self, f: &Name, ty: &IrType) -> String {
        let sym = self.c_name(f);
        let t = cty(ty);
        self.externs
            .entry(sym.clone())
            .or_insert_with(|| format!("    static {sym}: {t};"));
        sym
    }

    /// A closed term of the module, as a function computing it.
    fn closed_term(&mut self, f: &Name, d: &Decl) -> Result<String, String> {
        let key = f.to_string();
        if let Some(id) = self.closed.get(&key) {
            return Ok(id.clone());
        }
        if !self.in_progress.insert(key.clone()) {
            return Err(format!("cyclic closed term {f}"));
        }
        let Decl::Fdecl { body, ty, .. } = d else {
            return Err(format!("{f} is extern"));
        };
        let id = format!("closed_{}", self.next_closed);
        self.next_closed += 1;
        let code = match self.body(body, ty) {
            Ok(c) => c,
            Err(e) => {
                self.in_progress.remove(&key);
                return Err(e);
            }
        };
        let _ = writeln!(
            self.closed_code,
            "/// `{f}`\nunsafe fn {id}() -> {} {{\n    unsafe {{\n{code}    }}\n}}\n",
            cty(ty)
        );
        self.in_progress.remove(&key);
        self.closed.insert(key, id.clone());
        Ok(id)
    }

    fn arg(a: &Arg) -> String {
        match a {
            Arg::Var(x) => var(*x),
            Arg::Erased => "lean_box(0)".into(),
        }
    }

    /// A call of an `extern` declaration, as EmitC emits it (`emitExternCall`): its C function
    /// (the entry for the `c` backend) on the arguments that are neither `void` nor erased, or
    /// its inline pattern with `#i` replaced by the `i`-th argument. The C functions are
    /// `slean_rt::lean`'s (in scope through the glob import), which has lean.h's inline ones too.
    fn extern_call(
        &mut self,
        f: &Name,
        ext: &[slean_ir::types::ExternEntry],
        params: &[slean_ir::types::Param],
        ret: &IrType,
        args: &[Arg],
    ) -> Result<String, String> {
        use slean_ir::types::ExternEntry;
        let entry = ext.iter().find(|e| match e {
            ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _) => {
                let s = b.to_string();
                s == "c" || s == "all"
            }
            ExternEntry::Opaque => false,
        });
        match entry {
            Some(ExternEntry::Standard(_, sym)) => {
                if NOT_IN_SLEAN_RT_LEAN.contains(&sym.as_str()) {
                    let decl: Vec<String> = params
                        .iter()
                        .filter(|p| !matches!(p.ty, IrType::Void | IrType::Erased))
                        .enumerate()
                        .map(|(i, p)| format!("a{i}: {}", cty(&p.ty)))
                        .collect();
                    self.externs.entry(sym.clone()).or_insert_with(|| {
                        format!("    fn {sym}({}) -> {};", decl.join(", "), cty(ret))
                    });
                }
                let xs: Vec<String> = params
                    .iter()
                    .zip(args)
                    .filter(|(p, _)| !matches!(p.ty, IrType::Void | IrType::Erased))
                    .map(|(_, a)| Self::arg(a))
                    .collect();
                Ok(format!("{sym}({})", xs.join(", ")))
            }
            Some(ExternEntry::Inline(_, pat)) => {
                let mut s = pat.clone();
                // Highest index first, so that `#1` does not match the start of `#10`.
                for (i, a) in args.iter().enumerate().rev() {
                    s = s.replace(&format!("#{}", i + 1), &Self::arg(a));
                }
                Err(format!("inline extern {f}: {s}"))
            }
            _ => Err(format!("extern {f} without a C entry")),
        }
    }

    fn expr(&mut self, ty: &IrType, e: &Expr) -> Result<String, String> {
        Ok(match e {
            Expr::Fap(f, args) => {
                let d = self.decl(f)?;
                if let Decl::Extern {
                    ext, params, ty, ..
                } = &d
                {
                    return self.extern_call(f, ext, params, ty, args);
                }
                let (params, _) = Self::params_of(&d);
                if params.is_empty() && args.is_empty() {
                    if f.to_string().contains("._closed_")
                        && self.module_decls.contains_key(&f.to_string())
                    {
                        format!("{}()", self.closed_term(f, &d)?)
                    } else {
                        let ty = Self::params_of(&d).1.clone();
                        self.declare_static(f, &ty)
                    }
                } else {
                    let params = params.to_vec();
                    let sym = self.declare_fn(f, &d);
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
                let arity = Self::params_of(&d).0.len();
                // A partial application of an `extern` closes over its boxed wrapper, as EmitC does.
                let sym = if matches!(d, Decl::Extern { .. }) {
                    let b = f.clone().str("_boxed");
                    let sym = slean_ir::interp::Env::symbol_stem(self.env, &b);
                    let ps = (0..arity)
                        .map(|i| format!("a{i}: *mut lean_object"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.externs
                        .entry(sym.clone())
                        .or_insert_with(|| format!("    fn {sym}({ps}) -> *mut lean_object;"));
                    sym
                } else {
                    self.declare_fn(f, &d)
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
            Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, x) => {
                format!("lean_box({} as usize)", var(*x))
            }
            Expr::Box(IrType::USize, x) => format!("lean_box_usize({})", var(*x)),
            Expr::Box(IrType::UInt64, x) => format!("lean_box_uint64({})", var(*x)),
            Expr::Box(IrType::Float, x) => format!("lean_box_float({})", var(*x)),
            Expr::Box(IrType::Float32, x) => format!("lean_box_float32({})", var(*x)),
            Expr::Unbox(x) => match ty {
                IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                    format!("lean_unbox({}) as {}", var(*x), cty(ty))
                }
                IrType::USize => format!("lean_unbox_usize({})", var(*x)),
                IrType::UInt64 => format!("lean_unbox_uint64({})", var(*x)),
                IrType::Float => format!("lean_unbox_float({})", var(*x)),
                IrType::Float32 => format!("lean_unbox_float32({})", var(*x)),
                _ => return Err(format!("unbox to {ty:?}")),
            },
            Expr::UProj(i, x) => format!("lean_ctor_get_usize({}, {i})", var(*x)),
            Expr::IsShared(x) => format!("(!lean_is_exclusive({})) as u8", var(*x)),
            Expr::Ap(f, args) if (1..=16).contains(&args.len()) => {
                let xs: Vec<String> = args.iter().map(Self::arg).collect();
                format!("lean_apply_{}({}, {})", args.len(), var(*f), xs.join(", "))
            }
            Expr::SProj(n, off, x) => {
                let getter = match ty {
                    IrType::UInt8 => "lean_ctor_get_uint8",
                    IrType::UInt16 => "lean_ctor_get_uint16",
                    IrType::UInt32 => "lean_ctor_get_uint32",
                    IrType::UInt64 => "lean_ctor_get_uint64",
                    IrType::Float => "lean_ctor_get_float",
                    IrType::Float32 => "lean_ctor_get_float32",
                    _ => return Err(format!("sproj of {ty:?}")),
                };
                format!("{getter}({}, {n} * 8 + {off})", var(*x))
            }
            other => return Err(format!("expression {other:?}")),
        })
    }

    /// A function body as a Rust block's contents (statements, then the value); `ret` is the
    /// function's result type (join points are closures returning it).
    fn body(&mut self, b: &FnBody, ret: &IrType) -> Result<String, String> {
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
                Instr::Jdecl(j, params, jb) => {
                    let ps: Vec<String> = params
                        .iter()
                        .map(|p| format!("{}: {}", var(p.x), cty(&p.ty)))
                        .collect();
                    let code = self.body(jb, ret)?;
                    let _ = writeln!(
                        s,
                        "        let jp_{j} = |{}| -> {} {{\n{code}        }};",
                        ps.join(", "),
                        cty(ret)
                    );
                }
                Instr::Inc { x, n, .. } => {
                    let _ = writeln!(s, "        lean_inc_n({}, {n});", var(*x));
                }
                Instr::Dec { x, .. } => {
                    let _ = writeln!(s, "        lean_dec({});", var(*x));
                }
                Instr::Del(x) => {
                    let _ = writeln!(s, "        lean_free_object({});", var(*x));
                }
                Instr::SetTag(x, i) => {
                    let _ = writeln!(s, "        lean_ctor_set_tag({}, {i});", var(*x));
                }
                Instr::USet(x, n, y) => {
                    let _ = writeln!(
                        s,
                        "        lean_ctor_set_usize({}, {n}, {});",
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
                        IrType::Float32 => "lean_ctor_set_float32",
                        _ => return Err(format!("sset of {ty:?}")),
                    };
                    let _ = writeln!(
                        s,
                        "        {setter}({}, {} * 8 + {off}, {});",
                        var(*x),
                        n,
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
            }
        }
        match &b.term {
            Terminal::Ret(a) => {
                let _ = writeln!(s, "        {}", Self::arg(a));
            }
            Terminal::Jmp(j, args) => {
                let xs: Vec<String> = args.iter().map(Self::arg).collect();
                let _ = writeln!(s, "        jp_{j}({})", xs.join(", "));
            }
            Terminal::Case { x, x_ty, alts, .. } => {
                let scrutinee = match x_ty {
                    IrType::UInt8
                    | IrType::UInt16
                    | IrType::UInt32
                    | IrType::UInt64
                    | IrType::USize => {
                        format!("{} as u32", var(*x))
                    }
                    _ => format!("lean_obj_tag({})", var(*x)),
                };
                let _ = writeln!(s, "        match {scrutinee} {{");
                let mut has_default = false;
                for alt in alts {
                    let code = self.body(alt.body(), ret)?;
                    let pat = match alt {
                        slean_ir::types::Alt::Ctor(info, _) => info.cidx.to_string(),
                        slean_ir::types::Alt::Default(_) => {
                            has_default = true;
                            "_".to_string()
                        }
                    };
                    let _ = writeln!(s, "        {pat} => {{\n{code}        }}");
                }
                if !has_default {
                    let _ = writeln!(s, "        _ => lean_internal_panic_unreachable(),");
                }
                let _ = writeln!(s, "        }}");
            }
            Terminal::Unreachable => {
                let _ = writeln!(s, "        lean_internal_panic_unreachable()");
            }
        }
        Ok(s)
    }
}

/// Translates a module's initialization code to Rust: its eagerly evaluated constants
/// (`init_<symbol>()`, the value the C initializer stores into `<symbol>`) and its built-in
/// registrations (`reg_<symbol>()`, an `IO Unit` action's result), sharing one block of `extern`
/// declarations and closed terms. The caller runs them in the module's initialization order.
pub fn translate(
    env: &FileEnv,
    module_ir: &slean_ir::load::ModuleIr,
    constants: &[Name],
    registrations: &[Name],
) -> Registrations {
    let module_decls: BTreeMap<String, Decl> = module_ir
        .decls
        .iter()
        .map(|d| (d.name().to_string(), d.clone()))
        .collect();
    let mut ctx = Ctx {
        env,
        module_decls: &module_decls,
        externs: BTreeMap::new(),
        closed: BTreeMap::new(),
        closed_code: String::new(),
        in_progress: BTreeSet::new(),
        next_closed: 0,
    };
    let mut fns = String::new();
    let mut translated = Vec::new();
    let mut unsupported = Vec::new();
    let mut reg_fns = Vec::new();
    let items = constants.iter().map(|n| ("init", n)).chain(
        registrations
            .iter()
            .filter(|n| is_registration(n))
            .map(|n| ("reg", n)),
    );
    for (prefix, n) in items {
        let Some(Decl::Fdecl { body, ty, .. }) = module_decls.get(&n.to_string()) else {
            unsupported.push((n.to_string(), "no IR body".into()));
            continue;
        };
        match ctx.body(body, ty) {
            Ok(code) => {
                let f = format!("{prefix}_{}", n.mangle("l_"));
                let _ = writeln!(
                    fns,
                    "/// `{n}`\npub unsafe fn {f}() -> {} {{\n    unsafe {{\n{code}    }}\n}}\n",
                    cty(ty)
                );
                if prefix == "reg" {
                    reg_fns.push(f);
                }
                translated.push(n.to_string());
            }
            Err(e) => unsupported.push((n.to_string(), e)),
        }
    }
    let mut code = String::new();
    if !ctx.externs.is_empty() {
        code.push_str("unsafe extern \"C\" {\n");
        for e in ctx.externs.values() {
            code.push_str(e);
            code.push('\n');
        }
        code.push_str("}\n\n");
    }
    code.push_str(&ctx.closed_code);
    code.push_str(&fns);
    Registrations {
        code,
        translated,
        unsupported,
        reg_fns,
    }
}

/// The C functions of `extern` declarations that `slean_rt::lean` does not provide (they are
/// declared as imports instead). A generated `cannot find function` error names one to add.
const NOT_IN_SLEAN_RT_LEAN: &[&str] = &[
    "lean_int16_neg",
    "lean_int16_of_nat",
    "lean_int32_of_nat",
    "lean_uint64_to_float",
    "lean_internal_get_believer_trust_level",
    "lean_get_leanc_extra_flags",
    "lean_cadical_signature",
];
