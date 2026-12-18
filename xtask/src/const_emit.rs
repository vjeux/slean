//! `cargo xtask const-check --emit <Module> <decl>...` (spec 036 FR5): a module's constants as
//! `lean_const!` items transcribed from this branch's IR, for the constants compiled programs
//! read that no Rust computes yet (a no-op module initializer leaves them NULL). Each named
//! constant, and every closed term of the module it reaches, becomes one item in the IR's own
//! words: constructors with their scalar fields, numbers, strings, `Array.push` and empty arrays,
//! other modules' constants (`global!`) and calls (`import!`, the C symbol and the IR's parameter
//! types). `const-check` compares the items with the IR like any other `lean_const!`.

use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Terminal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;

/// The Rust name of a C symbol: lower case, one `_` between words (`l_Std_TreeMap___auto__1` →
/// `l_std_treemap_auto_1`), the generated files' convention.
fn snake(sym: &str) -> String {
    let mut out = String::new();
    for c in sym.chars() {
        let c = if c.is_ascii_alphanumeric() {
            c.to_ascii_lowercase()
        } else {
            '_'
        };
        if c == '_' && out.ends_with('_') {
            continue;
        }
        out.push(c);
    }
    out.trim_end_matches('_').to_string()
}

/// The Rust type of an IR parameter or result: scalars as themselves, objects as `Obj` (borrowed
/// ones by reference).
fn rust_type(ty: &IrType, borrowed: bool) -> Result<&'static str, String> {
    Ok(match ty {
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        IrType::Object | IrType::TObject | IrType::Tagged | IrType::Erased if borrowed => {
            "&lean_obj::Obj"
        }
        IrType::Object | IrType::TObject | IrType::Tagged | IrType::Erased => "lean_obj::Obj",
        t => return Err(format!("no Rust type for the IR type {t:?}")),
    })
}

/// The literal suffix of a scalar IR type (`3u8`).
fn scalar_suffix(ty: &IrType) -> Option<&'static str> {
    Some(match ty {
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

struct Emitter<'a> {
    prefix: String,
    /// The module's declarations by Lean name.
    decls: HashMap<String, &'a Decl>,
    fenv: &'a slean_ir::fileenv::FileEnv,
    externs: &'a HashMap<String, String>,
    /// `import!` lines by Rust name, `global!` lines by Rust name, and the `cst` helpers used.
    imports: BTreeMap<String, String>,
    globals: BTreeMap<String, String>,
    helpers: BTreeSet<&'static str>,
}

impl Emitter<'_> {
    /// Whether `n` is a constant of this module (a declaration without parameters).
    fn is_local_constant(&self, n: &str) -> bool {
        matches!(self.decls.get(n), Some(Decl::Fdecl { params, .. }) if params.is_empty())
    }

    fn const_ident(&self, n: &slean_ir::name::Name) -> String {
        format!("c_{}", snake(&n.mangle(&self.prefix)))
    }

    fn arg(&mut self, a: &Arg) -> String {
        match a {
            Arg::Var(x) => format!("x_{x}.clone()"),
            Arg::Erased => {
                self.helpers.insert("boxed");
                "boxed(0)".into()
            }
        }
    }

    /// A call of `f` with `args`: its `import!` (the C symbol, the IR's parameter types; an
    /// `@[extern]` function's C function does not take the erased arguments) and the call.
    fn call(
        &mut self,
        f: &slean_ir::name::Name,
        args: &[Arg],
        types: &HashMap<u32, IrType>,
    ) -> Result<String, String> {
        use slean_ir::interp::Env as _;
        let decl = self
            .fenv
            .decl(f)
            .ok_or_else(|| format!("{f}: not in the IR"))??;
        let (params, ret) = match &decl {
            Decl::Fdecl { params, ty, .. } | Decl::Extern { params, ty, .. } => (params, ty),
        };
        let ext = self.externs.get(&f.to_string());
        let sym = match (self.fenv.export_name(f), ext) {
            (Some(s), _) => s,
            (None, Some(s)) => s.clone(),
            (None, None) => f.mangle(&self.prefix),
        };
        let kept: Vec<(usize, &slean_ir::types::Param)> = params
            .iter()
            .enumerate()
            .filter(|(_, p)| ext.is_none() || !matches!(p.ty, IrType::Erased))
            .collect();
        let ident = format!("f_{}", snake(&sym));
        let mut sig = Vec::new();
        let mut call = Vec::new();
        for (k, (i, p)) in kept.iter().enumerate() {
            sig.push(format!("a{k}: {}", rust_type(&p.ty, p.borrow)?));
            let a = args.get(*i).ok_or_else(|| {
                format!(
                    "{f}: {} arguments for {} parameters",
                    args.len(),
                    params.len()
                )
            })?;
            call.push(match a {
                Arg::Var(x) if scalar_suffix(types.get(x).unwrap_or(&IrType::Object)).is_some() => {
                    format!("x_{x}")
                }
                Arg::Var(x) if p.borrow => format!("&x_{x}"),
                a => self.arg(a),
            });
        }
        let ret_ty = rust_type(ret, false)?;
        self.imports.insert(
            ident.clone(),
            format!("fn {ident}({}) -> {ret_ty} = {sym:?};", sig.join(", ")),
        );
        Ok(format!("{ident}({})", call.join(", ")))
    }

    /// One constant's body: its instructions as `let`s, scalar sets folded into their
    /// constructor.
    fn body(&mut self, name: &str, b: &FnBody) -> Result<String, String> {
        let mut out = String::new();
        let mut types: HashMap<u32, IrType> = HashMap::new();
        // The scalar sets of each constructor, as builder calls.
        let mut sets: HashMap<u32, Vec<String>> = HashMap::new();
        let mut sizes: HashMap<u32, u32> = HashMap::new();
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, Expr::Ctor(info, _)) => {
                    sizes.insert(*x, info.size);
                }
                Instr::SSet(x, n, off, y, ty) => {
                    let base = 8 * n.saturating_sub(sizes.get(x).copied().unwrap_or(0));
                    let m = scalar_suffix(ty).ok_or_else(|| format!("{name}: sset of {ty:?}"))?;
                    sets.entry(*x)
                        .or_default()
                        .push(format!(".{m}({}, x_{y})", base + off));
                }
                Instr::USet(x, n, y) => {
                    let i = n.saturating_sub(sizes.get(x).copied().unwrap_or(0));
                    sets.entry(*x)
                        .or_default()
                        .push(format!(".usize({i}, x_{y})"));
                }
                _ => {}
            }
        }
        for i in &b.instrs {
            let Instr::Vdecl(x, ty, e) = i else {
                match i {
                    Instr::SSet(..) | Instr::USet(..) | Instr::Inc { .. } | Instr::Dec { .. } => {
                        continue;
                    }
                    i => return Err(format!("{name}: no transcription of {i:?}")),
                }
            };
            types.insert(*x, ty.clone());
            let v = match e {
                Expr::Lit(LitVal::Num(n), _) => match scalar_suffix(ty) {
                    Some(sfx) => format!("{}{sfx}", n.to_decimal()),
                    None => {
                        let n = n
                            .to_u64()
                            .ok_or_else(|| format!("{name}: a number above 2^64"))?;
                        if matches!(ty, IrType::Tagged) {
                            self.helpers.insert("boxed");
                            format!("boxed({n})")
                        } else {
                            self.helpers.insert("nat");
                            format!("nat({n})")
                        }
                    }
                },
                Expr::Lit(LitVal::Str(s), _) => {
                    self.helpers.insert("s");
                    format!("s({s:?})")
                }
                Expr::Ctor(info, _) if !info.is_ref() => {
                    self.helpers.insert("boxed");
                    format!("boxed({})", info.cidx)
                }
                Expr::Ctor(info, args) => {
                    self.helpers.insert("ctor");
                    let fields: Vec<String> = args.iter().map(|a| self.arg(a)).collect();
                    format!(
                        "ctor({}, [{}], {}){}.finish()",
                        info.cidx,
                        fields.join(", "),
                        8 * info.usize + info.ssize,
                        sets.get(x).map(|s| s.concat()).unwrap_or_default()
                    )
                }
                Expr::Proj(i, y) => {
                    format!("x_{y}.ctor().expect(\"a constructor\").field({i}).clone()")
                }
                Expr::Fap(f, args) if args.is_empty() && self.is_local_constant(&f.to_string()) => {
                    format!("{}()", self.const_ident(f))
                }
                Expr::Fap(f, args) if args.is_empty() => {
                    // Another module's constant.
                    let sym = f.mangle(&self.prefix);
                    let ident = format!("G_{}", snake(&sym).to_ascii_uppercase());
                    self.globals.insert(
                        ident.clone(),
                        format!("pub static {ident}: lean_obj::Obj = {sym:?};"),
                    );
                    format!("{ident}.get().clone()")
                }
                Expr::Fap(f, args) => match f.to_string().as_str() {
                    "Array.push" if args.len() == 3 => {
                        self.helpers.insert("obj");
                        format!(
                            "obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj({}).push({}))",
                            self.arg(&args[1]),
                            self.arg(&args[2])
                        )
                    }
                    "Array.mkEmpty" | "Array.emptyWithCapacity" | "Array.empty" => {
                        self.helpers.insert("obj");
                        "obj(lean_obj::LArray::<lean_obj::Obj>::new())".into()
                    }
                    _ => self.call(f, args, &types)?,
                },
                e => return Err(format!("{name}: no transcription of {e:?}")),
            };
            writeln!(out, "        let x_{x} = {v};").unwrap();
        }
        match &b.term {
            Terminal::Ret(Arg::Var(x)) => writeln!(out, "        x_{x}").unwrap(),
            t => return Err(format!("{name}: no transcription of {t:?}")),
        }
        // A closed term is pure: a value nothing reads (an empty array's capacity) goes.
        let lines: Vec<&str> = out.lines().collect();
        let mut kept: Vec<&str> = Vec::new();
        for (i, l) in lines.iter().enumerate() {
            let read = l
                .trim_start()
                .strip_prefix("let ")
                .and_then(|r| r.split_once(" = "))
                .map(|(v, _)| v)
                .is_none_or(|v| {
                    lines[i + 1..].iter().any(|later| {
                        later
                            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                            .any(|w| w == v)
                    })
                });
            if read {
                kept.push(l);
            }
        }
        Ok(kept.iter().map(|l| format!("{l}\n")).collect())
    }
}

/// The `lean_consts` module of `module`'s constants `roots` and the closed terms they reach.
pub(crate) fn emit(lib: &Path, module: &str, roots: &[String]) -> Result<String, String> {
    let path: std::path::PathBuf = module.split('.').collect();
    let ir = slean_ir::load::read_ir_file(&lib.join(path).with_extension("ir"))
        .map_err(|e| format!("{module}: {e}"))?;
    let (externs, _) = crate::const_check::ir_index(lib);
    let fenv = slean_ir::fileenv::FileEnv::open_modules(
        &[slean_ir::name::Name::from_dotted(module)],
        &[lib.to_path_buf()],
    )?;
    let mut e = Emitter {
        prefix: slean_ir::name::package_symbol_prefix(ir.package.as_deref()),
        decls: ir.decls.iter().map(|d| (d.name().to_string(), d)).collect(),
        fenv: &fenv,
        externs: &externs,
        imports: BTreeMap::new(),
        globals: BTreeMap::new(),
        helpers: BTreeSet::new(),
    };
    // The constants to write: the roots and the module's constants they reach.
    let mut todo: Vec<String> = roots.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(n) = todo.pop() {
        if !e.is_local_constant(&n) {
            return Err(format!("{n}: not a constant of {module}"));
        }
        if !seen.insert(n.clone()) {
            continue;
        }
        let mut callees = Vec::new();
        if let Some(Decl::Fdecl { body, .. }) = e.decls.get(&n) {
            body.callees(&mut callees);
        }
        todo.extend(
            callees
                .iter()
                .map(|c| c.to_string())
                .filter(|c| e.is_local_constant(c)),
        );
    }
    let mut items = String::new();
    for n in &seen {
        let Some(Decl::Fdecl { name, body, .. }) = e.decls.get(n).copied() else {
            continue;
        };
        let text = e.body(n, body)?;
        let ident = e.const_ident(name);
        let head = if n.contains("._closed_") {
            format!("pub(crate) {ident}")
        } else {
            format!("#[lean_obj::lean_export({n:?}, module = {module:?})] pub {ident}")
        };
        write!(
            items,
            "    lean_obj::lean_const! {{ {head} {n:?} = {{\n{text}    }} }}\n"
        )
        .unwrap();
    }
    let mut out = String::from(
        "/// This module's closed constants (spec 016): compiled Rust, each computed once, on first\n/// use, and kept persistent.\npub mod lean_consts {\n",
    );
    if !e.helpers.is_empty() {
        let h: Vec<&str> = e.helpers.iter().copied().collect();
        writeln!(out, "    use lean_obj::cst::{{{}}};", h.join(", ")).unwrap();
    }
    if !e.imports.is_empty() {
        out.push_str("    lean_obj::import! {\n");
        for l in e.imports.values() {
            writeln!(out, "        {l}").unwrap();
        }
        out.push_str("    }\n");
    }
    if !e.globals.is_empty() {
        out.push_str("    lean_obj::global! {\n");
        for l in e.globals.values() {
            writeln!(out, "        {l}").unwrap();
        }
        out.push_str("    }\n");
    }
    out.push_str(&items);
    out.push_str("}\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    /// spec 036 FR5: an emitted item is named as the generated `lean_consts` files name theirs,
    /// from its C symbol.
    #[test]
    fn items_are_named_from_their_c_symbol() {
        assert_eq!(
            super::snake("l_Std_TreeMap___auto__1___closed__0"),
            "l_std_treemap_auto_1_closed_0"
        );
        assert_eq!(super::snake("l_Lean_Name_mkStr4"), "l_lean_name_mkstr4");
    }
}
