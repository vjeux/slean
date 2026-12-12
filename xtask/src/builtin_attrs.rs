//! `cargo xtask builtin-attrs`: the registration attributes of spec 016 FR44 for a crate's ported
//! simprocs, cbv simprocs and grind propagators, read from the original. For each hygienic
//! `<…>._regBuiltin.<decl>.declare_N._@…` init entry of the crate's modules, the original's IR
//! gives what the entry registers: the keys term it passes (evaluated: its closed terms build
//! `DiscrTree.Key`s from names and literals), whether it is a dsimproc, the simp sets and the
//! `post` flag its attribute entries pass, a cbv simproc's phase, a propagator's direction and the
//! function symbol it is registered under (not its own name). The module's Lean source gives the
//! declaration's line, and the crate's ports.txt the Rust function, above which `--write` puts the
//! attribute (`#[lean_obj::builtin_simproc]`, `builtin_dsimproc`, `builtin_cbv_simproc`,
//! `builtin_grind_propagator`). `SLEAN_BUILTIN_CHECK=1` then compares what each registers with
//! what the original does.

use slean_ir::name::{Comp, Name};
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, LitVal, Nat, Terminal};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  builtin-attrs --crate C [--module M]... [--propagators] [--write]
      The simproc and cbv simproc registration attributes (spec 016 FR44) for the crate's ported
      declarations whose hygienic declare_N init entries register them: keys, dsimproc, simp sets,
      pre/post and cbv phase from the original's IR, the line from the Lean source, the function
      from ports.txt. Prints them; --write puts each above its Rust function (skipping functions
      that already carry one). --module limits it to the named modules; --propagators does the
      grind propagators instead, each keyed by the function symbol it is registered under.
";

/// A value of a closed term, as far as keys need.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Nat(u64),
    Str(String),
    Name(Vec<Comp>),
    Ctor(String, Vec<V>),
    Array(Vec<V>),
    Erased,
}

/// Evaluates the IR's closed terms (parameterless declarations) of one module.
struct Eval<'a> {
    decls: &'a HashMap<Name, &'a Decl>,
    memo: HashMap<Name, Result<V, String>>,
}

impl<'a> Eval<'a> {
    fn closed(&mut self, n: &Name) -> Result<V, String> {
        if let Some(v) = self.memo.get(n) {
            return v.clone();
        }
        let r = match self.decls.get(n) {
            Some(Decl::Fdecl { params, body, .. }) if params.is_empty() => self.body(body, &[]),
            Some(_) => Err(format!("{n} is not a closed term")),
            None => Err(format!("{n} is not in the module's IR")),
        };
        self.memo.insert(n.clone(), r.clone());
        r
    }

    /// Runs a straight-line body; `stop_at` names callees whose call ends the run (`Err` carries
    /// nothing then: the caller reads the call's arguments instead).
    fn body(&mut self, b: &FnBody, _stop_at: &[&str]) -> Result<V, String> {
        let mut env: HashMap<u32, V> = HashMap::new();
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, e) => {
                    let v = self.expr(e, &env)?;
                    env.insert(*x, v);
                }
                Instr::Inc { .. } | Instr::Dec { .. } => {}
                other => return Err(format!("unsupported instruction {other:?}")),
            }
        }
        match &b.term {
            Terminal::Ret(Arg::Var(x)) => env.get(x).cloned().ok_or("unbound result".into()),
            other => Err(format!("unsupported terminal {other:?}")),
        }
    }

    fn arg(&self, a: &Arg, env: &HashMap<u32, V>) -> Result<V, String> {
        match a {
            Arg::Var(x) => env.get(x).cloned().ok_or_else(|| format!("unbound x_{x}")),
            Arg::Erased => Ok(V::Erased),
        }
    }

    fn expr(&mut self, e: &Expr, env: &HashMap<u32, V>) -> Result<V, String> {
        let args = |s: &mut Self, xs: &[Arg]| -> Result<Vec<V>, String> {
            xs.iter().map(|a| s.arg(a, env)).collect()
        };
        Ok(match e {
            Expr::Lit(LitVal::Num(Nat::Small(n)), _) => V::Nat(*n),
            Expr::Lit(LitVal::Str(s), _) => V::Str(s.clone()),
            Expr::Lit(other, _) => return Err(format!("unsupported literal {other:?}")),
            Expr::Box(_, x) | Expr::Unbox(x) => env
                .get(x)
                .cloned()
                .ok_or_else(|| format!("unbound x_{x}"))?,
            Expr::Ctor(info, xs) => {
                let c = info.name.to_string();
                if c == "Lean.Name.anonymous._impl" || c == "Lean.Name.anonymous" {
                    V::Name(Vec::new())
                } else {
                    V::Ctor(c, args(self, xs)?)
                }
            }
            Expr::Fap(f, xs) => {
                let vs = args(self, xs)?;
                let f = f.to_string();
                if let Some(k) = f.strip_prefix("Lean.Name.mkStr")
                    && k.parse::<u32>().is_ok()
                {
                    let mut comps = Vec::new();
                    for v in vs {
                        match v {
                            V::Str(s) => comps.push(Comp::Str(s.into())),
                            other => return Err(format!("{f}: a component {other:?}")),
                        }
                    }
                    return Ok(V::Name(comps));
                }
                match (f.as_str(), vs.as_slice()) {
                    ("Lean.Name.str._override" | "Lean.Name.mkStr", [V::Name(p), V::Str(s)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Str(s.as_str().into()));
                        V::Name(p)
                    }
                    ("Lean.Name.num._override" | "Lean.Name.mkNum", [V::Name(p), V::Nat(n)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Num(*n));
                        V::Name(p)
                    }
                    ("Array.mkEmpty" | "Array.emptyWithCapacity", _) => V::Array(Vec::new()),
                    ("Array.push", [_, V::Array(a), v]) => {
                        let mut a = a.clone();
                        a.push(v.clone());
                        V::Array(a)
                    }
                    (_, []) => self.closed(&Name::parse_escaped(&f))?,
                    _ => return Err(format!("unsupported call {f}")),
                }
            }
            other => return Err(format!("unsupported expression {other:?}")),
        })
    }
}

/// A name as the registry's attributes write it: components joined by `.` (spec 016 FR44's
/// runtime parser reads a numeric component as `Name.num`).
fn dotted(comps: &[Comp]) -> Result<String, String> {
    let mut parts = Vec::new();
    for c in comps {
        match c {
            Comp::Str(s) => {
                if s.contains('.') || s.contains(' ') || (!s.is_empty() && s.parse::<u64>().is_ok())
                {
                    return Err(format!("name component `{s}` has no dotted form"));
                }
                parts.push(s.to_string());
            }
            Comp::Num(n) => parts.push(n.to_string()),
        }
    }
    Ok(parts.join("."))
}

/// A `DiscrTree.Key` in the attributes' syntax.
fn key(v: &V) -> Result<String, String> {
    let nat = |v: &V| match v {
        V::Nat(n) => Ok(*n),
        other => Err(format!("a key's number {other:?}")),
    };
    let name = |v: &V| match v {
        V::Name(c) => dotted(c),
        other => Err(format!("a key's name {other:?}")),
    };
    let V::Ctor(c, fs) = v else {
        return Err(format!("a key {v:?}"));
    };
    Ok(
        match (c.strip_prefix("Lean.Meta.DiscrTree.Key."), fs.as_slice()) {
            (Some("star"), []) => "*".into(),
            (Some("other"), []) => "o".into(),
            (Some("arrow"), []) => "->".into(),
            (Some("const"), [n, a]) => format!("c:{}:{}", name(n)?, nat(a)?),
            (Some("proj"), [n, i, a]) => format!("p:{}:{}:{}", name(n)?, nat(i)?, nat(a)?),
            (Some("lit"), [V::Ctor(l, xs)]) => match (l.as_str(), xs.as_slice()) {
                ("Lean.Literal.natVal", [V::Nat(n)]) => format!("n:{n}"),
                ("Lean.Literal.strVal", [V::Str(s)]) if !s.contains(' ') && !s.is_empty() => {
                    format!("s:{s}")
                }
                _ => return Err(format!("a literal key {l} {xs:?}")),
            },
            _ => return Err(format!("a key {c} {fs:?}")),
        },
    )
}

/// What a declaration's `declare_N` entries register.
#[derive(Default, Debug)]
struct Reg {
    decl: String,
    keys: Option<Result<Vec<String>, String>>,
    dsimproc: bool,
    cbv: bool,
    sets: Vec<&'static str>,
    post: Option<bool>,
    phase: Option<&'static str>,
    /// A grind propagator's key (the function symbol it is registered under, not its own name)
    /// and directions.
    propagator: Option<Result<String, String>>,
    up: bool,
    down: bool,
}

/// The registration call of an init entry's body: callee and argument values.
fn registration_call(ev: &mut Eval<'_>, body: &FnBody) -> Option<(String, Vec<Result<V, String>>)> {
    let mut env: HashMap<u32, Result<V, String>> = HashMap::new();
    for i in &body.instrs {
        let Instr::Vdecl(x, _, e) = i else { continue };
        if let Expr::Fap(f, xs) = e {
            let f = f.to_string();
            if KINDS.iter().any(|(c, _)| *c == f) {
                let vals = xs
                    .iter()
                    .map(|a| match a {
                        Arg::Var(x) => env
                            .get(x)
                            .cloned()
                            .unwrap_or_else(|| Err(format!("unbound x_{x}"))),
                        Arg::Erased => Ok(V::Erased),
                    })
                    .collect();
                return Some((f, vals));
            }
        }
        let plain: HashMap<u32, V> = env
            .iter()
            .filter_map(|(k, v)| v.as_ref().ok().map(|v| (*k, v.clone())))
            .collect();
        env.insert(*x, ev.expr(e, &plain));
    }
    None
}

/// The registration functions read here, by kind.
const KINDS: &[(&str, &str)] = &[
    ("Lean.Meta.Simp.registerBuiltinSimproc", "SimprocDecl"),
    ("Lean.Meta.Simp.registerBuiltinDSimproc", "DSimprocDecl"),
    ("Lean.Meta.Simp.addSimprocBuiltinAttr", "SimprocAttr"),
    ("Lean.Meta.Simp.addSEvalprocBuiltinAttr", "SEvalprocAttr"),
    (
        "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc",
        "CbvSimprocDecl",
    ),
    (
        "Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttr",
        "CbvSimprocAttr",
    ),
    (
        "Lean.Meta.Grind.registerBuiltinUpwardPropagator",
        "GrindUpPropagator",
    ),
    (
        "Lean.Meta.Grind.registerBuiltinDownwardPropagator",
        "GrindDownPropagator",
    ),
];

/// The declaration a hygienic registration entry is for: `<…>._regBuiltin.<decl>.declare_N._@…`.
fn registered_decl(entry: &str) -> Option<String> {
    let (_, rest) = entry.split_once("._regBuiltin.")?;
    let (decl, after) = rest.split_once(".declare_")?;
    let (n, _) = after.split_once("._@.")?;
    (!decl.is_empty() && n.bytes().all(|b| b.is_ascii_digit())).then(|| decl.to_string())
}

fn registrations(module_ir: &[Decl]) -> BTreeMap<String, Reg> {
    let by_name: HashMap<Name, &Decl> = module_ir.iter().map(|d| (d.name().clone(), d)).collect();
    let mut ev = Eval {
        decls: &by_name,
        memo: HashMap::new(),
    };
    let mut out: BTreeMap<String, Reg> = BTreeMap::new();
    for d in module_ir {
        let Decl::Fdecl { name, body, .. } = d else {
            continue;
        };
        let Some(decl) = registered_decl(&name.to_string()) else {
            continue;
        };
        let Some((callee, vals)) = registration_call(&mut ev, body) else {
            continue;
        };
        let kind = KINDS.iter().find(|(c, _)| *c == callee).map(|(_, k)| *k);
        let r = out.entry(decl.clone()).or_insert_with(|| Reg {
            decl: decl.clone(),
            ..Reg::default()
        });
        let bool_arg = |v: Option<&Result<V, String>>| match v {
            Some(Ok(V::Nat(b))) => Some(*b != 0),
            _ => None,
        };
        match kind {
            Some(k @ ("SimprocDecl" | "DSimprocDecl" | "CbvSimprocDecl")) => {
                r.dsimproc = k == "DSimprocDecl";
                r.cbv = k == "CbvSimprocDecl";
                r.keys = Some(match vals.get(1) {
                    Some(Ok(V::Array(ks))) => ks.iter().map(key).collect(),
                    Some(Ok(other)) => Err(format!("keys {other:?}")),
                    Some(Err(e)) => Err(e.clone()),
                    None => Err("no keys argument".into()),
                });
            }
            Some(k @ ("SimprocAttr" | "SEvalprocAttr")) => {
                r.sets
                    .push(if k == "SimprocAttr" { "simp" } else { "seval" });
                // the sets as the attribute names them (`[simp, seval]`)
                r.sets.sort_unstable_by_key(|s| *s != "simp");
                r.post = bool_arg(vals.get(1)).or(r.post);
            }
            Some(k @ ("GrindUpPropagator" | "GrindDownPropagator")) => {
                if k == "GrindUpPropagator" {
                    r.up = true;
                } else {
                    r.down = true;
                }
                r.propagator = Some(match vals.first() {
                    Some(Ok(V::Name(c))) => dotted(c),
                    Some(Ok(other)) => Err(format!("propagator key {other:?}")),
                    Some(Err(e)) => Err(e.clone()),
                    None => Err("no key argument".into()),
                });
            }
            Some("CbvSimprocAttr") => {
                r.cbv = true;
                r.phase = match vals.get(1) {
                    Some(Ok(V::Nat(0))) => Some("pre"),
                    Some(Ok(V::Nat(1))) => Some("eval"),
                    Some(Ok(V::Nat(2))) => Some("post"),
                    _ => None,
                };
            }
            _ => {}
        }
    }
    out
}

/// The line of the declaration `decl` in its module's source: a `builtin_simproc…`,
/// `builtin_dsimproc…` or `builtin_cbv_simproc…` command naming it (by a dotted suffix of its
/// name, as the source's namespace leaves it), else the command (a `declare_…` macro) naming its
/// namespace, which declares it, else the first line naming it.
fn decl_line(src: &str, decl: &str) -> Option<usize> {
    let comps: Vec<&str> = decl.split('.').collect();
    let suffixes: Vec<String> = (1..=comps.len())
        .map(|k| comps[comps.len() - k..].join("."))
        .collect();
    let tokens = |l: &str| -> Vec<String> {
        l.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect()
    };
    let names_it = |l: &str| tokens(l).iter().any(|t| suffixes.contains(t));
    let lines: Vec<&str> = src.lines().collect();
    let command = |l: &str| {
        let t = l.trim_start();
        t.starts_with("builtin_simproc")
            || t.starts_with("builtin_dsimproc")
            || t.starts_with("builtin_cbv_simproc")
            || t.starts_with("builtin_grind_propagator")
    };
    let namespace = comps[..comps.len().saturating_sub(1)].join(".");
    lines
        .iter()
        .position(|l| command(l) && names_it(l))
        .or_else(|| {
            (!namespace.is_empty())
                .then(|| {
                    lines.iter().position(|l| {
                        let t = l.trim_start();
                        t.starts_with("declare_") && tokens(t).iter().any(|w| *w == namespace)
                    })
                })
                .flatten()
        })
        .or_else(|| lines.iter().position(|l| names_it(l)))
        .map(|i| i + 1)
}

/// The crate's active ports.txt entries: Lean name → Rust path.
fn ports(root: &Path, krate: &str) -> Result<HashMap<String, String>, String> {
    let p = root.join("crates").join(krate).join("ports.txt");
    let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
    Ok(text
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| l.split_once(" = "))
        .map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))
        .collect())
}

/// The file defining a Rust path's function and the function's name: the longest module prefix
/// that is a file (`a/b.rs` or `a/b/mod.rs`; the rest are inline modules).
fn rust_file(root: &Path, krate: &str, path: &str) -> Option<(PathBuf, String)> {
    let parts: Vec<&str> = path.split("::").collect();
    let (f, mods) = parts.split_last()?;
    let src = root.join("crates").join(krate).join("src");
    for k in (0..=mods.len()).rev() {
        let rel: PathBuf = mods[..k].iter().collect();
        let cands = if k == 0 {
            vec![src.join("lib.rs")]
        } else {
            vec![
                src.join(&rel).with_extension("rs"),
                src.join(&rel).join("mod.rs"),
            ]
        };
        if let Some(c) = cands.into_iter().find(|c| c.is_file()) {
            return Some((c, f.to_string()));
        }
    }
    None
}

/// The attribute for `r`, at `indent`.
fn attribute(r: &Reg, lean_src: &str, indent: &str) -> Result<String, String> {
    if let Some(k) = &r.propagator {
        let k = k.as_ref().map_err(|e| format!("propagator key: {e}"))?;
        let dirs: Vec<&str> = [(r.up, "up"), (r.down, "down")]
            .iter()
            .filter(|(on, _)| *on)
            .map(|(_, d)| *d)
            .collect();
        return Ok(format!(
            "{indent}#[lean_obj::builtin_grind_propagator(\n{indent}    \"{k}\",\n{indent}    decl = \"{}\",\n{indent}    lean_src = \"{lean_src}\",\n{indent}    {}\n{indent})]\n",
            r.decl,
            dirs.join(", ")
        ));
    }
    let keys = match &r.keys {
        Some(Ok(k)) => k.join(" "),
        Some(Err(e)) => return Err(format!("keys: {e}")),
        None => return Err("no declaration entry (keys)".into()),
    };
    let (attr, extra) = if r.cbv {
        let phase = r.phase.ok_or("no cbv attribute entry (phase)")?;
        ("builtin_cbv_simproc", format!("phase = \"{phase}\""))
    } else {
        let mut extra = Vec::new();
        // `sets` defaults to `simp`; a `builtin_simproc_decl` adds no attribute (`sets = ""`)
        if r.sets != ["simp"] {
            extra.push(format!("sets = \"{}\"", r.sets.join(" ")));
        }
        if r.post == Some(false) {
            extra.push("pre".to_string());
        }
        let attr = if r.dsimproc {
            "builtin_dsimproc"
        } else {
            "builtin_simproc"
        };
        (attr, extra.join(", "))
    };
    let mut s = format!(
        "{indent}#[lean_obj::{attr}(\n{indent}    decl = \"{}\",\n{indent}    lean_src = \"{lean_src}\",\n{indent}    keys = \"{keys}\"",
        r.decl
    );
    if !extra.is_empty() {
        s.push_str(&format!(",\n{indent}    {extra}"));
    }
    s.push_str(&format!("\n{indent})]\n"));
    Ok(s)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let val = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1).cloned())
    };
    let krate = val("--crate").ok_or("builtin-attrs: --crate C")?;
    let only: Vec<String> = args
        .windows(2)
        .filter(|w| w[0] == "--module")
        .map(|w| w[1].clone())
        .collect();
    let write = args.iter().any(|a| a == "--write");
    // `--propagators`: the grind propagators instead (their attribute names its key)
    let propagators = args.iter().any(|a| a == "--propagators");
    let root = crate::util::repo_root();
    let sysroot = crate::gen_check::lean_sysroot()?;
    let search = vec![sysroot.join("lib").join("lean")];
    let lean_src_root = sysroot.join("src").join("lean");
    let ports = ports(&root, &krate)?;
    // The crate's modules with registry init steps of these kinds.
    let exports = root.join("crates").join(&krate).join("src/gen/exports.rs");
    let text =
        std::fs::read_to_string(&exports).map_err(|e| format!("{}: {e}", exports.display()))?;
    let mut modules = Vec::new();
    let mut current: Option<String> = None;
    for l in text.lines() {
        let t = l.trim_start();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            current = m.strip_suffix("\";").map(str::to_string);
        } else if t.starts_with("init_steps ")
            && [
                "SimprocDecl",
                "CbvSimprocDecl",
                "GrindUpPropagator",
                "GrindDownPropagator",
            ]
            .iter()
            .any(|k| t.contains(k))
            && let Some(m) = current.take()
            && (only.is_empty() || only.contains(&m))
        {
            modules.push(m);
        }
    }
    let (mut written, mut skipped, mut problems) = (0usize, 0usize, Vec::new());
    for m in &modules {
        let ir = lean_abi_gen::calls::module_ir(&search, m)?;
        let regs = registrations(&ir.decls);
        let src_rel = format!("{}.lean", m.replace('.', "/"));
        let src = std::fs::read_to_string(lean_src_root.join(&src_rel)).unwrap_or_default();
        println!("== {m}: {} registered declarations", regs.len());
        for r in regs.values() {
            if r.propagator.is_some() != propagators {
                continue;
            }
            let Some(path) = ports.get(&r.decl) else {
                println!("  {}: not ported (no active ports.txt entry)", r.decl);
                continue;
            };
            let Some(line) = decl_line(&src, &r.decl) else {
                problems.push(format!("{}: no line in {src_rel}", r.decl));
                continue;
            };
            let Some((file, f)) = rust_file(&root, &krate, path) else {
                problems.push(format!("{}: no file for {path}", r.decl));
                continue;
            };
            let code = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
            let mut lines: Vec<String> = code.lines().map(str::to_string).collect();
            let defs: Vec<usize> = lines
                .iter()
                .enumerate()
                .filter(|(_, l)| {
                    let t = l.trim_start();
                    let t = t.strip_prefix("pub ").unwrap_or(t);
                    let t = t.strip_prefix("pub(crate) ").unwrap_or(t);
                    t.strip_prefix("fn ").is_some_and(|r| {
                        r.starts_with(&format!("{f}(")) || r.starts_with(&format!("{f}<"))
                    })
                })
                .map(|(i, _)| i)
                .collect();
            // Several: the one inside the path's inline module (`…::exports::f`).
            let inline = path.rsplit("::").nth(1).unwrap_or_default();
            let defs = if defs.len() > 1 {
                let open = lines.iter().position(|l| {
                    let t = l.trim_start();
                    let t = t.strip_prefix("pub ").unwrap_or(t);
                    t.starts_with(&format!("mod {inline} {{"))
                });
                match open {
                    Some(o) => defs.into_iter().filter(|d| *d > o).collect(),
                    None => defs,
                }
            } else {
                defs
            };
            // None: a function a `macro_rules!` invocation defines (`f = …;`, `f(…)`), whose
            // macro passes the entry's attributes on (`$(#[$a:meta])*`).
            let defs = if defs.is_empty() {
                lines
                    .iter()
                    .enumerate()
                    .filter(|(_, l)| {
                        let t = l.trim_start();
                        t.strip_prefix(f.as_str()).is_some_and(|r| {
                            r.starts_with(" =") || r.starts_with('(') || r.starts_with(',')
                        })
                    })
                    .map(|(i, _)| i)
                    .collect()
            } else {
                defs
            };
            let [at] = defs.as_slice() else {
                problems.push(format!(
                    "{}: {} definitions of fn {f} in {}",
                    r.decl,
                    defs.len(),
                    file.display()
                ));
                continue;
            };
            // Above the function's own attributes (not its doc comment).
            let mut top = *at;
            while top > 0 && lines[top - 1].trim_start().starts_with("#[") {
                top -= 1;
            }
            if lines[top..*at]
                .iter()
                .any(|l| l.contains("#[lean_obj::builtin_"))
                || (top > 0 && lines[top - 1].trim_start().starts_with(')'))
            {
                skipped += 1;
                continue;
            }
            let indent: String = lines[*at]
                .chars()
                .take_while(|c| c.is_whitespace())
                .collect();
            let a = match attribute(r, &format!("{src_rel}:{line}"), &indent) {
                Ok(a) => a,
                Err(e) => {
                    problems.push(format!("{}: {e}", r.decl));
                    continue;
                }
            };
            print!("  {} -> {}::{f}\n{a}", r.decl, file.display());
            if write {
                let new: Vec<String> = a.lines().map(str::to_string).collect();
                lines.splice(top..top, new);
                let mut out = lines.join("\n");
                out.push('\n');
                std::fs::write(&file, out).map_err(|e| e.to_string())?;
                written += 1;
            }
        }
    }
    for p in &problems {
        println!("problem: {p}");
    }
    println!(
        "builtin-attrs: {} module(s), {written} attribute(s) written, {skipped} already there, {} problem(s)",
        modules.len(),
        problems.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR44: a registration entry names its declaration (`_regBuiltin.<decl>.declare_N`).
    #[test]
    fn registered_decls_are_read_from_hygienic_entries() {
        assert_eq!(
            registered_decl(
                "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0._regBuiltin.Nat.reduceAdd.declare_34._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.2577847471._hygCtx._hyg.26"
            )
            .as_deref(),
            Some("Nat.reduceAdd")
        );
        assert_eq!(registered_decl("Lean.Meta.Simp.reduceAdd"), None);
    }

    /// spec 016 FR44: keys print in the attributes' syntax.
    #[test]
    fn keys_print_in_the_attribute_syntax() {
        let c = |n: &str, a| {
            V::Ctor(
                "Lean.Meta.DiscrTree.Key.const".into(),
                vec![
                    V::Name(n.split('.').map(|s| Comp::Str(s.into())).collect()),
                    V::Nat(a),
                ],
            )
        };
        assert_eq!(key(&c("HAdd.hAdd", 6)).unwrap(), "c:HAdd.hAdd:6");
        assert_eq!(
            key(&V::Ctor("Lean.Meta.DiscrTree.Key.star".into(), vec![])).unwrap(),
            "*"
        );
        let lit = V::Ctor(
            "Lean.Meta.DiscrTree.Key.lit".into(),
            vec![V::Ctor("Lean.Literal.natVal".into(), vec![V::Nat(3)])],
        );
        assert_eq!(key(&lit).unwrap(), "n:3");
    }
}
