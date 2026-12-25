//! `cargo xtask c-functions [--check] [--stock DIR]`: writes engines/slean-ir/data/c_functions.txt, the functions of
//! stock Lean's `lean.h` (spec 003 FR26: `slean_ir::c_types`), as the stock toolchain's C compiler reads them: a
//! line for each, its name, whether the header defines it (`inline`) or only declares it (`declared`), and
//! its type.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::{Command, Output};

pub const USAGE: &str = "  c-functions [--check] [--stock DIR]
      Writes engines/slean-ir/data/c_functions.txt: the functions of stock Lean's lean.h, which of them it
      defines, and their C types (spec 003 FR26). --check: fails when the file is not that of the stock
      toolchain.
";

const FILE: &str = "engines/slean-ir/data/c_functions.txt";

/// What the C compiler of the toolchain at `stock` says of the `lean.h` of the headers `include` followed by `text`, with
/// the arguments `args`.
fn compile(stock: &Path, include: &Path, text: &str, args: &[&str]) -> Result<Output, String> {
    static FILES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = FILES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = format!("slean-c-functions-{}-{n}.c", std::process::id());
    let file = std::env::temp_dir().join(name);
    let err = |e: std::io::Error| format!("{}: {e}", file.display());
    // (by its path: what a `-I` names comes behind the toolchain's own headers)
    let header = include.join("lean").join("lean.h");
    let header = format!("#include \"{}\"\n{text}", header.display());
    std::fs::write(&file, header).map_err(err)?;
    let mut leanc = Command::new(stock.join("bin").join("leanc"));
    let out = leanc.args(["-c", "-fsyntax-only"]).args(args).arg(&file);
    let out = out.output().map_err(|e| format!("leanc: {e}"));
    let _ = std::fs::remove_file(&file);
    out
}

/// The type of the result of a function of type `ty`: what is before its parameters.
fn result(ty: &str) -> &str {
    let ty = ty.split(" __attribute__").next().unwrap_or(ty);
    let mut open = 0;
    for (at, c) in ty.char_indices().rev() {
        open += i32::from(c == ')') - i32::from(c == '(');
        if open == 0 {
            return ty[..at].trim();
        }
    }
    ty
}

/// The functions of the `lean.h` of the headers `include`, as the C compiler of the toolchain at `stock` reads it, each with the
/// rest of its line: `inline` or `declared`, and its type as `slean_ir::c_types::declared` writes one.
fn functions(stock: &Path, include: &Path) -> Result<BTreeMap<String, String>, String> {
    let ast = ["-Xclang", "-ast-dump=json", "-Xclang"];
    let ast = [&ast[..], &["-ast-dump-filter=lean_"]].concat();
    let ast = compile(stock, include, "", &ast)?;
    // the names `lean.h` gives `lean_object *` (`b_lean_obj_arg`)
    let mut objects = BTreeSet::from(["lean_object *".to_string()]);
    let c = |t: &str, objects: &BTreeSet<String>| match t {
        "unsigned char" => "uint8_t".to_string(),
        "unsigned short" => "uint16_t".into(),
        "unsigned int" => "uint32_t".into(),
        t if objects.contains(t) => "lean_object*".into(),
        t => t.into(),
    };
    let mut all = BTreeMap::new();
    for d in serde_json::Deserializer::from_slice(&ast.stdout).into_iter::<serde_json::Value>() {
        let d = d.map_err(|e| format!("the C compiler's reading of lean.h: {e}"))?;
        let (name, ty) = (&d["name"], &d["type"]["qualType"]);
        let (Some(name), Some(ty)) = (name.as_str(), ty.as_str()) else {
            continue;
        };
        if d["kind"] == "TypedefDecl" && objects.contains(ty) {
            objects.insert(name.into());
        }
        if d["kind"] != "FunctionDecl" {
            continue;
        }
        let result = c(result(ty), &objects);
        let inner = || d["inner"].as_array().into_iter().flatten();
        let params = inner().filter(|p| p["kind"] == "ParmVarDecl");
        let mut params: Vec<String> = params
            .filter_map(|p| Some(c(p["type"]["qualType"].as_str()?, &objects)))
            .collect();
        if ty.contains("(void)") && params.is_empty() {
            params.push("void".into());
        }
        // (it may be declared before it is defined)
        let defined = inner().any(|p| p["kind"] == "CompoundStmt");
        let line = |how: &str| format!("{how} {result}({})", params.join(", "));
        if defined || !all.contains_key(name) {
            all.insert(
                name.into(),
                line(if defined { "inline" } else { "declared" }),
            );
        }
    }
    match all.contains_key("lean_nat_add") {
        true => Ok(all),
        false => Err(format!(
            "{}: no lean.h that stock Lean's leanc reads: {}",
            include.display(),
            String::from_utf8_lossy(&ast.stderr)
        )),
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let (mut check, mut stock) = (false, None);
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--check" => check = true,
            "--stock" => stock = args.next(),
            _ => return Err(format!("c-functions: unknown argument {a}\n{USAGE}")),
        }
    }
    let stock = crate::util::stock_dir(stock.as_deref())?;
    let file = crate::util::repo_root().join(FILE);
    let functions = functions(&stock, &stock.join("include"))?;
    let new: String = functions
        .iter()
        .map(|(f, rest)| format!("{f} {rest}\n"))
        .collect();
    if !check {
        return std::fs::write(&file, new).map_err(|e| format!("{FILE}: {e}"));
    }
    match std::fs::read_to_string(&file).map_err(|e| format!("{FILE}: {e}"))? == new {
        true => Ok(()),
        false => Err(format!(
            "{FILE} is not the stock toolchain's: `cargo xtask c-functions`"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::{compile, functions};
    use slean_ir::Name;
    use slean_ir::c_types;
    use slean_ir::types::{Decl, DeclInfo, ExternEntry, FnBody, IrType, Param, Terminal};
    use std::path::Path;

    /// spec 003 FR26: the C functions that a package's externs and exports are compared with are those of
    /// the stock toolchain's `lean.h`.
    #[test]
    fn the_c_functions_are_the_stock_headers() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let args = ["--check", "--stock", &stock.display().to_string()].map(String::from);
        super::run(args.into_iter()).unwrap();
    }

    /// spec 003 FR36: slean's `lean.h` has every function of stock Lean's, with its types, so that C code which was written for that one
    /// compiles.
    #[test]
    fn sleans_header_has_every_function_of_the_stock_header() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let ours = crate::util::repo_root().join("engines/slean-rt/include");
        let ours = functions(&stock, &ours).unwrap();
        let theirs = functions(&stock, &stock.join("include")).unwrap();
        assert!(theirs.len() > 700, "{}", theirs.len());
        // (it's slean's that was read: functions of its own are in it)
        assert!(
            ours.contains_key("lean_name_eq_fast") && !theirs.contains_key("lean_name_eq_fast")
        );
        let ty = |line: &str| line.split_once(' ').map(|(_, ty)| ty.to_string());
        let missing: Vec<String> = theirs
            .iter()
            .filter(|(f, line)| ours.get(*f).and_then(|l| ty(l)) != ty(line))
            .map(|(f, line)| format!("{f} {line}, ours: {:?}", ours.get(f)))
            .collect();
        assert!(missing.is_empty(), "{missing:#?}");
    }

    /// The types of C that a parameter or a result of a declaration can have.
    const TYPES: [(&str, IrType); 8] = [
        ("lean_object*", IrType::Object),
        ("uint8_t", IrType::UInt8),
        ("uint16_t", IrType::UInt16),
        ("uint32_t", IrType::UInt32),
        ("uint64_t", IrType::UInt64),
        ("size_t", IrType::USize),
        ("double", IrType::Float),
        ("float", IrType::Float32),
    ];

    /// `lean.h`'s functions, each with the types of its result and its parameters (an object for one that no
    /// declaration can have), but those that take a pointer to a function.
    fn header() -> Vec<(String, Vec<IrType>)> {
        let file = std::fs::read_to_string(crate::util::repo_root().join(super::FILE)).unwrap();
        let types = |f: &str| {
            let ty = c_types::in_header(f).unwrap().ty.strip_suffix(')')?;
            let (result, params) = ty.split_once('(').filter(|t| !t.1.contains('('))?;
            let of = |c: &str| {
                let known = TYPES.iter().find(|t| t.0 == c);
                known.map_or(IrType::Object, |t| t.1.clone())
            };
            let params = params.split(", ").filter(|p| !["", "void"].contains(p));
            Some(std::iter::once(result).chain(params).map(of).collect())
        };
        let names = file.lines().filter_map(|l| l.split(' ').next());
        names
            .filter_map(|f| Some((f.to_string(), types(f)?)))
            .collect()
    }

    fn params(types: &[IrType]) -> Vec<Param> {
        let param = |(x, ty): (u32, &IrType)| Param {
            x,
            borrow: false,
            ty: ty.clone(),
        };
        // (`void`: a declaration that takes nothing is a function still)
        (1..)
            .zip(types.iter().chain(&[IrType::Void]))
            .map(param)
            .collect()
    }

    /// `d`'s C as the backend writes it, under the name `f`: its result, its parameters and the same with
    /// names, and these names.
    fn c(d: &Decl) -> [String; 4] {
        let ty = c_types::declared(d);
        let (result, params) = ty.strip_suffix(')').unwrap().split_once('(').unwrap();
        let own = params.split(", ").filter(|p| !p.is_empty()).enumerate();
        let args: Vec<String> = own.clone().map(|(x, _)| format!("x{x}")).collect();
        let own: Vec<String> = own.map(|(x, p)| format!("{p} x{x}")).collect();
        [
            result.into(),
            params.into(),
            own.join(", "),
            args.join(", "),
        ]
    }

    /// Checks that slean refuses the declarations `all`, whose C is `lines`, as stock Lean's C compiler
    /// does after `lean.h`; how many both refuse.
    fn compare(stock: &Path, all: &[(&String, Decl)], lines: &[String]) -> usize {
        let headers = stock.join("include");
        let out = compile(stock, &headers, &lines.join("\n"), &["-ferror-limit=0"]).unwrap();
        let text = String::from_utf8(out.stderr).unwrap();
        let line = |l: &str| {
            let (at, _) = l.split_once(": error: ")?;
            at.rsplit(':').nth(1)?.parse::<usize>().ok()
        };
        // (the first line is the `#include`)
        let theirs: std::collections::BTreeSet<usize> =
            text.lines().filter_map(line).map(|l| l - 2).collect();
        let wrong = (0..all.len())
            .filter(|i| c_types::refused(all[*i].0, &all[*i].1).is_some() != theirs.contains(i));
        let wrong: Vec<&String> = wrong.map(|i| &lines[i]).take(10).collect();
        assert!(wrong.is_empty(), "not the same for {wrong:#?}");
        theirs.len()
    }

    /// spec 003 FR26: slean refuses a package's extern of a function of `lean.h` where stock Lean's C compiler
    /// does and nowhere else: each function of the header is declared with its own types, with every other
    /// that an extern can have in place of each, and with a parameter less or more.
    #[test]
    #[cfg(target_os = "linux")]
    fn stock_leans_c_compiler_refuses_the_same_externs() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let functions = header();
        let mut all = Vec::new();
        for (f, own) in &functions {
            let mut add = |types: &[IrType]| {
                let ext = vec![ExternEntry::Standard(Name::from_dotted("all"), f.clone())];
                let d = Decl::Extern {
                    name: Name::from_dotted("f"),
                    params: params(&types[1..]),
                    ty: types[0].clone(),
                    ext,
                };
                all.push((f, d));
            };
            add(own);
            if own.len() > 1 {
                add(&own[..own.len() - 1]);
            }
            for (_, t) in &TYPES {
                add(&[&own[..], std::slice::from_ref(t)].concat());
                for at in 0..own.len() {
                    let mut types = own.clone();
                    types[at] = t.clone();
                    add(&types);
                }
            }
        }
        // each in a function of its own, so that a wrong one is not compared with the next; it is called
        // there, as in the C of the module that declares an extern
        let line = |(i, (f, d)): (usize, &(&String, Decl))| {
            let [result, params, own, args] = c(d);
            format!("{result} t{i}({own}) {{ extern {result} {f}({params}); return {f}({args}); }}")
        };
        let lines: Vec<String> = all.iter().enumerate().map(line).collect();
        let refused = compare(&stock, &all, &lines);
        assert!(refused > 15_000 && refused < all.len() - functions.len() / 2);
    }

    /// spec 003 FR26: the same of the functions that a package exports under the names of `lean.h`'s, with
    /// the header's types and with every other result.
    #[test]
    #[cfg(target_os = "linux")]
    fn stock_leans_c_compiler_refuses_the_same_exports() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let functions = header();
        let results = std::iter::once(None).chain(TYPES.iter().map(|t| Some(&t.1)));
        // (a file for each: a C file defines a function once)
        for result in results {
            let define = |(f, own): &'_ (String, Vec<IrType>)| Decl::Fdecl {
                name: Name::from_dotted(f),
                params: params(&own[1..]),
                ty: result.unwrap_or(&own[0]).clone(),
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Unreachable,
                },
                info: DeclInfo::default(),
            };
            let all: Vec<(&String, Decl)> = functions.iter().map(|f| (&f.0, define(f))).collect();
            let line = |(f, d): &(&String, Decl)| {
                let [result, _, own, _] = c(d);
                format!("LEAN_EXPORT {result} {f}({own}) {{ for (;;); }}")
            };
            let lines: Vec<String> = all.iter().map(line).collect();
            let refused = compare(&stock, &all, &lines);
            assert!(refused > 500 && refused < all.len(), "{refused}");
        }
    }
}
