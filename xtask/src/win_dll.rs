//! spec 035 FR10 on Windows: slean's libleanshared as a set of DLLs.
//!
//! A PE image exports at most 65,535 symbols (its ordinals are 16 bits), and slean's library
//! exports about four times that: the compiled functions and data of Init, Std, Lean and Lake, the
//! runtime's C ABI (`lean_*`) and the module initializers. Stock Lean splits its compiled code over
//! six DLLs. slean keeps all of its code in one, `libleanshared.dll`: the multi-call binary's link
//! done a second time as a DLL, from the same objects, as on Linux. That DLL exports the data, the C
//! ABI, the initializers and as many functions as fit. Five thin DLLs under the stock toolchain's
//! other names (`libInit_shared.dll`, `libleanshared_1.dll`, `libleanshared_2.dll`,
//! `libleanshared_3.dll`, `libLake_shared.dll`) export the remaining functions, each a stub that
//! jumps through the main DLL's symbol table, `slean_win_syms`: the sorted in-process table of
//! slean's Lean-ABI symbols that the Windows binary already links (spec 035 FR11), which the main
//! DLL exports. One copy of the code and of the runtime, no thread-local storage across DLLs, and
//! every export a name a program compiled against Lean finds in one of the six import libraries it
//! links.
//!
//! Everything here is a pure function of the binary's link arguments, its symbol table and the
//! symbol table's order, except [`link_set`], which runs the links.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The most exports a PE image holds.
pub const MAX_EXPORTS: usize = 65_535;

/// The main DLL: all of slean's code.
pub const MAIN_DLL: &str = "libleanshared.dll";

/// The thin DLLs, in the order they are filled: the stock toolchain's other library names, which
/// its Lake looks for in a toolchain's `bin` (`Lake.leanSharedDynlibs`, `libleanshared_3` since
/// v4.37) and a program compiled against Lean imports from.
pub const THIN_DLLS: [&str; 5] = [
    "libInit_shared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
    "libleanshared_3.dll",
    "libLake_shared.dll",
];

/// The symbol table the main DLL exports and the thin DLLs jump through (`build_win_symtab`).
pub const TABLE: &str = "slean_win_syms";

/// The bytes of one table entry (`{ const char *name; void *addr; }`) and the offset of its address.
const ENTRY_SIZE: usize = 16;
const ADDR_OFFSET: usize = 8;

/// Exports the main DLL keeps free for the symbols its objects declare exported themselves
/// (`__declspec(dllexport)`: `slean_win_symtab_lookup`, `slean_win_symtab_all`).
const MAIN_RESERVE: usize = 64;

/// The thin DLLs' entry point: a `DllMain` that accepts every notification.
const THIN_ENTRY: &str = "slean_thin_entry";

/// A thin DLL's own `slean_lib_main`, which jumps to the main DLL's.
const THIN_MAIN: &str = "slean_thin_main";

/// Whether a program compiled against Lean, or a shim compiled for it, may import `name` from the
/// library.
pub fn exportable(name: &str) -> bool {
    // Everything the symbol table holds (`build_win_symtab`'s Lean-ABI names, which a Linux
    // library exports dynamically: Lean's compiled functions and data, `lp_` for a package's, the
    // runtime's C ABI, the module initializers, and slean's own C entry points such as the
    // `slean_aot_resolve` that compiled shims call), but the table's own entries (its lookup and
    // `slean_win_symtab_all`), which the main DLL exports itself.
    !name.is_empty() && !name.starts_with("slean_win_symtab")
}

/// Whether `name` must be exported by the main DLL itself: its data (a stub can only stand for a
/// function), the runtime's C ABI and the module initializers.
fn direct_only(name: &str, data: &BTreeSet<String>) -> bool {
    data.contains(name) || !(name.starts_with("l_") || name.starts_with("lp_"))
}

/// The family of a compiled function, the order in which the DLLs are filled (`0` Init and the
/// rest, `1` Std, `2` Lean, `3` Lake), so that a family stays together as far as the room allows.
fn family(name: &str) -> u8 {
    let body = name
        .strip_prefix("l___private_")
        .or_else(|| name.strip_prefix("l_"))
        .unwrap_or(name);
    let starts = |p: &str| {
        body.strip_prefix(p)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('_'))
    };
    if name.starts_with("lp_") || starts("Lean") {
        2
    } else if starts("Lake") {
        3
    } else if starts("Std") {
        1
    } else {
        0
    }
}

/// Which DLL exports each exportable symbol of the table.
#[derive(Debug, PartialEq, Eq)]
pub struct Plan {
    /// The main DLL's exports: each name, and whether it is data.
    pub direct: Vec<(String, bool)>,
    /// Each thin DLL's functions ([`THIN_DLLS`]' order): each one's index in the table, and its
    /// name.
    pub thin: Vec<Vec<(usize, String)>>,
}

/// The [`Plan`] for the symbol table `table` (its names in the table's order), of which `data` are
/// data: the main DLL gets the data, the C ABI and the initializers, then the functions by family
/// and name until it holds [`MAX_EXPORTS`] (less what it keeps for itself); the thin DLLs get the
/// rest, in order, each up to [`MAX_EXPORTS`].
pub fn plan(table: &[String], data: &BTreeSet<String>) -> Result<Plan, String> {
    let mut direct: Vec<(String, bool)> = Vec::new();
    let mut functions: Vec<(u8, usize)> = Vec::new();
    for (i, name) in table.iter().enumerate() {
        if !exportable(name) {
            continue;
        }
        if direct_only(name, data) {
            direct.push((name.clone(), data.contains(name)));
        } else {
            functions.push((family(name), i));
        }
    }
    functions.sort_by(|a, b| (a.0, &table[a.1]).cmp(&(b.0, &table[b.1])));
    // the main DLL also exports `slean_lib_main` and the table
    let room = (MAX_EXPORTS - MAIN_RESERVE - 2).saturating_sub(direct.len());
    if direct.len() + 2 + MAIN_RESERVE > MAX_EXPORTS {
        return Err(format!(
            "spec 035 FR10: {} data symbols, C ABI functions and initializers exceed what one DLL \
             exports ({MAX_EXPORTS})",
            direct.len()
        ));
    }
    let mut rest = functions.into_iter();
    for (_, i) in rest.by_ref().take(room) {
        direct.push((table[i].clone(), false));
    }
    // each thin DLL also exports `slean_lib_main`
    let per_thin = MAX_EXPORTS - 1;
    let mut thin: Vec<Vec<(usize, String)>> = Vec::new();
    for _ in THIN_DLLS {
        thin.push(
            rest.by_ref()
                .take(per_thin)
                .map(|(_, i)| (i, table[i].clone()))
                .collect(),
        );
    }
    let left = rest.count();
    if left > 0 {
        return Err(format!(
            "spec 035 FR10: {left} functions do not fit the {} DLLs ({MAX_EXPORTS} exports each): \
             another thin DLL is needed",
            THIN_DLLS.len() + 1
        ));
    }
    Ok(Plan { direct, thin })
}

/// The main DLL's module definition: its name, `slean_lib_main` (the binary's `main`, which a
/// launcher calls), the table, and the planned exports, data marked as such (a program imports
/// data through the auto-import of its `__imp_` pointer, never through a thunk).
pub fn main_def(plan: &Plan) -> String {
    let mut s = format!("LIBRARY {MAIN_DLL}\nEXPORTS\n");
    s.push_str(&format!("  {} = main\n", crate::shared_lib::ENTRY));
    s.push_str(&format!("  {TABLE} DATA\n"));
    for (name, is_data) in &plan.direct {
        if *is_data {
            s.push_str(&format!("  {name} DATA\n"));
        } else {
            s.push_str(&format!("  {name}\n"));
        }
    }
    s
}

/// A thin DLL's module definition: its name, `slean_lib_main` (a stub of its own, so that each DLL
/// of the set is recognizably slean's) and its functions.
pub fn thin_def(dll: &str, functions: &[(usize, String)]) -> String {
    let mut s = format!(
        "LIBRARY {dll}\nEXPORTS\n  {} = {THIN_MAIN}\n",
        crate::shared_lib::ENTRY
    );
    for (_, name) in functions {
        s.push_str(&format!("  {name}\n"));
    }
    s
}

/// A thin DLL's code (x86-64, GNU assembler syntax): an entry point that accepts every
/// notification, `slean_lib_main` through the main DLL's import, and each function a stub that
/// loads the table's address from its import and jumps to the function's entry, the arguments
/// untouched (`rax` is no argument register).
pub fn thin_asm(functions: &[(usize, String)]) -> String {
    let mut s = String::with_capacity(96 + functions.len() * 128);
    s.push_str("\t.text\n");
    let def = |s: &mut String, name: &str| {
        s.push_str(&format!(
            "\t.globl\t{name}\n\t.def\t{name}; .scl 2; .type 32; .endef\n\t.p2align\t4\n{name}:\n"
        ));
    };
    def(&mut s, THIN_ENTRY);
    s.push_str("\tmovl\t$1, %eax\n\tretq\n");
    // the thin DLL's `slean_lib_main` (exported under that name by its definition): a symbol of
    // that name would clash with the main DLL's import library, which defines its thunk
    def(&mut s, THIN_MAIN);
    s.push_str(&format!(
        "\tjmpq\t*__imp_{}(%rip)\n",
        crate::shared_lib::ENTRY
    ));
    for (i, name) in functions {
        def(&mut s, name);
        s.push_str(&format!(
            "\tmovq\t__imp_{TABLE}(%rip), %rax\n\tjmpq\t*{}(%rax)\n",
            i * ENTRY_SIZE + ADDR_OFFSET
        ));
    }
    s
}

/// The C compiler driver's flags of the binary's link that choose the target and the toolchain
/// (`--target`, `--sysroot`, `-resource-dir`, `-fuse-ld`, `--ld-path`): the thin DLLs' links take
/// them too.
pub fn driver_flags(args: &[String]) -> Vec<String> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let joined = [
            "--target=",
            "--sysroot=",
            "-resource-dir=",
            "-fuse-ld=",
            "--ld-path=",
        ];
        if joined.iter().any(|p| a.starts_with(p)) {
            v.push(a.clone());
        } else if (a == "-target" || a == "--sysroot" || a == "-resource-dir") && i + 1 < args.len()
        {
            v.push(a.clone());
            v.push(args[i + 1].clone());
            i += 1;
        }
        i += 1;
    }
    v
}

/// The binary's link arguments `args` turned into the main DLL's: `-shared`, written to `out`,
/// with the module definition `def` and the import library `implib`.
pub fn main_link_args(args: &[String], out: &Path, def: &Path, implib: &Path) -> Vec<String> {
    let mut v = Vec::with_capacity(args.len() + 4);
    v.push("-shared".to_string());
    let mut i = 0;
    while i < args.len() {
        if args[i] == "-o" && i + 1 < args.len() {
            v.push("-o".to_string());
            v.push(out.display().to_string());
            i += 2;
            continue;
        }
        v.push(args[i].clone());
        i += 1;
    }
    v.push(def.display().to_string());
    v.push(format!("-Wl,--out-implib,{}", implib.display()));
    v
}

/// A thin DLL's link: its object `obj` and module definition `def` against the main DLL's import
/// library `main_implib`, without the C runtime (its entry point is its own), written to `out`
/// with the import library `implib`.
pub fn thin_link_args(
    driver: &[String],
    obj: &Path,
    def: &Path,
    main_implib: &Path,
    out: &Path,
    implib: &Path,
) -> Vec<String> {
    let mut v = driver.to_vec();
    v.extend([
        "-shared".to_string(),
        "-nostdlib".to_string(),
        format!("-Wl,--entry,{THIN_ENTRY}"),
        "-o".to_string(),
        out.display().to_string(),
        obj.display().to_string(),
        def.display().to_string(),
        main_implib.display().to_string(),
        format!("-Wl,--out-implib,{}", implib.display()),
    ]);
    v
}

/// The import library of a DLL: `lib<name>.dll.a`.
pub fn import_library(dll: &str) -> String {
    format!("{dll}.a")
}

/// Whether `args` link a Windows executable (its output ends with `.exe`).
pub fn links_windows_exe(args: &[String]) -> bool {
    args.windows(2)
        .any(|w| w[0] == "-o" && w[1].to_ascii_lowercase().ends_with(".exe"))
        && !args.iter().any(|a| a == "-shared")
}

/// The data symbols among `names` in the linked image `exe`'s symbol table, and the names it does
/// not define (none, for the binary that links the symbol table).
fn image_data_symbols(
    exe: &Path,
    names: &BTreeSet<String>,
) -> Result<(BTreeSet<String>, BTreeSet<String>), String> {
    use object::{Object, ObjectSymbol, SymbolKind};
    let bytes = std::fs::read(exe).map_err(|e| format!("{}: {e}", exe.display()))?;
    let file = object::File::parse(&*bytes).map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut data = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for s in file.symbols() {
        // a real definition: in a section (an absolute or undefined symbol is none)
        if !s.is_definition() || !s.is_global() || s.section_index().is_none() {
            continue;
        }
        let Ok(name) = s.name() else { continue };
        if !names.contains(name) {
            continue;
        }
        seen.insert(name.to_string());
        if s.kind() == SymbolKind::Data {
            data.insert(name.to_string());
        }
    }
    let missing = names.difference(&seen).cloned().collect();
    Ok((data, missing))
}

/// Runs `cc` with `args` (through a response file beside `rsp` when the command is long: Windows
/// limits one to 32,767 characters), a failure an error naming `what`.
fn run(cc: &str, args: &[String], what: &str, rsp: &Path) -> Result<(), String> {
    let mut c = Command::new(cc);
    if args.iter().map(|a| a.len() + 3).sum::<usize>() > 8_000 {
        std::fs::write(rsp, response_file(args)).map_err(|e| format!("{}: {e}", rsp.display()))?;
        c.arg(format!("@{}", rsp.display()));
    } else {
        c.args(args);
    }
    let s = c.status().map_err(|e| format!("{cc}: {e}"))?;
    if s.success() {
        Ok(())
    } else {
        Err(format!("spec 035 FR10: linking {what} failed ({s})"))
    }
}

/// A response file of `args` as the C compiler driver reads one (GNU style, the tokenizer
/// `shared_lib`'s expansion mirrors): one argument a line, each backslash, quote and white space
/// escaped with a backslash.
pub fn response_file(args: &[String]) -> String {
    let mut s = String::new();
    for a in args {
        for ch in a.chars() {
            if matches!(ch, '\\' | '"' | '\'') || ch.is_whitespace() {
                s.push('\\');
            }
            s.push(ch);
        }
        s.push('\n');
    }
    s
}

/// The DLLs ([`MAIN_DLL`] and [`THIN_DLLS`]) and their import libraries, written to `dir` (the main
/// DLL as `main_out`), from
/// the binary's link `args` (expanded) run by the C compiler driver `cc`, the binary it wrote
/// (`exe`, whose symbol table tells data from functions) and the symbol table's names in order
/// (`table`, the file `build_win_symtab` writes).
pub fn link_set(
    cc: &str,
    args: &[String],
    exe: &Path,
    table: &Path,
    main_out: &Path,
) -> Result<(), String> {
    let dir = main_out
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let text = std::fs::read_to_string(table).map_err(|e| format!("{}: {e}", table.display()))?;
    let names: Vec<String> = text.lines().map(str::to_string).collect();
    let wanted: BTreeSet<String> = names.iter().filter(|n| exportable(n)).cloned().collect();
    let (data, missing) = image_data_symbols(exe, &wanted)?;
    if !missing.is_empty() {
        let first: Vec<&String> = missing.iter().take(5).collect();
        return Err(format!(
            "spec 035 FR10: {} has no symbol for {} of the symbol table's names ({first:?}...): \
             its symbol table was stripped?",
            exe.display(),
            missing.len()
        ));
    }
    let plan = plan(&names, &data)?;
    let tmp = |p: &Path| {
        let name = p.file_name().map(|n| n.to_string_lossy().into_owned());
        p.with_file_name(format!(
            "{}.tmp.{}",
            name.unwrap_or_default(),
            std::process::id()
        ))
    };
    // the main DLL
    let def = dir.join(format!("{MAIN_DLL}.def"));
    std::fs::write(&def, main_def(&plan)).map_err(|e| format!("{}: {e}", def.display()))?;
    let main_implib = dir.join(import_library(MAIN_DLL));
    let (dll_tmp, implib_tmp) = (tmp(main_out), tmp(&main_implib));
    let rsp = dir.join(format!("{MAIN_DLL}.rsp"));
    run(
        cc,
        &main_link_args(args, &dll_tmp, &def, &implib_tmp),
        MAIN_DLL,
        &rsp,
    )?;
    // the thin DLLs, against the main DLL's import library
    let driver = driver_flags(args);
    let mut outputs = vec![
        (dll_tmp, main_out.to_path_buf()),
        (implib_tmp.clone(), main_implib),
    ];
    for (dll, functions) in THIN_DLLS.iter().zip(&plan.thin) {
        let asm = dir.join(format!("{dll}.s"));
        let obj = dir.join(format!("{dll}.o"));
        let def = dir.join(format!("{dll}.def"));
        std::fs::write(&asm, thin_asm(functions)).map_err(|e| format!("{}: {e}", asm.display()))?;
        std::fs::write(&def, thin_def(dll, functions))
            .map_err(|e| format!("{}: {e}", def.display()))?;
        let mut compile = driver.clone();
        compile.extend([
            "-c".to_string(),
            asm.display().to_string(),
            "-o".to_string(),
            obj.display().to_string(),
        ]);
        let rsp = dir.join(format!("{dll}.rsp"));
        run(cc, &compile, dll, &rsp)?;
        let out = dir.join(dll);
        let implib = dir.join(import_library(dll));
        let (o_tmp, i_tmp) = (tmp(&out), tmp(&implib));
        run(
            cc,
            &thin_link_args(&driver, &obj, &def, &implib_tmp, &o_tmp, &i_tmp),
            dll,
            &rsp,
        )?;
        outputs.push((o_tmp, out));
        outputs.push((i_tmp, implib));
    }
    for (from, to) in outputs {
        std::fs::rename(&from, &to)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), to.display()))?;
    }
    eprintln!(
        "{}: {} exports in {MAIN_DLL}, {} in its thin DLLs",
        crate::shared_lib::WRAPPER_NAME,
        plan.direct.len() + 2,
        plan.thin.iter().map(Vec::len).sum::<usize>()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(v: &[&str]) -> Vec<String> {
        let mut v: Vec<String> = v.iter().map(|s| s.to_string()).collect();
        v.sort();
        v
    }

    /// spec 035 FR10: the main DLL exports the data, the C ABI (slean's own C entry points included,
    /// which compiled shims call) and the initializers whatever the count of functions, then
    /// functions by family (Init and the rest, Std, Lean, Lake); the lookup is exported by its own
    /// object, not by the plan.
    #[test]
    fn the_main_dll_exports_data_abi_and_initializers_first() {
        let table = names(&[
            "l_Lean_Meta_run",
            "l_Lean_instInhabited",
            "l_Lake_build",
            "l_Std_HashMap_insert",
            "l_List_map",
            "lean_alloc_small",
            "initialize_Init_Prelude",
            "slean_win_symtab_lookup",
            "slean_aot_resolve",
            "l___private_Lean_Elab_0__foo",
        ]);
        let data: BTreeSet<String> = ["l_Lean_instInhabited".to_string()].into();
        let p = plan(&table, &data).unwrap();
        let direct: Vec<&str> = p.direct.iter().map(|(n, _)| n.as_str()).collect();
        // the data and the ABI first (table order), then the functions by family
        assert_eq!(
            direct,
            [
                "initialize_Init_Prelude",
                "l_Lean_instInhabited",
                "lean_alloc_small",
                "slean_aot_resolve",
                "l_List_map",
                "l_Std_HashMap_insert",
                "l_Lean_Meta_run",
                "l___private_Lean_Elab_0__foo",
                "l_Lake_build",
            ]
        );
        assert!(
            p.direct
                .iter()
                .all(|(n, d)| *d == (n == "l_Lean_instInhabited"))
        );
        assert!(p.thin.iter().all(Vec::is_empty));
        assert!(!direct.contains(&"slean_win_symtab_lookup"));
    }

    /// spec 035 FR10: functions past the main DLL's room go to the thin DLLs in order, each up to
    /// 65,535 exports with its own `slean_lib_main`, keeping each function's table index; the six
    /// DLLs (v4.37's `libleanshared_3` among them) hold their room exactly, and one function more
    /// is an error.
    #[test]
    fn functions_overflow_into_the_thin_dlls_in_order() {
        let n = MAX_EXPORTS * 2;
        let table: Vec<String> = (0..n).map(|i| format!("l_Lean_f{i:07}")).collect();
        let p = plan(&table, &BTreeSet::new()).unwrap();
        let room = MAX_EXPORTS - MAIN_RESERVE - 2;
        assert_eq!(p.direct.len(), room);
        assert_eq!(p.thin.len(), THIN_DLLS.len());
        assert_eq!(p.thin[0].len(), MAX_EXPORTS - 1);
        assert_eq!(p.thin[1].len(), n - room - (MAX_EXPORTS - 1));
        assert!(p.thin[2..].iter().all(Vec::is_empty));
        // the table index of each stub is its name's position in the table
        assert!(p.thin.iter().flatten().all(|(i, name)| &table[*i] == name));
        // every DLL full, then one function more
        let full = room + THIN_DLLS.len() * (MAX_EXPORTS - 1);
        let table: Vec<String> = (0..=full).map(|i| format!("l_f{i:07}")).collect();
        let p = plan(&table[..full], &BTreeSet::new()).unwrap();
        assert!(p.thin.iter().all(|t| t.len() == MAX_EXPORTS - 1));
        assert_eq!(
            p.thin[3].first().map(|(_, n)| n.as_str()),
            Some(table[room + 3 * (MAX_EXPORTS - 1)].as_str()),
            "libleanshared_3.dll takes the functions after libleanshared_2.dll's"
        );
        let e = plan(&table, &BTreeSet::new()).unwrap_err();
        assert!(e.contains("1 functions do not fit the 6 DLLs"), "{e}");
    }

    /// spec 035 FR10: the module definitions name each DLL, export `slean_lib_main` from every one
    /// (the main DLL's is `main`), the table and the data marked DATA; a thin DLL's stub jumps
    /// through the table entry's address field.
    #[test]
    fn definitions_and_stubs_name_their_symbols() {
        let p = Plan {
            direct: vec![("lean_inc".into(), false), ("l_Lean_x".into(), true)],
            thin: vec![vec![(3, "l_Lean_f".into())], vec![], vec![], vec![]],
        };
        let def = main_def(&p);
        assert!(def.starts_with("LIBRARY libleanshared.dll\nEXPORTS\n"));
        assert!(def.contains("  slean_lib_main = main\n  slean_win_syms DATA\n"));
        assert!(def.contains("  lean_inc\n  l_Lean_x DATA\n"));
        let thin = thin_def("libleanshared_1.dll", &p.thin[0]);
        assert_eq!(
            thin,
            "LIBRARY libleanshared_1.dll\nEXPORTS\n  slean_lib_main = slean_thin_main\n  l_Lean_f\n"
        );
        let asm = thin_asm(&p.thin[0]);
        assert!(asm.contains("slean_thin_main:\n\tjmpq\t*__imp_slean_lib_main(%rip)\n"));
        // entry 3: 3 * 16 + 8
        assert!(
            asm.contains(
                "l_Lean_f:\n\tmovq\t__imp_slean_win_syms(%rip), %rax\n\tjmpq\t*56(%rax)\n"
            )
        );
        assert!(asm.contains("slean_thin_entry:\n\tmovl\t$1, %eax\n\tretq\n"));
    }

    /// spec 035 FR10: the main DLL's link is the binary's with `-shared`, its output, module
    /// definition and import library; a thin DLL's link keeps the binary's target and toolchain
    /// flags, no C runtime, its own entry point.
    #[test]
    fn links_derive_from_the_binary_link() {
        let args: Vec<String> = [
            "--target=x86_64-w64-mingw32",
            "-resource-dir",
            "/rd",
            "-fuse-ld=lld",
            "a.o",
            "-o",
            "slean.exe",
            "-lkernel32",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert!(links_windows_exe(&args));
        let main = main_link_args(
            &args,
            Path::new("d.dll"),
            Path::new("d.def"),
            Path::new("d.dll.a"),
        );
        assert_eq!(main[0], "-shared");
        assert!(main.windows(2).any(|w| w[0] == "-o" && w[1] == "d.dll"));
        assert!(!main.iter().any(|a| a == "slean.exe"));
        assert_eq!(
            &main[main.len() - 2..],
            ["d.def", "-Wl,--out-implib,d.dll.a"]
        );
        assert!(!links_windows_exe(&main));
        let driver = driver_flags(&args);
        assert_eq!(
            driver,
            [
                "--target=x86_64-w64-mingw32",
                "-resource-dir",
                "/rd",
                "-fuse-ld=lld"
            ]
        );
        let thin = thin_link_args(
            &driver,
            Path::new("t.o"),
            Path::new("t.def"),
            Path::new("d.dll.a"),
            Path::new("t.dll"),
            Path::new("t.dll.a"),
        );
        assert!(thin.contains(&"-nostdlib".to_string()));
        assert!(thin.contains(&"-Wl,--entry,slean_thin_entry".to_string()));
        assert_eq!(
            import_library("libleanshared_2.dll"),
            "libleanshared_2.dll.a"
        );
    }

    /// spec 035 FR10: the main DLL's response file reads back as its arguments: Windows paths'
    /// backslashes, spaces and quotes escaped for the driver's GNU tokenizer.
    #[test]
    fn response_files_escape_what_the_driver_splits_on() {
        let args: Vec<String> = [
            r"C:\Program Files\llvm\lib\a.o",
            "-Wl,--out-implib,x.dll.a",
            "say \"hi\"",
            "it's",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(
            crate::shared_lib::split_response(&response_file(&args)),
            args
        );
    }
}
