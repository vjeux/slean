//! spec 035 FR10 on Windows: slean's library as a set of DLLs.
//!
//! On Windows a program says of each name that it takes from a DLL which one has it, by the DLL's name. So a library with C code that was linked with
//! official Lean asks for its six, each for what's in that one, and a toolchain has to have these with the same names in them. A second Lean may not
//! come into a `lean.exe` with them.
//!
//! So the six have no code of Lean's. They are **doors**: each has the names that official Lean's has ([`slean_ir::jit::leans`]), and leads on to one DLL
//! beneath them, [`BENEATH`], of which there are two:
//! - In a user's own program it's slean's whole library, all of its code: the multi-call binary's link done a second time as a DLL, from the same
//!   objects, as on Linux. It lies in `bin`, beside the six.
//! - In `lean.exe` it's a small one of the same name, in a directory where nobody else looks (`lib/lean/doors`). `lean.exe` loads it first of all, by its path, and
//!   then a name means the one that's loaded. It has nothing but the constants' variables and two empty places for the functions of `lean.exe`
//!   that answer it.
//!
//! **A function** in a door is a jump by a table. At first each place in the table leads to a few instructions that ask what's beneath which function it is
//! ([`ASK`]), put the answer there, and go on to it with the arguments as they came. So nothing has to be bound beforehand, and what a program never
//! calls costs nothing. Those that slean has no native code for lie in a section of their own ([`LACKS`]): a program's shim has them, compiled for it.
//! **A constant** is another name of the variable beneath: Windows' loader leads one export on to another's by its number. **A module's initializer** is
//! run by what's beneath ([`INITIALIZE`]), which gives the variables their values that it has set.
//!
//! Slean has functions of its own beside these. Those by names of the runtime's (`lean_…`) are in `libInit_shared`: slean's `lean.h` calls some that official Lean's has inline, and a C
//! program that names Lean's libraries by itself names that one, but not always Lake's. The others only a shim calls, which has all of the doors: they're where there's room. Names of
//! official Lean's that slean hasn't got (functions of C++, of mimalloc's) are in none, and a link with one fails, as before.
//!
//! Everything here is a pure function of its arguments, except [`link_set`], which runs the links.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The most exports a PE image holds: their numbers have 16 bits.
pub const MAX_EXPORTS: usize = 65_535;

/// The DLL beneath the doors. (No library of Lean's has the name.)
pub const BENEATH: &str = "libslean_shared.dll";

/// The doors, by the names of official Lean's libraries, in the order of [`slean_ir::jit::shim::LEANS_LIBRARIES`].
pub const DOORS: [&str; 6] = [
    "libleanshared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
    "libleanshared_3.dll",
    "libInit_shared.dll",
    "libLake_shared.dll",
];

/// The directory with the small DLL beneath: in a toolchain below `lib/lean`, and in a build beside the others.
pub const SMALL: &str = "doors";

/// Exported by what's beneath: `void *slean_ask(const void *door, size_t number)`, where the function is that `door` has by the name with this number in its
/// table of exports. It doesn't come back without one.
const ASK: &str = "slean_ask";

/// Exported by what's beneath: `lean_object *slean_initialize(uint8_t builtin, const void *door, size_t number)`, which runs the initializer of that name.
const INITIALIZE: &str = "slean_initialize";

/// The section of a door with the functions that slean has no native code for.
pub const LACKS: &str = ".lacks";

/// Exported by the small one: pointers to the functions of `lean.exe` that are its [`ASK`] and its [`INITIALIZE`].
const ANSWERS: &str = "slean_doors_answers";

/// Exported by the small one: the constants' variables, of 8 bytes, `{ const char *name; void *variable; }` each, up to one without a name.
const VARIABLES: &str = "slean_doors_variables";

/// A door's `DllMain`, which has nothing to do.
const ENTRY_POINT: &str = "slean_door_entry";

/// A door's own [`crate::shared_lib::ENTRY`]: it says whose library that is, and nobody calls it.
const DOORS_MAIN: &str = "slean_door_main";

/// What stands at a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    Function,
    /// The initializer of a module.
    Initializer,
    /// A variable, of so many bytes.
    Data(usize),
}

/// What's in the doors: for each of [`DOORS`] its names, in order.
#[derive(Debug, PartialEq, Eq)]
pub struct Plan {
    pub doors: [BTreeMap<String, Is>; 6],
}

impl Plan {
    /// The variables that the doors lead on to, each once, in the order of their numbers beneath: from [`FIRST`] on.
    pub fn data(&self) -> BTreeMap<&str, usize> {
        let all = self.doors.iter().flatten();
        let data = all.filter_map(|(name, is)| match is {
            Is::Data(bytes) => Some((&**name, *bytes)),
            Is::Function | Is::Initializer => None,
        });
        data.collect()
    }
}

/// The number of the first variable's export beneath the doors. (Smaller ones are its other exports'.)
const FIRST: usize = 64;

/// The [`Plan`] for official Lean's names `leans` ([`leans`]), each with its door, and `sleans`, all that slean's whole library has, of which `data` are variables:
/// of Lean's each where official Lean has it; the functions of its C++ part in the two that have these there; what slean has besides of the runtime's in `Init`'s;
/// and the rest wherever there's most room.
pub fn plan(
    leans: &[(String, usize, Is)],
    sleans: &BTreeSet<String>,
    data: &BTreeSet<String>,
) -> Result<Plan, String> {
    let mut doors: [BTreeMap<String, Is>; 6] = Default::default();
    let mut named: BTreeSet<&str> = BTreeSet::new();
    for (name, door, is) in leans {
        doors[*door].insert(name.clone(), *is);
        named.insert(name);
    }
    let [leanshared, first, _, _, init, _] = [0, 1, 2, 3, 4, 5];
    // (`lean.h` calls those of mimalloc's, too. One of C++'s has another name there, by the types of Windows, so no list has it.)
    let of_the_c_part = |name: &str| {
        let is_cs = name.starts_with("lean_") || name.starts_with("mi_");
        name.starts_with("_ZN4lean") || is_cs && slean_ir::abi::stock_defines(name)
    };
    for name in sleans.iter().filter(|n| exportable(n)) {
        if named.contains(&**name) {
            continue;
        }
        if data.contains(name) {
            // (a constant that official Lean's libraries hide, or a table of slean's own: nobody asks a door for it)
            continue;
        }
        // (which of the two has a function of C++'s is a matter of Lean's build. So both have it.)
        let to: &[usize] = match &**name {
            "lean_main" | "lean_initialize" | "lean_initialize_runtime_module" => {
                &[leanshared, init]
            }
            name if of_the_c_part(name) => &[init, first],
            name if name.starts_with("lean_") => &[init],
            _ => &[],
        };
        for door in to {
            doors[*door].insert(name.clone(), Is::Function);
        }
        if to.is_empty() {
            let room = (0..doors.len())
                .min_by_key(|&d| doors[d].len())
                .expect("six");
            doors[room].insert(name.clone(), Is::Function);
        }
    }
    // (and its own `slean_lib_main`)
    if let Some((name, all)) = DOORS
        .iter()
        .zip(&doors)
        .find(|(_, all)| all.len() + 1 > MAX_EXPORTS)
    {
        return Err(format!(
            "spec 035 FR10: {name} would have {} exports, and a DLL has room for {MAX_EXPORTS}",
            all.len() + 1
        ));
    }
    Ok(Plan { doors })
}

/// Whether a program compiled against Lean, or a shim compiled for it, may import `name` from the library. (Not the lookup of the symbol table, which each of
/// slean's images has for itself.)
pub fn exportable(name: &str) -> bool {
    let its_own = [crate::shared_lib::ENTRY, ASK, INITIALIZE];
    !name.is_empty() && !name.starts_with("slean_win_symtab") && !its_own.contains(&name)
}

/// A door's module definition: its functions, and its constants, each led on to its number beneath, where `data` is as [`Plan::data`] says.
pub fn door_def(dll: &str, names: &BTreeMap<String, Is>, data: &BTreeMap<&str, usize>) -> String {
    let number: BTreeMap<&str, usize> = data.keys().zip(FIRST..).map(|(n, i)| (*n, i)).collect();
    let mut s = format!(
        "LIBRARY {dll}\nEXPORTS\n  {} = {DOORS_MAIN}\n",
        crate::shared_lib::ENTRY
    );
    let beneath = BENEATH.trim_end_matches(".dll");
    for (name, is) in names {
        s.push_str(&match is {
            Is::Function | Is::Initializer => format!("  {name}\n"),
            Is::Data(_) => format!("  {name} = {beneath}.#{} DATA\n", number[&**name]),
        });
    }
    s
}

/// The names in a door's table of exports, in the order in which the linker has them there: each one's place is its number ([`ASK`]).
fn numbered(names: &BTreeMap<String, Is>) -> Vec<(&str, Option<Is>)> {
    let its = names.iter().map(|(name, is)| (&**name, Some(*is)));
    let mut all: Vec<_> = its.chain([(crate::shared_lib::ENTRY, None)]).collect();
    all.sort_by_key(|(name, _)| *name);
    all
}

/// A door's code (x86-64, GNU assembler syntax), of the functions and initializers among `names`. A function jumps where its place in the table says. At first that's behind the
/// jump, where the function's number is pushed and the common way asks what's beneath. That one keeps all that a caller may have put arguments in: the
/// registers of Windows' own convention (`rcx`, `rdx`, `r8`, `r9`, `xmm0` to `xmm3`), and `rax`. `has`: whether slean has native code of that name.
pub fn door_asm(names: &BTreeMap<String, Is>, has: &dyn Fn(&str) -> bool) -> String {
    let all = numbered(names);
    let mut s = String::with_capacity(4096 + all.len() * 260);
    let def = |s: &mut String, name: &str| {
        s.push_str(&format!(
            "\t.globl\t{name}\n\t.def\t{name}; .scl 2; .type 32; .endef\n\t.p2align\t4\n{name}:\n"
        ));
    };
    s.push_str("\t.text\n");
    // (a symbol of the second one's exported name would clash with what the import library of the one beneath has)
    for says_yes in [ENTRY_POINT, DOORS_MAIN] {
        def(&mut s, says_yes);
        s.push_str("\tmovl\t$1, %eax\n\tretq\n");
    }
    // As it begins, the stack has the number, and below that where the caller goes on: so it's at a multiple of 16. (The `.seh_` lines say to whoever walks up the
    // stack what lies there.)
    let saved = ["rax", "rcx", "rdx", "r8", "r9"];
    let floats = (0..4).map(|i| (i, 32 + 16 * i));
    let (room, number) = (104, 104 + 8 * saved.len());
    s.push_str("\t.def\tasked; .scl 3; .type 32; .endef\n\t.p2align\t4\n\t.seh_proc\tasked\nasked:\n\t.seh_stackalloc\t8\n");
    for register in saved {
        s.push_str(&format!("\tpushq\t%{register}\n\t.seh_stackalloc\t8\n"));
    }
    s.push_str(&format!(
        "\tsubq\t${room}, %rsp\n\t.seh_stackalloc\t{room}\n\t.seh_endprologue\n"
    ));
    for (i, at) in floats.clone() {
        s.push_str(&format!("\tmovaps\t%xmm{i}, {at}(%rsp)\n"));
    }
    s.push_str(&format!(
        "\tleaq\t__ImageBase(%rip), %rcx\n\tmovq\t{number}(%rsp), %rdx\n\tcallq\t*__imp_{ASK}(%rip)\n\tmovq\t{number}(%rsp), %rcx\n\
         \tleaq\tplaces(%rip), %rdx\n\tmovq\t%rax, (%rdx,%rcx,8)\n\tmovq\t%rax, %r11\n"
    ));
    for (i, at) in floats {
        s.push_str(&format!("\tmovaps\t{at}(%rsp), %xmm{i}\n"));
    }
    s.push_str(&format!("\taddq\t${room}, %rsp\n"));
    for register in saved.iter().rev() {
        s.push_str(&format!("\tpopq\t%{register}\n"));
    }
    s.push_str("\taddq\t$8, %rsp\n\tjmpq\t*%r11\n\t.seh_endproc\n");
    for lacked in [false, true] {
        if lacked {
            s.push_str(&format!("\t.section\t{LACKS},\"xr\"\n"));
        }
        for (i, (name, is)) in all.iter().enumerate() {
            match is {
                Some(Is::Function) if has(name) != lacked => {
                    def(&mut s, name);
                    s.push_str(&format!(
                        "\tjmpq\t*places+{}(%rip)\n.La{i}:\tpushq\t${i}\n\tjmp\tasked\n",
                        i * 8
                    ));
                }
                // (which slean has or not, what's beneath answers for it)
                Some(Is::Initializer) if !lacked => {
                    def(&mut s, name);
                    s.push_str(&format!(
                        "\tleaq\t__ImageBase(%rip), %rdx\n\tmovl\t${i}, %r8d\n\tjmpq\t*__imp_{INITIALIZE}(%rip)\n"
                    ));
                }
                _ => {}
            }
        }
    }
    s.push_str("\t.data\n\t.p2align\t3\nplaces:\n");
    for (i, (_, is)) in all.iter().enumerate() {
        s.push_str(&match is {
            Some(Is::Function) => format!("\t.quad\t.La{i}\n"),
            _ => "\t.quad\t0\n".to_string(),
        });
    }
    s
}

/// The module definition of what's beneath the doors, of the whole one or the small one: what the doors call, the variables `data`, each by its number, and `others`.
pub fn beneath_def(data: &BTreeMap<&str, usize>, others: &[(&str, bool)]) -> String {
    let mut s = format!("LIBRARY {BENEATH}\nEXPORTS\n  {ASK} @1\n  {INITIALIZE} @2\n");
    for (i, (line, is_data)) in others.iter().enumerate() {
        let data = if *is_data { " DATA" } else { "" };
        s.push_str(&format!("  {line} @{}{data}\n", i + 3));
    }
    for (name, i) in data.keys().zip(FIRST..) {
        // (by its number alone: the names are the doors')
        s.push_str(&format!("  {name} @{i} NONAME DATA\n"));
    }
    s
}

/// The code of the small one beneath: a variable of 8 bytes for each constant, whose first ones it is, all zero; the table of them for `lean.exe`; and what the doors call, which that
/// one answers.
pub fn small_asm(data: &BTreeMap<&str, usize>) -> String {
    let mut s = String::with_capacity(1024 + data.len() * 260);
    s.push_str(&format!(
        "\t.text\n\t.globl\t{ENTRY_POINT}\n\t.def\t{ENTRY_POINT}; .scl 2; .type 32; .endef\n{ENTRY_POINT}:\n\tmovl\t$1, %eax\n\tretq\n\
         \t.globl\t{ASK}\n\t.def\t{ASK}; .scl 2; .type 32; .endef\n{ASK}:\n\tjmpq\t*{ANSWERS}(%rip)\n\
         \t.globl\t{INITIALIZE}\n\t.def\t{INITIALIZE}; .scl 2; .type 32; .endef\n{INITIALIZE}:\n\tjmpq\t*{ANSWERS}+8(%rip)\n\
         \t.bss\n\t.globl\t{ANSWERS}\n\t.p2align\t3\n{ANSWERS}:\n\t.zero\t16\n"
    ));
    for name in data.keys() {
        s.push_str(&format!(
            "\t.globl\t{name}\n\t.p2align\t3\n{name}:\n\t.zero\t8\n"
        ));
    }
    s.push_str(&format!(
        "\t.section\t.rdata,\"dr\"\n\t.globl\t{VARIABLES}\n\t.p2align\t3\n{VARIABLES}:\n"
    ));
    for (i, name) in data.keys().enumerate() {
        s.push_str(&format!("\t.quad\t.Ln{i}\n\t.quad\t{name}\n"));
    }
    // (the end: no name)
    s.push_str("\t.zero\t16\n");
    for (i, name) in data.keys().enumerate() {
        s.push_str(&format!(".Ln{i}:\t.asciz\t\"{name}\"\n"));
    }
    s
}

/// The C compiler driver's flags of the binary's link that choose the target and the toolchain
/// (`--target`, `--sysroot`, `-resource-dir`, `-fuse-ld`, `--ld-path`): the doors' links take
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

/// The binary's link arguments `args` turned into those of the whole library beneath the doors: `-shared`, written to `out`,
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

/// The link of a DLL made of the one object `obj` and the module definition `def`, without the C runtime (its entry point is its own), against `beneath`,
/// an import library, if it needs one: written to `out`, with the import library `implib`. No time is written into it.
pub fn door_link_args(
    driver: &[String],
    (obj, def): (&Path, &Path),
    beneath: Option<&Path>,
    (out, implib): (&Path, &Path),
) -> Vec<String> {
    let mut v = driver.to_vec();
    v.extend([
        "-shared".to_string(),
        "-nostdlib".to_string(),
        format!("-Wl,--entry,{ENTRY_POINT}"),
        "-Wl,--no-insert-timestamp".to_string(),
        "-o".to_string(),
        out.display().to_string(),
        obj.display().to_string(),
        def.display().to_string(),
    ]);
    v.extend(beneath.map(|b| b.display().to_string()));
    v.push(format!("-Wl,--out-implib,{}", implib.display()));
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
        std::fs::write(rsp, slean_base::response::text(args))
            .map_err(|e| format!("{}: {e}", rsp.display()))?;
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

/// What the link `args` (expanded) of the binary `exe` has of the symbol table's names (`table`): which of them are data, by the binary's own table. The link is kept, to be done
/// again as the library's ([`crate::whole_library`], [`link_set`]).
pub fn link_first(
    cc: &str,
    args: &[String],
    exe: &Path,
    table: &Path,
    library: &Path,
) -> Result<(), String> {
    let wanted: BTreeSet<String> = (names_of(table)?.into_iter())
        .filter(|n| exportable(n))
        .collect();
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
    crate::whole_library::keep(cc, args, library, exe, Some(&data))?;
    // (made of this link once there's a core to compile the rest from; until then the file says that the link is done)
    std::fs::write(library, "").map_err(|e| format!("{}: {e}", library.display()))
}

/// The names of the symbol table `table`, in order.
fn names_of(table: &Path) -> Result<Vec<String>, String> {
    let text = std::fs::read_to_string(table).map_err(|e| format!("{}: {e}", table.display()))?;
    Ok(text.lines().map(str::to_string).collect())
}

/// Official Lean's names, as `lean --slean-library-names` says them, a line each: the library, `f`, `i` or how many bytes the variable has, and the name.
pub fn leans(said: &str) -> Result<Vec<(String, usize, Is)>, String> {
    let line = |line: &str| {
        let mut parts = line.splitn(3, ' ');
        let library = format!("{}.dll", parts.next()?);
        let door = DOORS.iter().position(|door| *door == library)?;
        let is = match parts.next()? {
            "f" => Is::Function,
            "i" => Is::Initializer,
            bytes => Is::Data(bytes.parse().ok()?),
        };
        Some((parts.next()?.to_string(), door, is))
    };
    let of = |l: &str| line(l).ok_or_else(|| format!("no name of official Lean's: {l}"));
    said.lines().map(of).collect()
}

/// That the door `dll` has `names` in its table of exports in the order that its code goes by ([`numbered`]).
fn has_its_numbers(dll: &Path, names: &BTreeMap<String, Is>) -> Result<(), String> {
    let has = crate::shared_lib::all_exported(dll)?;
    let is_right = numbered(names).iter().map(|(name, _)| *name).eq(&has);
    match is_right {
        true => Ok(()),
        false => Err(format!(
            "spec 035 FR10: {}: the linker has its {} exports in another order than its code goes by",
            dll.display(),
            has.len()
        )),
    }
}

/// Everything that a toolchain for Windows has of the library, in the directory `dir`, by the C compiler driver `cc`: the whole library beneath the doors, of the binary's
/// link `args` with the symbol table `table`, in which `data` are variables; the doors, with official Lean's names `leans`, and their import libraries; and
/// the small one beneath, in [`SMALL`].
pub fn link_set(
    cc: &str,
    args: &[String],
    (table, data): (&Path, &BTreeSet<String>),
    leans: &[(String, usize, Is)],
    dir: &Path,
) -> Result<(), String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let sleans: BTreeSet<String> = names_of(table)?.into_iter().collect();
    let plan = plan(leans, &sleans, data)?;
    let variables = plan.data();
    if let Some(lacked) = variables.keys().find(|name| !data.contains(**name)) {
        let all = variables.keys().filter(|name| !data.contains(**name));
        return Err(format!(
            "spec 035 FR10: slean's library lacks {} constants of official Lean's: {lacked}, ...",
            all.count()
        ));
    }
    let driver = driver_flags(args);
    let write = |p: &Path, text: String| std::fs::write(p, text).map_err(|e| io(p, e));
    let entry = format!("{} = main", crate::shared_lib::ENTRY);
    let small = dir.join(SMALL);
    std::fs::create_dir_all(&small).map_err(|e| io(&small, e))?;
    // the whole one: its import library is the doors'
    let (def, implib) = (
        dir.join(format!("{BENEATH}.def")),
        dir.join(import_library(BENEATH)),
    );
    write(&def, beneath_def(&variables, &[(&entry, false)]))?;
    run(
        cc,
        &main_link_args(args, &dir.join(BENEATH), &def, &implib),
        BENEATH,
        &dir.join(format!("{BENEATH}.rsp")),
    )?;
    // the doors, and the small one, each of a source of its own
    let mut made: Vec<(PathBuf, String, String, Option<&Path>)> = Vec::new();
    for (door, names) in DOORS.iter().zip(&plan.doors) {
        let asm = door_asm(names, &|name| sleans.contains(name));
        let def = door_def(door, names, &variables);
        made.push((dir.join(door), asm, def, Some(&implib)));
    }
    let def = beneath_def(&variables, &[(ANSWERS, true), (VARIABLES, true)]);
    made.push((small.join(BENEATH), small_asm(&variables), def, None));
    let done = slean_base::desks::each(made.len(), |i| {
        let (dll, asm, def, beneath) = &made[i];
        let beside = |end: &str| {
            let mut name = dll.file_name().unwrap_or_default().to_os_string();
            name.push(end);
            dll.with_file_name(name)
        };
        let (source, object, definition) = (beside(".s"), beside(".o"), beside(".def"));
        write(&source, asm.clone())?;
        write(&definition, def.clone())?;
        let what = dll.display().to_string();
        let mut compile = driver.clone();
        let files = [&source, &object].map(|p| p.display().to_string());
        compile.extend(["-c", &files[0], "-o", &files[1]].map(String::from));
        run(cc, &compile, &what, &beside(".rsp"))?;
        let link = door_link_args(
            &driver,
            (&object, &definition),
            *beneath,
            (dll, &beside(".a")),
        );
        run(cc, &link, &what, &beside(".rsp"))?;
        for file in [source, object] {
            let _ = std::fs::remove_file(file);
        }
        Ok::<(), String>(())
    });
    done.into_iter().collect::<Result<Vec<()>, String>>()?;
    for (door, names) in DOORS.iter().zip(&plan.doors) {
        has_its_numbers(&dir.join(door), names)?;
    }
    let count = |is_function: bool| {
        let all = plan.doors.iter().flat_map(BTreeMap::values);
        all.filter(|is| !matches!(is, Is::Data(_)) == is_function)
            .count()
    };
    eprintln!(
        "{BENEATH}, and six libraries by the names of official Lean's with {} functions and {} constants (spec 035 FR10)",
        count(true),
        count(false)
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(all: &[(&str, Is)]) -> BTreeMap<String, Is> {
        all.iter().map(|(n, is)| (n.to_string(), *is)).collect()
    }

    fn set(all: &[&str]) -> BTreeSet<String> {
        all.iter().map(|n| n.to_string()).collect()
    }

    /// spec 035 FR10: each name of official Lean's is in the door that official Lean has it in, also one that's in two, and whether slean has it or not. What slean has besides:
    /// the runtime's functions in the two doors that have them in official Lean, those that official Lean has inline in `Init`'s, its own where there's room. A constant that official
    /// Lean's libraries haven't got, and what each image of slean's has for itself, is in none.
    #[test]
    fn a_name_is_in_the_door_that_official_lean_has_it_in() {
        let leans = [
            ("l_Lean_f", 0, Is::Function),
            ("initialize_Lean_Meta", 0, Is::Initializer),
            ("initialize_Lean_Meta", 2, Is::Initializer),
            (
                "l_Lean_Meta_g___at___00Lean_Meta_h_spec__0",
                1,
                Is::Function,
            ),
            ("l_Lean_Elab_Tactic_g", 3, Is::Function),
            ("l_instInhabitedNat", 4, Is::Data(8)),
            ("l_Lake_defaultBuildDir", 5, Is::Data(8)),
        ];
        let leans = leans.map(|(name, door, is)| (name.to_string(), door, is));
        let data = set(&[
            "l_instInhabitedNat",
            "l_Lake_defaultBuildDir",
            "l_Lean_of_a_table",
        ]);
        let mut sleans = set(&[
            "l_Lean_f",
            "lean_inc_heartbeat",
            "_ZN4lean14set_heartbeatsEy",
            "lean_main",
            "lean_nat_add",
            "slean_ir_throw",
            "slean_win_symtab_lookup",
            "slean_ask",
        ]);
        sleans.extend(data.iter().cloned());
        let plan = plan(&leans, &sleans, &data).unwrap();
        let its =
            |door: usize| -> Vec<&str> { plan.doors[door].keys().map(String::as_str).collect() };
        assert_eq!(its(0), ["initialize_Lean_Meta", "l_Lean_f", "lean_main"]);
        assert_eq!(
            its(1),
            [
                "_ZN4lean14set_heartbeatsEy",
                "l_Lean_Meta_g___at___00Lean_Meta_h_spec__0",
                "lean_inc_heartbeat"
            ]
        );
        assert_eq!(its(2), ["initialize_Lean_Meta", "slean_ir_throw"]);
        assert_eq!(
            its(4),
            [
                "_ZN4lean14set_heartbeatsEy",
                "l_instInhabitedNat",
                "lean_inc_heartbeat",
                "lean_main",
                "lean_nat_add"
            ]
        );
        assert_eq!(its(3), ["l_Lean_Elab_Tactic_g"]);
        assert_eq!(its(5), ["l_Lake_defaultBuildDir"]);
        assert_eq!(
            plan.data().into_iter().collect::<Vec<_>>(),
            [("l_Lake_defaultBuildDir", 8), ("l_instInhabitedNat", 8)]
        );
        let many = (0..MAX_EXPORTS).map(|i| (format!("l_Lean_f{i}"), 0, Is::Function));
        let refused = super::plan(&many.collect::<Vec<_>>(), &set(&[]), &set(&[])).unwrap_err();
        assert!(
            refused.contains("libleanshared.dll would have 65536"),
            "{refused}"
        );
    }

    /// spec 035 FR10, FR50: a C program that includes slean's `lean.h` and names `libInit_shared` finds there each function that the header calls, also one that official Lean of
    /// this version hasn't got: up to 4.34 that has `lean_alloc_small_object_core` inline. (Lake's door had it then, which no C program names; Dec 31, 2026.)
    #[test]
    fn what_the_header_calls_is_in_a_library_that_c_programs_link() {
        let header = include_str!("../../engines/slean-rt/include/lean/lean.h");
        // (what stands before a parenthesis: an attribute may come first, and the last ones are what a function takes)
        let declared = |of: &str| {
            let of = of.split([';', '{']).next()?;
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let mut called = of
                .split('(')
                .filter_map(|before| before.rsplit(|c| !word(c)).next());
            called
                .find(|name| name.starts_with("lean_"))
                .map(str::to_string)
        };
        let all: BTreeSet<String> = header
            .split("LEAN_EXPORT ")
            .skip(1)
            .filter_map(declared)
            .collect();
        assert!(
            all.len() > 200 && all.contains("lean_alloc_small_object_core"),
            "{all:?}"
        );
        let plan = plan(&[], &all, &BTreeSet::new()).unwrap();
        let mut doors = DOORS.iter().zip(&plan.doors);
        let (door, has) = doors.find(|(door, _)| door.contains("Init")).unwrap();
        let lacks: Vec<&String> = all.iter().filter(|name| !has.contains_key(*name)).collect();
        assert!(lacks.is_empty(), "{door} has none of {lacks:?}");
    }

    /// spec 035 FR10: a door's definition has its functions by themselves, and leads each constant on to its number in what's beneath, where both of these have it under the same.
    #[test]
    fn a_constant_leads_on_by_its_number() {
        let data = BTreeMap::from([("l_a", 8), ("l_b", 1)]);
        let door = names(&[
            ("initialize_Init", Is::Initializer),
            ("l_b", Is::Data(1)),
            ("l_f", Is::Function),
        ]);
        assert_eq!(
            door_def("libInit_shared.dll", &door, &data),
            "LIBRARY libInit_shared.dll\nEXPORTS\n  slean_lib_main = slean_door_main\n  initialize_Init\n  l_b = libslean_shared.#65 DATA\n  l_f\n"
        );
        assert_eq!(
            beneath_def(
                &data,
                &[
                    ("slean_lib_main = main", false),
                    ("slean_doors_variables", true)
                ]
            ),
            "LIBRARY libslean_shared.dll\nEXPORTS\n  slean_ask @1\n  slean_initialize @2\n  slean_lib_main = main @3\n  slean_doors_variables @4 DATA\n  l_a @64 NONAME DATA\n  l_b @65 NONAME DATA\n"
        );
    }

    /// spec 035 FR10: a function's number is its place among all of the door's exports, what's a constant's and its own entry's too, and a function that slean hasn't got lies apart.
    #[test]
    fn a_function_has_the_number_that_its_name_has_in_the_table() {
        let door = names(&[
            ("initialize_Init", Is::Initializer),
            ("l_a", Is::Data(8)),
            ("l_f", Is::Function),
            ("t_g", Is::Function),
        ]);
        let order: Vec<&str> = numbered(&door).iter().map(|(name, _)| *name).collect();
        let all = ["initialize_Init", "l_a", "l_f", "slean_lib_main", "t_g"];
        assert_eq!(order, all);
        let asm = door_asm(&door, &|name| name == "t_g");
        assert!(asm.contains("initialize_Init:\n\tleaq\t__ImageBase(%rip), %rdx\n\tmovl\t$0, %r8d\n\tjmpq\t*__imp_slean_initialize(%rip)\n"));
        assert!(asm.contains("t_g:\n\tjmpq\t*places+32(%rip)\n.La4:\tpushq\t$4\n\tjmp\tasked\n"));
        let (has, lacks) = asm.split_once("\t.section\t.lacks,\"xr\"\n").unwrap();
        assert!(has.contains("t_g:\n") && !has.contains("l_f:\n"));
        assert!(lacks.contains("l_f:\n\tjmpq\t*places+16(%rip)\n.La2:\tpushq\t$2\n"));
        assert!(asm.ends_with(
            "places:\n\t.quad\t0\n\t.quad\t0\n\t.quad\t.La2\n\t.quad\t0\n\t.quad\t.La4\n"
        ));
    }

    /// spec 035 FR10: what a toolchain says of its names is read as it's written, and a line that isn't one is an error.
    #[test]
    fn a_line_says_a_name_its_library_and_what_it_is() {
        let said =
            "libInit_shared i initialize_Init\nlibInit_shared 1 l_b\nlibleanshared_2 f l_f\n";
        let of = |name: &str, door, is| (name.to_string(), door, is);
        assert_eq!(
            leans(said).unwrap(),
            [
                of("initialize_Init", 4, Is::Initializer),
                of("l_b", 4, Is::Data(1)),
                of("l_f", 2, Is::Function)
            ]
        );
        assert!(
            leans("libother f l_f\n")
                .unwrap_err()
                .ends_with("libother f l_f")
        );
    }

    /// spec 035 FR10: the whole library's link is the binary's with `-shared`, its output, module definition and import library; a door's keeps the binary's target and toolchain
    /// flags, and has no C runtime and an entry point of its own.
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
        let at = Path::new;
        let main = main_link_args(&args, at("d.dll"), at("d.def"), at("d.dll.a"));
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
        let door = door_link_args(
            &driver,
            (at("t.o"), at("t.def")),
            Some(at("d.dll.a")),
            (at("t.dll"), at("t.dll.a")),
        );
        assert!(door.contains(&"-nostdlib".to_string()));
        assert!(door.contains(&"-Wl,--entry,slean_door_entry".to_string()));
        assert_eq!(
            &door[door.len() - 4..],
            ["t.o", "t.def", "d.dll.a", "-Wl,--out-implib,t.dll.a"]
        );
        assert_eq!(
            import_library("libleanshared_2.dll"),
            "libleanshared_2.dll.a"
        );
    }
}
