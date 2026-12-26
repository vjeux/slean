//! spec 035 FR10: what a program refers to once the linker has thrown out what nothing in it uses (`--gc-sections`, which the static
//! flags have): a function that goes needs nothing. So a program whose macros alone need `Lean` is linked without it.

use super::driver::Command;
use super::{Link, Loaded, Unit, Within};
use crate::code::{FxMap, FxSet};
use object::elf::{SHF_ALLOC, SHF_GNU_RETAIN, SHF_GROUP, SHF_LINK_ORDER};
use object::read::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionIndex};
use slean_olean::archive::{ReadOnlyMap, map_readonly};
use std::collections::BTreeSet;
use std::path::Path;

/// How the names of the sections begin that a linker throws out where nothing refers to them. It keeps what runs as the program starts, and
/// what's found by its section's own name.
const MAY_GO: [&str; 4] = [".bss", ".data", ".rodata", ".text"];

/// How the stack is unwound, which is said of each function and goes with it. (What that refers to besides, a language's own function and
/// its tables, are in sections for themselves.)
const UNWINDING: &str = ".eh_frame";

/// What a section refers to.
enum To {
    /// Another one of its file.
    Section(usize),
    /// What has this name, in whichever file.
    Named(String),
}

/// An object file, by its sections.
struct File {
    /// What each section refers to.
    refers: Vec<Vec<To>>,
    /// The section that each of its names is in.
    defines: FxMap<String, usize>,
}

/// `data`, an object file, by its sections. `None` where it can't be read so.
fn read(data: &[u8]) -> Option<File> {
    let file = object::File::parse(data).ok()?;
    let mut refers: Vec<Vec<To>> = Vec::new();
    for section in file.sections() {
        let SectionIndex(at) = section.index();
        refers.resize_with(refers.len().max(at + 1), Vec::new);
        if section.name().ok()? == UNWINDING {
            continue;
        }
        for (_, to) in section.relocations() {
            let symbol = match to.target() {
                RelocationTarget::Symbol(symbol) => file.symbol_by_index(symbol).ok()?,
                RelocationTarget::Absolute => continue,
                _ => return None,
            };
            refers[at].extend(match symbol.section_index() {
                _ if symbol.is_global() => Some(To::Named(symbol.name().ok()?.to_string())),
                its => its.map(|SectionIndex(its)| To::Section(its)),
            });
        }
    }
    let mut defines = FxMap::default();
    for symbol in file.symbols().filter(|s| s.is_global()) {
        // (memory that files share by its name is in none)
        if let Some(SectionIndex(at)) = symbol.section_index() {
            defines.insert(symbol.name().ok()?.to_string(), at);
        }
    }
    Some(File { refers, defines })
}

/// The sections of `data`, an object file, that may be in the program though nothing refers to them. `None` where that can't be told.
fn staying(data: &[u8]) -> Option<Vec<usize>> {
    let file = object::File::parse(data).ok()?;
    let mut stay = Vec::new();
    for section in file.sections() {
        let object::SectionFlags::Elf { sh_flags, .. } = section.flags() else {
            return None;
        };
        let name = section.name().ok()?;
        // (gcc's `-flto`: the code is made as the program is linked, and what it refers to stands nowhere yet)
        if name.starts_with(".gnu.lto_") {
            return None;
        }
        // (nobody follows what debug information refers to)
        let is_loaded = sh_flags.contains(SHF_ALLOC) && name != UNWINDING;
        let with_others = sh_flags.intersects(SHF_GROUP | SHF_LINK_ORDER | SHF_GNU_RETAIN);
        if is_loaded && (with_others || !MAY_GO.iter().any(|m| name.starts_with(m))) {
            stay.push(section.index().0);
        }
    }
    for symbol in file.symbols().filter(|s| s.is_global()) {
        // (Only the program's own files call a module's functions. What has another name, C code of a package's or `main`, may be called by
        // the system's.)
        if !slean_base::symbol::is_a_modules(symbol.name().ok()?) {
            stay.extend(symbol.section_index().map(|SectionIndex(at)| at));
        }
    }
    Some(stay)
}

/// The names in a shared library's table: what it defines and what it asks others for, weakly or not. What the program defines by one of
/// them is there for the library, too.
fn names_of_a_library(data: &[u8]) -> Option<Vec<String>> {
    let file = object::File::parse(data).ok()?;
    let name = |s: object::Symbol<'_, '_>| s.name().ok().map(str::to_string);
    file.dynamic_symbols().map(name).collect()
}

/// The files of a program, each read once something of it is asked for.
struct Files<'a> {
    /// Its object files and the members of archives, each with the file that it is or is in.
    all: Vec<(&'a Path, &'a Unit)>,
    read: Vec<Option<File>>,
    archives: FxMap<&'a Path, ReadOnlyMap>,
    /// The files that have a name.
    named: FxMap<&'a str, Vec<usize>>,
    /// The sections that are in the program, and those of them that nobody has looked at yet: each with its file.
    kept: FxSet<(usize, usize)>,
    left: Vec<(usize, usize)>,
}

impl<'a> Files<'a> {
    fn new(link: &'a Link, loaded: &'a [Loaded], places: &[(usize, usize)]) -> Option<Files<'a>> {
        let of = |(file, member): &(usize, usize)| {
            let unit = match &loaded[*file] {
                Loaded::Object(unit) => unit,
                Loaded::Archive(members) => &members[*member],
                Loaded::Shared(..) | Loaded::Other => return None,
            };
            Some((&*link.inputs[*file].path, unit))
        };
        let all = places.iter().map(of).collect::<Option<Vec<_>>>()?;
        let mut named: FxMap<&str, Vec<usize>> = FxMap::default();
        for (file, (_, unit)) in all.iter().enumerate() {
            for name in &unit.defined {
                named.entry(name).or_default().push(file);
            }
        }
        Some(Files {
            read: all.iter().map(|_| None).collect(),
            all,
            archives: FxMap::default(),
            named,
            kept: FxSet::default(),
            left: Vec::new(),
        })
    }

    /// What `of` makes of the object file `file`.
    fn with<T>(&mut self, file: usize, of: impl FnOnce(&[u8]) -> Option<T>) -> Option<T> {
        let (path, unit) = self.all[file];
        match &unit.within {
            Within::Itself => of(&map_readonly(path)?),
            Within::Named(path) => of(&map_readonly(path)?),
            Within::Part(at) => {
                if !self.archives.contains_key(path) {
                    self.archives.insert(path, map_readonly(path)?);
                }
                of(self.archives[path].get(at.clone())?)
            }
        }
    }

    /// The object file `file`, by its sections.
    fn read(&mut self, file: usize) -> Option<&mut File> {
        if self.read[file].is_none() {
            self.read[file] = Some(self.with(file, read)?);
        }
        self.read[file].as_mut()
    }

    fn keep(&mut self, file: usize, section: usize) {
        if self.kept.insert((file, section)) {
            self.left.push((file, section));
        }
    }

    /// The linker keeps what's called `name`, in every file that has it.
    fn keep_named(&mut self, name: &str) -> Option<()> {
        for file in self.named.get(name).cloned().unwrap_or_default() {
            if let Some(at) = self.read(file)?.defines.get(name).copied() {
                self.keep(file, at);
            }
        }
        Some(())
    }

    /// Whether what's kept refers to one of `names`, by itself or by what that refers to.
    fn refers_to(&mut self, names: &BTreeSet<String>) -> Option<bool> {
        while let Some((file, section)) = self.left.pop() {
            let refers = self.read(file)?.refers.get_mut(section)?;
            for to in std::mem::take(refers) {
                match to {
                    To::Section(at) => self.keep(file, at),
                    To::Named(name) if names.contains(&name) => return Some(true),
                    To::Named(name) => self.keep_named(&name)?,
                }
            }
        }
        Some(false)
    }
}

/// Whether what the linker leaves of a program refers to one of `names`, which none of its files defines. `command` links it, of the files
/// at `places` in the `link` and its shared libraries. Yes where that can't be told.
pub(super) fn refers_to(
    command: &Command<'_>,
    (link, loaded, places): (&Link, &[Loaded], &[(usize, usize)]),
    names: &BTreeSet<String>,
) -> bool {
    // (a file that isn't an object can be a script of the linker's, which has a say in what stays)
    if !command.throws_out_the_unused() || loaded.iter().any(|l| matches!(l, Loaded::Other)) {
        return true;
    }
    let look = || {
        let mut files = Files::new(link, loaded, places)?;
        // (a program that needs them does so by `main`, mostly: then no other file is read that that doesn't lead to)
        files.keep_named("main")?;
        if files.refers_to(names)? {
            return Some(true);
        }
        for file in 0..places.len() {
            for section in files.with(file, staying)? {
                files.keep(file, section);
            }
        }
        for (input, file) in link.inputs.iter().zip(loaded) {
            if let Loaded::Shared(..) = file {
                for name in names_of_a_library(&map_readonly(&input.path)?)? {
                    files.keep_named(&name)?;
                }
            }
        }
        files.refers_to(names)
    };
    look().unwrap_or(true)
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use crate::exe_link::{link_inputs, symbols};
    use std::collections::BTreeSet;
    use std::path::Path;
    use std::process::Command;

    /// Lean's function, which none of the files here has, and what a module's code can do with it.
    const ASKS: &str = "int l_Lean_f(int); int lp_p_macro(int n) { return l_Lean_f(n); }\n";

    /// spec 035 FR10: what only a function names that the linker throws out isn't needed. Each program here is linked, too: one that needs
    /// `l_Lean_f` isn't made, by the host's linker nor by stock Lean's, since nobody defines it; and where the file can't tell, it's needed.
    #[test]
    fn what_a_linker_throws_out_needs_nothing() {
        let d = std::env::temp_dir().join(format!("slean-kept-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let run = |tool: &str, args: &[&str]| {
            let said = Command::new(tool)
                .args(args)
                .current_dir(&d)
                .output()
                .unwrap();
            let err = String::from_utf8_lossy(&said.stderr).into_owned();
            (said.status.success(), err)
        };
        let bin = Path::new(&std::env::var("LEAN_SYSROOT").unwrap_or_default()).join("bin");
        let linkers = [String::new(), format!("-B{} -fuse-ld=lld", bin.display())];
        let linkers = &linkers[..if bin.join("ld.lld").is_file() { 2 } else { 1 }];
        // Each case: the files of C, the command's options besides, and whether the program needs it.
        let (keep, unused) = ("-Wl,--gc-sections", "int main(void) { return 0; }\n");
        let through = |how: &str| format!("int lp_p_macro(int); {how}\n");
        let mut cases: Vec<(&str, Vec<String>, Vec<&str>, bool)> = vec![
            ("unused", vec![unused.into()], vec![keep], false),
            ("all are kept", vec![unused.into()], vec![], true),
            (
                "called",
                vec![through("int main(void) { return lp_p_macro(1); }")],
                vec![keep],
                true,
            ),
            (
                "called by one that's called",
                vec![
                    through("int lp_p_g(int n) { return lp_p_macro(n); }"),
                    "int lp_p_g(int); static int g(int n) { return lp_p_g(n); } int main(void) { return g(2); }\n".into(),
                ],
                vec![keep],
                true,
            ),
            (
                "called by one that isn't called",
                vec![
                    through("int lp_p_g(int n) { return lp_p_macro(n); }"),
                    unused.into(),
                ],
                vec![keep],
                false,
            ),
            (
                "in a table",
                vec![through(
                    "int (*const lp_p_table[])(int) = { lp_p_macro }; int main(int n, char **a) { return lp_p_table[n - 1](n); }",
                )],
                vec![keep],
                true,
            ),
            (
                "in a table that nobody reads",
                vec![through("int (*const lp_p_table[])(int) = { lp_p_macro }; int main(void) { return 0; }")],
                vec![keep],
                false,
            ),
            (
                "called as the program starts",
                vec![through(
                    "static __attribute__((constructor)) void f(void) { lp_p_macro(1); } int main(void) { return 0; }",
                )],
                vec![keep],
                true,
            ),
        ];
        // (what isn't there before the program is linked, which `lld` doesn't do for gcc's objects)
        let at_the_link =
            "// -flto\nint lp_p_macro(int); int helper(int n) { return lp_p_macro(n); }\n";
        cases.push((
            "called by code that's made at the link",
            vec![
                "int helper(int); int main(void) { return helper(1); }\n".into(),
                at_the_link.into(),
            ],
            vec![keep],
            true,
        ));
        // (a library calls the program's own function, or has one of that name)
        for (library, what) in [
            (
                "int lp_p_macro(int); int called(void) { return lp_p_macro(1); }",
                "libasks.so",
            ),
            (
                "__attribute__((weak)) int lp_p_macro(int); int called(void) { return lp_p_macro ? lp_p_macro(1) : 0; }",
                "libmay.so",
            ),
            (
                "int lp_p_macro(int n) { return n; } int called(void) { return 0; }",
                "libhas.so",
            ),
        ] {
            let c = format!("{what}.c");
            std::fs::write(d.join(&c), format!("{library}\n")).unwrap();
            let (made, said) = run("cc", &["-shared", "-fPIC", "-o", what, &c]);
            assert!(made, "{what}: {said}");
            let calls = "int called(void); int main(void) { return called(); }\n";
            cases.push((what, vec![calls.into()], vec![keep, what], true));
        }
        for (what, sources, options, needs) in cases {
            let mut args: Vec<String> = vec!["asks.o".into()];
            for (i, text) in [ASKS.to_string()].iter().chain(&sources).enumerate() {
                let o = if i == 0 {
                    "asks".to_string()
                } else {
                    format!("{i}")
                };
                std::fs::write(d.join(format!("{o}.c")), text).unwrap();
                let c = ["-O1", "-ffunction-sections", "-fdata-sections", "-c"];
                let more = text.starts_with("// -flto").then_some("-flto");
                let c: Vec<&str> = c.into_iter().chain(more).collect();
                let (made, said) = run("cc", &[&c[..], &[&format!("{o}.c")]].concat());
                assert!(made, "{what}: {said}");
                if i > 0 {
                    args.push(format!("{o}.o"));
                }
            }
            args.extend(options.iter().map(|o| o.to_string()));
            let by_gcc = sources.iter().any(|text| text.starts_with("// -flto"));
            for linker in &linkers[..if by_gcc { 1 } else { linkers.len() }] {
                let mut all: Vec<&str> = linker.split(' ').filter(|o| !o.is_empty()).collect();
                all.extend(args.iter().map(String::as_str));
                let (made, said) = run("cc", &all);
                assert_eq!(!made, needs, "{what}, `cc {}`: {said}", all.join(" "));
                assert!(made || said.contains("l_Lean_f"), "{what}: {said}");
            }
            assert_eq!(asked(&d, &args), needs, "{what}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// What's said here of the program that `args` link in the directory `d`.
    fn asked(d: &Path, args: &[String]) -> bool {
        let named = |a: &String| match a.starts_with('-') {
            true => a.clone(),
            false => d.join(a).display().to_string(),
        };
        let args: Vec<String> = args.iter().map(named).collect();
        let link = link_inputs(&args, Path::new("/t/lib/lean"), true);
        let loaded = link.load();
        let all = symbols(&link, &loaded);
        let names = BTreeSet::from(["l_Lean_f".to_string()]);
        assert!(all.undefined.contains("l_Lean_f"));
        let files = (&link, &loaded[..], &all.files[..]);
        super::refers_to(&super::Command::read(&args), files, &names)
    }
}
