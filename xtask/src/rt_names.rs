//! spec 035 FR47: the names in slean's static runtime that aren't Lean's. The archive has all of Rust's standard library in it, as every static
//! library has that's written in Rust. So a program with one of a user's would have it twice, under the same names: the linker refuses that, and
//! stock Lean, whose runtime is C++, links the program. Here each crate gets another hash than the one that rustc gave it, which is what tells two
//! copies of a crate apart: its names stay readable, and are nobody else's.
//!
//! The new names are as long as the old ones and stand where these stood, whatever the object files' format is. So no archiver is asked.

use object::read::archive::ArchiveFile;
use object::{Object as _, ObjectSymbol as _};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// What Rust's names in slean's runtime are told from others by.
const OURS: &[u8] = b"slean's runtime";

/// The function that Rust's standard library gives the unwinder, a name that it doesn't mangle, and what it's called here.
const PERSONALITY: [&[u8]; 2] = [b"rust_eh_personality", b"slean_h_personality"];

/// How the functions begin that the crate `blake3` has in C and in assembly, the names of BLAKE3's own library, and how they do here.
const BLAKE3: [&[u8]; 2] = [b"blake3_", b"slean3_"];

/// How the names begin that the archive gives to others: the runtime's functions, by Lean's names, and slean's own.
const GIVEN: [&str; 7] = [
    "lean_",
    "l_",
    "initialize_",
    "_init_",
    "_ZN4lean",
    "slean_",
    "mi_",
];

/// How a constant without a name begins that two of a crate's parts share: `anon.<the crate's part, 32 digits>.7.llvm.123`.
const ANON: &[u8] = b"anon.";

/// How what a crate has of another library's begins, by the crate's hash and that one's name.
const LINKAGE: &[u8] = b"rust_extern_with_linkage_";

const HEX: &[u8] = b"0123456789abcdef";

/// The digits of a crate's hash in Rust's names, by what each stands for.
const BASE_62: [u8; 62] = *b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

/// As many digits as `old` has, others, out of `among`.
fn another(old: &[u8], among: &[u8]) -> Vec<u8> {
    let digest = slean_base::hash::digest_parts(&[OURS, old]);
    let pick = |b: &u8| among[usize::from(*b) % among.len()];
    digest.iter().cycle().take(old.len()).map(pick).collect()
}

/// Where `what` begins in `name`, by itself or behind what compilers put before a name: underscores; the section of a COFF file that it's in
/// (`.data$…`); and `__imp_`, for its address in another DLL.
fn begins(name: &[u8], what: &[u8]) -> Option<usize> {
    let bare = |name: &[u8]| name.iter().rposition(|b| *b != b'_').map_or(0, |at| at + 1);
    let is_before = |before: &[u8]| {
        let before = &before[..bare(before)];
        let before = before.strip_suffix(b"__imp").unwrap_or(before);
        // (1: LLVM's mark of a name that's to stay as it is)
        matches!(before[..bare(before)], [] | [.., b'.' | b'$' | 1])
    };
    let mut at = name.windows(what.len()).enumerate();
    at.find_map(|(at, w)| (w == what && is_before(&name[..at])).then_some(at))
}

/// `name`, a symbol of an object file, as slean's runtime has it: as long, and another one where a static library of a user's can have it.
fn renamed(name: &[u8]) -> Vec<u8> {
    let mut new = name.to_vec();
    if let Some(at) = begins(name, BLAKE3[0]) {
        new[at..at + BLAKE3[0].len()].copy_from_slice(BLAKE3[1]);
    } else if name.ends_with(PERSONALITY[0]) {
        // (`DW.ref.rust_eh_personality`, too)
        let at = name.len() - PERSONALITY[0].len();
        new[at..].copy_from_slice(PERSONALITY[1]);
    } else if let Some((at, of)) = [ANON, LINKAGE]
        .iter()
        .find_map(|w| Some((begins(name, w)?, w)))
    {
        let from = at + of.len();
        let digits = name[from..].iter().take_while(|b| b.is_ascii_hexdigit());
        let to = from + digits.count();
        new[from..to].copy_from_slice(&another(&name[from..to], HEX));
    } else if let Some(at) = name.windows(2).position(|w| w == b"_R") {
        // Rust's: `_RNvCs<the crate's hash>_3std…`, for each crate that it names. What was made for one has its name in it (`.text$unlikely$_RNv…`,
        // `l_switch.table._RNv…`, `.Lfunc_end___RNv…`), and often its very bytes.
        let mut at = at;
        while let Some(found) = name[at..].windows(2).position(|w| w == b"Cs") {
            let from = at + found + 2;
            let digits = name[from..]
                .iter()
                .take_while(|b| b.is_ascii_alphanumeric());
            let digits = digits.count();
            // (`_`, and then how long the crate's name is)
            let is_a_crate = matches!(name[from + digits..], [b'_', b'0'..=b'9', ..]);
            // (a number of 64 bits: 11 digits, whose first one is at most `l`, or 10. One of fewer than eight is left, and ends the build.)
            at = match is_a_crate && (8..=11).contains(&digits) {
                true => {
                    let mut hash = another(&name[from..from + digits], &BASE_62);
                    hash[0] = b'k';
                    new[from..from + digits].copy_from_slice(&hash);
                    from + digits
                }
                false => from,
            };
        }
    }
    new
}

/// Gives `look` each name in the archive `data`: its index's, and those of each member's symbols, with the member's name and how strongly it
/// defines one (`None`: not at all, or for itself alone).
fn each_name(
    data: &[u8],
    look: &mut dyn FnMut(&[u8], Option<(&str, Strength)>),
) -> Result<(), String> {
    let archive = ArchiveFile::parse(data).map_err(|e| e.to_string())?;
    let index = archive.symbols().map_err(|e| e.to_string())?;
    for s in index.ok_or("no index")? {
        look(s.map_err(|e| e.to_string())?.name(), None);
    }
    for member in archive.members() {
        let member = member.map_err(|e| e.to_string())?;
        // (a member that is no object defines nothing)
        let Ok(file) = object::File::parse(member.data(data).map_err(|e| e.to_string())?) else {
            continue;
        };
        let its = String::from_utf8_lossy(member.name());
        for s in file.symbols() {
            let strength = match (s.is_definition() && s.is_global(), s.is_weak()) {
                (false, _) => None,
                (true, true) => Some(Strength::Weak),
                (true, false) => Some(Strength::Strong),
            };
            let name = s.name_bytes().map_err(|e| e.to_string())?;
            look(name, strength.map(|strength| (&*its, strength)));
        }
    }
    Ok(())
}

/// How a member of an archive defines a name for others.
#[derive(Clone, Copy, PartialEq)]
enum Strength {
    Weak,
    Strong,
}

/// The archive `data` with [`renamed`]'s names, in its objects and in its index.
fn with_new_names(data: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = data.to_vec();
    let (mut old, mut now) = (Vec::new(), Vec::new());
    each_name(data, &mut |name, _| {
        let new = renamed(name);
        // (a name is a part of the file, where it's read)
        let at = name.as_ptr() as usize - data.as_ptr() as usize;
        out[at..at + new.len()].copy_from_slice(&new);
        old.push(new);
    })?;
    each_name(&out, &mut |name, _| now.push(name.to_vec()))?;
    let wrong = old.iter().zip(&now).find(|(old, now)| old != now);
    match wrong {
        None => Ok(out),
        // (two names can share their bytes in a file, where one is the end of the other)
        Some((old, now)) => Err(format!(
            "`{}` should be there, and `{}` is: another name has its end there",
            String::from_utf8_lossy(old),
            String::from_utf8_lossy(now)
        )),
    }
}

/// The names that the archive `data` gives others and that another static library written in Rust can have, too: all that aren't Lean's or slean's,
/// by how they begin, or Rust's under another hash. The C compiler's helpers are out of the question, which begin with two underscores
/// (`__addvdi3`), and so is a member with one name alone: a linker takes them only for a name that nothing else defines, as from the C compiler's own
/// library.
fn anybodys(data: &[u8]) -> Result<BTreeSet<String>, String> {
    let mut of: BTreeMap<String, Vec<String>> = BTreeMap::new();
    each_name(data, &mut |name, given| {
        if let Some((member, Strength::Strong)) = given {
            let name = String::from_utf8_lossy(name).into_owned();
            of.entry(member.to_string()).or_default().push(name);
        }
    })?;
    let is_known = |name: &&String| {
        // (a Mach-O symbol has an underscore before C's name)
        let of_c = name.strip_prefix('_').unwrap_or(name);
        let given = |g: &&str| name.starts_with(*g) || of_c.starts_with(*g);
        let is_a_helper = match name.starts_with("___") {
            // (a Mach-O one)
            true => of_c.starts_with("__"),
            false => name.starts_with("__") && !name.starts_with("__R"),
        };
        // (what an import library for a DLL of Windows has at its end, the same in each for that DLL)
        let is_an_import = name.starts_with('\u{7f}');
        is_a_helper || is_an_import || GIVEN.iter().any(|g| given(g)) || is_new(name.as_bytes())
    };
    let shared = of.into_values().filter(|names| names.len() > 1).flatten();
    Ok(shared.filter(|name| !is_known(&name)).collect())
}

/// Whether `name` is one that [`renamed`] makes, or can't tell from one.
fn is_new(name: &[u8]) -> bool {
    let has = |part: &[u8]| name.windows(part.len()).any(|w| w == part);
    let told = [PERSONALITY[1], BLAKE3[1], ANON, LINKAGE, b"Csk"];
    told.iter().any(|part| has(part))
}

/// Gives the names in the archive at `path` that aren't Lean's others. An error where one is left that another library can have.
pub fn make_ours(path: &Path) -> Result<(), String> {
    let err = |e: String| format!("{}: {e}", path.display());
    let data = std::fs::read(path).map_err(|e| err(e.to_string()))?;
    let new = with_new_names(&data).map_err(err)?;
    let left = anybodys(&new).map_err(err)?;
    if !left.is_empty() {
        return Err(err(format!(
            "another static library written in Rust can define these, too: {left:?}"
        )));
    }
    // (cargo has a link to its own copy here, which stays as it is)
    let made = path.with_extension("new");
    let written = std::fs::write(&made, new).and_then(|()| std::fs::rename(&made, path));
    written.map_err(|e| err(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR47: names of rustc's by its own scheme, and what tells the crates in them apart. (Worked out by hand, but for the digits.)
    #[test]
    fn a_name_of_rust_s_is_another_crate_s() {
        // `<core::io::error::Error>::new::<&str>`, and a function of the runtime's
        for (name, crates) in [
            (
                "_RINvMNtNtCsgxBkk5gSRhY_4core2io5errorNtB3_5Error3newReECs404fvBejtFD_13slean_rt_core",
                2,
            ),
            ("_RNvCs1_4core", 0),
            ("_RNvNtCs9ZzQ1xY7pb_3std2rt10lang_start", 1),
        ] {
            for before in [
                "",
                "_",
                ".text$",
                ".pdata$unlikely$_",
                "__imp_",
                ".data$\u{1}__imp_",
                "l_switch.table.",
                ".Lfunc_end__",
            ] {
                let name = format!("{before}{name}");
                let new = String::from_utf8(renamed(name.as_bytes())).expect("a text");
                assert_eq!(new.len(), name.len(), "{new}");
                assert_eq!(new != name, crates > 0, "{new}");
                assert_eq!(new.matches("Csk").count(), crates, "{new}");
                // (what the names say to people stays)
                for part in ["4core", "slean_rt_core", "lang_start", "Error"] {
                    assert_eq!(new.contains(part), name.contains(part), "{new}");
                }
                // (the same crate has the same new hash in each name)
                assert_eq!(new, String::from_utf8_lossy(&renamed(name.as_bytes())));
            }
        }
        for (name, new) in [
            ("rust_eh_personality", "slean_h_personality"),
            ("_rust_eh_personality", "_slean_h_personality"),
            ("DW.ref.rust_eh_personality", "DW.ref.slean_h_personality"),
            ("blake3_hash_many_avx2", "slean3_hash_many_avx2"),
            ("_blake3_hash_many_avx2", "_slean3_hash_many_avx2"),
            (".text$rust_eh_personality", ".text$slean_h_personality"),
            (".text$blake3_hash", ".text$slean3_hash"),
        ] {
            assert_eq!(String::from_utf8_lossy(&renamed(name.as_bytes())), new);
        }
        // Lean's names and the C library's are what they are
        for name in [
            "lean_nat_big_add",
            "_ZN4lean14set_heartbeatsEm",
            "memcpy",
            "_Unwind_Resume",
            "l_Cs12_3std",
            "l_Lean__RNvCs12_3std",
            "my_blake3_hash",
            "",
            "_",
        ] {
            assert_eq!(renamed(name.as_bytes()), name.as_bytes());
        }
    }

    /// spec 035 FR47: the static libraries that this tree's rustc makes for each platform, whose object files are ELF, Mach-O and COFF: every name of
    /// Rust's in one is given anew, and none is left but the library's own. (rustc needs no linker for these. A platform whose standard library isn't
    /// installed here is asked where a release is made.)
    #[test]
    fn each_platform_s_archive_gets_new_names() {
        let dir = std::env::temp_dir().join(format!("slean-rt-platforms-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let text = "#[unsafe(no_mangle)]\npub extern \"C\" fn somebodys(n: u32) -> u32 {\n\
                    std::thread::spawn(move || format!(\"{n:>5}\").len() as u32).join().unwrap_or(0)\n}\n\
                    #[unsafe(no_mangle)]\npub extern \"C\" fn another() -> u32 { 1 }\n";
        std::fs::write(dir.join("library.rs"), text).expect("the source");
        let mut asked = 0;
        for target in [
            "x86_64-unknown-linux-gnu",
            "aarch64-unknown-linux-gnu",
            "aarch64-apple-darwin",
            "x86_64-apple-darwin",
            "x86_64-pc-windows-gnullvm",
        ] {
            let made = dir.join(format!("{target}.a"));
            let ran = std::process::Command::new("rustc")
                .args([
                    "--edition=2024",
                    "--crate-type=staticlib",
                    "--target",
                    target,
                    "-o",
                ])
                .args([&made, &dir.join("library.rs")])
                .output()
                .expect("rustc");
            if !ran.status.success() {
                let said = String::from_utf8_lossy(&ran.stderr);
                assert!(
                    said.contains("target may not be installed"),
                    "{target}: {said}"
                );
                eprintln!("not asked: {target}, whose standard library isn't installed");
                continue;
            }
            asked += 1;
            let old = std::fs::read(&made).expect("the library");
            let new = with_new_names(&old).unwrap_or_else(|e| panic!("{target}: {e}"));
            let mut of = [BTreeSet::new(), BTreeSet::new()];
            for (data, names) in [&old, &new].into_iter().zip(&mut of) {
                let rusts = |name: &[u8]| {
                    name.windows(4).any(|w| w == b"3std") || name.ends_with(b"personality")
                };
                each_name(data, &mut |name, _| {
                    if rusts(name) {
                        names.insert(name.to_vec());
                    }
                })
                .expect("its names");
            }
            assert!(of[0].len() > 100, "{target}");
            assert_eq!(of[0].len(), of[1].len(), "{target}");
            let kept = of[0]
                .intersection(&of[1])
                .map(|n| String::from_utf8_lossy(n));
            assert_eq!(kept.collect::<Vec<_>>(), [""; 0], "{target}");
            let left = anybodys(&new).expect("its names");
            let own = ["another", "somebodys"].map(|n| match target.contains("apple") {
                true => format!("_{n}"),
                false => n.to_string(),
            });
            assert_eq!(left, own.into(), "{target}");
        }
        assert!(asked > 0);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR47: an archive's names are given anew in its objects and in its index, and one that's left and that another library can have is an
    /// error, unless its member has nothing else.
    #[test]
    fn an_archive_shares_no_name_with_a_library_of_a_user_s() {
        let dir = std::env::temp_dir().join(format!("slean-rt-names-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let run = |program: &str, args: &[&str]| {
            let ran = std::process::Command::new(program)
                .args(args)
                .current_dir(&dir)
                .status();
            assert!(ran.expect(program).success(), "{program} {args:?}");
        };
        let archive = |name: &str, objects: &[(&str, &str)]| {
            let mut args = vec!["rcs".to_string(), name.to_string()];
            for (object, text) in objects {
                std::fs::write(dir.join(format!("{object}.c")), text).expect("the source");
                run("cc", &["-c", "-fPIC", &format!("{object}.c")]);
                args.push(format!("{object}.o"));
            }
            let _ = std::fs::remove_file(dir.join(name));
            run("ar", &args.iter().map(String::as_str).collect::<Vec<_>>());
            dir.join(name)
        };
        let std_s = "int _RNvCs9ZzQ1xY7pb_3std3one(void) { return 1; }\nint _RNvCs9ZzQ1xY7pb_3std3two(void) { return 2; }\n";
        let calls = "int _RNvCs9ZzQ1xY7pb_3std3one(void);\nint lean_calls(void) { return 10 + _RNvCs9ZzQ1xY7pb_3std3one(); }\n";
        let helper = "int __a_helper(void) { return 5; }\n";
        let ours = archive(
            "libours.a",
            &[("std", std_s), ("calls", calls), ("helper", helper)],
        );
        make_ours(&ours).unwrap();
        let bytes = std::fs::read(&ours).expect("the archive");
        assert!(anybodys(&bytes).unwrap().is_empty());
        // Twice says the same as once.
        make_ours(&ours).unwrap();
        // A program with the same two functions of its own, and with the archive's.
        let mains = "int _RNvCs9ZzQ1xY7pb_3std3one(void) { return 100; }\nint _RNvCs9ZzQ1xY7pb_3std3two(void) { return 200; }\n\
                     int lean_calls(void);\nint main(void) { return lean_calls() + _RNvCs9ZzQ1xY7pb_3std3one() == 111 ? 0 : 1; }\n";
        std::fs::write(dir.join("main.c"), mains).expect("the source");
        run("cc", &["-o", "main", "main.c", "libours.a"]);
        run(&dir.join("main").display().to_string(), &[]);
        let left = "int somebodys(void) { return 1; }\nint lean_other(void) { return 2; }\n";
        let left = archive("libleft.a", &[("left", left)]);
        let why = make_ours(&left).unwrap_err();
        assert!(
            why.contains("somebodys") && !why.contains("lean_other"),
            "{why}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
