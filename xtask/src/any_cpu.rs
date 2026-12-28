//! spec 015 FR94: what slean compiles ahead of time runs on every x86-64 CPU. This reads the machine code itself
//! (`objdump`, of binutils): of Lean's own library in a toolchain, which every program is linked with, and of a
//! program and a precompiled library that `lake build` made.

use std::collections::BTreeSet;
use std::io::{BufRead as _, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};

use object::{Object as _, ObjectSection as _, ObjectSymbol as _};

use crate::symbols::of_member;

/// Instructions that came after SSE2, which is all that an x86-64 CPU must have, but for AVX's, whose names begin with
/// `v`. (Where `tzcnt` and `lzcnt` are missing, others run in their place and give another number.)
const LATER: &str = "\
    adcx addsubpd addsubps adox andn bextr blendpd blendps blendvpd blendvps blsi blsmsk blsr bzhi cmpxchg16b \
    crc32b crc32l crc32q crc32w dppd dpps extractps haddpd haddps hsubpd hsubps insertps lddqu lzcnt movbe \
    movddup movshdup movsldup mulx pabsb pabsd pabsw packusdw palignr pblendvb pblendw pcmpeqq pcmpgtq pdep pext \
    pextrb pextrd pextrq phaddd phaddw pinsrb pinsrd pinsrq pmaddubsw pmaxsb pmaxsd pmaxud pmaxuw pminsb pminsd \
    pminud pminuw pmovsxbw pmovsxdq pmovsxwd pmovzxbw pmovzxdq pmovzxwd pmuldq pmulhrsw pmulld popcnt pshufb \
    ptest rorx roundpd roundps roundsd roundss sarx shlx shrx tzcnt";

fn came_later(instruction: &str) -> bool {
    instruction.starts_with('v') || LATER.split(' ').any(|l| l == instruction)
}

/// The functions of `bytes`, an archive of objects, an object, a program or a library, whose name begins with `prefix`: each one's name, and
/// its code by its symbol. (`objdump` takes sections of one name for one section. Of an object it goes on at a symbol of any of them, in the
/// middle of an instruction where a function doesn't begin its section, spec 015 FR113.)
fn functions(bytes: &[u8], prefix: &str) -> Result<Vec<(String, Vec<u8>)>, object::Error> {
    let of_file = |file: &object::File| -> Result<Vec<(String, Vec<u8>)>, object::Error> {
        let mut its = Vec::new();
        for s in file.symbols() {
            let name = s.name()?;
            if let Some(section) = s.section_index()
                && s.kind() == object::SymbolKind::Text
                && name.starts_with(prefix)
            {
                let section = file.section_by_index(section)?;
                let code = section.data_range(s.address(), s.size())?;
                its.push((name.to_string(), code.unwrap_or_default().to_vec()));
            }
        }
        Ok(its)
    };
    let Ok(archive) = object::read::archive::ArchiveFile::parse(bytes) else {
        return of_member(bytes, of_file)?;
    };
    let mut all = Vec::new();
    for member in archive.members() {
        all.extend(of_member(member?.data(bytes)?, of_file)??);
    }
    Ok(all)
}

/// How many functions `file` has whose name begins with `prefix`: none of them may have an instruction that a CPU may
/// lack.
pub fn check(file: &Path, prefix: &str) -> Result<usize, String> {
    let shown = file.display();
    let bytes = std::fs::read(file).map_err(|e| format!("{shown}: {e}"))?;
    let functions = functions(&bytes, prefix).map_err(|e| format!("{shown}: {e}"))?;
    if functions.is_empty() || functions.iter().any(|(_, code)| code.is_empty()) {
        return Err(format!(
            "{shown}: no function `{prefix}…`, or one without its code"
        ));
    }
    let later = later(&functions).map_err(|e| format!("{shown}: {e}"))?;
    if later.is_empty() {
        return Ok(functions.len());
    }
    let some: Vec<&str> = later.iter().take(8).map(String::as_str).collect();
    let n = later.len();
    Err(format!(
        "spec 015 FR94: {shown} has instructions that a CPU may lack, {n} in all: {}",
        some.join(", ")
    ))
}

/// What stands between two functions in the file that `objdump` reads: `int3`, an instruction of one byte, as many as the longest instruction
/// has. (Behind a function's code may lie its tables of jumps, which read as some instruction: it takes none of the next function.)
const BETWEEN: [u8; 15] = [0xcc; 15];

/// The instructions of `functions`, each a name and its code, that a CPU may lack, and in which function each is.
fn later(functions: &[(String, Vec<u8>)]) -> Result<BTreeSet<String>, String> {
    let (mut code, mut begins) = (Vec::new(), Vec::new());
    for (_, its) in functions {
        begins.push(code.len());
        code.extend(its);
        code.extend(BETWEEN);
    }
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let next = NEXT.fetch_add(1, Ordering::Relaxed);
    let file = format!("slean-any-cpu-{}-{next}", std::process::id());
    let file = std::env::temp_dir().join(file);
    std::fs::write(&file, code).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut objdump = Command::new("objdump")
        .args(["-D", "-b", "binary", "-m", "i386:x86-64"])
        .arg("--no-show-raw-insn")
        .arg(&file)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("objdump (of binutils): {e}"))?;
    let (mut read, mut later) = (0, BTreeSet::new());
    for line in BufReader::new(objdump.stdout.take().expect("piped")).lines() {
        let line = line.map_err(|e| e.to_string())?;
        // a line for each instruction, `  10:	mov    %rdi,%rax`
        let Some((at, i)) = line.split_once(":\t") else {
            continue;
        };
        let at = usize::from_str_radix(at.trim(), 16).map_err(|e| format!("{line}: {e}"))?;
        read += 1;
        if let Some(i) = i.split_whitespace().next().filter(|i| came_later(i)) {
            let f = begins.partition_point(|begins| *begins <= at) - 1;
            later.insert(format!("{i} in {}", functions[f].0));
        }
    }
    let status = objdump.wait().map_err(|e| format!("objdump: {e}"))?;
    let _ = std::fs::remove_file(&file);
    if !status.success() || read < functions.len() {
        return Err(format!("objdump ({status}) read {read} instructions"));
    }
    Ok(later)
}

/// [`check`] of Lean's own library in the toolchain `dir`.
pub fn check_library(dir: &Path) -> Result<usize, String> {
    let archives = ["libInit.a", "libStd.a"].map(|a| check(&dir.join("lib/lean").join(a), ""));
    archives.into_iter().sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::write::{Object, StandardSection, Symbol, SymbolSection};

    /// spec 015 FR94: an instruction that a CPU may lack is seen in the function that has it, and nothing else is read as one: not a
    /// function's code from its middle, where another one begins in a section of the same name (spec 015 FR113). (By GNU's `objdump`, which Linux has.)
    #[cfg(target_os = "linux")]
    #[test]
    fn each_function_is_read_from_its_beginning() {
        // `mov $0xc563..., %rax` has `vpacksswb`'s bytes in its number, from the third one on
        let number = [0x48, 0xb8, 0xc5, 0xf9, 0x63, 0xc1, 1, 2, 3, 4, 0xc3];
        let later = [0xc5, 0xf9, 0x63, 0xc1, 0xc3];
        let object = |functions: &[(&str, &[u8], u64)]| {
            let (elf, x64) = (object::BinaryFormat::Elf, object::Architecture::X86_64);
            let mut o = Object::new(elf, x64, object::Endianness::Little);
            for (name, code, behind) in functions {
                let section = o.add_subsection(StandardSection::Text, b"subsection");
                o.append_section_data(section, &vec![0xcc; *behind as usize], 1);
                o.append_section_data(section, code, 1);
                o.add_symbol(Symbol {
                    name: name.as_bytes().to_vec(),
                    value: *behind,
                    size: code.len() as u64,
                    kind: object::SymbolKind::Text,
                    scope: object::SymbolScope::Linkage,
                    weak: false,
                    section: SymbolSection::Section(section),
                    flags: object::SymbolFlags::None,
                });
            }
            o.write().unwrap()
        };
        let checked = |functions: &[(&str, &[u8], u64)]| {
            let of = super::functions(&object(functions), "f").unwrap();
            (of.len(), super::later(&of).unwrap())
        };
        let ret: &[u8] = &[0xc3];
        let right = checked(&[("f1", &number, 0), ("f2", ret, 2), ("g", &later, 0)]);
        assert_eq!(right, (2, BTreeSet::new()));
        let (_, wrong) = checked(&[("f1", &number, 0), ("f2", &later, 2), ("f3", ret, 0)]);
        assert_eq!(wrong, BTreeSet::from(["vpacksswb in f2".to_string()]));
    }
}
