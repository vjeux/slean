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

/// `code` with `int3` in the place of its tables of jumps. slean's code generator lays one behind the jump that reads it, in the middle of a function, and `objdump` takes it for code: where it gets out of step
/// there, the bytes of two right instructions behind it are a newer one.
fn without_tables(code: &[u8]) -> Vec<u8> {
    let mut code = code.to_vec();
    for at in 0..code.len() {
        if let Some(table) = table_read_at(&code, at) {
            code[table].fill(BETWEEN[0]);
        }
    }
    code
}

/// The table of jumps that `code` reads from byte `at` on, if that's what it does there: `lea table(%rip),%a; movslq (%a,%i,4),%b; add %b,%a; jmp *%a`, and the table right behind that. In front of it `%i`, a number that no
/// table has room for, was made the table's last one: `mov $last,%i; cmp %i,%n; cmovb %n,%i`, with a `mov %n,%n` of 32 bits behind the first for some.
fn table_read_at(code: &[u8], at: usize) -> Option<std::ops::Range<usize>> {
    let &[0x48 | 0x4c, 0x8d, to, far @ 8..=12, 0, 0, 0] = code.get(at..at + 7)? else {
        return None;
    };
    let table = at + 7 + usize::from(far);
    let &[0xff, jumps] = code.get(table - 2..table)? else {
        return None;
    };
    if to & 0xc7 != 5 || jumps & 0xf8 != 0xe0 {
        return None;
    }
    // (an instruction's first byte may say more of its registers)
    let front = |end: usize| match end.checked_sub(1).map(|i| code[i]) {
        Some(0x40..=0x4f) => end - 1,
        _ => end,
    };
    let ends_with = |end: usize, op: &[u8]| {
        let begins = end.checked_sub(op.len() + 1)?;
        let its = code[begins..].starts_with(op) && code[end - 1] >= 0xc0;
        its.then(|| front(begins))
    };
    let end = ends_with(at, &[0x0f, 0x42])?;
    let end = ends_with(end, &[0x3b])?;
    let end = ends_with(end, &[0x8b]).unwrap_or(end);
    let number = code.get(end.checked_sub(5)?..end)?;
    let last = u32::from_le_bytes(number[1..].try_into().expect("four bytes"));
    let size = usize::try_from(last).ok()?.checked_add(1)?.checked_mul(4)?;
    let table = table..table.checked_add(size)?;
    (number[0] & 0xf8 == 0xb8 && table.end <= code.len()).then_some(table)
}

/// The instructions of `functions`, each a name and its code, that a CPU may lack, and in which function each is.
fn later(functions: &[(String, Vec<u8>)]) -> Result<BTreeSet<String>, String> {
    let (mut code, mut begins) = (Vec::new(), Vec::new());
    for (_, its) in functions {
        begins.push(code.len());
        code.extend(without_tables(its));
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

    /// `vpacksswb %xmm1,%xmm0,%xmm0`, which came with AVX, and `ret`.
    #[cfg(target_os = "linux")]
    const NEWER: [u8; 5] = [0xc5, 0xf9, 0x63, 0xc1, 0xc3];

    /// spec 015 FR94: an instruction that a CPU may lack is seen in the function that has it, and nothing else is read as one: not a
    /// function's code from its middle, where another one begins in a section of the same name (spec 015 FR113). (By GNU's `objdump`, which Linux has.)
    #[cfg(target_os = "linux")]
    #[test]
    fn each_function_is_read_from_its_beginning() {
        // `mov $0xc563..., %rax` has `vpacksswb`'s bytes in its number, from the third one on
        let number = [0x48, 0xb8, 0xc5, 0xf9, 0x63, 0xc1, 1, 2, 3, 4, 0xc3];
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
        let right = checked(&[("f1", &number, 0), ("f2", ret, 2), ("g", &NEWER, 0)]);
        assert_eq!(right, (2, BTreeSet::new()));
        let (_, wrong) = checked(&[("f1", &number, 0), ("f2", &NEWER, 2), ("f3", ret, 0)]);
        assert_eq!(wrong, BTreeSet::from(["vpacksswb in f2".to_string()]));
    }

    /// spec 015 FR94: a table of jumps in the middle of a function is none of its code, and what stands behind it is read from its beginning. (The bytes are `Lean.Grind.Linarith.Expr.denote`'s in a library of
    /// Jan 1, 2027: `mov %r8,%r13; jmp` behind the table was read as `vpsubd`.)
    #[cfg(target_os = "linux")]
    #[test]
    fn a_table_of_jumps_is_no_code() {
        // `mov $5,%r9d; cmp %r9d,%esi; cmovb %esi,%r9d`
        let number = [
            0x41, 0xb9, 5, 0, 0, 0, 0x41, 0x3b, 0xf1, 0x44, 0x0f, 0x42, 0xce,
        ];
        // `lea table(%rip),%rsi; movslq (%rsi,%r9,4),%rax; add %rax,%rsi; jmp *%rsi`
        let jump = [
            0x48, 0x8d, 0x35, 9, 0, 0, 0, 0x4a, 0x63, 4, 0x8e, 0x48, 3, 0xf0, 0xff, 0xe6,
        ];
        let table = [32_i32, 40, 51, 62, 216, 24].map(i32::to_le_bytes).concat();
        // `mov %r8,%r13; jmp …`, twice
        let behind = [
            0x4d, 0x89, 0xc5, 0xe9, 0x4d, 8, 0, 0, 0x4d, 0x89, 0xc5, 0xe9, 0xfa, 6, 0, 0,
        ];
        let function = |table: &[u8], behind: &[u8]| [&number[..], &jump, table, behind].concat();
        let of = |code: &[u8]| super::later(&[("f".to_string(), code.to_vec())]).unwrap();
        let code = function(&table, &behind);
        assert_eq!(of(&code), BTreeSet::new());
        assert_eq!(
            super::without_tables(&code),
            function(&[BETWEEN[0]; 24], &behind)
        );
        // (the same function with `mov %esi,%esi` in front of the comparison, which some have)
        let some = [
            &number[..6],
            &[0x8b, 0xf6],
            &number[6..],
            &jump,
            &table,
            &behind,
        ]
        .concat();
        assert_eq!(of(&some), BTreeSet::new());
        // (a newer one right behind the table is seen, and without the jump nothing is a table)
        let newer = function(&table, &NEWER[..4]);
        assert_eq!(of(&newer), BTreeSet::from(["vpacksswb in f".to_string()]));
        let alone = [&number[..], &table, &behind].concat();
        assert_eq!(super::without_tables(&alone), alone);
    }
}
