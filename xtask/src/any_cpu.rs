//! spec 015 FR94: what slean compiles ahead of time runs on every x86-64 CPU. This reads the machine code itself
//! (`objdump`, of binutils): of Lean's own library in a toolchain, which every program is linked with, and of a
//! program and a precompiled library that `lake build` made.

use std::collections::BTreeSet;
use std::io::{BufRead as _, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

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

/// How many functions `file` has whose name begins with `prefix`: none of them may have an instruction that a CPU may
/// lack.
pub fn check(file: &Path, prefix: &str) -> Result<usize, String> {
    let shown = file.display();
    let mut objdump = Command::new("objdump")
        .args(["-d", "--no-show-raw-insn"])
        .arg(file)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("objdump (of binutils): {e}"))?;
    let (mut functions, mut later) = (0, BTreeSet::new());
    let mut at = None;
    for line in BufReader::new(objdump.stdout.take().expect("piped")).lines() {
        let line = line.map_err(|e| format!("{shown}: {e}"))?;
        // `0000000000000010 <name>:`, then a line for each instruction, `  10:	mov    %rdi,%rax`
        if let Some((_, name)) = line.strip_suffix(">:").and_then(|l| l.split_once(" <")) {
            at = name.starts_with(prefix).then(|| name.to_string());
            functions += usize::from(at.is_some());
        } else if let Some(f) = &at
            && let Some(i) = line.split_whitespace().nth(1)
            && came_later(i)
        {
            later.insert(format!("{i} in {f}"));
        }
    }
    let status = objdump.wait().map_err(|e| format!("objdump: {e}"))?;
    if !status.success() || functions == 0 {
        return Err(format!(
            "{shown}: objdump ({status}) read {functions} functions `{prefix}…`"
        ));
    }
    if later.is_empty() {
        return Ok(functions);
    }
    let some: Vec<&str> = later.iter().take(8).map(String::as_str).collect();
    let n = later.len();
    Err(format!(
        "spec 015 FR94: {shown} has instructions that a CPU may lack, {n} in all: {}",
        some.join(", ")
    ))
}

/// [`check`] of Lean's own library in the toolchain `dir`.
pub fn check_library(dir: &Path) -> Result<usize, String> {
    let archives = ["libInit.a", "libStd.a"].map(|a| check(&dir.join("lib/lean").join(a), ""));
    archives.into_iter().sum()
}
