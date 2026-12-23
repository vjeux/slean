//! The library's file on Linux: ELF, as System V's ABI has it. `SHN_ABS` says that a name's address is one of the process,
//! wherever the library lies.

use cranelift_object::object::write::elf::{
    Encoder, FileHeader, FileHeaderLayout, ProgramHeader, Sym,
};
use cranelift_object::object::{Endianness, elf};

pub fn bytes(library: &str, names: &[(String, usize)]) -> Vec<u8> {
    let e_machine = match cfg!(target_arch = "aarch64") {
        true => elf::EM_AARCH64,
        false => elf::EM_X86_64,
    };
    let e = Encoder::new(Endianness::Little, true, e_machine);
    // The texts, after an empty one, and the symbols, after one that means none.
    let mut texts = vec![0];
    let mut text = |s: &str| {
        let at = texts.len();
        texts.extend(s.as_bytes());
        texts.push(0);
        at
    };
    let own = (!library.is_empty()).then(|| text(library));
    let mut symbols = Vec::new();
    e.null_symbol(&mut symbols);
    for (name, at) in names {
        let symbol = Sym {
            section: None,
            st_name: text(name) as u32,
            st_info: elf::STB_GLOBAL | elf::STT_NOTYPE,
            st_other: Default::default(),
            st_shndx: elf::SHN_ABS,
            st_value: *at as u64,
            st_size: 0,
        };
        e.symbol(&mut symbols, &symbol);
    }
    let mut table = Vec::new();
    let count = names.len() as u32;
    e.hash_table(&mut table, count.max(1), count + 1, |i| {
        let (name, _) = names.get((i as usize).checked_sub(1)?)?;
        Some(elf::hash(name.as_bytes()))
    });
    // Each part lies at the same place in the file and in memory.
    const SEGMENTS: u64 = 3;
    let head = e.file_header_size() + SEGMENTS * e.program_header_size();
    let table_at = head + symbols.len() as u64;
    let texts_at = table_at + table.len() as u64;
    let dynamic_at = (texts_at + texts.len() as u64).next_multiple_of(8);
    let mut says: Vec<(elf::DynamicTag, u64)> = Vec::new();
    says.extend(own.map(|own| (elf::DT_SONAME, own as u64)));
    says.extend([
        (elf::DT_HASH, table_at),
        (elf::DT_SYMTAB, head),
        (elf::DT_SYMENT, e.sym_size()),
        (elf::DT_STRTAB, texts_at),
        (elf::DT_STRSZ, texts.len() as u64),
        (elf::DT_NULL, 0),
    ]);
    let end = dynamic_at + says.len() as u64 * e.dyn_size();
    let mut out = Vec::with_capacity(end as usize);
    let header = FileHeader {
        os_abi: elf::ELFOSABI_NONE,
        abi_version: 0,
        e_type: elf::ET_DYN,
        e_machine,
        e_entry: 0,
        e_flags: Default::default(),
    };
    let layout = FileHeaderLayout {
        e_phoff: e.file_header_size(),
        segment_num: SEGMENTS as u32,
        ..Default::default()
    };
    let written = e.file_header(&mut out, &header, &layout);
    written.expect("three segments and no section");
    // All of it is one segment, which may be written to: the loader notes in the last part where it is. (No machine that slean
    // runs on has larger pages than 64 KiB.)
    for (p_type, at, size, p_align) in [
        (elf::PT_LOAD, 0, end, 1 << 16),
        (elf::PT_DYNAMIC, dynamic_at, end - dynamic_at, 8),
        (elf::PT_GNU_STACK, 0, 0, 16),
    ] {
        let segment = ProgramHeader {
            p_type,
            p_flags: elf::PF_R | elf::PF_W,
            p_offset: at,
            p_vaddr: at,
            p_paddr: at,
            p_filesz: size,
            p_memsz: size,
            p_align,
        };
        e.program_header(&mut out, &segment);
    }
    out.extend(symbols);
    out.extend(table);
    out.extend(texts);
    out.resize(dynamic_at as usize, 0);
    for (tag, value) in says {
        let written = e.dynamic(&mut out, tag, value);
        written.expect("a value of 64 bits");
    }
    out
}
