//! Reading a registry's link section (spec 035 FR11): the entries its statics placed between the
//! bounds the linker defines, for the builtins' registry ([`crate::builtin`]) and the
//! `#[lean_export]` functions' ([`crate::lean_export`]), each of one entry type.

/// `section_entries!(T, start, stop)`: the `T` statics an ELF or Mach-O section holds between its
/// bound markers `start` and `stop` (the section's sentinel makes it nonempty), as a slice.
/// `section_entries!(ptrs T, start, stop)`: on PE/COFF, the entries the pointer slots between
/// `start` and `stop` point to, cloned (a null slot, the padding between objects, skipped).
macro_rules! section_entries {
    (ptrs $t:ty, $start:expr, $stop:expr) => {
        // SAFETY: the slots between the markers are pointer-aligned pointers (and any zero-filled
        // inter-object COFF alignment padding, which reads as null and is skipped); every non-null
        // slot points to an immutable `'static` entry.
        unsafe {
            let start = (&raw const $start).cast::<*const $t>();
            let stop = (&raw const $stop).cast::<*const $t>();
            let n = (stop as usize - start as usize) / size_of::<*const $t>();
            let ptrs = std::slice::from_raw_parts(start, n);
            ptrs.iter()
                .copied()
                .filter(|p| !p.is_null())
                .map(|p| (*p).clone())
                .collect::<Vec<$t>>()
        }
    };
    ($t:ty, $start:expr, $stop:expr) => {
        // SAFETY: the linker places the registry's statics, all of type `$t` (one size and
        // alignment, so no padding between them), contiguously in its section and defines the
        // bound markers at its ends; the sentinel makes the section nonempty. The entries are
        // immutable statics, alive for the whole process.
        unsafe {
            let start = (&raw const $start).cast::<$t>();
            let stop = (&raw const $stop).cast::<$t>();
            let n = (stop as usize - start as usize) / size_of::<$t>();
            std::slice::from_raw_parts(start, n)
        }
    };
}

pub(crate) use section_entries;
