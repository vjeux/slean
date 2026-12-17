//! spec 016 FR26, FR67: the ports' Rust entries in the binary, for `import!` sites to call. Each
//! port's glue (`export!`'s generated one and `#[lean_export]`'s alike: its C entries, boxed and
//! `_redArg` forms and slot function) adds an [`ExportEntry`] to the `slean_exports` link section
//! (Mach-O `__DATA,slean_exports`; PE/COFF pointers in `.slexp$a`..`.slexp$z`, as spec 035
//! FR11's builtins): static data, so nothing runs at startup. `lean_obj::slot` indexes the section
//! on an import's first lookup. The C entries themselves are kept by the module tables that list
//! their symbols (`keep [..]`).

#[cfg(windows)]
use std::sync::OnceLock;

/// One port's Rust entry.
#[derive(Clone, Copy, Debug)]
pub struct ExportEntry {
    /// The full form's C symbol (empty for the section's sentinel).
    pub symbol: &'static str,
    /// The port's slot function, of its symbol's slot signature (spec 016 FR26).
    pub slot: &'static (dyn std::any::Any + Send + Sync),
}

/// Pointer wrapper placed in COFF `.slexp$m` on Windows (spec 035 FR11): every slot in `.slexp$a`
/// .. `.slexp$z` is a single pointer, so COFF inter-object section padding (zero bytes, read as
/// null pointers and skipped) can never misalign `ExportEntry` structs.
#[cfg(windows)]
#[repr(transparent)]
pub struct ExportEntryPtr(pub *const ExportEntry);

#[cfg(windows)]
// SAFETY: `ExportEntryPtr` points exclusively to immutable `'static ExportEntry` statics.
unsafe impl Sync for ExportEntryPtr {}

/// `lean_export_entry!(NAME = ExportEntry { .. })`: adds the entry to the binary's entries (a static
/// in the `slean_exports` link section, kept by the linker).
#[macro_export]
macro_rules! lean_export_entry {
    ($name:ident = $entry:expr) => {
        #[cfg(not(target_os = "windows"))]
        #[used]
        #[cfg_attr(target_os = "linux", unsafe(link_section = "slean_exports"))]
        #[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,slean_exports"))]
        static $name: $crate::lean_export::ExportEntry = $entry;

        #[cfg(target_os = "windows")]
        const _: () = {
            static ENTRY: $crate::lean_export::ExportEntry = $entry;
            #[used]
            #[unsafe(link_section = ".slexp$m")]
            static $name: $crate::lean_export::ExportEntryPtr = $crate::lean_export::ExportEntryPtr(
                &ENTRY as *const $crate::lean_export::ExportEntry,
            );
        };
    };
}

// The section exists even in a binary with no other entry (the linker defines its bounds only
// then).
lean_export_entry!(
    SENTINEL = ExportEntry {
        symbol: "",
        slot: &(),
    }
);

#[cfg(not(windows))]
unsafe extern "C" {
    // The bounds of the section the linker defines (markers, not values): ELF linkers'
    // `__start_`/`__stop_<section>`, ld64's `section$start$<segment>$<section>` (a name LLVM
    // must not mangle: the `\u{1}` prefix).
    #[cfg_attr(
        target_os = "macos",
        link_name = "\u{1}section$start$__DATA$slean_exports"
    )]
    static __start_slean_exports: u8;
    #[cfg_attr(
        target_os = "macos",
        link_name = "\u{1}section$end$__DATA$slean_exports"
    )]
    static __stop_slean_exports: u8;
}

#[cfg(windows)]
#[used]
#[unsafe(link_section = ".slexp$a")]
static SLEAN_EXPORTS_START: [ExportEntryPtr; 0] = [];

#[cfg(windows)]
#[used]
#[unsafe(link_section = ".slexp$z")]
static SLEAN_EXPORTS_STOP: [ExportEntryPtr; 0] = [];

/// Every entry of the binary.
pub fn entries() -> &'static [ExportEntry] {
    #[cfg(not(windows))]
    {
        crate::link_section::section_entries!(
            ExportEntry,
            __start_slean_exports,
            __stop_slean_exports
        )
    }
    #[cfg(windows)]
    {
        static ENTRIES: OnceLock<Vec<ExportEntry>> = OnceLock::new();
        ENTRIES.get_or_init(|| {
            crate::link_section::section_entries!(
                ptrs ExportEntry,
                SLEAN_EXPORTS_START,
                SLEAN_EXPORTS_STOP
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR67: the section holds at least its sentinel.
    #[test]
    fn the_entries_are_readable() {
        assert!(entries().iter().any(|e| e.symbol.is_empty()));
    }
}
