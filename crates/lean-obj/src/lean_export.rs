//! spec 016 FR26, FR67: the ports' Rust entries, for `import!` sites to call. An [`ExportEntry`]
//! is a port's symbol and slot function, static data: `export!`'s generated modules hold theirs
//! in one table per module (`lean_obj::slot::link`), and each `#[lean_export]` function (whose
//! glue is expanded next to it: its C entries, boxed and `_redArg` forms and slot) adds its own to
//! the `slean_exports` link section (Mach-O `__DATA,slean_exports`; PE/COFF pointers in
//! `.slexp$a`..`.slexp$z`, as spec 035 FR11's builtins). `lean_obj::slot` indexes both on an
//! import's first lookup. The C entries themselves are kept by the module tables that list their
//! symbols (`keep [..]`). A constant's `#[lean_export]` defines its C global next to it and
//! registers it here ([`GlobalPort`], spec 016 FR22): its module's initializer stores the value
//! ([`store_module_constants`]), and a Rust reader that comes first computes it
//! ([`crate::ffi::Global::get`]).

#[cfg(windows)]
use std::sync::OnceLock;

/// One port's Rust entry.
#[derive(Clone, Copy, Debug)]
pub struct ExportEntry {
    /// The full form's C symbol (empty for the section's sentinel).
    pub symbol: &'static str,
    /// The port's slot function, of its symbol's slot signature (spec 016 FR26).
    pub slot: &'static (dyn std::any::Any + Send + Sync),
    /// A constant's C global (spec 016 FR22): `None` for a function.
    pub global: Option<&'static GlobalPort>,
    /// The C entries the binary keeps for it (its symbol forms, a module's initializers): the
    /// entry is kept, so these are (spec 016 FR67: nothing else need reference them).
    pub keep: &'static [KeepPtr],
}

/// A C entry's address, as static data: an [`ExportEntry`]'s `keep`.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct KeepPtr(pub *const ());

// SAFETY: the address of a `'static` function, never called or dereferenced through this.
unsafe impl Sync for KeepPtr {}
// SAFETY: as `Sync`.
unsafe impl Send for KeepPtr {}

/// spec 016 FR22, FR67: a constant's C global, which its `#[lean_export]` function defines next
/// to it (`#[unsafe(no_mangle)] static mut <symbol>`) and stores its value into, once and
/// persistent: from its module's initializer ([`store_module_constants`]), or from the first Rust
/// reader that comes before it ([`crate::ffi::Global::get`]).
#[derive(Clone, Copy, Debug)]
pub struct GlobalPort {
    /// The global's C symbol.
    pub symbol: &'static str,
    /// The Lean module whose initializer stores it (the attribute's `module = "M"`).
    pub module: &'static str,
    /// The global's address.
    pub slot: GlobalSlot,
    /// Stores the value into the global (computed once; later calls store the same object).
    pub force: fn(),
}

/// The address of a constant's C global, as static data.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct GlobalSlot(pub *const ());

// SAFETY: the address of a `'static` global, only compared and read through its forcer.
unsafe impl Sync for GlobalSlot {}
// SAFETY: as `Sync`: an address, never dereferenced here.
unsafe impl Send for GlobalSlot {}

/// Pointer wrapper placed in COFF `.slexp$m` on Windows (spec 035 FR11): every slot in `.slexp$a`
/// .. `.slexp$z` is a single pointer, so COFF inter-object section padding (zero bytes, read as
/// null pointers and skipped) can never misalign `ExportEntry` structs.
#[cfg(windows)]
#[repr(transparent)]
pub struct ExportEntryPtr(pub *const ExportEntry);

#[cfg(windows)]
// SAFETY: `ExportEntryPtr` points exclusively to immutable `'static ExportEntry` statics.
unsafe impl Sync for ExportEntryPtr {}

/// `lean_export_entry!(NAME = ExportEntry { .. })`: adds the entry to the `slean_exports` link
/// section (a static, kept by the linker).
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
        global: None,
        keep: &[],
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

/// The constants of the binary by their Lean module, read from the section once.
fn constants_by_module()
-> &'static std::collections::HashMap<&'static str, Vec<&'static GlobalPort>> {
    static BY_MODULE: std::sync::OnceLock<
        std::collections::HashMap<&'static str, Vec<&'static GlobalPort>>,
    > = std::sync::OnceLock::new();
    BY_MODULE.get_or_init(|| {
        let mut m: std::collections::HashMap<&'static str, Vec<&'static GlobalPort>> =
            std::collections::HashMap::new();
        for e in entries() {
            if let Some(g) = e.global {
                m.entry(g.module).or_default().push(g);
            }
        }
        m
    })
}

/// spec 016 FR22: stores the value of every constant of `module` into its C global, but those of
/// `scheduled` (the module initializer's first step: its schedule stores those at their place,
/// [`store_constant`], as they may read globals its init entries set).
pub fn store_module_constants(module: &str, scheduled: &[&str]) {
    for g in constants_by_module().get(module).into_iter().flatten() {
        if !scheduled.contains(&g.symbol) {
            (g.force)();
        }
    }
}

/// spec 016 FR22: stores the value of the constant whose C symbol is `symbol` into its global (a
/// step of its module's initializer); a symbol no `#[lean_export]` defines is a broken table.
pub fn store_constant(symbol: &str) {
    static BY_SYMBOL: std::sync::OnceLock<std::collections::HashMap<&'static str, fn()>> =
        std::sync::OnceLock::new();
    let force = BY_SYMBOL
        .get_or_init(|| {
            entries()
                .iter()
                .filter_map(|e| e.global.map(|g| (g.symbol, g.force)))
                .collect()
        })
        .get(symbol)
        .unwrap_or_else(|| panic!("{symbol}: no #[lean_export] constant defines it"));
    force();
}

/// The forcer of the constant whose C global is at `addr`, if a `#[lean_export]` defines it.
pub(crate) fn forcer_at(addr: usize) -> Option<fn()> {
    static BY_ADDR: std::sync::OnceLock<std::collections::HashMap<usize, fn()>> =
        std::sync::OnceLock::new();
    BY_ADDR
        .get_or_init(|| {
            entries()
                .iter()
                .filter_map(|e| e.global.map(|g| (g.slot.0 as usize, g.force)))
                .collect()
        })
        .get(&addr)
        .copied()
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
