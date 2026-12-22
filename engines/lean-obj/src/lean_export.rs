//! spec 016: the ports' Rust entries, for `import!` sites to call. An [`ExportEntry`]
//! is a port's symbol and slot function, static data: `export!`'s generated modules hold theirs
//! in one table per module (`lean_obj::slot::link`), and each `#[lean_export]` function with a
//! slot (whose glue is expanded next to it: its C entries, boxed and `_redArg` forms and slot) adds
//! its own to the `slean_exports` link section (Mach-O `__DATA,slean_exports`; PE/COFF pointers in
//! `.slexp$a`..`.slexp$z`, as spec 035 FR11's builtins). `lean_obj::slot` indexes both on an
//! import's first lookup. The C entries themselves need no entry to stay in a binary: rustc's
//! link refers to every `#[no_mangle]` symbol of the crates it links (spec 016 FR8). A constant's `#[lean_export]` defines its C global next to it and
//! registers it here ([`GlobalPort`], spec 002 FR5): its module's initializer stores the value
//! ([`store_module_constants`]), and a Rust reader that comes first computes it
//! ([`crate::ffi::Global::get`]).

#[cfg(windows)]
use slean_base::sync::OnceLock;

/// One port's Rust entry.
#[derive(Clone, Copy, Debug)]
pub struct ExportEntry {
    /// The full form's C symbol (empty for the section's sentinel).
    pub symbol: &'static str,
    /// The port's slot function, of its symbol's slot signature (spec 016).
    pub slot: &'static (dyn std::any::Any + Send + Sync),
    /// A constant's C global (spec 002 FR5): `None` for a function.
    pub global: Option<&'static GlobalPort>,
}

/// spec 002 FR5: a constant's C global, which its `#[lean_export]` function defines next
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
/// section (a static, kept by the linker). One definition per target (spec 016): each use expands
/// to its own target's static alone, not every target's under `cfg`s.
#[cfg(target_os = "linux")]
#[macro_export]
macro_rules! lean_export_entry {
    ($name:ident = $entry:expr) => {
        #[used]
        #[unsafe(link_section = "slean_exports")]
        static $name: $crate::lean_export::ExportEntry = $entry;
    };
}

/// `lean_export_entry!` on macOS: the `__DATA,slean_exports` section.
#[cfg(target_os = "macos")]
#[macro_export]
macro_rules! lean_export_entry {
    ($name:ident = $entry:expr) => {
        #[used]
        #[unsafe(link_section = "__DATA,slean_exports")]
        static $name: $crate::lean_export::ExportEntry = $entry;
    };
}

/// `lean_export_entry!` on Windows: a pointer to the entry in the `.slexp$m` section, between the
/// `$a` and `$z` markers.
#[cfg(target_os = "windows")]
#[macro_export]
macro_rules! lean_export_entry {
    ($name:ident = $entry:expr) => {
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

/// `lean_export_entry!` elsewhere: the static alone.
#[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
#[macro_export]
macro_rules! lean_export_entry {
    ($name:ident = $entry:expr) => {
        #[used]
        static $name: $crate::lean_export::ExportEntry = $entry;
    };
}

// The section exists even in a binary with no other entry (the linker defines its bounds only
// then).
lean_export_entry!(
    SENTINEL = ExportEntry {
        symbol: "",
        slot: &(),
        global: None,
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

/// A map hashed as the slot index hashes (FxHash: a few instructions a key, where SipHash's
/// rounds cost a startup tens of millions of instructions over the binary's constants).
type FxMap<K, V> =
    std::collections::HashMap<K, V, std::hash::BuildHasherDefault<crate::slot::FxHasher>>;

/// The binary's constants (spec 002 FR5) by Lean module, indexed once from the section.
fn constants_by_module() -> &'static FxMap<&'static str, Vec<&'static GlobalPort>> {
    static BY_MODULE: slean_base::sync::OnceLock<FxMap<&'static str, Vec<&'static GlobalPort>>> =
        slean_base::sync::OnceLock::new();
    BY_MODULE.get_or_init(|| {
        let globals: Vec<&'static GlobalPort> = entries().iter().filter_map(|e| e.global).collect();
        let mut m: FxMap<&'static str, Vec<&'static GlobalPort>> =
            FxMap::with_capacity_and_hasher(globals.len() / 4, Default::default());
        for g in globals {
            m.entry(g.module).or_default().push(g);
        }
        m
    })
}

/// spec 002 FR5: stores the value of every constant of `module` into its C global, but those of
/// `scheduled` (sorted: the module initializer's first step; its schedule stores those at their
/// place, calling their forcers, as they may read globals its init entries set).
pub fn store_module_constants(module: &str, scheduled: &[&str]) {
    for g in constants_by_module().get(module).into_iter().flatten() {
        if scheduled.binary_search(&g.symbol).is_err() {
            (g.force)();
        }
    }
}

/// The forcer of the constant whose C global is at `addr`, if a `#[lean_export]` defines it.
pub(crate) fn forcer_at(addr: usize) -> Option<fn()> {
    static BY_ADDR: slean_base::sync::OnceLock<FxMap<usize, fn()>> =
        slean_base::sync::OnceLock::new();
    BY_ADDR
        .get_or_init(|| {
            let globals = entries().iter().filter_map(|e| e.global);
            let mut m =
                FxMap::with_capacity_and_hasher(globals.clone().count(), Default::default());
            m.extend(globals.map(|g| (g.slot.0 as usize, g.force)));
            m
        })
        .get(&addr)
        .copied()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: the section holds at least its sentinel.
    #[test]
    fn the_entries_are_readable() {
        assert!(entries().iter().any(|e| e.symbol.is_empty()));
    }
}
