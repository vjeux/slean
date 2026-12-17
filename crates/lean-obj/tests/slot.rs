//! spec 016 FR26: an `import!` calls its symbol's registered Rust entry instead of the C one.

// The "compiled" C entries the imports declare.
#[unsafe(no_mangle)]
extern "C" fn slean_slot_test_registered(x: u8) -> u8 {
    x.wrapping_add(1)
}

#[unsafe(no_mangle)]
extern "C" fn slean_slot_test_other_signature(x: u8) -> u8 {
    x.wrapping_add(1)
}

#[unsafe(no_mangle)]
extern "C" fn slean_slot_test_unregistered(x: u8) -> u8 {
    x.wrapping_add(1)
}

#[unsafe(no_mangle)]
extern "C" fn slean_slot_test_linked(x: u8) -> u8 {
    x.wrapping_add(1)
}

lean_obj::import! {
    #[slot]
    pub fn registered(x: u8) -> u8 = "slean_slot_test_registered";
    #[slot]
    pub fn other_signature(x: u8) -> u8 = "slean_slot_test_other_signature";
    #[slot]
    pub fn unregistered(x: u8) -> u8 = "slean_slot_test_unregistered";
    #[slot]
    pub fn linked(x: u8) -> u8 = "slean_slot_test_linked";
}

fn rust_entry(x: u8) -> u8 {
    x.wrapping_add(2)
}

fn wide_entry(x: u16) -> u8 {
    x as u8
}

// A generated module's table, which its crate's `entry_points()` links with the crate's others.
static TABLE: [lean_obj::lean_export::ExportEntry; 1] = [lean_obj::lean_export::ExportEntry {
    symbol: "slean_slot_test_linked",
    slot: &(rust_entry as fn(u8) -> u8),
    global: None,
    keep: &[],
}];
static TABLES: [&[lean_obj::lean_export::ExportEntry]; 1] = [&TABLE];

// `#[lean_export]` functions' entries, in the link section.
lean_obj::lean_export_entry!(
    REGISTERED = lean_obj::lean_export::ExportEntry {
        symbol: "slean_slot_test_registered",
        slot: &(rust_entry as fn(u8) -> u8),
        global: None,
        keep: &[],
    }
);
lean_obj::lean_export_entry!(
    OTHER_SIGNATURE = lean_obj::lean_export::ExportEntry {
        symbol: "slean_slot_test_other_signature",
        slot: &(wide_entry as fn(u16) -> u8),
        global: None,
        keep: &[],
    }
);

/// spec 016 FR26: an import whose symbol has a Rust entry of its slot signature calls it; one
/// whose entry has another signature, or that has none, calls the C entry. The entries are static
/// link-section data, indexed on the first lookup (nothing registers at startup).
/// spec 021 FR23: through the out-of-line lookup.
#[test]
fn an_import_calls_the_registered_rust_entry() {
    assert_eq!(registered(1), 3, "the Rust entry");
    assert_eq!(registered(5), 7, "the cached Rust entry");
    assert_eq!(other_signature(1), 2, "another signature: the C entry");
    assert_eq!(unregistered(1), 2, "no registration: the C entry");
}

/// spec 016 FR26: a crate's tables, linked after the index was first made (an import of another
/// symbol already looked up), are indexed by the next lookup.
#[test]
fn a_linked_table_is_looked_up() {
    assert_eq!(unregistered(1), 2, "the C entry; the index is made");
    lean_obj::slot::link(&TABLES);
    assert_eq!(linked(1), 3, "the linked table's Rust entry");
}
