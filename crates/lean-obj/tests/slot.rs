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

lean_obj::import! {
    #[slot]
    pub fn registered(x: u8) -> u8 = "slean_slot_test_registered";
    #[slot]
    pub fn other_signature(x: u8) -> u8 = "slean_slot_test_other_signature";
    #[slot]
    pub fn unregistered(x: u8) -> u8 = "slean_slot_test_unregistered";
}

fn rust_entry(x: u8) -> u8 {
    x.wrapping_add(2)
}

fn wide_entry(x: u16) -> u8 {
    x as u8
}

/// spec 016 FR26: an import whose symbol has a Rust entry of its slot signature calls it; one
/// registered with another signature, or not at all, calls the C entry.
/// spec 021 FR23: through the out-of-line registration and lookup.
#[test]
fn an_import_calls_the_registered_rust_entry() {
    lean_obj::slot::register::<fn(u8) -> u8>("slean_slot_test_registered", rust_entry);
    lean_obj::slot::register::<fn(u16) -> u8>("slean_slot_test_other_signature", wide_entry);
    assert_eq!(registered(1), 3, "the Rust entry");
    assert_eq!(registered(5), 7, "the cached Rust entry");
    assert_eq!(other_signature(1), 2, "another signature: the C entry");
    assert_eq!(unregistered(1), 2, "no registration: the C entry");
}
