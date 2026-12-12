//! Reading `Lean.Options` (`map : NameMap DataValue`) the way `Lean.Option.get` does: the value
//! stored under the option's name when it has the option's type, else the default.

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};
use lean_types::prelude::*;

/// The value stored under `name` (a `Std.TreeMap` lookup in `Name.quickCmp` order).
pub(crate) fn option_value(opts: &Options, name: &Name) -> Option<DataValue> {
    let mut t: &Obj = opts.map();
    loop {
        let c = t.ctor().filter(|c| c.tag() == 0)?;
        match lean_containers::name::quick_cmp(name, Name::cast_ref(c.field(1))) {
            std::cmp::Ordering::Less => t = c.field(3),
            std::cmp::Ordering::Greater => t = c.field(4),
            std::cmp::Ordering::Equal => return Some(DataValue::cast_ref(c.field(2)).clone()),
        }
    }
}

/// `opt.get opts` for a natural number option.
pub(crate) fn get_nat_option(opts: &Options, name: &Name, default: u64) -> Nat {
    match option_value(opts, name).as_ref().map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => Nat::from_u64(default),
    }
}

/// `opt.get opts` for a Boolean option.
pub(crate) fn get_bool_option(opts: &Options, name: &Name, default: bool) -> bool {
    match option_value(opts, name).as_ref().map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => default,
    }
}

/// A name from its components, built once per thread: the elaborator's constant names (syntax
/// kinds, trace classes, declarations) are Lean's closed terms, allocated at start-up, so building
/// one at every call cost its allocations and the heartbeats Lean does not spend.
pub(crate) fn name_of(parts: &[&str]) -> Name {
    use std::cell::RefCell;
    use std::collections::HashMap;
    thread_local! {
        /// By the components' FNV-1a hash: each built name with its components.
        static CACHE: RefCell<std::mem::ManuallyDrop<HashMap<u64, Vec<(Box<[Box<str>]>, Name)>>>> =
            RefCell::new(std::mem::ManuallyDrop::new(HashMap::new()));
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for p in parts {
        for b in p.bytes().chain(std::iter::once(0xff)) {
            h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }
    let same =
        |k: &[Box<str>]| k.len() == parts.len() && k.iter().zip(parts).all(|(a, b)| &**a == *b);
    if let Some(n) = CACHE.with(|c| {
        c.borrow()
            .get(&h)
            .and_then(|v| v.iter().find(|(k, _)| same(k)).map(|(_, n)| n.clone()))
    }) {
        return n;
    }
    // built off the heartbeat count, as a closed term is (`LeanLazy` too); never dropped (a
    // thread-exit destructor could run after the runtime is gone)
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let n = parts.iter().fold(Name::anonymous(), |n, s| {
        Name::str(n, lean_obj::LString::new(s))
    });
    io_set_heartbeats(hb);
    let key: Box<[Box<str>]> = parts.iter().map(|s| Box::<str>::from(*s)).collect();
    CACHE.with(|c| c.borrow_mut().entry(h).or_default().push((key, n.clone())));
    n
}

lean_obj::import! {
    /// `IO.setHeartbeats n` (no world argument), as `LeanLazy` restores the count.
    fn io_set_heartbeats(n: Nat) -> Obj = "lean_io_set_heartbeats";
}
