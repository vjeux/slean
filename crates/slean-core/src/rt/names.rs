//! Constant names the runtime and its ports use (trace classes, options, tags), each built once
//! on first use outside the heartbeat budget (`lean_obj::LeanLazy`), as Lean's closed terms are.

use super::views::*;

/// The name with these string components (`a.b.c` is `&["a", "b", "c"]`), built once per thread.
/// Ports use it for Lean's closed terms (syntax kinds, trace classes, options, declarations),
/// which compiled Lean allocates once at start-up: building one at every call cost its
/// allocations, and the heartbeats Lean does not spend.
///
/// A call site's literal `&["a", "b"]` is a constant with a fixed address, so the first lookup
/// is by the slice's address and length, confirmed by comparing the components (a slice built
/// at run time may reuse an address with other strings); only a miss hashes the components.
pub fn name(parts: &[&str]) -> Name {
    use std::cell::RefCell;
    use std::collections::HashMap;
    type ByAddr = HashMap<(usize, usize), (Box<[Box<str>]>, Name), AddrHash>;
    thread_local! {
        static BY_ADDR: RefCell<std::mem::ManuallyDrop<ByAddr>> =
            RefCell::new(std::mem::ManuallyDrop::new(HashMap::with_hasher(AddrHash)));
    }
    let addr = (parts.as_ptr() as usize, parts.len());
    let same =
        |k: &[Box<str>]| k.len() == parts.len() && k.iter().zip(parts).all(|(a, b)| &**a == *b);
    let hit = BY_ADDR.with(|c| {
        c.borrow()
            .get(&addr)
            .and_then(|(k, n)| same(k).then(|| n.clone()))
    });
    if let Some(n) = hit {
        return n;
    }
    let n = name_by_content(parts);
    BY_ADDR.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() < MAX_CACHED {
            let key: Box<[Box<str>]> = parts.iter().map(|s| Box::<str>::from(*s)).collect();
            c.insert(addr, (key, n.clone()));
        }
    });
    n
}

/// A bound on the names a thread keeps in each cache (a caller passing names it reads at run
/// time would otherwise grow them without end); past it, names are built at every call.
const MAX_CACHED: usize = 1 << 16;

/// The address-keyed cache's hasher: the slice's address and length, mixed.
#[derive(Clone, Copy, Default)]
struct AddrHash;

impl std::hash::BuildHasher for AddrHash {
    type Hasher = AddrHasher;
    fn build_hasher(&self) -> AddrHasher {
        AddrHasher(0)
    }
}

struct AddrHasher(u64);

impl std::hash::Hasher for AddrHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7cc1_b727_220a_95);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

/// [`name`]'s second level: by the components' FNV-1a hash.
fn name_by_content(parts: &[&str]) -> Name {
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
    let (hit, full) = CACHE.with(|c| {
        let c = c.borrow();
        let hit = c
            .get(&h)
            .and_then(|v| v.iter().find(|(k, _)| same(k)).map(|(_, n)| n.clone()));
        (hit, c.len() >= MAX_CACHED)
    });
    if let Some(n) = hit {
        return n;
    }
    let build = || {
        let mut n = Name::anonymous();
        for p in parts {
            n = Name::str(n, LString::new(p));
        }
        n
    };
    if full {
        return build();
    }
    // built off the heartbeat count, as a closed term is (`LeanLazy` too); never dropped (a
    // thread-exit destructor could run after the runtime is gone)
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let n = build();
    io_set_heartbeats(hb);
    let key: Box<[Box<str>]> = parts.iter().map(|s| Box::<str>::from(*s)).collect();
    CACHE.with(|c| c.borrow_mut().entry(h).or_default().push((key, n.clone())));
    n
}

lean_obj::import! {
    /// `IO.setHeartbeats n` (no world argument), as `LeanLazy` restores the count.
    fn io_set_heartbeats(n: lean_obj::Nat) -> lean_obj::Obj = "lean_io_set_heartbeats";
}

/// `static_name!(NAME = "a.b.c")`: a [`lean_obj::LeanLazy`] name (components split at dots).
#[macro_export]
macro_rules! static_name {
    ($($id:ident = $s:literal;)*) => {$(
        pub static $id: lean_obj::LeanLazy<$crate::rt::views::Name> = lean_obj::LeanLazy::new(|| {
            let parts: Vec<&str> = $s.split('.').collect();
            $crate::rt::names::name(&parts)
        });
    )*};
}

/// The name of a hygienic `initFn` (a `builtin_initialize` block's, or an option's):
/// `_private.<module>.0.<name>._@.<module>.<ctx>._hygCtx._hyg.<hyg>`, multi-threaded, as the
/// `decl_name%` a registration keeps in a global table every thread reads. `ctx` and `hyg` come
/// from the compiled declaration's name (`cargo xtask abi-gen --ir <module> ''`).
pub fn hygienic_private_name(module: &[&str], name: &[&str], ctx: u64, hyg: u64) -> Name {
    use lean_obj::Nat;
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(0));
    for p in name {
        n = Name::str(n, LString::new(p));
    }
    n = Name::str(n, LString::new("_@"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(ctx));
    n = Name::str(n, LString::new("_hygCtx"));
    n = Name::str(n, LString::new("_hyg"));
    lean_obj::Shared::new(Name::num(n, Nat::from_u64(hyg))).into_inner()
}

/// `by exact decl_name%`, the tactic block of a `(ref : Name := by exact decl_name%)`
/// auto-parameter, as the compiled `_auto_N` constants hold it (`SourceInfo.none` throughout).
pub fn decl_name_auto_param() -> lean_types::init::prelude::Syntax {
    use lean_obj::{LArray, LString};
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    static SYNTAX: lean_obj::LeanLazy<Syntax> = lean_obj::LeanLazy::new(|| {
        let node = |kind: Name, args: Vec<Syntax>| {
            Syntax::node(SourceInfo::none(), kind, LArray::from_vec(args))
        };
        let atom = |s: &str| Syntax::atom(SourceInfo::none(), LString::new(s));
        let decl_name = node(
            name(&["Lean", "Parser", "Term", "declName"]),
            vec![atom("decl_name%")],
        );
        let exact = node(
            name(&["Lean", "Parser", "Tactic", "exact"]),
            vec![atom("exact"), decl_name],
        );
        let null = node(name(&["null"]), vec![exact]);
        let seq1 = node(
            name(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]),
            vec![null],
        );
        node(name(&["Lean", "Parser", "Tactic", "tacticSeq"]), vec![seq1])
    });
    SYNTAX.get().clone()
}
