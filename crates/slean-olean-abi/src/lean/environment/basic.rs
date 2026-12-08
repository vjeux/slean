//! Small definitions of `Lean.Environment`: module indices, constant kinds, OLean levels,
//! visibilities, asynchronous constant infos and the declaration change log.

use super::MODULE;
use slean_rt::lean::*;

type Obj = *mut lean_object;

unsafe extern "C" {
    // `Lean.Declaration` (stays Lean for now).
    fn l_Lean_ConstantInfo_name(c: Obj) -> Obj;
    fn l_Lean_ConstantInfo_toConstantVal(c: Obj) -> Obj;
    fn l_Lean_ConstantInfo_isUnsafe(c: Obj) -> u8;
}

// `ModuleIdx := Nat`.

entry!(obj "Lean.ModuleIdx.toNat"; fn l_Lean_ModuleIdx_toNat(midx: Obj) owned [] {
    lean_inc(midx);
    midx
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ModuleIdx_toNat___boxed(midx: Obj) -> Obj {
    unsafe {
        let r = l_Lean_ModuleIdx_toNat(midx);
        lean_dec(midx);
        r
    }
}

/// `BEq` of an enumeration derived by `deriving BEq`: equal constructor indices.
macro_rules! enum_beq {
    ($decl:literal, $name:ident, $boxed:ident) => {
        entry!(scalar $decl; fn $name(x: u8, y: u8) -> u8; owned [] {
            u8::from(x == y)
        });

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(x: Obj, y: Obj) -> Obj {
            unsafe { lean_box($name(lean_unbox(x) as u8, lean_unbox(y) as u8) as usize) }
        }
    };
}

enum_beq!(
    "Lean.instBEqConstantKind.beq",
    l_Lean_instBEqConstantKind_beq,
    l_Lean_instBEqConstantKind_beq___boxed
);
enum_beq!(
    "Lean.instBEqAsyncBranch.beq",
    l_Lean_instBEqAsyncBranch_beq,
    l_Lean_instBEqAsyncBranch_beq___boxed
);
enum_beq!(
    "Lean.instDecidableEqOLeanLevel",
    l_Lean_instDecidableEqOLeanLevel,
    l_Lean_instDecidableEqOLeanLevel___boxed
);
enum_beq!(
    "Lean.Environment.instBEqVisibility.beq",
    l_Lean_Environment_instBEqVisibility_beq,
    l_Lean_Environment_instBEqVisibility_beq___boxed
);

// `OLeanLevel`: exported (0), server (1), private (2).

entry!(scalar "Lean.instOrdOLeanLevel.ord"; fn l_Lean_instOrdOLeanLevel_ord(x: u8, y: u8) -> u8; owned [] {
    // `Ordering`: lt (0), eq (1), gt (2).
    match x.cmp(&y) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instOrdOLeanLevel_ord___boxed(x: Obj, y: Obj) -> Obj {
    unsafe {
        lean_box(l_Lean_instOrdOLeanLevel_ord(lean_unbox(x) as u8, lean_unbox(y) as u8) as usize)
    }
}

entry!(scalar "Lean.OLeanLevel.ofNat"; fn l_Lean_OLeanLevel_ofNat(n: Obj) -> u8; owned [] {
    if lean_nat_dec_le(n, lean_unsigned_to_nat(0)) != 0 {
        0
    } else if lean_nat_dec_le(n, lean_unsigned_to_nat(1)) != 0 {
        1
    } else {
        2
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_OLeanLevel_ofNat___boxed(n: Obj) -> Obj {
    unsafe {
        let r = l_Lean_OLeanLevel_ofNat(n);
        lean_dec(n);
        lean_box(r as usize)
    }
}

// `ConstantKind`: defn (0), thm (1), axiom (2), opaque (3), quot (4), induct (5), ctor (6),
// recursor (7); `ConstantInfo`'s constructors are axiomInfo, defnInfo, thmInfo, opaqueInfo,
// quotInfo, inductInfo, ctorInfo, recInfo.

entry!(scalar "Lean.ConstantKind.ofConstantInfo"; fn l_Lean_ConstantKind_ofConstantInfo(x: Obj) -> u8; owned [] {
    match lean_obj_tag(x) {
        0 => 2,
        1 => 0,
        2 => 1,
        t @ 3..=6 => t as u8,
        _ => 7,
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ConstantKind_ofConstantInfo___boxed(x: Obj) -> Obj {
    unsafe {
        let r = l_Lean_ConstantKind_ofConstantInfo(x);
        lean_dec_ref(x);
        lean_box(r as usize)
    }
}

// `AsyncConstantInfo`: name, sig (`Task ConstantVal`), constInfo (`Task ConstantInfo`); kind
// (`ConstantKind`, scalar).

entry!(addr "Lean.AsyncConstantInfo.toConstantVal"; fn l_Lean_AsyncConstantInfo_toConstantVal(c: Obj) owned [c] {
    let sig = lean_ctor_get(c, 1);
    lean_inc_ref(sig);
    lean_dec_ref(c);
    lean_task_get_own(sig)
});

entry!(addr "Lean.AsyncConstantInfo.toConstantInfo"; fn l_Lean_AsyncConstantInfo_toConstantInfo(c: Obj) owned [c] {
    let info = lean_ctor_get(c, 2);
    lean_inc_ref(info);
    lean_dec_ref(c);
    lean_task_get_own(info)
});

entry!(obj "Lean.AsyncConstantInfo.ofConstantInfo"; fn l_Lean_AsyncConstantInfo_ofConstantInfo(c: Obj) owned [c] {
    let name = l_Lean_ConstantInfo_name(c);
    let kind = l_Lean_ConstantKind_ofConstantInfo(c);
    let val = l_Lean_ConstantInfo_toConstantVal(c);
    let sig = lean_task_pure(val);
    let info = lean_task_pure(c);
    let r = lean_alloc_ctor(0, 3, 1);
    lean_ctor_set(r, 0, name);
    lean_ctor_set(r, 1, sig);
    lean_ctor_set(r, 2, info);
    *lean_ctor_scalar_cptr(r) = kind;
    r
});

entry!(scalar "Lean.AsyncConstantInfo.isUnsafe"; fn l_Lean_AsyncConstantInfo_isUnsafe(c: Obj) -> u8; owned [c] {
    let kind = *lean_ctor_scalar_cptr(c);
    if kind == 1 {
        // A theorem is never unsafe.
        lean_dec_ref(c);
        0
    } else {
        let info = l_Lean_AsyncConstantInfo_toConstantInfo(c);
        let r = l_Lean_ConstantInfo_isUnsafe(info);
        lean_dec_ref(info);
        r
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_AsyncConstantInfo_isUnsafe___boxed(c: Obj) -> Obj {
    unsafe { lean_box(l_Lean_AsyncConstantInfo_isUnsafe(c) as usize) }
}

// `DeclChangeLog`: size (`Nat`), entries (`List Name`, newest first).

entry!(obj "Lean.DeclChangeLog.push"; fn l_Lean_DeclChangeLog_push(log: Obj, decl_name: Obj) owned [log, decl_name] {
    let size = lean_ctor_get(log, 0);
    let entries = lean_ctor_get(log, 1);
    // Reuse the log's cell when it is not shared, as the compiled code does.
    let reuse = lean_is_exclusive(log);
    if !reuse {
        lean_inc(entries);
        lean_inc(size);
        lean_dec(log);
    }
    let size1 = lean_nat_add(size, lean_unsigned_to_nat(1));
    lean_dec(size);
    let cons = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cons, 0, decl_name);
    lean_ctor_set(cons, 1, entries);
    if reuse {
        lean_ctor_set(log, 1, cons);
        lean_ctor_set(log, 0, size1);
        log
    } else {
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, size1);
        lean_ctor_set(r, 1, cons);
        r
    }
});

/// `DeclChangeLog.allSince.go (p : Name → Bool) : Nat → List Name → Bool`: all owned.
unsafe fn all_since_go(p: Obj, mut n: Obj, mut l: Obj) -> u8 {
    unsafe {
        loop {
            if lean_nat_dec_eq(n, lean_unsigned_to_nat(0)) != 0 {
                lean_dec(l);
                lean_dec(n);
                lean_dec_ref(p);
                return 1;
            }
            if lean_is_scalar(l) {
                lean_dec(n);
                lean_dec_ref(p);
                return 1;
            }
            let head = lean_ctor_get(l, 0);
            lean_inc(head);
            let tail = lean_ctor_get(l, 1);
            lean_inc(tail);
            lean_dec_ref(l);
            lean_inc_ref(p);
            let b = lean_unbox(lean_apply_1(p, head)) as u8;
            if b == 0 {
                lean_dec(tail);
                lean_dec(n);
                lean_dec_ref(p);
                return 0;
            }
            let n1 = lean_nat_sub(n, lean_unsigned_to_nat(1));
            lean_dec(n);
            n = n1;
            l = tail;
        }
    }
}

entry!(scalar "Lean.DeclChangeLog.allSince"; fn l_Lean_DeclChangeLog_allSince(log: Obj, from_pos: Obj, p: Obj) -> u8; owned [log, p] {
    let size = lean_ctor_get(log, 0);
    lean_inc(size);
    let entries = lean_ctor_get(log, 1);
    lean_inc(entries);
    lean_dec_ref(log);
    let n = lean_nat_sub(size, from_pos);
    lean_dec(size);
    all_since_go(p, n, entries)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_DeclChangeLog_allSince___boxed(
    log: Obj,
    from_pos: Obj,
    p: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_DeclChangeLog_allSince(log, from_pos, p);
        lean_dec(from_pos);
        lean_box(r as usize)
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_ModuleIdx_toNat as *const (),
        l_Lean_ConstantKind_ofConstantInfo as *const (),
        l_Lean_AsyncConstantInfo_ofConstantInfo as *const (),
        l_Lean_DeclChangeLog_push as *const (),
        l_Lean_DeclChangeLog_allSince as *const (),
    ]
}
