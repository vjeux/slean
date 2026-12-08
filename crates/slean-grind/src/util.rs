//! Helpers shared by the ports: Lean names and the calling conventions of compiled code.

use slean_rt::lean::*;

unsafe extern "C" {
    // `Init` (stays Lean): `Name.str` with its cached hash; both arguments owned.
    fn l_Lean_Name_str___override(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
}

/// The hierarchical name with the given components (`Lean.Grind.Ring` is
/// `["Lean", "Grind", "Ring"]`), built with Lean's own `Name.str`, so it hashes and compares like
/// the compiled modules' closed names. Persistent: built once by a module initializer, where the
/// compiled module has a static object.
pub unsafe fn persistent_name(parts: &[&str]) -> *mut lean_object {
    unsafe {
        let mut n = lean_box(0);
        for p in parts {
            let s = lean_mk_string_from_bytes(p.as_ptr().cast(), p.len());
            n = l_Lean_Name_str___override(n, s);
        }
        lean_mark_persistent(n);
        n
    }
}
