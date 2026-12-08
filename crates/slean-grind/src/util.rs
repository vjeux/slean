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
pub unsafe fn persistent_name(parts: &[&'static str]) -> *mut lean_object {
    unsafe { Names::new().name(parts) }
}

/// Persistent names built the way a compiled module's closed names are: each component string
/// is one object shared by every name of the module that uses it, while each name has its own
/// `Name.str` cells. (Results that contain these names then have the sharing of the compiled
/// module's results.)
#[derive(Default)]
pub struct Names {
    strings: Vec<(&'static str, *mut lean_object)>,
}

impl Names {
    pub fn new() -> Names {
        Names::default()
    }

    unsafe fn string(&mut self, s: &'static str) -> *mut lean_object {
        if let Some(&(_, o)) = self.strings.iter().find(|(t, _)| *t == s) {
            return o;
        }
        unsafe {
            let o = lean_mk_string_from_bytes(s.as_ptr().cast(), s.len());
            lean_mark_persistent(o);
            self.strings.push((s, o));
            o
        }
    }

    /// The name with these components (persistent).
    pub unsafe fn name(&mut self, parts: &[&'static str]) -> *mut lean_object {
        unsafe {
            let mut n = lean_box(0);
            for p in parts {
                n = l_Lean_Name_str___override(n, self.string(p));
            }
            lean_mark_persistent(n);
            n
        }
    }
}
