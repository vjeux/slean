//! Port of Lean v4.36.0's `src/library/print.cpp` (Copyright Microsoft Corporation, Apache
//! 2.0; author Leonardo de Moura), with the name and level printers of `src/util/name.cpp` and
//! `src/kernel/level.cpp` and `src/util/escaped.cpp`: `Expr.dbgToString`, the basic expression
//! printer behind `ToString Expr`. Like the C++, it allocates fresh free variables (and
//! renamed metavariable names) while printing binders, which Lean counts as heartbeats.

use slean_leanobj::crosscheck;
use slean_leanobj::for_each::for_each_offset;
use slean_leanobj::instantiate::instantiate;
use slean_leanobj::level::is_explicit;
use slean_leanobj::loose_bvars::{has_loose_bvar, lower_loose_bvars};
use slean_leanobj::obj::*;
use slean_rt::lean::*;
use std::sync::OnceLock;

unsafe extern "C-unwind" {
    // `src/Lean/Expr.lean`, `src/Init/Meta.lean` and `src/Lean/Data/KVMap.lean` exports;
    // arguments owned.
    fn lean_expr_mk_fvar(n: *mut lean_object) -> *mut lean_object;
    fn lean_name_append_index_after(n: *mut lean_object, i: *mut lean_object) -> *mut lean_object;
    fn lean_data_value_bool(d: *mut lean_object) -> u8;
    fn lean_name_mk_string(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
    fn lean_name_mk_numeral(p: *mut lean_object, n: *mut lean_object) -> *mut lean_object;
}

fn owned(o: *mut lean_object) -> ObjRef {
    // SAFETY: an owned object returned by Lean.
    unsafe { ObjRef::from_owned(o) }
}

/// A persistent atomic name, created on first use like the C++ creates it at initialization:
/// the heartbeats of its allocation are not charged to the caller.
fn persistent_name(cell: &OnceLock<usize>, s: &str) -> ObjRef {
    let p = *cell.get_or_init(|| {
        let h = slean_leanobj::abi::heartbeats();
        let n = unsafe {
            let str = lean_mk_string_from_bytes(s.as_ptr() as *const std::ffi::c_char, s.len());
            let n = lean_name_mk_string(lean_box(0), str);
            lean_mark_persistent(n);
            n
        };
        slean_leanobj::abi::set_heartbeats(h);
        n as usize
    });
    // SAFETY: a persistent object, never freed.
    unsafe { ObjRef::from_borrowed(p as *mut lean_object) }
}

fn name_m() -> ObjRef {
    static M: OnceLock<usize> = OnceLock::new();
    persistent_name(&M, "M")
}

fn name_x() -> ObjRef {
    static X: OnceLock<usize> = OnceLock::new();
    persistent_name(&X, "x")
}

// Names: `anonymous` is a scalar; `str p s` has tag 1 and `num p n` tag 2.

fn is_anonymous(n: &ObjRef) -> bool {
    n.is_scalar()
}

fn is_numeral(n: &ObjRef) -> bool {
    !n.is_scalar() && n.tag() == 2
}

fn name_prefix(n: &ObjRef) -> &ObjRef {
    n.field(0)
}

/// C++ `name::is_atomic`.
fn is_atomic_name(n: &ObjRef) -> bool {
    is_anonymous(n) || is_anonymous(name_prefix(n))
}

/// C++ `name::get_root`.
fn get_root(n: &ObjRef) -> ObjRef {
    let mut n = n.clone();
    while !is_anonymous(&n) && !is_anonymous(name_prefix(&n)) {
        n = name_prefix(&n).clone();
    }
    n
}

fn string_bytes(s: &ObjRef) -> &[u8] {
    // SAFETY: a Lean string.
    // `lean_string_size` counts the terminating NUL.
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s.raw()), lean_string_size(s.raw()) - 1) }
}

/// The decimal digits of a `Nat` (C++ `nat::to_std_string`, `mpz` output).
fn write_nat(out: &mut Vec<u8>, n: &ObjRef) {
    if n.is_scalar() {
        out.extend(lean_unbox(n.raw()).to_string().bytes());
    } else {
        // SAFETY: a big `Nat` (an `mpz` object, GMP's layout in both runtimes).
        let limbs = unsafe { slean_rt::nat::mpz_limbs(n.raw()) };
        out.extend(slean_rt::nat::mag_to_decimal(limbs).bytes());
    }
}

/// `Nat` + 1, in decimal (C++ `proj_idx(a).to_mpz() + 1`).
fn write_nat_succ(out: &mut Vec<u8>, n: &ObjRef) {
    if n.is_scalar() {
        out.extend((lean_unbox(n.raw()) as u128 + 1).to_string().bytes());
    } else {
        let limbs = unsafe { slean_rt::nat::mpz_limbs(n.raw()) };
        let mut v = limbs.to_vec();
        let mut carry = true;
        for l in v.iter_mut() {
            if !carry {
                break;
            }
            let (r, c) = l.overflowing_add(1);
            *l = r;
            carry = c;
        }
        if carry {
            v.push(1);
        }
        out.extend(slean_rt::nat::mag_to_decimal(&v).bytes());
    }
}

/// C++ `display_name` (`operator<<(ostream, name)`).
fn write_name(out: &mut Vec<u8>, n: &ObjRef) {
    if is_anonymous(n) {
        out.extend(b"[anonymous]");
    } else {
        write_name_core(out, n);
    }
}

fn write_name_core(out: &mut Vec<u8>, n: &ObjRef) {
    let pre = name_prefix(n);
    if !is_anonymous(pre) {
        write_name_core(out, pre);
        out.push(b'.');
    }
    if is_numeral(n) {
        write_nat(out, n.field(1));
    } else {
        let s = string_bytes(n.field(1));
        if s.is_empty() {
            out.extend("«»".as_bytes());
        } else {
            out.extend(s);
        }
    }
}

/// C++ `operator<<(ostream, escaped)` with the default flags: the C string `s` (up to its first
/// NUL), with `"` escaped.
fn write_escaped(out: &mut Vec<u8>, s: &[u8]) {
    for &c in s.iter().take_while(|&&c| c != 0) {
        if c == b'"' {
            out.push(b'\\');
        }
        out.push(c);
    }
}

/// C++ `print(ostream, level)` (`src/kernel/level.cpp`).
fn write_level(out: &mut Vec<u8>, l: &Level) {
    if is_explicit(l) {
        out.extend(l.depth().to_string().bytes());
        return;
    }
    match l.kind() {
        LevelKind::Zero => unreachable!(),
        LevelKind::Param => write_name(out, l.id()),
        LevelKind::MVar => {
            out.push(b'?');
            write_name(out, l.id());
        }
        LevelKind::Succ => {
            out.extend(b"succ ");
            write_level_child(out, l.succ_of());
        }
        LevelKind::Max | LevelKind::IMax => {
            let kind = l.kind();
            out.extend(if kind == LevelKind::Max {
                &b"max "[..]
            } else {
                &b"imax "[..]
            });
            write_level_child(out, l.lhs());
            // max and imax are right associative
            let mut l = l;
            while l.rhs().kind() == kind {
                l = l.rhs();
                out.push(b' ');
                write_level_child(out, l.lhs());
            }
            out.push(b' ');
            write_level_child(out, l.rhs());
        }
    }
}

fn write_level_child(out: &mut Vec<u8>, l: &Level) {
    if is_explicit(l) || matches!(l.kind(), LevelKind::Param | LevelKind::MVar) {
        write_level(out, l);
    } else {
        out.push(b'(');
        write_level(out, l);
        out.push(b')');
    }
}

/// C++ `is_used_name`: `t` has a constant whose root is `n`, or the free variable `n`.
fn is_used_name(t: &Expr, n: &ObjRef) -> bool {
    let mut found = false;
    for_each_offset(t, |e, _| {
        if found {
            return false;
        }
        if (e.kind() == ExprKind::Const && name_eq(&get_root(e.const_name()), n))
            || (e.kind() == ExprKind::FVar && name_eq(e.fvar_name(), n))
        {
            found = true;
            return false;
        }
        true
    });
    found
}

/// C++ `pick_unused_name`: `s`, or `s_i` for the first `i ≥ 1` not used in `t`.
fn pick_unused_name(t: &Expr, s: &ObjRef) -> ObjRef {
    let mut r = s.clone();
    let mut i: u32 = 1;
    while is_used_name(t, &r) {
        r = owned(unsafe { lean_name_append_index_after(s.to_obj_arg(), lean_unsigned_to_nat(i)) });
        i += 1;
    }
    r
}

/// C++ `is_numerical_name`: the root is a number.
fn is_numerical_name(n: &ObjRef) -> bool {
    let mut n = n.clone();
    while !is_atomic_name(&n) {
        n = name_prefix(&n).clone();
    }
    is_numeral(&n)
}

fn cleanup_name(n: &ObjRef) -> ObjRef {
    if is_numerical_name(n) {
        name_x()
    } else {
        n.clone()
    }
}

fn mk_fvar(n: &ObjRef) -> Expr {
    Expr(owned(unsafe { lean_expr_mk_fvar(n.to_obj_arg()) }))
}

/// C++ `binding_body_fresh`: the body instantiated with a fresh free variable, and the variable.
fn binding_body_fresh(b: &Expr) -> (Expr, Expr) {
    let n = cleanup_name(b.binding_name());
    let n = pick_unused_name(b.binding_body(), &n);
    let c = mk_fvar(&n);
    (instantiate(b.binding_body(), 0, &[&c]), c)
}

/// C++ `let_body_fresh`.
fn let_body_fresh(b: &Expr) -> (Expr, Expr) {
    let n = cleanup_name(b.let_name());
    let n = pick_unused_name(b.let_body(), &n);
    let c = mk_fvar(&n);
    (instantiate(b.let_body(), 0, &[&c]), c)
}

/// C++ `fix_name`: numeric components at the root become `M`.
fn fix_name(a: &ObjRef) -> ObjRef {
    if is_atomic_name(a) {
        if is_numeral(a) { name_m() } else { a.clone() }
    } else {
        let p = fix_name(name_prefix(a));
        if name_eq(&p, name_prefix(a)) {
            a.clone()
        } else if is_numeral(a) {
            owned(unsafe { lean_name_mk_numeral(p.to_obj_arg(), a.field(1).to_obj_arg()) })
        } else {
            owned(unsafe { lean_name_mk_string(p.to_obj_arg(), a.field(1).to_obj_arg()) })
        }
    }
}

/// C++ `is_arrow` (`src/kernel/expr.cpp`).
fn is_arrow(t: &Expr) -> bool {
    if t.kind() != ExprKind::Pi {
        return false;
    }
    if t.has_loose_bvars() {
        !has_loose_bvar(t.binding_body(), 0)
    } else {
        !t.binding_body().has_loose_bvars()
    }
}

/// C++ `print_expr_fn`.
struct Printer<'a> {
    out: &'a mut Vec<u8>,
}

impl Printer<'_> {
    fn is_atomic(a: &Expr) -> bool {
        match a.kind() {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => true,
            ExprKind::Proj => Self::is_atomic(a.proj_expr()),
            _ => false,
        }
    }

    fn print_child(&mut self, a: &Expr) {
        if Self::is_atomic(a) {
            self.print(a);
        } else {
            self.out.push(b'(');
            self.print(a);
            self.out.push(b')');
        }
    }

    fn print_sort(&mut self, a: &Expr) {
        let l = Level::of(a.sort_level());
        if l.kind() == LevelKind::Zero {
            self.out.extend(b"Prop");
        } else if l.kind() == LevelKind::Succ && l.succ_of().kind() == LevelKind::Zero {
            self.out.extend(b"Type");
        } else if l.kind() == LevelKind::Succ {
            self.out.extend(b"Type.{");
            write_level(self.out, l.succ_of());
            self.out.push(b'}');
        } else {
            self.out.extend(b"Sort.{");
            write_level(self.out, l);
            self.out.push(b'}');
        }
    }

    fn print_app(&mut self, e: &Expr) {
        let f = e.app_fn();
        if f.kind() == ExprKind::App {
            self.print(f);
        } else {
            self.print_child(f);
        }
        self.out.push(b' ');
        self.print_child(e.app_arg());
    }

    /// An arrow with a default binder.
    fn is_arrow(t: &Expr) -> bool {
        is_arrow(t) && t.binding_info() == 0
    }

    fn print_arrow_body(&mut self, a: &Expr) {
        if Self::is_atomic(a) || Self::is_arrow(a) {
            self.print(a)
        } else {
            self.print_child(a)
        }
    }

    fn print_binding(&mut self, bname: &str, e: &Expr, is_lambda: bool) {
        let mut e = e.clone();
        let k = e.kind();
        self.out.extend(bname.bytes());
        while e.kind() == k && !Self::is_arrow(&e) {
            self.out.push(b' ');
            let (body, n) = binding_body_fresh(&e);
            let (open, close): (&[u8], &[u8]) = match e.binding_info() {
                1 => (b"{", b"}"),
                3 => (b"[", b"]"),
                2 => (b"{{", b"}}"),
                _ => (b"(", b")"),
            };
            self.out.extend(open);
            // `out << n`: the expression printer, on the free variable.
            Printer { out: self.out }.print(&n);
            self.out.extend(b" : ");
            self.print(e.binding_domain());
            self.out.extend(close);
            e = body;
        }
        self.out
            .extend(if is_lambda { &b" => "[..] } else { &b", "[..] });
        self.print(&e);
    }

    fn print_let(&mut self, e: &Expr) {
        self.out.extend(if e.let_nondep() {
            &b"have "[..]
        } else {
            &b"let "[..]
        });
        let (body, n) = let_body_fresh(e);
        Printer { out: self.out }.print(&n);
        self.out.extend(b" : ");
        self.print(e.let_type());
        self.out.extend(b" := ");
        self.print(e.let_value());
        self.out.extend(b"; ");
        self.print(&body);
    }

    fn print_const(&mut self, a: &Expr) {
        write_name(self.out, a.const_name());
        let ls = a.const_levels();
        if !ls.is_scalar() {
            self.out.extend(b".{");
            let mut first = true;
            for l in list_iter(ls) {
                if first {
                    first = false;
                } else {
                    self.out.extend(b", ");
                }
                write_level(self.out, Level::of(l));
            }
            self.out.push(b'}');
        }
    }

    fn print_mdata(&mut self, a: &Expr) {
        self.out.extend(b"[mdata ");
        for kv in list_iter(a.mdata_data()) {
            write_name(self.out, kv.field(0));
            self.out.push(b':');
            let v = kv.field(1);
            match v.tag() {
                // `ostream << bool` without `boolalpha`.
                1 => self
                    .out
                    .push(if unsafe { lean_data_value_bool(v.to_obj_arg()) } != 0 {
                        b'1'
                    } else {
                        b'0'
                    }),
                2 => write_name(self.out, v.field(0)),
                3 => write_nat(self.out, v.field(0)),
                0 => write_escaped(self.out, string_bytes(v.field(0))),
                _ => {}
            }
            self.out.push(b' ');
        }
        self.print(a.mdata_expr());
        self.out.push(b']');
    }

    fn print(&mut self, a: &Expr) {
        match a.kind() {
            ExprKind::MVar => {
                self.out.push(b'?');
                write_name(self.out, &fix_name(a.mvar_name()));
            }
            ExprKind::FVar => write_name(self.out, a.fvar_name()),
            ExprKind::MData => self.print_mdata(a),
            ExprKind::Proj => {
                self.print_child(a.proj_expr());
                self.out.push(b'.');
                write_nat_succ(self.out, a.proj_idx());
            }
            ExprKind::BVar => {
                self.out.push(b'#');
                write_nat(self.out, a.bvar_idx());
            }
            ExprKind::Const => self.print_const(a),
            ExprKind::App => self.print_app(a),
            ExprKind::Let => self.print_let(a),
            ExprKind::Lambda => self.print_binding("fun", a, true),
            ExprKind::Pi => {
                if !Self::is_arrow(a) {
                    self.print_binding("forall", a, false);
                } else {
                    self.print_child(a.binding_domain());
                    self.out.extend(b" -> ");
                    self.print_arrow_body(&lower_loose_bvars(a.binding_body(), 1, 1));
                }
            }
            ExprKind::Sort => self.print_sort(a),
            ExprKind::Lit => {
                let v = a.lit_value();
                if v.tag() == 0 {
                    write_nat(self.out, v.field(0));
                } else {
                    self.out.push(b'"');
                    write_escaped(self.out, string_bytes(v.field(0)));
                    self.out.push(b'"');
                }
            }
        }
    }
}

/// `Expr.dbgToString` (`lean_expr_dbg_to_string`): `e` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_dbg_to_string(e: *mut lean_object) -> *mut lean_object {
    type F = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
    crosscheck::object_call(
        "lean_expr_dbg_to_string",
        || {
            let mut out = Vec::new();
            {
                // The C++ prints `expr(e, true)`: a new reference for the duration.
                let e = Expr(unsafe { ObjRef::from_borrowed(e) });
                Printer { out: &mut out }.print(&e);
            }
            unsafe { lean_mk_string_from_bytes(out.as_ptr() as *const std::ffi::c_char, out.len()) }
        },
        // SAFETY: `F` is the C++ signature; `e` borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_dbg_to_string").map(|f| f(e)) },
    )
}
