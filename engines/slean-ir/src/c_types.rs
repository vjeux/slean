//! spec 003 FR26: `lean.h`'s functions, their C types and which of them it defines.
//!
//! In stock Lean a package's `@[extern "f"]` and `@[export f]` are C code: the C of a module that calls the
//! one declares `f` with the types of the Lean declaration, that of the module with the other defines it, and
//! the C compiler refuses the module where `lean.h` says otherwise. slean runs a precompiled library
//! that has no C of its own without a C compiler, so it compares them itself. `cargo xtask c-functions`
//! writes data/c_functions.txt from stock Lean's `lean.h`.

use crate::types::{Callable, ExternEntry, IrType};
use std::collections::BTreeMap;

/// A function of `lean.h`.
#[derive(Clone, Copy)]
pub struct CFunction {
    /// `uint8_t(lean_object*, lean_object*)`: `()` for one defined without a prototype, `(void)` for
    /// any other that takes nothing.
    pub ty: &'static str,
    /// Whether the header defines it (`static inline`), not only declares it.
    pub inline: bool,
}

/// `lean.h`'s function `sym`, if it has it.
pub fn in_header(sym: &str) -> Option<CFunction> {
    static FUNCTIONS: slean_base::sync::OnceLock<Vec<(&str, CFunction)>> =
        slean_base::sync::OnceLock::new();
    let functions = FUNCTIONS.get_or_init(|| {
        let line = |l: &'static str| {
            let (name, rest) = l.split_once(' ')?;
            let (how, ty) = rest.split_once(' ')?;
            let inline = how == "inline";
            Some((name, CFunction { ty, inline }))
        };
        let lines = include_str!("../data/c_functions.txt").lines();
        lines.filter_map(line).collect()
    });
    let at = functions.binary_search_by_key(&sym, |f| f.0).ok()?;
    Some(functions[at].1)
}

/// Whether slean runs the C function `sym` of a package's extern without the package's C: stock Lean's
/// process has the function, from `lean.h` or a library, and so has slean's.
pub fn runs(sym: &str) -> bool {
    let stock = in_header(sym).is_some()
        || crate::abi::stock_defines(sym)
        || crate::abi::LIBM_NATIVES.contains(&sym);
    stock && crate::jit::has_c_function(sym)
}

/// Whether a package's extern `d` is its C function though the package's C is not here: slean runs the
/// function ([`runs`]), and a C compiler takes `d`'s types for its.
pub fn links(d: &impl Callable) -> bool {
    let sym = d.names_in_c();
    sym.is_some_and(|sym| runs(sym) && refused(sym, d).is_none())
}

/// What a C compiler says of the C of the declaration `d` under the name `sym` (an extern's C function, a
/// definition's `@[export]` name) where it refuses it: `lean.h` gives the function `sym` another type, or
/// defines it already. A function that is not in `lean.h` is whatever it is declared.
pub fn refused(sym: &str, d: &impl Callable) -> Option<String> {
    let has = in_header(sym)?;
    let given = declared(d);
    if d.ext().is_none() && has.inline {
        return Some(format!(
            "redefinition of '{sym}': `lean.h` defines it, and so does {}",
            d.name()
        ));
    }
    (!one_type(&given, has.ty)).then(|| {
        format!(
            "conflicting types for '{sym}': it is '{}', and '{given}' where {} is declared",
            has.ty,
            d.name()
        )
    })
}

/// Whether `given`, as [`declared`] writes it, and `has`, `lean.h`'s, are one type of C's.
fn one_type(given: &str, has: &str) -> bool {
    // (`size_t` and `uint64_t` are but on macOS)
    let macos = match crate::jit::objects_for() {
        Some(target) => target.contains("apple"),
        None => cfg!(target_vendor = "apple"),
    };
    let c = |ty: &str| match macos {
        true => ty.to_string(),
        false => ty.replace("size_t", "uint64_t"),
    };
    let (given, has) = (c(given), c(has));
    match (has.strip_suffix("()"), given.split_once('(')) {
        // without a prototype it takes anything that an argument without one is passed as
        (Some(result), Some((r, params))) => {
            let promoted = ["uint8_t", "uint16_t", "float"];
            r == result && !promoted.iter().any(|t| params.contains(t))
        }
        _ => given == has.replace("(void)", "()"),
    }
}

/// The type of the C of the declaration `d`, as Lean's C backend writes it (`emitFnDeclAux`): a
/// variable's when `d` has no parameters, and without the `void` ones, and an extern's erased ones, when
/// it has.
pub fn declared(d: &impl Callable) -> String {
    let c = |t: &IrType| match t {
        IrType::Float => "double",
        IrType::Float32 => "float",
        IrType::UInt8 => "uint8_t",
        IrType::UInt16 => "uint16_t",
        IrType::UInt32 => "uint32_t",
        IrType::UInt64 => "uint64_t",
        IrType::USize => "size_t",
        IrType::Object | IrType::TObject | IrType::Tagged => "lean_object*",
        IrType::Erased | IrType::Void => "lean_object*",
        // (which the backend has no C for)
        IrType::Struct(..) | IrType::Union(..) => "struct",
    };
    let result = c(d.result_type());
    if d.params().is_empty() {
        return result.into();
    }
    let passes = |t: &IrType| match t {
        IrType::Void => false,
        IrType::Erased => d.ext().is_none(),
        _ => true,
    };
    let passed = d.params().iter().filter(|p| passes(&p.ty));
    let params: Vec<&str> = passed.map(|p| c(&p.ty)).collect();
    format!("{result}({})", params.join(", "))
}

/// spec 003 FR26: the C functions of packages that a module's C declares, by their names, each with its type there. A call of one is a call
/// of whatever the linker finds under the name, where the name means nothing else to that C.
#[derive(Default)]
pub struct OfPackages(BTreeMap<String, String>);

impl OfPackages {
    /// Adds the C function that the package's extern `d` names. An error where the module's C does more than to declare a function of
    /// `d`'s types and to call it: what comes of that, only a C compiler can say.
    pub fn add(&mut self, d: &impl Callable) -> Result<(), String> {
        let is_c = || Err(format!("the extern {} is C code", d.name()));
        let Some(sym) = d.names_in_c() else {
            return is_c();
        };
        // (of an extern with other entries than one for all backends, the function is declared with its erased parameters and called
        // without; and one that takes nothing is declared as a variable and called)
        let for_all =
            |e: &ExternEntry| matches!(e, ExternEntry::Standard(of, _) if of.to_string() == "all");
        let for_all = matches!(d.ext(), Some([e]) if for_all(e));
        let of = |is: fn(&IrType) -> bool| {
            let mut types = d.params().iter().map(|p| &p.ty).chain([d.result_type()]);
            types.any(is)
        };
        let is_called_as_declared = for_all || !of(|t| *t == IrType::Erased);
        let has_struct = of(|t| matches!(t, IrType::Struct(..) | IrType::Union(..)));
        if !is_called_as_declared || d.params().is_empty() || has_struct || !is_free(sym) {
            return is_c();
        }
        let ty = declared(d);
        match self.0.get(sym) {
            Some(other) if *other != ty => Err(format!(
                "`{sym}` is '{other}' here, and '{ty}' where {} is declared",
                d.name()
            )),
            Some(_) => Ok(()),
            None => {
                self.0.insert(sym.to_string(), ty);
                Ok(())
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn has(&self, sym: &str) -> bool {
        self.0.contains_key(sym)
    }

    /// C that a compiler refuses where one of the names means something in `lean.h` or in a header behind it, whatever that is: each is
    /// asked for as a macro, and declared with types that no header has.
    pub fn question(&self) -> String {
        let mut c = String::from("#include <lean/lean.h>\nstruct slean_no_type;\n");
        for f in self.0.keys() {
            c += &format!(
                "#ifdef {f}\n#error \"{f} is a macro\"\n#endif\nstruct slean_no_type *{f}(struct slean_no_type *);\n"
            );
        }
        c
    }
}

/// Whether Lean's C has no use of its own for the name `sym`: no variable of a function's is called so (`v_x_1_`), no function that
/// Lean's compiler names, and none that a compiler calls by itself or knows. clang works out some of the C library's functions where they're
/// called, by the name and the type, and says nothing of it: `isdigit` gives 1 for a digit there, and 2048 in the C library itself.
fn is_free(sym: &str) -> bool {
    use slean_base::symbol::{OF_A_PACKAGE, Phases, initializer_prefix, package_prefix};
    let letter = |c: char| c == '_' || c.is_ascii_alphabetic();
    let is_c_name = sym.starts_with(letter) && sym.chars().all(|c| letter(c) || c.is_ascii_digit());
    let is_variable = sym.starts_with('_') || sym.starts_with("v_");
    let is_leans = sym.starts_with(&package_prefix(None))
        || sym.starts_with(OF_A_PACKAGE)
        || sym.contains(&initializer_prefix(None, Phases::All));
    let is_known = crate::abi::is_called_anywhere(sym) || crate::abi::is_called_by_any(sym);
    is_c_name && !(is_variable || is_leans || is_known || sym == "main")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;
    use crate::types::{Decl, DeclInfo, ExternEntry, FnBody, Param, Terminal};

    fn params(types: &[IrType]) -> Vec<Param> {
        let param = |(x, ty): (u32, &IrType)| Param {
            x,
            borrow: false,
            ty: ty.clone(),
        };
        (1..).zip(types).map(param).collect()
    }

    /// spec 003 FR26: an extern has the type of `lean.h`'s function it names, or a C compiler refuses it: an
    /// object is an object whatever is known of it, a parameter that is not passed is none, and `size_t`
    /// is `uint64_t` but on macOS. (xtask asks stock Lean's C compiler the same of every type.)
    #[test]
    fn an_extern_has_the_type_of_leans_c_function_or_not() {
        use IrType::*;
        let refused = |sym: &str, types: &[IrType], ty| {
            let d = Decl::Extern {
                name: Name::from_dotted("f"),
                params: params(types),
                ty,
                ext: vec![ExternEntry::Standard(Name::from_dotted("all"), sym.into())],
            };
            refused(sym, &d)
        };
        let fits = |sym: &str, types: &[IrType], ty| refused(sym, types, ty).is_none();
        assert!(fits("lean_uint16_to_nat", &[UInt16], TObject));
        assert!(fits("lean_uint16_to_nat", &[Erased, UInt16, Void], Tagged));
        assert!(fits("lean_nat_dec_le", &[TObject, Object], UInt8));
        assert!(!fits("lean_uint16_to_nat", &[UInt32], TObject));
        assert!(!fits("lean_uint16_to_nat", &[UInt16, UInt16], TObject));
        assert!(!fits("lean_uint16_to_nat", &[], TObject));
        assert!(!fits("lean_nat_dec_le", &[TObject, TObject], UInt32));
        assert!(!fits("lean_uint64_to_float", &[UInt32], Float));
        assert!(!fits("lean_float32_add", &[Float, Float], Float));
        assert_eq!(
            fits("lean_usize_to_nat", &[UInt64], TObject),
            !cfg!(target_vendor = "apple")
        );
        // a result that no Lean type is, a function without a prototype, and two that `lean.h` lacks
        assert!(!fits("lean_mark_persistent", &[TObject], TObject));
        assert!(fits("lean_mk_empty_array", &[TObject], TObject));
        assert!(!fits("lean_mk_empty_array", &[UInt8], TObject));
        assert!(fits("lean_io_get_tid", &[UInt8], Float));
        assert!(fits("sin", &[Float32], Float32));
        assert_eq!(
            refused("lean_uint16_to_nat", &[UInt32], TObject).unwrap(),
            "conflicting types for 'lean_uint16_to_nat': it is 'lean_object*(uint16_t)', and \
             'lean_object*(uint32_t)' where f is declared"
        );
    }

    /// spec 003 FR26: which externs of packages a module's code calls by their C function's name: those that Lean's C declares as the
    /// function that it calls, under a name that it has no use for itself, each name with one type.
    #[test]
    fn a_packages_c_function_is_called_where_leans_c_only_declares_it() {
        use IrType::*;
        let entry = |of: &str, sym: &str| ExternEntry::Standard(Name::from_dotted(of), sym.into());
        let of = |ext: Vec<ExternEntry>, types: &[IrType], ty| Decl::Extern {
            name: Name::from_dotted("f"),
            params: params(types),
            ty,
            ext,
        };
        let all = |sym: &str, types: &[IrType], ty| of(vec![entry("all", sym)], types, ty);
        let takes = |d: &Decl| OfPackages::default().add(d).is_ok();
        assert!(takes(&all("own_add", &[UInt32, UInt8], UInt32)));
        // (Lean's C has neither parameter)
        assert!(takes(&all("own_add", &[Erased, UInt32, Void], TObject)));
        // one that's declared with other parameters than it's called with, or as a variable
        assert!(takes(&of(vec![entry("c", "own_add")], &[UInt32], UInt32)));
        assert!(!takes(&of(
            vec![entry("c", "own_add")],
            &[Erased, UInt32],
            UInt32
        )));
        let two = vec![entry("cpp", "other"), entry("all", "own_add")];
        assert!(!takes(&of(two, &[Erased, UInt32], UInt32)));
        assert!(!takes(&all("own_add", &[], UInt32)));
        // C that's no call of a function
        let inline = ExternEntry::Inline(Name::from_dotted("c"), "#1 + 1".into());
        assert!(!takes(&of(vec![inline], &[UInt32], UInt32)));
        assert!(!takes(&of(vec![ExternEntry::Opaque], &[UInt32], UInt32)));
        // names of `lean.h`, of mathematical functions, of Lean's compiler's own functions and variables, and what is no name in C
        for sym in [
            "lean_nat_add",
            "sin",
            "memcpy",
            "isdigit",
            // (Windows' C library has none)
            #[cfg(unix)]
            "ffs",
            "abs",
            "l_f",
            "lp_p_f",
            "initialize_p_M",
            "_init_l_f",
            "v_x_1_",
            "main",
            "",
            "7up",
            "own.add",
            "größe",
            "own add(void), own_add",
        ] {
            assert!(!takes(&all(sym, &[UInt32], UInt32)), "{sym}");
        }
        // two declarations of one function
        let mut some = OfPackages::default();
        assert_eq!(some.add(&all("own_add", &[UInt32], UInt32)), Ok(()));
        assert_eq!(some.add(&all("own_add", &[Erased, UInt32], UInt32)), Ok(()));
        assert_eq!(
            some.add(&all("own_add", &[UInt64], UInt32)),
            Err(
                "`own_add` is 'uint32_t(uint32_t)' here, and 'uint32_t(uint64_t)' where f is declared"
                    .to_string()
            )
        );
        assert!(some.has("own_add") && !some.has("own") && !some.is_empty());
    }

    /// spec 003 FR26: a definition exported as one of `lean.h`'s functions is refused where the header defines
    /// that one, and where it only declares it when the types are others. An erased parameter is one of
    /// the definition's, and none of an extern's.
    #[test]
    fn a_function_exported_as_one_of_leans_header_is_refused_or_has_its_types() {
        use IrType::*;
        let refused = |sym: &str, types: &[IrType], ty| {
            let d = Decl::Fdecl {
                name: Name::from_dotted("f"),
                params: params(types),
                ty,
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Unreachable,
                },
                info: DeclInfo::default(),
            };
            refused(sym, &d)
        };
        assert_eq!(
            refused("lean_nat_lxor", &[TObject, TObject], TObject).unwrap(),
            "redefinition of 'lean_nat_lxor': `lean.h` defines it, and so does f"
        );
        assert_eq!(refused("lean_nat_gcd", &[TObject, TObject], TObject), None);
        assert!(refused("lean_nat_gcd", &[TObject, TObject, Erased], TObject).is_some());
        assert!(refused("lean_nat_gcd", &[TObject, TObject], UInt32).is_some());
        assert_eq!(refused("my_own_name", &[TObject], UInt32), None);
    }

    /// spec 003 FR26: a package's extern runs without the package's C when stock Lean's process has the C
    /// function too: `lean.h`'s, inline or not, a library's, or the C library's mathematics; never one that
    /// slean's program alone has, nor another of the C library's.
    #[test]
    fn a_c_function_of_stock_leans_process_runs_without_the_packages_c() {
        for sym in ["lean_expr_instantiate1", "slean_fr26_own"] {
            crate::abi::register_symbol(sym, 0x1000);
        }
        for (sym, answer) in [
            ("lean_nat_add", true),
            ("lean_expr_instantiate1", true),
            ("slean_fr26_own", false),
            ("lean_usize_to_usize", false),
            ("getpid", false),
            ("lean_no_such_function", false),
        ] {
            assert_eq!(runs(sym), answer, "{sym}");
        }
    }
}
