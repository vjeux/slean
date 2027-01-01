//! `export!`: the C entries Rust defines (spec 016). A module block is one entry of a
//! crate's module-initializer table (`lean_module_init!`, spec 016): its globals, its
//! initializers and its `@[extern]` declarations' boxed forms. A `native` block defines
//! C entries with no Lean declaration behind them (runtime functions, self-tests); `entry_points`
//! lists a crate's modules for the linker.

use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Ident, LitInt, LitStr, Path, Token, Type, braced, bracketed, parenthesized};

/// A C type of the ABI: `O` (an object pointer) or a scalar.
#[derive(Clone, Copy, PartialEq)]
pub enum CTy {
    O,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
}

impl CTy {
    fn from_ident(i: &Ident) -> Option<CTy> {
        Some(match i.to_string().as_str() {
            "O" => CTy::O,
            "u8" => CTy::U8,
            "u16" => CTy::U16,
            "u32" => CTy::U32,
            "u64" => CTy::U64,
            "usize" => CTy::Usize,
            "f32" => CTy::F32,
            "f64" => CTy::F64,
            _ => return None,
        })
    }
    fn tokens(self) -> Tokens {
        match self {
            CTy::O => quote!(::lean_obj::ffi::O),
            CTy::U8 => quote!(u8),
            CTy::U16 => quote!(u16),
            CTy::U32 => quote!(u32),
            CTy::U64 => quote!(u64),
            CTy::Usize => quote!(usize),
            CTy::F32 => quote!(f32),
            CTy::F64 => quote!(f64),
        }
    }
    /// The placeholder of a dropped (`_redArg`) argument of this type.
    fn poison(self) -> Tokens {
        match self {
            CTy::O => quote!(::lean_obj::ffi::erased()),
            CTy::F32 | CTy::F64 => {
                let t = self.tokens();
                quote!(0.0 as #t)
            }
            _ => {
                let t = self.tokens();
                quote!(0 as #t)
            }
        }
    }
    /// The C value of type `self` from a `___boxed` argument `x` (an owned object), within the call's `unsafe`.
    fn unboxed(self, x: &Ident) -> Tokens {
        if self == CTy::O {
            return quote!(#x);
        }
        let t = self.tokens();
        quote! {
            <#t as ::lean_obj::ffi::FromBoxed>::from_boxed(::lean_obj::ffi::from_raw::<::lean_obj::Obj>(#x))
        }
    }
}

fn parse_cty(input: ParseStream) -> syn::Result<CTy> {
    let i: Ident = input.parse()?;
    CTy::from_ident(&i).ok_or_else(|| {
        syn::Error::new(
            i.span(),
            "a C type: O, u8, u16, u32, u64, usize, f32 or f64",
        )
    })
}

/// What the check does with a handle slot.
#[derive(Clone, Copy, PartialEq)]
enum Cell {
    /// A context: nothing.
    None,
    /// A state cell whose changes the two runs must agree on.
    Compared,
    /// A state cell put back between the runs and not compared.
    Restored,
}

/// Who has the reference of an object that's an argument.
#[derive(Clone, Copy, PartialEq)]
enum Held {
    /// `&T`: C's caller. The Rust function borrows it, too.
    Borrowed,
    /// `T`: the Rust function, to which C hands it over.
    Owned,
    /// `lent T`: the entry, to which C hands it over. The Rust function borrows it, and the entry frees it after the call.
    Lent,
}

/// How one argument of the full form crosses into the Rust function.
#[derive(Clone)]
enum Kind {
    /// The world: absent from direct calls, `box(0)` in the boxed form.
    Void,
    /// An erased argument of C type `CTy`, not passed on.
    Erased(CTy),
    /// The next trailing argument of the monad handle; `owned` when the callee consumes it. A
    /// state cell is compared by the check, or only restored between its two runs (grind's goal,
    /// grind and sym states, spec 023 FR57).
    Slot {
        owned: bool,
        cell: Cell,
    },
    /// The next trailing argument of the monad handle when it is a scalar reader's value, passed
    /// unboxed (`slot scalar u8`: `SearchM`'s `ReaderT Search.Kind`, `ScalarReaderLayer`).
    ScalarSlot(CTy),
    /// A scalar passed as itself.
    Scalar(CTy),
    Bool,
    Char,
    /// An enumeration passed as its representation.
    Enum {
        repr: CTy,
        ty: Type,
    },
    /// An object of the declaration's own; `cell` for an `ST.Ref` whose changes the check compares.
    Object {
        ty: Type,
        held: Held,
        cell: bool,
    },
}

impl Kind {
    fn cty(&self) -> CTy {
        match self {
            Kind::Void | Kind::Slot { .. } | Kind::Object { .. } => CTy::O,
            Kind::Erased(c) | Kind::Scalar(c) | Kind::ScalarSlot(c) => *c,
            Kind::Bool => CTy::U8,
            Kind::Char => CTy::U32,
            Kind::Enum { repr, .. } => *repr,
        }
    }

    /// Whether C only borrows the object: its caller frees it.
    fn borrowed_in_c(&self) -> bool {
        match self {
            Kind::Slot { owned, .. } => !owned,
            Kind::Object { held, .. } => *held == Held::Borrowed,
            _ => false,
        }
    }

    /// Whether it's an object that C hands over.
    fn owned_in_c(&self) -> bool {
        matches!(self, Kind::Slot { .. } | Kind::Object { .. }) && !self.borrowed_in_c()
    }
}

fn scalar_type(ty: &Type) -> Option<Kind> {
    let Type::Path(p) = ty else { return None };
    let i = p.path.get_ident()?;
    match i.to_string().as_str() {
        "bool" => Some(Kind::Bool),
        "char" => Some(Kind::Char),
        _ => CTy::from_ident(i)
            .filter(|c| *c != CTy::O)
            .map(Kind::Scalar),
    }
}

struct Param {
    name: Ident,
    kind: Kind,
}

impl Parse for Param {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        input.parse::<Token![:]>()?;
        let kind = if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            Kind::Erased(parse_cty(input)?)
        } else if input.peek(Ident) && input.fork().parse::<Ident>()? == "void" {
            input.parse::<Ident>()?;
            Kind::Void
        } else if input.peek(Ident) && input.fork().parse::<Ident>()? == "slot" {
            input.parse::<Ident>()?;
            if peek_kw(input, "scalar") {
                input.parse::<Ident>()?;
                return Ok(Param {
                    name,
                    kind: Kind::ScalarSlot(parse_cty(input)?),
                });
            }
            let owned = peek_kw(input, "owned");
            if owned {
                input.parse::<Ident>()?;
            }
            let cell = if peek_kw(input, "cell") {
                input.parse::<Ident>()?;
                Cell::Compared
            } else if peek_kw(input, "restored") {
                input.parse::<Ident>()?;
                Cell::Restored
            } else {
                Cell::None
            };
            Kind::Slot { owned, cell }
        } else {
            let word = |w: &str| -> syn::Result<bool> {
                let is = peek_kw(input, w) && !input.peek2(Token![,]) && !input.peek2(Token![::]);
                is.then(|| input.parse::<Ident>()).transpose()?;
                Ok(is)
            };
            let (cell, lent) = (word("cell")?, word("lent")?);
            let ty: Type = input.parse()?;
            if input.peek(Token![as]) {
                input.parse::<Token![as]>()?;
                let path: Type = input.parse()?;
                let Some(Kind::Scalar(repr)) = scalar_type(&ty) else {
                    return Err(syn::Error::new_spanned(
                        ty,
                        "an enumeration's representation is an unsigned scalar",
                    ));
                };
                Kind::Enum { repr, ty: path }
            } else if let Some(k) = scalar_type(&ty) {
                k
            } else if let Type::Reference(r) = &ty {
                Kind::Object {
                    ty: (*r.elem).clone(),
                    held: Held::Borrowed,
                    cell,
                }
            } else {
                let held = if lent { Held::Lent } else { Held::Owned };
                Kind::Object { ty, held, cell }
            }
        };
        Ok(Param { name, kind })
    }
}

/// The value inside an `EIO` result.
enum EioValue {
    Unit,
    Bool,
    /// A scalar other than `Bool` and `Char`, boxed as lean.h boxes it (`IntoBoxed`).
    Scalar,
    /// An enumeration (`eio u8 as Enum`): its representation, boxed.
    Enum(CTy),
    Object,
}

/// What the Rust function returns, and how it is encoded for C.
enum RetKind {
    Unit,
    Scalar(CTy),
    Bool,
    Char,
    Enum(CTy),
    Object,
    /// `maybe T`: an object, or a null pointer for `None`, no answer: whoever called runs Lean's own code then.
    Maybe,
    Eio(EioValue),
}

impl RetKind {
    fn cty(&self) -> CTy {
        match self {
            RetKind::Unit | RetKind::Object | RetKind::Maybe | RetKind::Eio(_) => CTy::O,
            RetKind::Scalar(c) | RetKind::Enum(c) => *c,
            RetKind::Bool => CTy::U8,
            RetKind::Char => CTy::U32,
        }
    }
    /// The encoding of the Rust result `r` for C.
    fn encode(&self) -> Tokens {
        match self {
            RetKind::Unit => quote!({
                let _ = r;
                ::lean_obj::ffi::erased()
            }),
            RetKind::Scalar(_) => quote!(r),
            RetKind::Bool => quote!(r as u8),
            RetKind::Char => quote!(r as u32),
            RetKind::Enum(c) => {
                let t = c.tokens();
                quote!(r as #t)
            }
            RetKind::Object => quote!(::lean_obj::ffi::into_raw(::lean_obj::states::result(r))),
            RetKind::Maybe => quote!(r.map_or(::core::ptr::null_mut(), |r| {
                ::lean_obj::ffi::into_raw(::lean_obj::states::result(r))
            })),
            RetKind::Eio(v) => {
                let map = match v {
                    EioValue::Unit => quote!(|_| ::lean_obj::Obj::boxed(0)),
                    EioValue::Bool => quote!(|b: bool| ::lean_obj::Obj::boxed(b as usize)),
                    EioValue::Scalar => quote!(::lean_obj::ffi::IntoBoxed::into_boxed),
                    EioValue::Enum(c) => {
                        let t = c.tokens();
                        quote!(|e| <#t as ::lean_obj::ffi::IntoBoxed>::into_boxed(e as #t))
                    }
                    EioValue::Object => quote!(::lean_obj::states::result),
                };
                quote!(::lean_obj::ffi::into_raw(::lean_obj::closure::est_out(
                    r.map(#map).map_err(::lean_obj::Value::into_obj)
                )))
            }
        }
    }
}

/// The result: how it is encoded (the `T` of `eio T`, a plain type, or an enumeration's
/// representation).
fn parse_ret(input: ParseStream) -> syn::Result<RetKind> {
    let word = |w: &str| -> syn::Result<bool> {
        let is = input.peek(Ident) && input.fork().parse::<Ident>()? == w;
        if is {
            input.parse::<Ident>()?;
        }
        Ok(is)
    };
    if word("maybe")? {
        input.parse::<Type>()?;
        return Ok(RetKind::Maybe);
    }
    let eio = word("eio")?;
    let ty: Type = input.parse()?;
    let unit = matches!(&ty, Type::Tuple(t) if t.elems.is_empty());
    if eio {
        let v = if unit {
            EioValue::Unit
        } else {
            match scalar_type(&ty) {
                // `eio u8 as Enum`: an enumeration, its representation boxed.
                Some(Kind::Scalar(c)) if input.peek(Token![as]) => {
                    input.parse::<Token![as]>()?;
                    let _path: Type = input.parse()?;
                    EioValue::Enum(c)
                }
                Some(Kind::Bool) => EioValue::Bool,
                Some(Kind::Scalar(_)) => EioValue::Scalar,
                Some(_) => {
                    return Err(syn::Error::new_spanned(ty, "an EIO Char result"));
                }
                None => EioValue::Object,
            }
        };
        return Ok(RetKind::Eio(v));
    }
    if unit {
        return Ok(RetKind::Unit);
    }
    if input.peek(Token![as]) {
        input.parse::<Token![as]>()?;
        let _path: Type = input.parse()?;
        let Some(Kind::Scalar(repr)) = scalar_type(&ty) else {
            return Err(syn::Error::new_spanned(
                ty,
                "an enumeration's representation is an unsigned scalar",
            ));
        };
        return Ok(RetKind::Enum(repr));
    }
    let kind = match scalar_type(&ty) {
        Some(Kind::Bool) => RetKind::Bool,
        Some(Kind::Char) => RetKind::Char,
        Some(Kind::Scalar(c)) => RetKind::Scalar(c),
        _ => RetKind::Object,
    };
    Ok(kind)
}

/// A kept argument of the `_redArg` form: the full form's argument it is, and whether the reduced
/// form borrows it; or the world.
enum RedParam {
    Kept { name: Ident, borrowed: bool },
    Void,
}

impl Parse for RedParam {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        if name == "void" {
            return Ok(RedParam::Void);
        }
        let borrowed = input.peek(Ident) && input.fork().parse::<Ident>()? == "borrowed";
        if borrowed {
            input.parse::<Ident>()?;
        }
        Ok(RedParam::Kept { name, borrowed })
    }
}

struct RedArg {
    symbol: Ident,
    params: Vec<RedParam>,
    boxed: Option<Ident>,
}

/// `port "Lean.Name" = crate::path { fn …; boxed …; red_arg …; }`
pub struct Port {
    lean: LitStr,
    rust: Path,
    symbol: Ident,
    params: Vec<Param>,
    ret: RetKind,
    handle: Option<Type>,
    boxed: Option<Ident>,
    red_arg: Option<RedArg>,
    /// Whether the port has a slot entry (spec 016 FR8): every `export!` block's port; a
    /// `#[lean_export]` one only with `slot`, which a `#[slot]` import of its symbol needs.
    pub has_slot: bool,
    /// What the function reads for the Lean code that calls it (`reads = place`, `crate::ExportArgs`), as the variant of
    /// `slean_rt_core::observe::Reads`.
    pub reads: Option<Ident>,
    /// Whether what it says is for its caller to ask about (`answers`, `crate::ExportArgs`).
    pub answers: bool,
    /// The function's last arguments, which the declaration doesn't have (`given(..)`).
    pub given: Vec<syn::Expr>,
}

impl Port {
    /// The type of each argument that isn't an object of any type left to the compiler, which sees it in the function's signature: an
    /// entry in a crate of its own can't name a type that a module keeps to itself. The arguments in `said` keep the one they have.
    pub fn leave_types(&mut self, said: &[usize]) {
        for (i, p) in self.params.iter_mut().enumerate() {
            let (Kind::Object { ty, .. } | Kind::Enum { ty, .. }) = &mut p.kind else {
                continue;
            };
            if !said.contains(&i) && quote!(#ty).to_string() != quote!(::lean_obj::Obj).to_string()
            {
                *ty = syn::parse_quote!(_);
            }
        }
    }
}

fn kw(input: ParseStream, word: &str) -> syn::Result<()> {
    let i: Ident = input.parse()?;
    if i != word {
        return Err(syn::Error::new(i.span(), format!("expected `{word}`")));
    }
    Ok(())
}

fn peek_kw(input: ParseStream, word: &str) -> bool {
    input.peek(Ident) && input.fork().parse::<Ident>().is_ok_and(|i| i == word)
}

impl Parse for Port {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        kw(input, "port")?;
        let lean: LitStr = input.parse()?;
        input.parse::<Token![=]>()?;
        let rust: Path = input.parse()?;
        // `unchecked` and `value_only` chose how check mode compared the entry; with check mode
        // gone (PLAN Phase 1 #4) they are read and ignored, until abi-gen stops writing them.
        for flag in ["unchecked", "value_only"] {
            if peek_kw(input, flag) {
                input.parse::<Ident>()?;
            }
        }
        let body;
        braced!(body in input);
        body.parse::<Token![fn]>()?;
        let symbol: Ident = body.parse()?;
        let ps;
        parenthesized!(ps in body);
        let params: Vec<Param> = Punctuated::<Param, Token![,]>::parse_terminated(&ps)?
            .into_iter()
            .collect();
        body.parse::<Token![->]>()?;
        let ret = parse_ret(&body)?;
        let handle = if peek_kw(&body, "via") {
            body.parse::<Ident>()?;
            Some(body.parse::<Type>()?)
        } else {
            None
        };
        body.parse::<Token![;]>()?;
        let mut boxed = None;
        let mut red_arg = None;
        while !body.is_empty() {
            if peek_kw(&body, "boxed") {
                body.parse::<Ident>()?;
                boxed = Some(body.parse()?);
                body.parse::<Token![;]>()?;
            } else {
                kw(&body, "red_arg")?;
                let symbol: Ident = body.parse()?;
                let rs;
                parenthesized!(rs in body);
                let params = Punctuated::<RedParam, Token![,]>::parse_terminated(&rs)?
                    .into_iter()
                    .collect();
                let rboxed = if peek_kw(&body, "boxed") {
                    body.parse::<Ident>()?;
                    Some(body.parse()?)
                } else {
                    None
                };
                body.parse::<Token![;]>()?;
                red_arg = Some(RedArg {
                    symbol,
                    params,
                    boxed: rboxed,
                });
            }
        }
        Ok(Port {
            lean,
            rust,
            symbol,
            params,
            ret,
            handle,
            boxed,
            red_arg,
            has_slot: true,
            reads: None,
            answers: false,
            given: Vec::new(),
        })
    }
}

/// spec 016: the boxed form `bsym` of an `@[extern]` declaration, over its C symbol `csym`:
/// each parameter's C type, whether it is the world (`void`), and whether `csym` borrows it.
struct ExternBoxed {
    bsym: Ident,
    csym: Ident,
    params: Vec<(CTy, bool, bool)>,
    ret: CTy,
}

struct Import {
    module: Ident,
    runtime: Ident,
    legacy: Ident,
}

/// A module-initializer table entry's module (spec 016, `lean_module_init!`): its
/// initializers, the statics its init steps store into, and its `@[extern]` declarations' boxed
/// forms. No build links a compiled original (spec 002 FR30), so nothing is forwarded, aliased or
/// copied from one.
pub struct Module {
    ident: Ident,
    name: LitStr,
    initializers: (Ident, Ident, Ident),
    imports: Vec<Import>,
    phase_runtime: Vec<Ident>,
    phase_meta: Vec<Ident>,
    /// The boxed forms of `@[extern]` declarations, built over their C symbols (spec 016).
    extern_boxed: Vec<ExternBoxed>,
    /// Zero-initialized object globals, which the init steps set.
    globals: Vec<Ident>,
    scalar_globals: Vec<(Ident, CTy)>,
    /// `init!`: the runtime and meta initializers' steps (spec 002 FR5).
    init_steps: (Vec<InitStep>, Vec<InitStep>),
}

fn idents(input: ParseStream) -> syn::Result<Vec<Ident>> {
    let inner;
    bracketed!(inner in input);
    Ok(Punctuated::<Ident, Token![,]>::parse_terminated(&inner)?
        .into_iter()
        .collect())
}

impl Parse for Module {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        kw(input, "module")?;
        let ident: Ident = input.parse()?;
        input.parse::<Token![=]>()?;
        let name: LitStr = input.parse()?;
        input.parse::<Token![;]>()?;
        kw(input, "initializers")?;
        let a: Ident = input.parse()?;
        input.parse::<Token![,]>()?;
        let b: Ident = input.parse()?;
        input.parse::<Token![,]>()?;
        let c: Ident = input.parse()?;
        input.parse::<Token![;]>()?;
        kw(input, "imports")?;
        let inner;
        bracketed!(inner in input);
        let mut imports = Vec::new();
        while !inner.is_empty() {
            let module: Ident = inner.parse()?;
            inner.parse::<Token![:]>()?;
            let runtime: Ident = inner.parse()?;
            inner.parse::<Token![,]>()?;
            let legacy: Ident = inner.parse()?;
            imports.push(Import {
                module,
                runtime,
                legacy,
            });
            if inner.peek(Token![;]) {
                inner.parse::<Token![;]>()?;
            }
        }
        input.parse::<Token![;]>()?;
        kw(input, "phases")?;
        kw(input, "runtime")?;
        let phase_runtime = idents(input)?;
        kw(input, "meta")?;
        let phase_meta = idents(input)?;
        input.parse::<Token![;]>()?;
        // spec 016: `extern_boxed [l_X___boxed = lean_x(u8, O borrowed, void) -> O; ...];`, the
        // boxed forms of `@[extern]` declarations over their C symbols.
        let mut extern_boxed = Vec::new();
        if peek_kw(input, "extern_boxed") {
            input.parse::<Ident>()?;
            let inner;
            bracketed!(inner in input);
            while !inner.is_empty() {
                let bsym: Ident = inner.parse()?;
                inner.parse::<Token![=]>()?;
                let csym: Ident = inner.parse()?;
                let ps;
                parenthesized!(ps in inner);
                let mut params = Vec::new();
                while !ps.is_empty() {
                    if peek_kw(&ps, "void") {
                        ps.parse::<Ident>()?;
                        params.push((CTy::O, true, false));
                    } else {
                        let c = parse_cty(&ps)?;
                        let borrowed = peek_kw(&ps, "borrowed");
                        if borrowed {
                            ps.parse::<Ident>()?;
                        }
                        params.push((c, false, borrowed));
                    }
                    if ps.peek(Token![,]) {
                        ps.parse::<Token![,]>()?;
                    }
                }
                inner.parse::<Token![->]>()?;
                let ret = parse_cty(&inner)?;
                extern_boxed.push(ExternBoxed {
                    bsym,
                    csym,
                    params,
                    ret,
                });
                if inner.peek(Token![;]) {
                    inner.parse::<Token![;]>()?;
                }
            }
            input.parse::<Token![;]>()?;
        }
        kw(input, "globals")?;
        let globals = idents(input)?;
        input.parse::<Token![;]>()?;
        kw(input, "scalar_globals")?;
        let inner;
        bracketed!(inner in input);
        let mut scalar_globals = Vec::new();
        while !inner.is_empty() {
            let g: Ident = inner.parse()?;
            inner.parse::<Token![:]>()?;
            scalar_globals.push((g, parse_cty(&inner)?));
            if inner.peek(Token![,]) {
                inner.parse::<Token![,]>()?;
            }
        }
        input.parse::<Token![;]>()?;
        // `init_steps runtime [..] meta [..];`: the module's initializers' `init!` steps (spec 016
        // FR22).
        kw(input, "init_steps")?;
        kw(input, "runtime")?;
        let rt = init_step_list(input)?;
        kw(input, "meta")?;
        let meta = init_step_list(input)?;
        input.parse::<Token![;]>()?;
        if !input.is_empty() {
            return Err(input.error("expected the end of the module after `init_steps`"));
        }
        Ok(Module {
            ident,
            name,
            initializers: (a, b, c),
            imports,
            phase_runtime,
            phase_meta,
            extern_boxed,
            globals,
            scalar_globals,
            init_steps: (rt, meta),
        })
    }
}

/// A step of a module's initializer run by `init!` (spec 002 FR5), in the compiled
/// initializer's order (`init_schedule`; Lean's own modules are compiled as builtin, so every
/// init entry runs).
pub enum InitStep {
    /// An init entry: `sym` (the init function, without arguments) called, its result stored
    /// into `global` if any (unboxed as `scalar` for a scalar global).
    Init {
        sym: Ident,
        global: Option<Ident>,
        scalar: Option<CTy>,
    },
    /// spec 002 FR19: a builtin attribute's registration (`_regBuiltin…`, an `IO Unit` init entry): what the port's attribute defines
    /// for the declaration and kind (lean-obj's `builtin`).
    Builtin { decl: LitStr, kind: Ident },
    /// An eager constant: its Rust value if it is a `global` port, else computed by the
    /// interpreter from the declaration's IR (`scalar`: its C type, for a scalar constant), or
    /// boxed natively from the integer literal its body boxes (`boxed`).
    Constant {
        sym: Ident,
        decl: LitStr,
        scalar: Option<CTy>,
        boxed: Option<(CTy, LitInt)>,
    },
    /// spec 002 FR5: a constant whose `#[lean_export]` defines its global, stored at its place
    /// in the schedule (it may read a global an init entry before it set).
    Exported { sym: Ident },
}

fn init_step_list(input: ParseStream) -> syn::Result<Vec<InitStep>> {
    let inner;
    bracketed!(inner in input);
    let mut out = Vec::new();
    while !inner.is_empty() {
        if peek_kw(&inner, "init") {
            inner.parse::<Ident>()?;
            let sym: Ident = inner.parse()?;
            let global = if inner.peek(Token![->]) {
                inner.parse::<Token![->]>()?;
                Some(inner.parse()?)
            } else {
                None
            };
            let scalar = if global.is_some() && inner.peek(Ident) {
                Some(parse_cty(&inner)?)
            } else {
                None
            };
            out.push(InitStep::Init {
                sym,
                global,
                scalar,
            });
        } else if peek_kw(&inner, "builtin") {
            inner.parse::<Ident>()?;
            // (the init entry's name, for who reads the table)
            inner.parse::<Ident>()?;
            let decl: LitStr = inner.parse()?;
            let kind: Ident = inner.parse()?;
            out.push(InitStep::Builtin { decl, kind });
        } else if peek_kw(&inner, "exported") {
            inner.parse::<Ident>()?;
            out.push(InitStep::Exported {
                sym: inner.parse()?,
            });
        } else {
            kw(&inner, "constant")?;
            let sym: Ident = inner.parse()?;
            let decl: LitStr = inner.parse()?;
            let mut boxed = None;
            let mut scalar = None;
            // `box` is a reserved word: not an identifier.
            if inner.peek(Token![box]) {
                inner.parse::<Token![box]>()?;
                let t = parse_cty(&inner)?;
                boxed = Some((t, inner.parse::<LitInt>()?));
            } else if inner.peek(Ident) {
                scalar = Some(parse_cty(&inner)?);
            }
            out.push(InitStep::Constant {
                sym,
                decl,
                scalar,
                boxed,
            });
        }
        if inner.peek(Token![,]) {
            inner.parse::<Token![,]>()?;
        }
    }
    Ok(out)
}

/// `native fn sym(params) -> T = path [boxed sym___boxed];`: a C entry with no original (a runtime
/// function lean.h or an `@[extern]` declaration names), converting its arguments and result only;
/// `boxed` adds the boxed calling convention's entry (every argument an owned object), which the
/// interpreter calls for an `@[extern]` declaration with scalar or borrowed arguments. `via H`
/// with `slot` parameters gives the Rust function a monad handle over the trailing arguments (an
/// `@[extern]` declaration's are borrowed); there is no check, so no state cells.
pub struct Native {
    symbol: Ident,
    params: Vec<Param>,
    ret: RetKind,
    handle: Option<Type>,
    rust: Path,
    boxed: Option<Ident>,
}

impl Parse for Native {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        kw(input, "native")?;
        input.parse::<Token![fn]>()?;
        let symbol: Ident = input.parse()?;
        let ps;
        parenthesized!(ps in input);
        let params: Vec<Param> = Punctuated::<Param, Token![,]>::parse_terminated(&ps)?
            .into_iter()
            .collect();
        for p in &params {
            if cell_of(&p.kind) != Cell::None {
                return Err(syn::Error::new(
                    p.name.span(),
                    "a native entry has no check, so no state cells",
                ));
            }
        }
        input.parse::<Token![->]>()?;
        let ret = parse_ret(input)?;
        let handle = if peek_kw(input, "via") {
            input.parse::<Ident>()?;
            Some(input.parse::<Type>()?)
        } else {
            None
        };
        input.parse::<Token![=]>()?;
        let rust: Path = input.parse()?;
        let boxed = if peek_kw(input, "boxed") {
            input.parse::<Ident>()?;
            Some(input.parse()?)
        } else {
            None
        };
        input.parse::<Token![;]>()?;
        Ok(Native {
            symbol,
            params,
            ret,
            handle,
            rust,
            boxed,
        })
    }
}

/// `export!`'s input: a module, the crate's `entry_points [m, ..];`, or native entries
/// (optionally named, `natives m;`, for `entry_points` to list).
pub enum Export {
    Module(Box<Module>),
    EntryPoints(Vec<Ident>),
    Natives(Option<Ident>, Vec<Native>),
}

impl Parse for Export {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        if peek_kw(input, "entry_points") {
            input.parse::<Ident>()?;
            let ms = idents(input)?;
            input.parse::<Token![;]>()?;
            return Ok(Export::EntryPoints(ms));
        }
        let name = if peek_kw(input, "natives") {
            input.parse::<Ident>()?;
            let n: Ident = input.parse()?;
            input.parse::<Token![;]>()?;
            Some(n)
        } else {
            None
        };
        if name.is_some() || peek_kw(input, "native") {
            let mut natives = Vec::new();
            while !input.is_empty() {
                natives.push(input.parse()?);
            }
            return Ok(Export::Natives(name, natives));
        }
        Ok(Export::Module(Box::new(input.parse()?)))
    }
}

/// The enumeration of type `ty` that `a` is the index of. (`_` is the type that the function takes.)
fn enumeration(ty: &Type, a: &Tokens) -> Tokens {
    match ty {
        Type::Infer(_) => quote!(::lean_types::BoxedScalar::from_bits(#a as u64)),
        _ => quote!(<#ty>::from_repr(#a)),
    }
}

/// The body of one entry: binds each argument the Rust function `rust` receives, calls it, encodes
/// the result. `args[i]` is parameter `i` as a C expression (`None` for the world), and
/// `entry_borrows[i]` whether the entry borrows it (the full form's flag, or the `_redArg` form's).
/// `given`: the function's last arguments, which the declaration doesn't have.
fn call_body(
    params: &[Param],
    rust: &Path,
    given: &[syn::Expr],
    handle: Option<&Type>,
    ret: &RetKind,
    args: &[Option<Tokens>],
    entry_borrows: &[bool],
) -> syn::Result<Tokens> {
    let mut binds = Vec::new();
    let mut rust_args = Vec::new();
    let mut slots = Vec::new();
    let mut release = Vec::new();
    for (i, (p, a)) in params.iter().zip(args).enumerate() {
        let Some(a) = a else { continue };
        let v = format_ident!("v{}", i);
        let cty = p.kind.cty().tokens();
        match &p.kind {
            Kind::Void | Kind::Erased(_) => {}
            Kind::Slot { .. } => {
                binds.push(quote!(let #v: #cty = #a;));
                slots.push(quote!(#v));
                if !entry_borrows[i] {
                    // An owned slot: the handle borrows it; released after the call.
                    release.push(
                        quote!(drop(unsafe { ::lean_obj::ffi::from_raw::<::lean_obj::Obj>(#v) });),
                    );
                }
            }
            // A scalar reader's value: the handle takes it as a word.
            Kind::ScalarSlot(_) => {
                binds.push(quote!(let #v: #cty = #a;));
                slots.push(quote!(#v as usize as *mut ::lean_obj::ffi::lean_object));
            }
            Kind::Scalar(_) => rust_args.push(quote!(#a)),
            Kind::Bool => rust_args.push(quote!((#a) != 0)),
            Kind::Char => rust_args.push(quote!(char::from_u32(#a).unwrap_or('\0'))),
            Kind::Enum { ty, .. } => rust_args.push(enumeration(ty, a)),
            Kind::Object { ty, held, .. } => {
                binds.push(quote!(let #v: #cty = #a;));
                match (*held != Held::Owned, entry_borrows[i]) {
                    // The Rust function borrows what the entry borrows.
                    (true, true) => {
                        rust_args.push(quote!(unsafe { ::lean_obj::ffi::borrow::<#ty>(&#v) }))
                    }
                    // The Rust function consumes what the entry owns.
                    (false, false) => {
                        rust_args.push(quote!(unsafe { ::lean_obj::ffi::from_raw::<#ty>(#v) }))
                    }
                    // It consumes what the entry borrows: a new reference.
                    (false, true) => {
                        rust_args.push(quote!(unsafe { ::lean_obj::ffi::kept::<#ty>(&#v) }))
                    }
                    // It borrows what the entry owns: released after the call.
                    (true, false) => {
                        let g = format_ident!("g{}", i);
                        binds.push(
                            quote!(let #g = unsafe { ::lean_obj::ffi::from_raw::<#ty>(#v) };),
                        );
                        rust_args.push(quote!(&#g));
                    }
                }
            }
        }
    }
    let call = if let Some(h) = handle {
        binds.push(quote! {
            let __slots = [#(#slots),*];
            let mut m = unsafe { <#h as ::lean_obj::monad::FromArgs>::from_args(&__slots) };
        });
        // spec 003 FR27: in `grind`'s monads, what the function's own code passes around stays in
        // slean's form.
        quote!(::lean_obj::states::entered(&mut m, |m| #rust(m, #(#rust_args),* #(, #given)*)))
    } else {
        if !slots.is_empty() {
            return Err(syn::Error::new_spanned(
                rust,
                "slots without a `via` handle",
            ));
        }
        rust_args.extend(given.iter().map(|g| quote!(#g)));
        quote!(#rust(#(#rust_args),*))
    };
    let enc = ret.encode();
    Ok(quote! {
        #(#binds)*
        let r = #call;
        #(#release)*
        #enc
    })
}

/// One C entry: `symbol` with parameters `cps` (name, C type), the IR's arguments in order, and
/// the Rust call's body.
fn entry(port: &Port, symbol: &Ident, cps: &[(Ident, CTy)], body: Tokens) -> syn::Result<Tokens> {
    let c_ret_t = port.ret.cty().tokens();
    let decl: Vec<Tokens> = cps
        .iter()
        .map(|(n, t)| {
            let t = t.tokens();
            quote!(#n: #t)
        })
        .collect();
    let reads = port.reads.iter().map(|r| match r == "Threads" {
        // (what's made of tasks in here is a program's)
        true => quote!(let _its = ::lean_obj::about_tasks();),
        false => quote!(::lean_obj::reads(::lean_obj::Reads::#r);),
    });
    // PLAN Phase 1 #4: the port switch and the check modes are gone (spec 002 FR28), so the entry
    // is its Rust call alone: no original to fall back to, no comparison wrapper.
    // Arguments the Rust call does not take (erased types, `void`) are unused.
    Ok(quote! {
        #[unsafe(no_mangle)]
        #[allow(unused_variables)]
        unsafe extern "C" fn #symbol(#(#decl),*) -> #c_ret_t {
            #(#reads)*
            // SAFETY: each argument is what the IR declares (owned or borrowed per its flags); the
            // handle borrows the trailing arguments for the call.
            #body
        }
    })
}

/// lean.h's `LEAN_CLOSURE_MAX_ARGS`: past it, a boxed form takes its arguments as an array.
const CLOSURE_MAX_ARGS: usize = 16;

/// A `___boxed` form: every argument an owned object (the world included), scalars unboxed, the
/// direct form called, borrowed objects released, a scalar result boxed. Where that's a word, in which a hash may be, or something of an order (`answers`), it
/// tells whose it is first (spec 043 FR38): whoever applies a closure doesn't know what comes.
fn boxed(
    bsym: &Ident,
    sym: &Ident,
    params: &[(Ident, CTy, bool, bool)],
    ret: CTy,
    answers: bool,
) -> syn::Result<Tokens> {
    // params: (name, C type, is the world, borrowed object)
    let decl: Vec<Tokens> = params
        .iter()
        .map(|(n, _, void, _)| {
            let n = if *void {
                format_ident!("_{}", n)
            } else {
                n.clone()
            };
            quote!(#n: ::lean_obj::ffi::O)
        })
        .collect();
    let args: Vec<Tokens> = params
        .iter()
        .filter(|(_, _, void, _)| !*void)
        .map(|(n, c, _, _)| c.unboxed(n))
        .collect();
    let release: Vec<Tokens> = params
        .iter()
        .filter(|(_, _, void, b)| !*void && *b)
        .map(|(n, _, _, _)| quote!(drop(unsafe { ::lean_obj::ffi::from_raw::<::lean_obj::Obj>(#n) });))
        .collect();
    let boxed_ret = match ret {
        CTy::O => quote!(r),
        c => {
            let t = c.tokens();
            quote!(::lean_obj::ffi::into_raw(
                <#t as ::lean_obj::ffi::IntoBoxed>::into_boxed(r)
            ))
        }
    };
    let of: Vec<&Ident> = params
        .iter()
        .filter(|(_, c, void, _)| (answers || ret == CTy::U64) && !*void && *c == CTy::O)
        .map(|(n, ..)| n)
        .collect();
    // SAFETY: (of what this makes) each is an argument, which the form owns until it gives it on.
    let told = (!of.is_empty()).then(|| {
        quote! {
            ::lean_obj::numbers::show_to_whom(
                #bsym as *const () as usize,
                [#(unsafe { ::lean_obj::ffi::borrow::<::lean_obj::Obj>(&#of) }),*],
            );
        }
    });
    // Past `LEAN_CLOSURE_MAX_ARGS` (16) parameters, the boxed form takes one array of the
    // arguments (EmitC's `lean_object** _args`), as closures over it are applied.
    if params.len() > CLOSURE_MAX_ARGS {
        let reads: Vec<Tokens> = params
            .iter()
            .enumerate()
            .map(|(i, (n, _, void, _))| {
                let n = if *void {
                    format_ident!("_{}", n)
                } else {
                    n.clone()
                };
                quote!(let #n: ::lean_obj::ffi::O = unsafe { *args.add(#i) };)
            })
            .collect();
        return Ok(quote! {
            #[unsafe(no_mangle)]
            unsafe extern "C" fn #bsym(args: *mut ::lean_obj::ffi::O) -> ::lean_obj::ffi::O {
                // SAFETY: the boxed calling convention past 16 parameters: `args` points to the
                // owned arguments, one per parameter in order; the direct form takes the unboxed
                // values, and the borrowed objects are released after it.
                #(#reads)*
                #told
                let r = unsafe { #sym(#(#args),*) };
                #(#release)*
                #boxed_ret
            }
        });
    }
    Ok(quote! {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn #bsym(#(#decl),*) -> ::lean_obj::ffi::O {
            // SAFETY: the boxed calling convention: every argument an owned object; the direct
            // form takes the unboxed values, and the borrowed objects are released after it.
            #told
            let r = unsafe { #sym(#(#args),*) };
            #(#release)*
            #boxed_ret
        }
    })
}

/// What the check does with an argument of kind `k` (its role as a state cell, if any).
fn cell_of(k: &Kind) -> Cell {
    match k {
        Kind::Slot { cell, .. } => *cell,
        Kind::Object { cell: true, .. } => Cell::Compared,
        _ => Cell::None,
    }
}

/// spec 016: the port's Rust entry for `import!` sites and its registration. The slot
/// signature is the import's with views erased: the handle as it is, an object as an [`Obj`]
/// (`&Obj` when the full form borrows it, as the import does), scalars and `bool` as they are, a
/// `Char` as its `u32`, an enumeration as its representation; the result likewise, an `EIO` one
/// as `Result<value, Obj>`. `None` for an `EIO` scalar result (whose type the entry
/// does not name).
fn slot(port: &Port) -> Option<(Tokens, Tokens)> {
    // (the slot function's definition, the entry's `symbol` and `slot` fields)
    let obj = quote!(::lean_obj::Obj);
    let (mut tys, mut decl, mut args) = (Vec::new(), Vec::new(), Vec::new());
    if let Some(h) = &port.handle {
        tys.push(quote!(&mut #h));
        decl.push(quote!(m: &mut #h));
    }
    for (i, p) in port.params.iter().enumerate() {
        let a = format_ident!("a{}", i);
        let (t, arg) = match &p.kind {
            Kind::Void | Kind::Erased(_) | Kind::Slot { .. } | Kind::ScalarSlot(_) => continue,
            Kind::Scalar(c) => (c.tokens(), quote!(#a)),
            Kind::Bool => (quote!(bool), quote!(#a)),
            Kind::Char => (quote!(u32), quote!(char::from_u32(#a).unwrap_or('\0'))),
            Kind::Enum { repr, ty } => (repr.tokens(), enumeration(ty, &quote!(#a))),
            Kind::Object { ty, held, .. } => {
                let owned = quote!(<#ty as ::lean_obj::Value>::from_obj(#a));
                match held {
                    Held::Borrowed => {
                        (quote!(&#obj), quote!(::lean_obj::slot::view_ref::<#ty>(#a)))
                    }
                    Held::Owned => (obj.clone(), owned),
                    Held::Lent => (obj.clone(), quote!(&#owned)),
                }
            }
        };
        tys.push(t.clone());
        decl.push(quote!(#a: #t));
        args.push(arg);
    }
    let err = quote!(.map_err(::lean_obj::Value::into_obj));
    let (ret, conv) = match &port.ret {
        RetKind::Unit => (
            obj.clone(),
            quote!({
                let _ = r;
                ::lean_obj::Obj::boxed(0)
            }),
        ),
        RetKind::Scalar(c) => (c.tokens(), quote!(r)),
        RetKind::Bool => (quote!(bool), quote!(r)),
        RetKind::Char => (quote!(u32), quote!(r as u32)),
        RetKind::Enum(c) => {
            let t = c.tokens();
            (t.clone(), quote!(r as #t))
        }
        RetKind::Object => (obj.clone(), quote!(::lean_obj::Value::into_obj(r))),
        // (a port always has an answer)
        RetKind::Maybe => return None,
        RetKind::Eio(v) => match v {
            EioValue::Unit => (
                quote!(::core::result::Result<#obj, #obj>),
                quote!(r.map(|_| ::lean_obj::Obj::boxed(0))#err),
            ),
            EioValue::Bool => (quote!(::core::result::Result<bool, #obj>), quote!(r #err)),
            EioValue::Scalar => return None,
            EioValue::Enum(c) => {
                let t = c.tokens();
                (
                    quote!(::core::result::Result<#t, #obj>),
                    quote!(r.map(|e| e as #t)#err),
                )
            }
            EioValue::Object => (
                quote!(::core::result::Result<#obj, #obj>),
                quote!(r.map(::lean_obj::Value::into_obj)#err),
            ),
        },
    };
    let rust = &port.rust;
    args.extend(port.given.iter().map(|g| quote!(#g)));
    let call = if port.handle.is_some() {
        quote!(#rust(m, #(#args),*))
    } else {
        quote!(#rust(#(#args),*))
    };
    let f = format_ident!("__slot_{}", port.symbol);
    let sym = port.symbol.to_string();
    let def = quote! {
        #[allow(non_snake_case, clippy::too_many_arguments)]
        fn #f(#(#decl),*) -> #ret {
            let r = #call;
            #conv
        }
    };
    // Every port is on and nothing is compared (PLAN Phase 1 #4): the slot is always an entry
    // (static data: its module's table, or `#[lean_export]`'s link section; spec 016).
    let fields = quote! {
        symbol: #sym,
        slot: &(#f as fn(#(#tys),*) -> #ret),
    };
    Some((def, fields))
}

/// A pending port's entry (a `#[lean_export(.., pending = "..")]`, spec 016 FR6): the body
/// an exported entry runs (its arguments bound, the Rust function called, the result encoded),
/// type-checked inside a plain function `name` that has no symbol of its own, is never swapped in
/// and never runs.
pub fn expand_pending_named(port: &Port, name: &Ident) -> syn::Result<Tokens> {
    let mut cps = Vec::new();
    let mut args = Vec::new();
    let mut borrows = Vec::new();
    for p in &port.params {
        borrows.push(!p.kind.owned_in_c());
        if matches!(p.kind, Kind::Void) {
            args.push(None);
            continue;
        }
        let n = &p.name;
        cps.push((n.clone(), p.kind.cty()));
        args.push(Some(quote!(#n)));
    }
    let body = call_body(
        &port.params,
        &port.rust,
        &port.given,
        port.handle.as_ref(),
        &port.ret,
        &args,
        &borrows,
    )?;
    let doc = format!("The glue of `{}` (`{}`).", port.symbol, port.lean.value());
    let decl: Vec<Tokens> = cps
        .iter()
        .map(|(n, t)| {
            let t = t.tokens();
            quote!(#n: #t)
        })
        .collect();
    let names: Vec<&Ident> = cps.iter().map(|(n, _)| n).collect();
    Ok(quote! {
        #[doc = #doc]
        pub unsafe extern "C" fn #name(#(#decl),*) {
            let _ = (#(&#names,)*);
            let _rust = move || { #body };
        }
    })
}

/// One ported function's items: its slot, entry and boxed forms, with the symbols they define and
/// the slot's registration.
pub fn expand_port(port: &Port) -> syn::Result<(Tokens, Vec<Ident>, Option<Tokens>)> {
    let mut out = Tokens::new();
    let mut symbols = Vec::new();
    let fields = if port.has_slot { slot(port) } else { None }.map(|(def, fields)| {
        out.extend(def);
        fields
    });
    // The full form.
    let mut cps = Vec::new();
    let mut args = Vec::new();
    let mut borrows = Vec::new();
    let (mut owned, mut cells, mut restored) = (Vec::new(), Vec::new(), Vec::new());
    for p in &port.params {
        borrows.push(!p.kind.owned_in_c());
        if matches!(p.kind, Kind::Void) {
            args.push(None);
            continue;
        }
        let n = &p.name;
        cps.push((n.clone(), p.kind.cty()));
        args.push(Some(quote!(#n)));
        if p.kind.owned_in_c() {
            owned.push(n.clone());
        }
        match cell_of(&p.kind) {
            Cell::Compared => cells.push(n.clone()),
            Cell::Restored => restored.push(n.clone()),
            Cell::None => {}
        }
    }
    let body = call_body(
        &port.params,
        &port.rust,
        &port.given,
        port.handle.as_ref(),
        &port.ret,
        &args,
        &borrows,
    )?;
    out.extend(entry(port, &port.symbol, &cps, body)?);
    symbols.push(port.symbol.clone());
    if let Some(b) = &port.boxed {
        let ps: Vec<(Ident, CTy, bool, bool)> = port
            .params
            .iter()
            .map(|p| {
                (
                    p.name.clone(),
                    p.kind.cty(),
                    matches!(p.kind, Kind::Void),
                    p.kind.borrowed_in_c(),
                )
            })
            .collect();
        out.extend(boxed(b, &port.symbol, &ps, port.ret.cty(), port.answers)?);
        symbols.push(b.clone());
    }
    // The `_redArg` form: the kept arguments under their full-form names; the dropped ones
    // poisoned (`box(0)` or 0).
    if let Some(red) = &port.red_arg {
        let mut args: Vec<Option<Tokens>> = port
            .params
            .iter()
            .map(|p| match p.kind {
                Kind::Void => None,
                _ => Some(p.kind.cty().poison()),
            })
            .collect();
        let mut borrows: Vec<bool> = vec![true; port.params.len()];
        let mut cps = Vec::new();
        let mut bps = Vec::new();
        let (mut owned, mut cells, mut restored) = (Vec::new(), Vec::new(), Vec::new());
        for (j, rp) in red.params.iter().enumerate() {
            match rp {
                RedParam::Void => bps.push((format_ident!("w{}", j), CTy::O, true, false)),
                RedParam::Kept { name, borrowed } => {
                    let i = port
                        .params
                        .iter()
                        .position(|p| &p.name == name)
                        .ok_or_else(|| {
                            syn::Error::new(name.span(), "not an argument of the full form")
                        })?;
                    let p = &port.params[i];
                    args[i] = Some(quote!(#name));
                    borrows[i] = *borrowed;
                    cps.push((name.clone(), p.kind.cty()));
                    let object = matches!(p.kind, Kind::Slot { .. } | Kind::Object { .. });
                    bps.push((name.clone(), p.kind.cty(), false, object && *borrowed));
                    if object && !borrowed {
                        owned.push(name.clone());
                    }
                    match cell_of(&p.kind) {
                        Cell::Compared => cells.push(name.clone()),
                        Cell::Restored => restored.push(name.clone()),
                        Cell::None => {}
                    }
                }
            }
        }
        let body = call_body(
            &port.params,
            &port.rust,
            &port.given,
            port.handle.as_ref(),
            &port.ret,
            &args,
            &borrows,
        )?;
        out.extend(entry(port, &red.symbol, &cps, body)?);
        symbols.push(red.symbol.clone());
        if let Some(b) = &red.boxed {
            out.extend(boxed(b, &red.symbol, &bps, port.ret.cty(), port.answers)?);
            symbols.push(b.clone());
        }
    }
    // The entry, with the port's slot: none without one (spec 016 FR8). Nothing needs to list the
    // C entries for a binary to keep them: rustc's link of an executable or a shared library refers
    // to every `#[no_mangle]` symbol of the crates it links (its linked-symbols object), which
    // brings in the objects defining them.
    let reg = fields.map(|fields| {
        quote! {
            ::lean_obj::lean_export::ExportEntry {
                #fields
                global: None,
            }
        }
    });
    Ok((out, symbols, reg))
}

fn expand_module(m: &Module) -> syn::Result<Tokens> {
    let ident = &m.ident;
    let name = &m.name;
    let (rt, mt, legacy) = &m.initializers;
    let globals = &m.globals;
    let scalar_names: Vec<&Ident> = m.scalar_globals.iter().map(|(g, _)| g).collect();
    let scalar_types: Vec<Tokens> = m.scalar_globals.iter().map(|(_, c)| c.tokens()).collect();
    let imports: Vec<Tokens> = m
        .imports
        .iter()
        .map(|i| {
            let (a, b, c) = (&i.module, &i.runtime, &i.legacy);
            quote!(#a: #b, #c,)
        })
        .collect();
    let (phase_rt, phase_meta) = (&m.phase_runtime, &m.phase_meta);
    let mut boxed_forms = Tokens::new();
    let mut boxed_symbols = Vec::new();
    // spec 016: the boxed forms of `@[extern]` declarations, over their C symbols (declared
    // once each: two declarations can share one, as `String.get?` and `String.Pos.Raw.get?` do).
    let mut declared = std::collections::HashSet::new();
    for eb in &m.extern_boxed {
        let cname = format_ident!("__extern_{}", eb.csym);
        let link = eb.csym.to_string();
        let first = declared.insert(link.clone());
        let cps: Vec<Tokens> = eb
            .params
            .iter()
            .enumerate()
            .filter(|(_, (_, void, _))| !*void)
            .map(|(i, (c, _, _))| {
                let a = format_ident!("x{}", i);
                let t = c.tokens();
                quote!(#a: #t)
            })
            .collect();
        let r = eb.ret.tokens();
        if first {
            boxed_forms.extend(quote! {
                unsafe extern "C" {
                    #[link_name = #link]
                    fn #cname(#(#cps),*) -> #r;
                }
            });
        }
        let ps: Vec<(Ident, CTy, bool, bool)> = eb
            .params
            .iter()
            .enumerate()
            .map(|(i, (c, void, borrowed))| {
                (
                    format_ident!("x{}", i),
                    *c,
                    *void,
                    *borrowed && matches!(c, CTy::O),
                )
            })
            .collect();
        boxed_forms.extend(boxed(&eb.bsym, &cname, &ps, eb.ret, false)?);
        boxed_symbols.push(eb.bsym.clone());
    }
    // The initializer bodies, `init!`'s steps (spec 002 FR5): each eager constant is the
    // interpreter's evaluation of its IR (or its boxed literal), stored into the Rust static, each
    // exported constant forced through its `#[lean_export]`, and each init entry's function run
    // in order.
    // spec 002 FR5: each list of the schedule is a table of steps (`slean_leanobj::port::Step`),
    // which one function runs: no code per step.
    let store_of = |g: &Ident, scalar: Option<&CTy>| -> Tokens {
        let v = match scalar {
            None | Some(CTy::O) => quote!(Obj),
            Some(CTy::U8) => quote!(U8),
            Some(CTy::U16) => quote!(U16),
            Some(CTy::U32) => quote!(U32),
            Some(CTy::U64) => quote!(U64),
            Some(CTy::Usize) => quote!(Usize),
            Some(CTy::F32) => quote!(F32),
            Some(CTy::F64) => quote!(F64),
        };
        quote!(::slean_leanobj::port::Store::#v(&raw mut #g))
    };
    let mut forcers: Vec<Ident> = Vec::new();
    let mut inits: Vec<Ident> = Vec::new();
    let mut builtins: Vec<Ident> = Vec::new();
    let mut steps_table = |steps: &[InitStep]| -> syn::Result<Tokens> {
        let mut out = Tokens::new();
        let mut seen: std::collections::HashMap<(String, String), u32> =
            std::collections::HashMap::new();
        for s in steps {
            out.extend(match s {
                InitStep::Init {
                    sym,
                    global,
                    scalar,
                } => {
                    let store = match global {
                        Some(g) => store_of(g, scalar.as_ref()),
                        None => quote!(::slean_leanobj::port::Store::None),
                    };
                    if !inits.contains(sym) {
                        inits.push(sym.clone());
                    }
                    quote!(::slean_leanobj::port::Step::Init { run: #sym, store: #store },)
                }
                InitStep::Builtin { decl, kind } => {
                    let kind = kind.to_string();
                    let n = seen.entry((decl.value(), kind.clone())).or_insert(0);
                    let symbol = crate::builtin_symbol(&name.value(), &decl.value(), &kind, *n);
                    *n += 1;
                    let symbol = format_ident!("{symbol}");
                    if !builtins.contains(&symbol) {
                        builtins.push(symbol.clone());
                    }
                    // SAFETY: an immutable static that the port's attribute defines
                    quote!(::slean_leanobj::port::Step::Builtin(unsafe { &#symbol }),)
                }
                InitStep::Exported { sym } => {
                    let forcer = format_ident!("slean_force_{}", sym);
                    if !forcers.contains(&forcer) {
                        forcers.push(forcer.clone());
                    }
                    quote!(::slean_leanobj::port::Step::Exported(#forcer),)
                }
                InitStep::Constant {
                    sym,
                    boxed: Some((c, n)),
                    ..
                } => {
                    let (v, t) = match c {
                        CTy::U8 => (quote!(U8), quote!(u8)),
                        CTy::U16 => (quote!(U16), quote!(u16)),
                        CTy::U32 => (quote!(U32), quote!(u32)),
                        CTy::U64 => (quote!(U64), quote!(u64)),
                        CTy::Usize => (quote!(Usize), quote!(usize)),
                        CTy::F32 => (quote!(F32), quote!(f32)),
                        CTy::F64 => (quote!(F64), quote!(f64)),
                        CTy::O => {
                            return Err(syn::Error::new(
                                sym.span(),
                                "a boxed constant's literal is of a scalar type",
                            ));
                        }
                    };
                    quote! {
                        ::slean_leanobj::port::Step::Boxed {
                            global: &raw mut #sym,
                            value: ::slean_leanobj::port::Lit::#v(#n as #t),
                        },
                    }
                }
                InitStep::Constant {
                    sym, decl, scalar, ..
                } => {
                    let store = store_of(sym, scalar.as_ref());
                    quote!(::slean_leanobj::port::Step::Constant { decl: #decl, store: #store },)
                }
            });
        }
        Ok(out)
    };
    let (rs, ms) = &m.init_steps;
    // The exported constants the schedule stores, sorted (`store_module_constants` looks them
    // up); the module's others (static data, which no initializer computes) are stored first.
    let mut exported: Vec<String> = rs
        .iter()
        .chain(ms)
        .filter_map(|s| match s {
            InitStep::Exported { sym } => Some(sym.to_string()),
            _ => None,
        })
        .collect();
    exported.sort();
    let rt_steps = steps_table(rs)?;
    let ms_steps = steps_table(ms)?;
    let builtin_run = if !builtins.is_empty() {
        quote!(Some(
            ::slean_lean::core::rt::builtin::run as ::slean_leanobj::port::BuiltinRun
        ))
    } else {
        quote!(None)
    };
    Ok(quote! {
        #[doc = concat!("`", #name, "`.")]
        pub mod #ident {
            #![allow(non_upper_case_globals, clippy::missing_safety_doc)]
            use ::slean_rt::lean::*;
            const MODULE: &str = #name;
            type O = *mut lean_object;

            #(
                #[unsafe(no_mangle)]
                pub static mut #globals: O = ::std::ptr::null_mut();
            )*
            #(
                #[unsafe(no_mangle)]
                pub static mut #scalar_names: #scalar_types = 0 as #scalar_types;
            )*

            ::slean_leanobj::module_init! {
                module: MODULE,
                names: #rt, #mt, #legacy;
                imports: [ #(#imports)* ];
                phases: runtime [#(#phase_rt),*], meta [#(#phase_meta),*];
                runtime: |builtin| unsafe {
                    // spec 002 FR5: the constants whose `#[lean_export]` defines their global.
                    ::lean_obj::lean_export::store_module_constants(MODULE, &[#(#exported),*]);
                    ::slean_leanobj::port::run_steps(MODULE, __RUNTIME_STEPS, #builtin_run)
                };
                meta: |builtin| unsafe {
                    ::slean_leanobj::port::run_steps(MODULE, __META_STEPS, #builtin_run)
                };
            }

            unsafe extern "C" {
                #(fn #forcers();)*
                #(fn #inits() -> O;)*
            }
            // (the ports' attributes define them: Rust's on both sides)
            unsafe extern "Rust" {
                #(static #builtins: ::lean_obj::builtin::BuiltinEntry;)*
            }
            /// The runtime initializer's steps (spec 002 FR5), in order.
            static __RUNTIME_STEPS: &[::slean_leanobj::port::Step] = &[#rt_steps];
            /// The meta initializer's steps, in order.
            static __META_STEPS: &[::slean_leanobj::port::Step] = &[#ms_steps];

            /// The module's ports' Rust entries for `import!` sites (spec 016): none, as the
            /// module's ports are their functions' `#[lean_export]` attributes (spec 016).
            pub static __SLOT_TABLE: [::lean_obj::lean_export::ExportEntry; 0] = [];

            /// Every entry point of the module, referenced from the binary so the linker keeps them.
            pub fn entry_points() -> Vec<*const ()> {
                vec![
                    #(&raw const #globals as *const (),)*
                    #(&raw const #scalar_names as *const (),)*
                    #rt as *const (),
                    #mt as *const (),
                    #legacy as *const (),
                    #(#boxed_symbols as *const (),)*
                ]
            }

            #boxed_forms
        }
    })
}

/// A `native` entry: the C function, its arguments converted, the Rust function called, its result
/// encoded (no original, no check).
fn expand_native(n: &Native) -> syn::Result<Tokens> {
    let mut decl = Vec::new();
    let mut args = Vec::new();
    let mut borrows = Vec::new();
    for p in &n.params {
        let void = matches!(p.kind, Kind::Void);
        borrows.push(!p.kind.owned_in_c());
        let pn = &p.name;
        if void {
            // The world: absent from direct calls (the boxed form takes it).
            args.push(None);
            continue;
        }
        let t = p.kind.cty().tokens();
        if matches!(p.kind, Kind::Erased(_)) {
            // An erased argument: in the C signature, not passed on.
            let unused = format_ident!("_{}", pn);
            decl.push(quote!(#unused: #t));
            args.push(None);
            continue;
        }
        decl.push(quote!(#pn: #t));
        args.push(Some(quote!(#pn)));
    }
    let body = call_body(
        &n.params,
        &n.rust,
        &[],
        n.handle.as_ref(),
        &n.ret,
        &args,
        &borrows,
    )?;
    let sym = &n.symbol;
    let ret = n.ret.cty().tokens();
    let boxed_entry = match &n.boxed {
        Some(b) => {
            let ps: Vec<(Ident, CTy, bool, bool)> = n
                .params
                .iter()
                .map(|p| {
                    (
                        p.name.clone(),
                        p.kind.cty(),
                        matches!(p.kind, Kind::Void),
                        p.kind.borrowed_in_c(),
                    )
                })
                .collect();
            boxed(b, sym, &ps, n.ret.cty(), false)?
        }
        None => Tokens::new(),
    };
    let sig = syn::parse_quote!(unsafe extern "C" fn #sym(#(#decl),*) -> #ret);
    let (named, beside) = crate::of_the_runtime(&sig);
    Ok(quote! {
        #beside
        #named
        pub #sig {
            // SAFETY: the arguments are what the C declaration says: owned or borrowed objects
            // (lean.h's lean_obj_arg / b_lean_obj_arg) and scalars.
            #body
        }
        #boxed_entry
    })
}

pub fn expand(e: &Export) -> syn::Result<Tokens> {
    match e {
        Export::Module(m) => expand_module(m),
        Export::Natives(name, ns) => {
            let mut out = Tokens::new();
            let mut syms = Vec::new();
            for n in ns {
                out.extend(expand_native(n)?);
                syms.push(n.symbol.clone());
                if let Some(b) = &n.boxed {
                    syms.push(b.clone());
                }
            }
            let Some(name) = name else {
                return Ok(out);
            };
            Ok(quote! {
                pub mod #name {
                    #out
                    /// Native entries have no slot (spec 016).
                    pub static __SLOT_TABLE: [::lean_obj::lean_export::ExportEntry; 0] = [];
                    /// The native entries, referenced so the linker keeps them.
                    pub fn entry_points() -> Vec<*const ()> {
                        vec![#(#syms as *const ()),*]
                    }
                }
            })
        }
        Export::EntryPoints(ms) => {
            let n = ms.len();
            Ok(quote! {
                /// The crate's modules' slot tables (spec 016), which [`entry_points`] links.
                static __SLOT_TABLES: [&[::lean_obj::lean_export::ExportEntry]; #n] =
                    [#(&#ms::__SLOT_TABLE),*];

                /// Every entry point of the crate's ported modules, referenced from the binary so
                /// the linker keeps them. First links the modules' slot tables, once for the crate:
                /// so a binary keeps the ports it references, and `import!` sites find their Rust
                /// entries (spec 016).
                pub fn entry_points() -> Vec<*const ()> {
                    ::lean_obj::slot::link(&__SLOT_TABLES);
                    let mut v = Vec::new();
                    #(v.extend(#ms::entry_points());)*
                    v
                }
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: two `@[extern]` declarations over one C symbol (`String.get?` and
    /// `String.Pos.Raw.get?`, both `lean_string_utf8_get_opt`) get their boxed forms over one
    /// declaration of it: a second `__extern_` item would not compile.
    #[test]
    fn shared_extern_symbols_are_declared_once() {
        let m: Module = syn::parse_str(
            r#"module init_data_string_basic = "Init.Data.String.Basic";
            initializers runtime_initialize_Init_Data_String_Basic, meta_initialize_Init_Data_String_Basic, initialize_Init_Data_String_Basic;
            imports [];
            phases runtime [] meta [];
            extern_boxed [
                l_String_get_x3f___boxed = lean_string_utf8_get_opt(O borrowed, O borrowed) -> O;
                l_String_Pos_Raw_get_x3f___boxed = lean_string_utf8_get_opt(O borrowed, O borrowed) -> O;
            ];
            globals [];
            scalar_globals [];
            init_steps runtime [] meta [];"#,
        )
        .expect("a module");
        let s = expand_module(&m).expect("expands").to_string();
        assert_eq!(
            s.matches("link_name = \"lean_string_utf8_get_opt\"")
                .count(),
            1,
            "{s}"
        );
        assert!(s.contains("l_String_get_x3f___boxed"), "{s}");
        assert!(s.contains("l_String_Pos_Raw_get_x3f___boxed"), "{s}");
    }

    /// spec 002 FR28: a module table entry's glue references no compiled original: its
    /// initializers run its steps (spec 002 FR5) and its globals are its own statics, shared with
    /// none. A port or `global` item after the steps, which only the deleted exports.rs wrote, is
    /// refused (spec 016: a port is its function's `#[lean_export]`).
    #[test]
    fn module_glue_references_no_original() {
        let module = |rest: &str| {
            format!(
                r#"module lean_m = "Lean.M";
                initializers runtime_initialize_Lean_M, meta_initialize_Lean_M, initialize_Lean_M;
                imports [Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude;];
                phases runtime [runtime_initialize_Init_Prelude] meta [];
                globals [l_Lean_M_g, l_Lean_M_c];
                scalar_globals [l_Lean_M_s: u8];
                init_steps runtime [init l_Lean_M_init -> l_Lean_M_g, constant l_Lean_M_c "Lean.M.c"] meta [];{rest}"#
            )
        };
        let m: Module = syn::parse_str(&module("")).expect("a module");
        let s = expand_module(&m).expect("expands").to_string();
        for present in [
            "l_Lean_M_init",
            "\"Lean.M.c\"",
            "initialize_Init_Prelude",
            "l_Lean_M_s",
        ] {
            assert!(s.contains(present), "{present}: {s}");
        }
        for absent in ["original", "slean_lean_", "slean_orig_", "forward"] {
            assert!(!s.contains(absent), "{absent}: {s}");
        }
        for item in [
            "\nglobal l_Lean_M_k = crate::m::k;",
            "\nport \"Lean.M.f\" = crate::m::f { fn l_Lean_M_f(x0: &lean_obj::Obj) -> lean_obj::Obj; }",
        ] {
            assert!(
                syn::parse_str::<Module>(&module(item)).is_err(),
                "refused: {item}"
            );
        }
    }

    /// spec 002 FR5: a module's initializers run its steps from static tables (`Step`), in the
    /// schedule's order, with no code per step: an init entry's function, what a builtin's attribute defines and an exported
    /// constant's forcer are pointers in the table.
    #[test]
    fn a_modules_steps_are_a_table() {
        let m: Module = syn::parse_str(
            r#"module lean_m = "Lean.M";
            initializers runtime_initialize_Lean_M, meta_initialize_Lean_M, initialize_Lean_M;
            imports [];
            phases runtime [] meta [];
            globals [l_Lean_M_g, l_Lean_M_c];
            scalar_globals [l_Lean_M_s: u8];
            init_steps runtime [
                init l_Lean_M_init -> l_Lean_M_g,
                init l_Lean_M_sinit -> l_Lean_M_s u8,
                builtin l_Lean_M_reg "Lean.M.e" Declare,
                builtin l_Lean_M_reg2 "Lean.M.e" Declare,
                exported l_Lean_M_x,
                constant l_Lean_M_c "Lean.M.c"
            ] meta [exported l_Lean_M_x];"#,
        )
        .expect("a module");
        let s = expand_module(&m).expect("expands").to_string();
        for present in [
            "static __RUNTIME_STEPS",
            "static __META_STEPS",
            "Step :: Init { run : l_Lean_M_init , store : :: slean_leanobj :: port :: Store :: Obj (& raw mut l_Lean_M_g) }",
            "Store :: U8 (& raw mut l_Lean_M_s)",
            "Step :: Builtin (unsafe { & slean_builtin_Declare_0_Lean_M__Lean_M_e })",
            "Step :: Builtin (unsafe { & slean_builtin_Declare_1_Lean_M__Lean_M_e })",
            "Step :: Exported (slean_force_l_Lean_M_x)",
            "Step :: Constant { decl : \"Lean.M.c\"",
            "run_steps (MODULE , __RUNTIME_STEPS",
            "core :: rt :: builtin :: run",
        ] {
            assert!(s.contains(present), "{present}: {s}");
        }
        // One forcer declaration, though both lists force it; no step's code.
        assert_eq!(s.matches("fn slean_force_l_Lean_M_x").count(), 1, "{s}");
        for absent in ["resolve ::", "find_key", "lean_io_result_is_error"] {
            assert!(!s.contains(absent), "{absent}: {s}");
        }
    }

    fn expanded(port: &str) -> String {
        let p: Port = syn::parse_str(port).expect("a port item");
        let (t, _, _) = expand_port(&p).expect("expands");
        t.to_string()
    }

    /// spec 016: a scalar reader's value (`slot scalar u8`) reaches the handle as a word.
    #[test]
    fn scalar_slots_are_words_in_the_handle() {
        let s = expanded(
            r#"port "Lean.Meta.Grind.Arith.Cutsat.isApprox" = crate::is_approx {
                fn l_isApprox(x0: slot scalar u8, x1: slot cell, x2: slot, x3: slot, x4: slot cell, x5: void) -> eio bool via lean_types::monad::CoreM<'_>;
            }"#,
        );
        assert!(
            s.contains("as usize as * mut :: lean_obj :: ffi :: lean_object"),
            "{s}"
        );
    }

    /// spec 016 FR6: an argument that C hands over and the Rust function borrows (`lent T`) is freed once, by the full form's entry
    /// after the call, and the `___boxed` form, which hands it on, doesn't free it again; one that C only lends is freed by that form
    /// alone. (engines/lean-obj/tests/lent.rs counts the references.)
    #[test]
    fn a_lent_argument_is_freed_by_the_entry_alone() {
        let form = |ty: &str| {
            let s = expanded(&format!(
                r#"port "Lean.f" = crate::f {{ fn l_f(x0: {ty}) -> u8; boxed l_f___boxed; }}"#
            ));
            let (full, boxed) = s.split_once("fn l_f___boxed").expect("the boxed entry");
            (
                full.contains("crate :: f (& g0)"),
                full.contains("from_raw"),
                boxed.contains("drop"),
            )
        };
        assert_eq!(form("lent lean_obj::Obj"), (true, true, false));
        assert_eq!(form("lean_obj::Obj"), (false, true, false));
        assert_eq!(form("&lean_obj::Obj"), (false, false, true));
    }

    /// spec 016: a `___boxed` form past 16 parameters takes its arguments as one array, as
    /// EmitC's `lean_object** _args` does (Sym's `normalizeRelCore`, 22 with its handle and the
    /// world); with 16 it takes them one by one.
    #[test]
    fn boxed_forms_past_sixteen_parameters_take_an_array() {
        let port = |n: usize| {
            let ps: String = (0..n).map(|i| format!("x{i}: lean_obj::Obj, ")).collect();
            format!(
                "port \"Lean.f\" = crate::f {{ fn l_f({ps}) -> lean_obj::Obj; boxed l_f___boxed; }}"
            )
        };
        let s = expanded(&port(17));
        assert!(
            s.contains("l_f___boxed (args : * mut :: lean_obj :: ffi :: O)"),
            "{s}"
        );
        assert!(s.contains("args . add (16usize)"), "{s}");
        let s = expanded(&port(16));
        assert!(!s.contains("args : * mut"), "{s}");
    }

    /// spec 016: an enumeration in an `EST.Out` (`eio u8 as Enum`, grind's `satisfied`
    /// functions) parses, and its representation is boxed.
    #[test]
    fn eio_enumerations_are_boxed_representations() {
        let s = expanded(
            r#"port "Lean.Meta.Grind.s" = crate::s {
                fn l_s(x0: lean_obj::Obj, x1: slot, x2: slot cell, x3: void) -> eio u8 as lean_types::Lbool via lean_types::monad::CoreM<'_>;
            }"#,
        );
        assert!(s.contains("into_boxed (e as u8)"), "{s}");
    }

    /// spec 002 FR5: `init_steps` parse, a `_boxed_const_` constant's `box T n` included (`box`
    /// is a reserved word), and the boxed literal is built natively.
    #[test]
    fn init_steps_parse_boxed_literals() {
        use syn::parse::Parser as _;
        let steps = init_step_list
            .parse2(quote::quote!([
                init l_f -> l_g,
                constant l_c "M.c" box u32 125,
                constant l_s "M.s" u8,
                constant l_o "M.o"
            ]))
            .expect("init_steps parse");
        assert!(matches!(
            &steps[1],
            InitStep::Constant { boxed: Some((CTy::U32, n)), .. } if n.base10_digits() == "125"
        ));
        assert!(matches!(
            &steps[2],
            InitStep::Constant {
                scalar: Some(CTy::U8),
                boxed: None,
                ..
            }
        ));
        assert!(matches!(
            &steps[3],
            InitStep::Constant {
                scalar: None,
                boxed: None,
                ..
            }
        ));
    }

    /// spec 016: a `_redArg` form keeps only the cells of the slots it keeps and poisons the
    /// others with `box(0)`.
    #[test]
    fn red_arg_keeps_only_its_cells() {
        let s = expanded(
            r#"port "Lean.Meta.h" = crate::h {
                fn l_h(x0: lean_obj::Obj, x1: slot, x2: slot cell, x3: slot, x4: slot cell) -> eio lean_obj::Obj via lean_types::monad::MetaM<'_>;
                red_arg l_h___redArg(x0, x4 borrowed);
            }"#,
        );
        let red = s
            .split("fn l_h___redArg")
            .nth(1)
            .expect("the _redArg entry");
        assert!(red.contains("erased ()"), "{red}");
    }
}
