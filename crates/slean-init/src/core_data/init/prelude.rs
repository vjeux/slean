//! Init/Prelude.lean (Lean 4, Apache 2.0): names and their macro scopes, the syntax accessors
//! and builders, source positions, the syntax node kinds and the prelude's constants
//! (spec 002 FR29). Each function is the Lean definition named in its comment, with the
//! signature of its compiled code.

use lean_obj::{LArray, LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{
    ApplicativeApi, BindApi, BitVec, BitVecApi, Context as MacroContext, ContextApi,
    Exception as MacroException, ExceptionApi, Fin, FinApi, Inhabited, InhabitedApi,
    MacroScopesView, MacroScopesViewApi, Methods, MethodsApi, Monad, MonadApi, MonadRef,
    MonadRefApi, Name, NameApi, NameView, PosRaw, PosRawApi, PureApi, Result as EStateResult,
    ResultApi, SourceInfo, SourceInfoApi, SourceInfoView, State as MacroState, SubstringRaw,
    SubstringRawApi, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi,
};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

type LOption<T> = lean_types::Option<T>;

/// `.str .anonymous s`.
fn simple(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

macro_rules! kinds {
    ($($(#[$doc:meta])* $f:ident, $id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<Name> = LeanLazy::new(|| simple($s));
        $(#[$doc])*
        pub fn $f() -> Name {
            $id.get().clone()
        }
    )*};
}

// Closed terms (spec 002 FR16): the syntax node kinds.
kinds! {
    /// `Lean.choiceKind`.
    #[lean_obj::lean_export("Lean.choiceKind", module = "Init.Prelude")] choice_kind, CHOICE_KIND = "choice";
    /// `Lean.nullKind`.
    #[lean_obj::lean_export("Lean.nullKind", module = "Init.Prelude")] null_kind, NULL_KIND = "null";
    /// `Lean.groupKind`.
    #[lean_obj::lean_export("Lean.groupKind", module = "Init.Prelude")] group_kind, GROUP_KIND = "group";
    /// `Lean.identKind`.
    #[lean_obj::lean_export("Lean.identKind", module = "Init.Prelude")] ident_kind, IDENT_KIND = "ident";
    /// `Lean.strLitKind`.
    #[lean_obj::lean_export("Lean.strLitKind", module = "Init.Prelude")] str_lit_kind, STR_LIT_KIND = "str";
    /// `Lean.charLitKind`.
    #[lean_obj::lean_export("Lean.charLitKind", module = "Init.Prelude")] char_lit_kind, CHAR_LIT_KIND = "char";
    /// `Lean.numLitKind`.
    #[lean_obj::lean_export("Lean.numLitKind", module = "Init.Prelude")] num_lit_kind, NUM_LIT_KIND = "num";
    /// `Lean.hexnumKind`.
    #[lean_obj::lean_export("Lean.hexnumKind", module = "Init.Prelude")] hexnum_kind, HEXNUM_KIND = "hexnum";
    /// `Lean.scientificLitKind`.
    #[lean_obj::lean_export("Lean.scientificLitKind", module = "Init.Prelude")] scientific_lit_kind, SCIENTIFIC_LIT_KIND = "scientific";
    /// `Lean.nameLitKind`.
    #[lean_obj::lean_export("Lean.nameLitKind", module = "Init.Prelude")] name_lit_kind, NAME_LIT_KIND = "name";
    /// `Lean.fieldIdxKind`.
    #[lean_obj::lean_export("Lean.fieldIdxKind", module = "Init.Prelude")] field_idx_kind, FIELD_IDX_KIND = "fieldIdx";
    /// `Lean.hygieneInfoKind`.
    #[lean_obj::lean_export("Lean.hygieneInfoKind", module = "Init.Prelude")] hygiene_info_kind, HYGIENE_INFO_KIND = "hygieneInfo";
    /// `Lean.interpolatedStrLitKind`.
    #[lean_obj::lean_export("Lean.interpolatedStrLitKind", module = "Init.Prelude")] interpolated_str_lit_kind, INTERPOLATED_STR_LIT_KIND = "interpolatedStrLitKind";
    /// `Lean.interpolatedStrKind`.
    #[lean_obj::lean_export("Lean.interpolatedStrKind", module = "Init.Prelude")] interpolated_str_kind, INTERPOLATED_STR_KIND = "interpolatedStrKind";
}

/// `` `missing ``: `Syntax.getKind`'s pseudo kind of `Syntax.missing`.
static MISSING_KIND: LeanLazy<Name> = LeanLazy::new(|| simple("missing"));
static S_HYG: LeanLazy<LString> = LeanLazy::new(|| LString::new("_hyg"));
static S_AT: LeanLazy<LString> = LeanLazy::new(|| LString::new("_@"));
static MAX_REC_DEPTH_ERROR_MESSAGE: LeanLazy<LString> = LeanLazy::new(|| {
    LString::new(
        "maximum recursion depth has been reached\n\
         use `set_option maxRecDepth <num>` to increase limit\n\
         use `set_option diagnostics true` to get diagnostic information",
    )
});

/// `Lean.maxRecDepthErrorMessage`.
#[lean_obj::lean_export("Lean.maxRecDepthErrorMessage", module = "Init.Prelude")]
pub fn max_rec_depth_error_message() -> LString {
    MAX_REC_DEPTH_ERROR_MESSAGE.get().clone()
}

/// `Lean.firstFrontendMacroScope`: `reservedMacroScope + 1`, with `reservedMacroScope := 0`.
#[lean_obj::lean_export("Lean.firstFrontendMacroScope", module = "Init.Prelude")]
pub fn first_frontend_macro_scope() -> Nat {
    Nat::small(1)
}

/// `System.Platform.numBits`: the word size (`getNumBits ()`, `lean_system_platform_nbits`).
#[lean_obj::lean_export("System.Platform.numBits", module = "Init.Prelude")]
pub fn system_platform_num_bits() -> Nat {
    Nat::small(usize::BITS as usize)
}

// ----- Numbers and characters -----

/// `instDecidableEqNat`.
#[lean_obj::lean_export("instDecidableEqNat", boxed)]
pub fn inst_decidable_eq_nat(a: &Nat, b: &Nat) -> bool {
    a == b
}

/// `BitVec.ofNat n i`: `i` modulo `2 ^ n` (a `BitVec` is its `Fin`, a `Fin` its value).
#[lean_obj::lean_export("BitVec.ofNat", boxed)]
pub fn bit_vec_of_nat(n: &Nat, i: &Nat) -> BitVec {
    let m = Nat::small(2).pow(n);
    BitVec::mk(Fin::mk(i.modulo(&m)))
}

/// `Char.ofNat n`: the character `n` when it is a Unicode scalar value, else `'\0'`.
#[lean_obj::lean_export("Char.ofNat", boxed)]
pub fn char_of_nat(n: &Nat) -> char {
    n.to_u64()
        .and_then(|v| u32::try_from(v).ok())
        .and_then(char::from_u32)
        .unwrap_or('\0')
}

/// `Char.utf8Size c`: the length of `c`'s UTF-8 encoding.
#[lean_obj::lean_export("Char.utf8Size", boxed)]
pub fn char_utf8_size(c: char) -> Nat {
    let v = c as u32;
    Nat::small(if v <= 0x7F {
        1
    } else if v <= 0x7FF {
        2
    } else if v <= 0xFFFF {
        3
    } else {
        4
    })
}

// ----- Substrings -----

/// `Substring.Raw.bsize`: the byte length of the substring (`stopPos - startPos`, truncated).
#[lean_obj::lean_export("Substring.Raw.bsize", boxed)]
pub fn substring_raw_bsize(s: &SubstringRaw) -> Nat {
    s.stop_pos().byte_idx().sub(s.start_pos().byte_idx())
}

/// `String.toRawSubstring s`: all of `s`.
#[lean_obj::lean_export("String.toRawSubstring")]
pub fn string_to_raw_substring(s: LString) -> SubstringRaw {
    let end = PosRaw::mk(Nat::small(s.as_bytes().len()));
    SubstringRaw::mk(s, PosRaw::mk(Nat::small(0)), end)
}

/// `String.toRawSubstring'`: `String.toRawSubstring`, not inlined.
#[lean_obj::lean_export("String.toRawSubstring'")]
pub fn string_to_raw_substring_prime(s: LString) -> SubstringRaw {
    string_to_raw_substring(s)
}

// ----- Names -----

/// `Lean.Name.mkStr` (`@[export lean_name_mk_string]`).
#[lean_obj::lean_export("Lean.Name.mkStr", symbol = "lean_name_mk_string")]
pub fn name_mk_str(p: Name, s: LString) -> Name {
    Name::str(p, s)
}

/// `Lean.Name.mkNum` (`@[export lean_name_mk_numeral]`).
#[lean_obj::lean_export("Lean.Name.mkNum", symbol = "lean_name_mk_numeral")]
pub fn name_mk_num(p: Name, v: Nat) -> Name {
    Name::num(p, v)
}

/// `Lean.Name.str._override` (Init/Prelude.lean): the constructor Lean's compiler makes for `Name`'s
/// computed field `hash`, which `Name.str` computes as it builds the name.
#[lean_obj::lean_export("Lean.Name.str._override")]
pub fn name_str_override(p: Name, s: LString) -> Name {
    Name::str(p, s)
}

/// `Lean.Name.num._override` (Init/Prelude.lean): `Name.num` with its computed hash.
#[lean_obj::lean_export("Lean.Name.num._override")]
pub fn name_num_override(p: Name, v: Nat) -> Name {
    Name::num(p, v)
}

/// `Lean.Name.hash._override` (Init/Prelude.lean): the computed field `hash` of `Name`.
#[lean_obj::lean_export("Lean.Name.hash._override", boxed)]
pub fn name_hash_override(n: &Name) -> u64 {
    lean_types::derive::Hashable::hash(n)
}

/// `Lean.Name.mkSimple s`: `.str .anonymous s`.
#[lean_obj::lean_export("Lean.Name.mkSimple")]
pub fn name_mk_simple(s: LString) -> Name {
    Name::str(Name::anonymous(), s)
}

/// `Lean.Name.mkStr1`.
#[lean_obj::lean_export("Lean.Name.mkStr1")]
pub fn name_mk_str1(s1: LString) -> Name {
    Name::str(Name::anonymous(), s1)
}

/// `Lean.Name.mkStr2`.
#[lean_obj::lean_export("Lean.Name.mkStr2")]
pub fn name_mk_str2(s1: LString, s2: LString) -> Name {
    Name::str(name_mk_str1(s1), s2)
}

/// `Lean.Name.mkStr3`.
#[lean_obj::lean_export("Lean.Name.mkStr3")]
pub fn name_mk_str3(s1: LString, s2: LString, s3: LString) -> Name {
    Name::str(name_mk_str2(s1, s2), s3)
}

/// `Lean.Name.mkStr4`.
#[lean_obj::lean_export("Lean.Name.mkStr4")]
pub fn name_mk_str4(s1: LString, s2: LString, s3: LString, s4: LString) -> Name {
    Name::str(name_mk_str3(s1, s2, s3), s4)
}

/// `Lean.Name.mkStr5`.
#[lean_obj::lean_export("Lean.Name.mkStr5")]
pub fn name_mk_str5(s1: LString, s2: LString, s3: LString, s4: LString, s5: LString) -> Name {
    Name::str(name_mk_str4(s1, s2, s3, s4), s5)
}

/// `Lean.Name.mkStr6`.
#[lean_obj::lean_export("Lean.Name.mkStr6")]
pub fn name_mk_str6(
    s1: LString,
    s2: LString,
    s3: LString,
    s4: LString,
    s5: LString,
    s6: LString,
) -> Name {
    Name::str(name_mk_str5(s1, s2, s3, s4, s5), s6)
}

/// `Lean.Name.mkStr7`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Name.mkStr7")]
pub fn name_mk_str7(
    s1: LString,
    s2: LString,
    s3: LString,
    s4: LString,
    s5: LString,
    s6: LString,
    s7: LString,
) -> Name {
    Name::str(name_mk_str6(s1, s2, s3, s4, s5, s6), s7)
}

/// `Lean.Name.mkStr8`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Name.mkStr8")]
pub fn name_mk_str8(
    s1: LString,
    s2: LString,
    s3: LString,
    s4: LString,
    s5: LString,
    s6: LString,
    s7: LString,
    s8: LString,
) -> Name {
    Name::str(name_mk_str7(s1, s2, s3, s4, s5, s6, s7), s8)
}

/// `Lean.Name.appendCore n m`: `m`'s components after `n`'s, macro scopes ignored.
#[lean_obj::lean_export("Lean.Name.appendCore", boxed)]
pub fn name_append_core(n: &Name, m: Name) -> Name {
    match m.view() {
        NameView::Str { pre, str } => Name::str(name_append_core(n, pre.clone()), str.clone()),
        NameView::Num { pre, i } => Name::num(name_append_core(n, pre.clone()), i.clone()),
        _ => n.clone(),
    }
}

/// `Lean.Name.hasMacroScopes`: whether the last string component is `_hyg`.
#[lean_obj::lean_export("Lean.Name.hasMacroScopes", boxed)]
pub fn name_has_macro_scopes(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { str, .. } => return str.as_str() == "_hyg",
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `eraseMacroScopesAux` (private): the name before the `_@` component.
fn erase_macro_scopes_aux(n: &Name) -> Name {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str() == "_@" {
                    return pre.clone();
                }
                n = pre;
            }
            NameView::Num { pre, .. } => n = pre,
            _ => return Name::anonymous(),
        }
    }
}

/// `Lean.Name.eraseMacroScopes`.
#[lean_obj::lean_export("Lean.Name.eraseMacroScopes", boxed)]
pub fn name_erase_macro_scopes(n: &Name) -> Name {
    if name_has_macro_scopes(n) {
        erase_macro_scopes_aux(n)
    } else {
        n.clone()
    }
}

/// `simpMacroScopesAux` (private): the trailing numbers kept, the scopes before them erased.
fn simp_macro_scopes_aux(n: &Name) -> Name {
    match n.view() {
        NameView::Num { pre, i } => Name::num(simp_macro_scopes_aux(pre), i.clone()),
        _ => erase_macro_scopes_aux(n),
    }
}

/// `Lean.Name.simpMacroScopes`.
#[lean_obj::lean_export("Lean.Name.simpMacroScopes")]
pub fn name_simp_macro_scopes(n: Name) -> Name {
    if name_has_macro_scopes(&n) {
        simp_macro_scopes_aux(&n)
    } else {
        n
    }
}

/// `MacroScopesView`'s `Inhabited` default: every field empty.
fn default_view() -> MacroScopesView {
    MacroScopesView::mk(
        Name::anonymous(),
        Name::anonymous(),
        Name::anonymous(),
        List::nil(),
    )
}

/// Lean's `panic msg` for its report alone (the caller supplies the default afterwards).
pub(crate) fn panic_message(msg: &str) {
    let _ = lean_obj::lean_h::panic_fn_borrowed(&lean_obj::Obj::boxed(0), LString::new(msg));
}

/// Lean's `panic msg` (`panicCore`): the runtime reports `msg` and returns `default`.
fn panic_default<T: Value>(default: T, msg: &str) -> T {
    T::from_obj(lean_obj::lean_h::panic_fn_borrowed(
        default.as_obj(),
        LString::new(msg),
    ))
}

/// `assembleParts` (private): `parts` (a `List Name`, head first) appended to `acc` component
/// by component.
fn assemble_parts<'a>(parts: impl Iterator<Item = &'a Name>, acc: Name) -> Name {
    let mut acc = acc;
    for p in parts {
        acc = match p.view() {
            NameView::Str { str, .. } => Name::str(acc, str.clone()),
            NameView::Num { i, .. } => Name::num(acc, i.clone()),
            _ => return panic_default(Name::anonymous(), "Error: unreachable @ assembleParts"),
        };
    }
    acc
}

/// `extractImported` (private). `parts` is the `List Name` as a stack: its head is the last
/// element.
fn extract_imported(
    scps: List<Nat>,
    main_module: Name,
    n: &Name,
    mut parts: Vec<Name>,
) -> MacroScopesView {
    let mut n = n.clone();
    loop {
        let next = match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str() == "_@" {
                    let imported = assemble_parts(parts.iter().rev(), Name::anonymous());
                    return MacroScopesView::mk(pre.clone(), imported, main_module, scps);
                }
                pre.clone()
            }
            NameView::Num { pre, .. } => pre.clone(),
            _ => return panic_default(default_view(), "Error: unreachable @ extractImported"),
        };
        parts.push(n);
        n = next;
    }
}

/// `extractMainModule` (private), `parts` as in [`extract_imported`].
fn extract_main_module(scps: List<Nat>, n: &Name) -> MacroScopesView {
    let mut parts: Vec<Name> = Vec::new();
    let mut n = n.clone();
    loop {
        let next = match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str() == "_@" {
                    let ctx = assemble_parts(parts.iter().rev(), Name::anonymous());
                    return MacroScopesView::mk(pre.clone(), Name::anonymous(), ctx, scps);
                }
                pre.clone()
            }
            NameView::Num { .. } => {
                let main_module = assemble_parts(parts.iter().rev(), Name::anonymous());
                return extract_imported(scps, main_module, &n, Vec::new());
            }
            _ => return panic_default(default_view(), "Error: unreachable @ extractMainModule"),
        };
        parts.push(n);
        n = next;
    }
}

/// `extractMacroScopesAux` (private): the scopes (numbers after `_hyg`) collected, first last.
fn extract_macro_scopes_aux(n: &Name) -> MacroScopesView {
    let mut acc: List<Nat> = List::nil();
    let mut n = n;
    loop {
        match n.view() {
            NameView::Num { pre, i } => {
                acc = List::cons(i.clone(), acc);
                n = pre;
            }
            // the string is `_hyg`
            NameView::Str { pre, .. } => return extract_main_module(acc, pre),
            _ => {
                return panic_default(default_view(), "Error: unreachable @ extractMacroScopesAux");
            }
        }
    }
}

/// `Lean.extractMacroScopes n`: the view `addMacroScope` built `n` from.
#[lean_obj::lean_export("Lean.extractMacroScopes")]
pub fn extract_macro_scopes(n: Name) -> MacroScopesView {
    if name_has_macro_scopes(&n) {
        extract_macro_scopes_aux(&n)
    } else {
        MacroScopesView::mk(n, Name::anonymous(), Name::anonymous(), List::nil())
    }
}

/// `Lean.MacroScopesView.review`: the name a view stands for.
#[lean_obj::lean_export("Lean.MacroScopesView.review")]
pub fn macro_scopes_view_review(view: MacroScopesView) -> Name {
    if view.scopes().is_nil() {
        return view.name().clone();
    }
    let base = Name::str(view.name().clone(), S_AT.get().clone());
    let base = name_append_core(&base, view.imported().clone());
    let base = name_append_core(&base, view.ctx().clone());
    let base = Name::str(base, S_HYG.get().clone());
    view.scopes()
        .iter()
        .fold(base, |n, scp| Name::num(n, scp.clone()))
}

/// `Lean.addMacroScope ctx n scp`.
#[lean_obj::lean_export("Lean.addMacroScope")]
pub fn add_macro_scope(ctx: Name, n: Name, scp: Nat) -> Name {
    if name_has_macro_scopes(&n) {
        let view = extract_macro_scopes(n.clone());
        if *view.ctx() == ctx {
            Name::num(n, scp)
        } else {
            let imported = name_append_core(view.imported(), view.ctx().clone());
            let imported = view
                .scopes()
                .iter()
                .fold(imported, |n, s| Name::num(n, s.clone()));
            let view = view
                .with_imported(imported)
                .with_ctx(ctx)
                .with_scopes(List::cons(scp, List::nil()));
            macro_scopes_view_review(view)
        }
    } else {
        let base = name_append_core(&Name::str(n, S_AT.get().clone()), ctx);
        Name::num(Name::str(base, S_HYG.get().clone()), scp)
    }
}

/// `Lean.Name.append a b`: `b` after `a`, keeping the macro scopes of the one that has them.
#[lean_obj::lean_export("Lean.Name.append")]
pub fn name_append(a: Name, b: Name) -> Name {
    match (name_has_macro_scopes(&a), name_has_macro_scopes(&b)) {
        (true, true) => panic_default(
            Name::anonymous(),
            "Error: invalid `Name.append`, both arguments have macro scopes, consider using \
             `eraseMacroScopes`",
        ),
        (true, false) => {
            let view = extract_macro_scopes(a);
            let name = name_append_core(view.name(), b);
            macro_scopes_view_review(view.with_name(name))
        }
        (false, true) => {
            let view = extract_macro_scopes(b);
            let name = name_append_core(&a, view.name().clone());
            macro_scopes_view_review(view.with_name(name))
        }
        (false, false) => name_append_core(&a, b),
    }
}

// ----- Source positions -----

/// `Lean.SourceInfo.getPos? info canonicalOnly`.
#[lean_obj::lean_export("Lean.SourceInfo.getPos?", boxed)]
pub fn source_info_get_pos_q(info: &SourceInfo, canonical_only: bool) -> LOption<PosRaw> {
    match info.view() {
        SourceInfoView::Original { pos, .. } => LOption::some(pos.clone()),
        SourceInfoView::Synthetic { pos, canonical, .. } if canonical || !canonical_only => {
            LOption::some(pos.clone())
        }
        _ => LOption::none(),
    }
}

/// `Lean.SourceInfo.getTailPos? info canonicalOnly`.
#[lean_obj::lean_export("Lean.SourceInfo.getTailPos?", boxed)]
pub fn source_info_get_tail_pos_q(info: &SourceInfo, canonical_only: bool) -> LOption<PosRaw> {
    match info.view() {
        SourceInfoView::Original { end_pos, .. } => LOption::some(end_pos.clone()),
        SourceInfoView::Synthetic {
            end_pos, canonical, ..
        } if canonical || !canonical_only => LOption::some(end_pos.clone()),
        _ => LOption::none(),
    }
}

// ----- Syntax -----

/// `Lean.Syntax.node1`.
#[lean_obj::lean_export("Lean.Syntax.node1")]
pub fn syntax_node1(info: SourceInfo, kind: Name, a1: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1]))
}

/// `Lean.Syntax.node2`.
#[lean_obj::lean_export("Lean.Syntax.node2")]
pub fn syntax_node2(info: SourceInfo, kind: Name, a1: Syntax, a2: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2]))
}

/// `Lean.Syntax.node3`.
#[lean_obj::lean_export("Lean.Syntax.node3")]
pub fn syntax_node3(info: SourceInfo, kind: Name, a1: Syntax, a2: Syntax, a3: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2, a3]))
}

/// `Lean.Syntax.node4`.
#[lean_obj::lean_export("Lean.Syntax.node4")]
pub fn syntax_node4(
    info: SourceInfo,
    kind: Name,
    a1: Syntax,
    a2: Syntax,
    a3: Syntax,
    a4: Syntax,
) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2, a3, a4]))
}

/// `Lean.Syntax.node5`.
#[lean_obj::lean_export("Lean.Syntax.node5")]
pub fn syntax_node5(
    info: SourceInfo,
    kind: Name,
    a1: Syntax,
    a2: Syntax,
    a3: Syntax,
    a4: Syntax,
    a5: Syntax,
) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2, a3, a4, a5]))
}

/// `Lean.Syntax.node6`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Syntax.node6")]
pub fn syntax_node6(
    info: SourceInfo,
    kind: Name,
    a1: Syntax,
    a2: Syntax,
    a3: Syntax,
    a4: Syntax,
    a5: Syntax,
    a6: Syntax,
) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2, a3, a4, a5, a6]))
}

/// `Lean.Syntax.node7`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Syntax.node7")]
pub fn syntax_node7(
    info: SourceInfo,
    kind: Name,
    a1: Syntax,
    a2: Syntax,
    a3: Syntax,
    a4: Syntax,
    a5: Syntax,
    a6: Syntax,
    a7: Syntax,
) -> Syntax {
    Syntax::node(
        info,
        kind,
        LArray::from_vec(vec![a1, a2, a3, a4, a5, a6, a7]),
    )
}

/// `Lean.mkNode k args`: a node without source information.
#[lean_obj::lean_export("Lean.mkNode")]
pub fn mk_node(k: Name, args: LArray<Syntax>) -> TSyntax {
    TSyntax::mk(Syntax::node(SourceInfo::none(), k, args))
}

/// `Lean.mkNullNode args`.
#[lean_obj::lean_export("Lean.mkNullNode")]
pub fn mk_null_node(args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), null_kind(), args)
}

/// `Lean.Syntax.getKind`: a node's kind, and the pseudo kinds of the other syntax.
#[lean_obj::lean_export("Lean.Syntax.getKind")]
pub fn syntax_get_kind(stx: Syntax) -> Name {
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Atom { val, .. } => name_mk_simple(val.clone()),
        SyntaxView::Ident { .. } => ident_kind(),
        _ => MISSING_KIND.get().clone(),
    }
}

/// `Lean.Syntax.setKind`.
#[lean_obj::lean_export("Lean.Syntax.setKind")]
pub fn syntax_set_kind(stx: Syntax, k: Name) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, args, .. } => Syntax::node(info.clone(), k, args.clone()),
        _ => stx,
    }
}

/// `Lean.Syntax.isOfKind`.
#[lean_obj::lean_export("Lean.Syntax.isOfKind", boxed)]
pub fn syntax_is_of_kind(stx: Syntax, k: &Name) -> bool {
    syntax_get_kind(stx) == *k
}

/// `Lean.Syntax.getArg stx i`: the `i`th argument of a node, else `missing`.
#[lean_obj::lean_export("Lean.Syntax.getArg", boxed)]
pub fn syntax_get_arg(stx: &Syntax, i: &Nat) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => i
            .to_small()
            .and_then(|i| args.get(i))
            .cloned()
            .unwrap_or_else(Syntax::missing),
        _ => Syntax::missing(),
    }
}

/// `Lean.Syntax.getArgs`.
#[lean_obj::lean_export("Lean.Syntax.getArgs", boxed)]
pub fn syntax_get_args(stx: &Syntax) -> LArray<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.clone(),
        _ => LArray::new(),
    }
}

/// `Lean.Syntax.getNumArgs`.
#[lean_obj::lean_export("Lean.Syntax.getNumArgs", boxed)]
pub fn syntax_get_num_args(stx: &Syntax) -> Nat {
    match stx.view() {
        SyntaxView::Node { args, .. } => Nat::small(args.len()),
        _ => Nat::small(0),
    }
}

/// `Lean.Syntax.isNodeOf stx k n`.
fn syntax_is_node_of(stx: Syntax, k: &Name, n: &Nat) -> bool {
    let num = syntax_get_num_args(&stx);
    syntax_is_of_kind(stx, k) && num == *n
}

/// `Lean.Syntax.getOptional?`: the argument of a one-argument null node.
#[lean_obj::lean_export("Lean.Syntax.getOptional?", boxed)]
pub fn syntax_get_optional_q(stx: &Syntax) -> LOption<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if *kind == *NULL_KIND.get() && args.len() == 1 => {
            LOption::some(args.as_slice()[0].clone())
        }
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.isMissing`.
#[lean_obj::lean_export("Lean.Syntax.isMissing", boxed)]
pub fn syntax_is_missing(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Missing)
}

/// `Lean.Syntax.isIdent`.
#[lean_obj::lean_export("Lean.Syntax.isIdent", boxed)]
pub fn syntax_is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `Lean.Syntax.getId`: an identifier's name, else `anonymous`.
#[lean_obj::lean_export("Lean.Syntax.getId", boxed)]
pub fn syntax_get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    }
}

/// `Lean.Syntax.getInfo?`.
#[lean_obj::lean_export("Lean.Syntax.getInfo?", boxed)]
pub fn syntax_get_info_q(stx: &Syntax) -> LOption<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. }
        | SyntaxView::Ident { info, .. }
        | SyntaxView::Node { info, .. } => LOption::some(info.clone()),
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.getHeadInfo?`: the source information of the first token, or of the first node
/// that has some.
#[lean_obj::lean_export("Lean.Syntax.getHeadInfo?", boxed)]
pub fn syntax_get_head_info_q(stx: &Syntax) -> LOption<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => {
            LOption::some(info.clone())
        }
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                for a in args.iter() {
                    let r = syntax_get_head_info_q(a);
                    if r.get().is_some() {
                        return r;
                    }
                }
                LOption::none()
            } else {
                LOption::some(info.clone())
            }
        }
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.getHeadInfo`.
#[lean_obj::lean_export("Lean.Syntax.getHeadInfo", boxed)]
pub fn syntax_get_head_info(stx: &Syntax) -> SourceInfo {
    syntax_get_head_info_q(stx)
        .get()
        .cloned()
        .unwrap_or_else(SourceInfo::none)
}

/// `Lean.Syntax.getPos? stx canonicalOnly`.
#[lean_obj::lean_export("Lean.Syntax.getPos?", boxed)]
pub fn syntax_get_pos_q(stx: &Syntax, canonical_only: bool) -> LOption<PosRaw> {
    source_info_get_pos_q(&syntax_get_head_info(stx), canonical_only)
}

/// `Lean.Syntax.getTailPos? stx canonicalOnly`: the end of the last token, or of the last node
/// that has one.
#[lean_obj::lean_export("Lean.Syntax.getTailPos?", boxed)]
pub fn syntax_get_tail_pos_q(stx: &Syntax, canonical_only: bool) -> LOption<PosRaw> {
    let info = match stx.view() {
        SyntaxView::Atom { info, .. }
        | SyntaxView::Ident { info, .. }
        | SyntaxView::Node { info, .. } => info,
        _ => return LOption::none(),
    };
    let pos = source_info_get_tail_pos_q(info, canonical_only);
    if pos.get().is_some() {
        return pos;
    }
    if let SyntaxView::Node { args, .. } = stx.view() {
        for a in args.as_slice().iter().rev() {
            let r = syntax_get_tail_pos_q(a, canonical_only);
            if r.get().is_some() {
                return r;
            }
        }
    }
    LOption::none()
}

/// `Lean.SourceInfo.fromRef ref canonical`: synthetic source information spanning `ref`.
#[lean_obj::lean_export("Lean.SourceInfo.fromRef", boxed)]
pub fn source_info_from_ref(r: &Syntax, canonical: bool) -> SourceInfo {
    let span = |canonical_only: bool| match (
        syntax_get_pos_q(r, canonical_only).get(),
        syntax_get_tail_pos_q(r, canonical_only).get(),
    ) {
        (Some(pos), Some(tail)) => Some((pos.clone(), tail.clone())),
        _ => None,
    };
    let noncanonical = || match span(false) {
        Some((pos, tail)) => SourceInfo::synthetic(pos, tail, false),
        None => SourceInfo::none(),
    };
    if canonical {
        match span(true) {
            Some((pos, tail)) => SourceInfo::synthetic(pos, tail, true),
            None => noncanonical(),
        }
    } else {
        noncanonical()
    }
}

/// `Lean.mkAtom val`.
#[lean_obj::lean_export("Lean.mkAtom")]
pub fn mk_atom(val: LString) -> Syntax {
    Syntax::atom(SourceInfo::none(), val)
}

/// `Lean.mkAtomFrom src val canonical`.
#[lean_obj::lean_export("Lean.mkAtomFrom", boxed)]
pub fn mk_atom_from(src: &Syntax, val: LString, canonical: bool) -> Syntax {
    Syntax::atom(source_info_from_ref(src, canonical), val)
}

/// `Lean.replaceRef ref oldRef`: `ref` when it has a position, else `oldRef`.
#[lean_obj::lean_export("Lean.replaceRef", boxed)]
pub fn replace_ref(r: &Syntax, old_ref: &Syntax) -> Syntax {
    if syntax_get_pos_q(r, false).get().is_some() {
        r.clone()
    } else {
        old_ref.clone()
    }
}

/// `Lean.Syntax.matchesNull stx n`: a null node with `n` arguments.
#[lean_obj::lean_export("Lean.Syntax.matchesNull", boxed)]
pub fn syntax_matches_null(stx: Syntax, n: &Nat) -> bool {
    syntax_is_node_of(stx, NULL_KIND.get(), n)
}

/// `Lean.Syntax.matchesIdent stx id`: an identifier for `id`, macro scopes ignored.
#[lean_obj::lean_export("Lean.Syntax.matchesIdent", boxed)]
pub fn syntax_matches_ident(stx: &Syntax, id: &Name) -> bool {
    syntax_is_ident(stx)
        && name_erase_macro_scopes(&syntax_get_id(stx)) == name_erase_macro_scopes(id)
}

// ----- Instances -----

/// `Lean.instInhabitedName`: `⟨Name.anonymous⟩`.
#[lean_obj::lean_export("Lean.instInhabitedName", module = "Init.Prelude")]
pub fn inst_inhabited_name() -> Inhabited<Name> {
    Inhabited::mk(Name::anonymous())
}

/// `Lean.instInhabitedSyntax`: `⟨Syntax.missing⟩`.
#[lean_obj::lean_export("Lean.instInhabitedSyntax", module = "Init.Prelude")]
pub fn inst_inhabited_syntax() -> Inhabited<Syntax> {
    Inhabited::mk(Syntax::missing())
}

/// `panic msg`: `panicCore msg` (`lean_panic_fn`), the instance's default its value.
#[lean_obj::lean_export("panic", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn panic(inst: &Inhabited<lean_obj::Obj>, msg: LString) -> lean_obj::Obj {
    lean_obj::lean_h::panic_fn_borrowed(inst.as_obj(), msg)
}

static BYTE_ARRAY_EMPTY: LeanLazy<lean_types::ByteArray> =
    LeanLazy::new(|| lean_types::ByteArray::from_obj(lean_obj::LByteArray::new().into_obj()));

/// `ByteArray.empty`: `ByteArray.emptyWithCapacity 0`.
#[lean_obj::lean_export("ByteArray.empty", module = "Init.Prelude")]
pub fn byte_array_empty() -> lean_types::ByteArray {
    BYTE_ARRAY_EMPTY.get().clone()
}

// ----- Monadic helpers: `withRef`, `MacroM`'s methods -----

/// `bind x k` with a `Monad` instance (its erased type arguments boxed, as compiled code passes
/// them).
pub(crate) fn monad_bind(
    inst: &Monad<lean_obj::Obj>,
    x: lean_obj::Obj,
    k: lean_obj::closure::Closure,
) -> lean_obj::Obj {
    let bind = inst.to_bind().bind();
    lean_obj::closure::Closure::cast_ref(bind).apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k.into_obj(),
    )
}

/// `pure a` with a `Monad` instance.
pub(crate) fn monad_pure(inst: &Monad<lean_obj::Obj>, a: lean_obj::Obj) -> lean_obj::Obj {
    let pure = inst.to_applicative().to_pure().pure();
    lean_obj::closure::Closure::cast_ref(pure).apply2(lean_obj::Obj::boxed(0), a)
}

/// `Lean.withRef ref x`: `x` under `ref`, or under the current reference when `ref` has no
/// position (`replaceRef`).
#[lean_obj::lean_export("Lean.withRef", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_ref(
    inst: Monad<lean_obj::Obj>,
    inst_ref: MonadRef<lean_obj::Obj>,
    r: Syntax,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let get_ref = inst_ref.get_ref().clone();
    let caps = vec![inst_ref.into_obj(), r.into_obj(), x];
    let k = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
        let old = Syntax::from_obj(args.remove(0));
        let r = replace_ref(Syntax::cast_ref(&c[1]), &old);
        let with_ref = MonadRef::<lean_obj::Obj>::cast_ref(&c[0]).with_ref();
        lean_obj::closure::Closure::cast_ref(with_ref).apply3(
            lean_obj::Obj::boxed(0),
            r.into_obj(),
            c[2].clone(),
        )
    });
    monad_bind(&inst, get_ref, k)
}

/// `Lean.withRef? ref? x`.
#[lean_obj::lean_export("Lean.withRef?", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_ref_q(
    inst: Monad<lean_obj::Obj>,
    inst_ref: MonadRef<lean_obj::Obj>,
    r: LOption<Syntax>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    match r.get() {
        Some(r) => with_ref(inst, inst_ref, r.clone(), x),
        None => x,
    }
}

/// The context's methods (`getMethods`: `unsafeCast ctx.methods`).
fn macro_methods(ctx: &MacroContext) -> &Methods {
    Methods::cast_ref(ctx.methods())
}

/// A `MacroM` method's result.
fn macro_result<T: Value>(o: lean_obj::Obj) -> EStateResult<MacroException, MacroState, T> {
    EStateResult::from_obj(o)
}

/// `Lean.Macro.expandMacro? stx`: the methods' `expandMacro?`.
#[lean_obj::lean_export("Lean.Macro.expandMacro?", boxed)]
pub fn macro_expand_macro_q(
    stx: Syntax,
    ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, LOption<Syntax>> {
    let f = macro_methods(ctx).expand_macro_q();
    macro_result(lean_obj::closure::Closure::cast_ref(f).apply3(
        stx.into_obj(),
        ctx.clone().into_obj(),
        s.into_obj(),
    ))
}

/// `Lean.Macro.getCurrNamespace`: the methods' `getCurrNamespace`.
#[lean_obj::lean_export("Lean.Macro.getCurrNamespace", boxed)]
pub fn macro_get_curr_namespace(
    ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, Name> {
    let f = macro_methods(ctx).get_curr_namespace();
    macro_result(
        lean_obj::closure::Closure::cast_ref(f).apply2(ctx.clone().into_obj(), s.into_obj()),
    )
}

/// `Lean.Macro.hasDecl declName`: the methods' `hasDecl`.
#[lean_obj::lean_export("Lean.Macro.hasDecl", boxed)]
pub fn macro_has_decl(
    decl_name: Name,
    ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, lean_types::Boxed<bool>> {
    let f = macro_methods(ctx).has_decl();
    macro_result(lean_obj::closure::Closure::cast_ref(f).apply3(
        decl_name.into_obj(),
        ctx.clone().into_obj(),
        s.into_obj(),
    ))
}

/// `Lean.Macro.resolveGlobalName n`: the methods' `resolveGlobalName`.
#[lean_obj::lean_export("Lean.Macro.resolveGlobalName", boxed)]
pub fn macro_resolve_global_name(
    n: Name,
    ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, List<lean_types::Prod<Name, List<LString>>>> {
    let f = macro_methods(ctx).resolve_global_name();
    macro_result(lean_obj::closure::Closure::cast_ref(f).apply3(
        n.into_obj(),
        ctx.clone().into_obj(),
        s.into_obj(),
    ))
}

/// `Lean.Macro.throwUnsupported`: `throw Exception.unsupportedSyntax`.
#[lean_obj::lean_export("Lean.Macro.throwUnsupported", erased = [0], boxed, red_arg(x2))]
pub fn macro_throw_unsupported(
    _ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, lean_obj::Obj> {
    EStateResult::error(MacroException::unsupported_syntax(), s)
}

/// `instInhabitedOfMonad`: `default := pure default`.
#[lean_obj::lean_export("instInhabitedOfMonad", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_inhabited_of_monad(
    inst: Monad<lean_obj::Obj>,
    inst_a: Inhabited<lean_obj::Obj>,
) -> Inhabited<lean_obj::Obj> {
    Inhabited::from_obj(monad_pure(&inst, inst_a.into_obj()))
}

/// `List.lengthTRAux as n`: `n` plus the length of `as`.
#[lean_obj::lean_export("List.lengthTRAux", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn list_length_tr_aux(as_: &List<lean_obj::Obj>, n: Nat) -> Nat {
    n.add(&Nat::from_u64(as_.iter().count() as u64))
}

// ----- Compiled lambdas of Init.Prelude's instances (untyped, as compiled lambdas are) -----

/// `ok a s` of `MacroM`/`EStateM`.
fn estate_ok(a: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    EStateResult::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(a, s).into_obj()
}

/// `Macro.instInhabitedMethods.default`'s `expandMacro? _ := pure none` (`_lam_0`).
#[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default._lam_0", boxed)]
pub fn macro_default_expand_macro_q_lam(
    _stx: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(lean_types::Option::<lean_obj::Obj>::none().into_obj(), s)
}

/// Its `getCurrNamespace := pure .anonymous` (`_lam_1`).
#[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default._lam_1", boxed)]
pub fn macro_default_get_curr_namespace_lam(
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(Name::anonymous().into_obj(), s)
}

/// Its `hasDecl _ := pure false` (`_lam_2`).
#[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default._lam_2", boxed)]
pub fn macro_default_has_decl_lam(
    _n: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(lean_types::Boxed::new(false).into_obj(), s)
}

/// Its `resolveNamespace _ := pure []` (`_lam_3`).
#[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default._lam_3", boxed)]
pub fn macro_default_resolve_lam(
    _n: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(List::<lean_obj::Obj>::nil().into_obj(), s)
}

/// Its `resolveGlobalName _ := pure []` (`_lam_4`).
#[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default._lam_4", boxed)]
pub fn macro_default_resolve_global_name_lam(
    n: &lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    macro_default_resolve_lam(n, ctx, s)
}

/// `Macro.instMonadQuotationMacroM`'s `getCurrMacroScope` (`_lam_0`): the context's scope.
#[lean_obj::lean_export("Lean.Macro.instMonadQuotationMacroM._lam_0", boxed)]
pub fn macro_get_curr_macro_scope_lam(ctx: &lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    estate_ok(
        MacroContext::cast_ref(ctx)
            .curr_macro_scope()
            .clone()
            .into_obj(),
        s,
    )
}

/// Its `getContext` (`_lam_1`): the context's quotation context.
#[lean_obj::lean_export("Lean.Macro.instMonadQuotationMacroM._lam_1", boxed)]
pub fn macro_get_context_lam(ctx: &lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    estate_ok(
        MacroContext::cast_ref(ctx)
            .quot_context()
            .clone()
            .into_obj(),
        s,
    )
}

/// `Macro.instMonadRefMacroM`'s `getRef` (`_lam_0`): the context's reference.
#[lean_obj::lean_export("Lean.Macro.instMonadRefMacroM._lam_0", boxed)]
pub fn macro_get_ref_lam(
    ctx: &lean_obj::Obj,
    _unit: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(MacroContext::cast_ref(ctx).r#ref().clone().into_obj(), s)
}

/// Its `withRef ref x` (`_lam_1`): `x` under the context with `ref` (already replaced).
#[lean_obj::lean_export("Lean.Macro.instMonadRefMacroM._lam_1", erased = [0], boxed)]
pub fn macro_with_ref_lam(
    r: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let c = MacroContext::cast_ref(ctx);
    let ctx = MacroContext::mk(
        c.methods().clone(),
        c.quot_context().clone(),
        c.curr_macro_scope().clone(),
        c.curr_rec_depth().clone(),
        c.max_rec_depth().clone(),
        Syntax::from_obj(r),
    );
    lean_obj::closure::Closure::cast_ref(&x).apply2(ctx.into_obj(), s)
}

/// `PrettyPrinter.instMonadQuotationUnexpandM`'s `withFreshMacroScope x` (`_lam_1`): `x` itself
/// (`UnexpandM` has no scopes), applied to the reference and the state.
#[lean_obj::lean_export("Lean.PrettyPrinter.instMonadQuotationUnexpandM._lam_1", erased = [0], boxed)]
pub fn unexpand_with_fresh_macro_scope_lam(
    x: lean_obj::Obj,
    r: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&x).apply2(r.clone(), s)
}

/// Its `withRef ref x` (`_lam_0`): `x` under the new reference.
#[lean_obj::lean_export("Lean.PrettyPrinter.instMonadQuotationUnexpandM._lam_0", erased = [0], boxed)]
pub fn unexpand_with_ref_lam(
    r: lean_obj::Obj,
    x: lean_obj::Obj,
    _old: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&x).apply2(r, s)
}

/// `instMinNat`'s `min` (`_lam_0`).
#[lean_obj::lean_export("instMinNat._lam_0", boxed)]
pub fn inst_min_nat_lam(a: &lean_obj::Obj, b: &lean_obj::Obj) -> lean_obj::Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lean.SourceInfo.getTrailing? info`: an original's trailing whitespace.
#[lean_obj::lean_export("Lean.SourceInfo.getTrailing?", boxed)]
pub fn source_info_get_trailing_q(info: &SourceInfo) -> LOption<SubstringRaw> {
    match info.view() {
        SourceInfoView::Original { trailing, .. } => LOption::some(trailing.clone()),
        _ => LOption::none(),
    }
}

/// `withTheReader ρ f x`: the instance's `withReader f x` (a `MonadWithReaderOf` is its function).
#[lean_obj::lean_export("withTheReader", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn with_the_reader(
    inst: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>,
    f: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply3(lean_obj::Obj::boxed(0), f, x)
}

/// `getHeadInfo?.loop args i` (private): the first head information of `args[i:]`.
#[lean_obj::lean_export("_private.Init.Prelude.0.Lean.Syntax.getHeadInfo?.loop", boxed)]
pub fn syntax_get_head_info_q_loop(args: &LArray<Syntax>, i: Nat) -> LOption<SourceInfo> {
    let start = i.to_u64().map_or(usize::MAX, |i| i as usize);
    for a in args.as_slice().iter().skip(start) {
        let r = syntax_get_head_info_q(a);
        if r.get().is_some() {
            return r;
        }
    }
    LOption::none()
}

/// `getTailPos?.loop canonicalOnly args i` (private): the first tail position of `args`, read
/// from the end, skipping its last `i`.
#[lean_obj::lean_export("_private.Init.Prelude.0.Lean.Syntax.getTailPos?.loop", boxed)]
pub fn syntax_get_tail_pos_q_loop(
    canonical_only: bool,
    args: &LArray<Syntax>,
    i: Nat,
) -> LOption<PosRaw> {
    let skip = i.to_u64().map_or(usize::MAX, |i| i as usize);
    for a in args.as_slice().iter().rev().skip(skip) {
        let r = syntax_get_tail_pos_q(a, canonical_only);
        if r.get().is_some() {
            return r;
        }
    }
    LOption::none()
}

// ---- Instance builders (the bootstrap closure's instance dictionaries) ----
//
// Init.Prelude's instances over other instances (`[Monad m] : Monad (ReaderT ρ m)`, ...), as the
// compiled code builds them: each dictionary is a structure of paps of the instance's lambdas,
// which are ported functions (generated, or below), never Rust closures, so a dictionary stays
// saveable in an import image.

lean_obj::import! {
    pap fn p_reader_map(functor: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
    pap fn p_reader_map_const(functor: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
    pap fn p_reader_seq(seq: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
    pap fn p_reader_seq_left(seq_left: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
    pap fn p_reader_seq_right(seq_right: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
    pap fn p_reader_pure(e1: lean_obj::Obj, e2: lean_obj::Obj, monad: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_pure___boxed" / 6;
    pap fn p_reader_bind(e1: lean_obj::Obj, e2: lean_obj::Obj, monad: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn p_beq_of_dec_eq(dec_eq: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instBEqOfDecidableEq___redArg___lam__0___boxed" / 3;
    pap fn p_estate_map(e1: lean_obj::Obj, e2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_map" / 7;
    pap fn p_estate_pure(e1: lean_obj::Obj, e2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_pure" / 5;
    pap fn p_estate_seq_right(e1: lean_obj::Obj, e2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_seqRight" / 7;
    pap fn p_estate_bind(e1: lean_obj::Obj, e2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_bind" / 7;
    pap fn p_quot_lam_0(with_fresh: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg___lam__0" / 3;
    pap fn p_quot_lam_1(monad_map: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg___lam__1" / 4;
    pap fn p_ref_lam_0(with_ref: lean_obj::Obj, stx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instMonadRefOfMonadLiftOfMonadFunctor___redArg___lam__0" / 4;
    pap fn p_ref_lam_1(with_ref: lean_obj::Obj, monad_map: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instMonadRefOfMonadLiftOfMonadFunctor___redArg___lam__1" / 5;
}

// spec 036 FR4: Lean 4.35 split `___redArg` on `ReaderT.instMonad{Functor,Lift}` and
// `EStateM.instMonad`; on <= v4.34 their compiled lambdas have no `___redArg` segment.

lean_obj::import! {
    pap fn p_reader_monad_map() -> lean_obj::closure::Closure = "l_ReaderT_instMonadFunctor___redArg___lam__0" / 4;
    pap fn p_reader_monad_lift() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    pap fn p_estate_map_const() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__0" / 5;
    pap fn p_estate_seq() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__1" / 5;
    pap fn p_estate_seq_left() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__2" / 5;
}

/// An erased argument (`◾`).
fn erased() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// Field `i` of a dictionary (a structure object).
fn field(o: &lean_obj::Obj, i: usize) -> lean_obj::Obj {
    o.ctor()
        .unwrap_or_else(|| panic!("a dictionary: {o:?}"))
        .field(i)
        .clone()
}

/// `f ◾ x`.
fn app_e1(f: &lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(f).apply2(erased(), x)
}

/// A dictionary: a constructor object of tag 0 over `fields`.
fn dict<const N: usize>(fields: [lean_obj::Obj; N]) -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, fields, 0).finish()
}

/// `ReaderT`'s `Functor` over the monad's own `functor`: `map` and `mapConst` pass the context on.
fn reader_functor(functor: lean_obj::Obj) -> lean_obj::Obj {
    dict([
        p_reader_map(functor.clone()).into_obj(),
        p_reader_map_const(functor).into_obj(),
    ])
}

/// `ReaderT.instApplicativeOfMonad` over `monad` (`_redArg`): `pure` and the `seq` family pass
/// the context on (`toFunctor`, `toPure`, `toSeq`, `toSeqLeft`, `toSeqRight`).
fn reader_applicative(monad: &lean_obj::Obj) -> lean_obj::Obj {
    let app = field(monad, 0);
    dict([
        reader_functor(field(&app, 0)),
        p_reader_pure(erased(), erased(), monad.clone()).into_obj(),
        p_reader_seq(field(&app, 2)).into_obj(),
        p_reader_seq_left(field(&app, 3)).into_obj(),
        p_reader_seq_right(field(&app, 4)).into_obj(),
    ])
}

/// `ReaderT.instFunctorOfMonad` (`[Monad m] : Functor (ReaderT ρ m)`, untyped).
#[lean_obj::lean_export("ReaderT.instFunctorOfMonad", erased = [0, 1], red_arg(x2))]
pub fn reader_t_inst_functor_of_monad(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_types::init::prelude::Functor<lean_obj::Obj> {
    Value::from_obj(reader_functor(field(&field(monad.as_obj(), 0), 0)))
}

/// `ReaderT.instApplicativeOfMonad` (`[Monad m] : Applicative (ReaderT ρ m)`, untyped).
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad", erased = [0, 1])]
pub fn reader_t_inst_applicative_of_monad(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_types::init::prelude::Applicative<lean_obj::Obj> {
    Value::from_obj(reader_applicative(monad.as_obj()))
}

/// `ReaderT.instMonad` over `monad` (untyped): its applicative and
/// `ReaderT.bind`.
fn reader_monad(monad: lean_obj::Obj) -> lean_obj::Obj {
    dict([
        reader_applicative(&monad),
        p_reader_bind(erased(), erased(), monad).into_obj(),
    ])
}

/// `ReaderT.instMonadFunctor` (`MonadFunctor m (ReaderT ρ m)`, untyped): its `monadMap`.
#[lean_obj::lean_export("ReaderT.instMonadFunctor", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn reader_t_inst_monad_functor() -> lean_types::init::prelude::MonadFunctor<lean_obj::Obj> {
    Value::from_obj(p_reader_monad_map().into_obj())
}

/// `ReaderT.instMonadLift` (`MonadLift m (ReaderT ρ m)`, untyped): its `monadLift`.
#[lean_obj::lean_export("ReaderT.instMonadLift", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn reader_t_inst_monad_lift() -> lean_types::init::prelude::MonadLift<lean_obj::Obj> {
    Value::from_obj(p_reader_monad_lift().into_obj())
}

/// `instBEqOfDecidableEq` (`[DecidableEq α] : BEq α`, untyped): `beq a b := decide (a = b)`.
#[lean_obj::lean_export("instBEqOfDecidableEq", erased = [0], red_arg(x1))]
pub fn inst_beq_of_decidable_eq(
    dec_eq: lean_obj::Obj,
) -> lean_types::init::prelude::BEq<lean_obj::Obj> {
    Value::from_obj(p_beq_of_dec_eq(dec_eq).into_obj())
}

/// `EStateM.instMonad` (untyped): `EStateM.map`, `pure`, `seqRight` and `bind`, with the
/// instance's `mapConst`, `seq` and `seqLeft` lambdas.
#[lean_obj::lean_export("EStateM.instMonad", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn e_state_m_inst_monad() -> lean_types::init::prelude::Monad<lean_obj::Obj> {
    let functor = dict([
        p_estate_map(erased(), erased()).into_obj(),
        p_estate_map_const().into_obj(),
    ]);
    let applicative = dict([
        functor,
        p_estate_pure(erased(), erased()).into_obj(),
        p_estate_seq().into_obj(),
        p_estate_seq_left().into_obj(),
        p_estate_seq_right(erased(), erased()).into_obj(),
    ]);
    Value::from_obj(dict([
        applicative,
        p_estate_bind(erased(), erased()).into_obj(),
    ]))
}

/// `instMonadQuotationOfMonadFunctorOfMonadLift` (`[MonadFunctor m n] [MonadLift m n]
/// [MonadQuotation m] : MonadQuotation n`, `_redArg`, untyped): the `MonadRef` part lifted, the
/// scope and context lifted, `withFreshMacroScope` through `monadMap`.
fn monad_quotation(
    monad_map: lean_obj::Obj,
    monad_lift: lean_obj::Obj,
    quot: lean_obj::Obj,
) -> lean_obj::Obj {
    let with_fresh = p_quot_lam_0(field(&quot, 3)).into_obj();
    dict([
        inst_monad_ref_of_monad_lift_of_monad_functor(
            monad_lift.clone(),
            monad_map.clone(),
            field(&quot, 0),
        ),
        app_e1(&monad_lift, field(&quot, 1)),
        app_e1(&monad_lift, field(&quot, 2)),
        p_quot_lam_1(monad_map, with_fresh).into_obj(),
    ])
}

/// `instMonadQuotationOfMonadFunctorOfMonadLift`'s `withFreshMacroScope` step (`_redArg._lam_0
/// withFresh x`, untyped): `withFreshMacroScope x`.
#[lean_obj::lean_export("Lean.instMonadQuotationOfMonadFunctorOfMonadLift._redArg._lam_0", erased = [1])]
pub fn inst_monad_quotation_lam_0(with_fresh: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    app_e1(&with_fresh, x)
}

/// `instMonadQuotationOfMonadFunctorOfMonadLift`'s lifted step (`_redArg._lam_1 monadMap k x`,
/// untyped): `monadMap k x`.
#[lean_obj::lean_export("Lean.instMonadQuotationOfMonadFunctorOfMonadLift._redArg._lam_1", erased = [2])]
pub fn inst_monad_quotation_lam_1(
    monad_map: lean_obj::Obj,
    k: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&monad_map).apply3(erased(), k, x)
}

/// `instMonadRefOfMonadLiftOfMonadFunctor` (`[MonadLift m n] [MonadFunctor m n] [MonadRef m] :
/// MonadRef n`, `_redArg`, untyped): `getRef` lifted, `withRef ref x` through `monadMap`.
#[lean_obj::lean_export("Lean.instMonadRefOfMonadLiftOfMonadFunctor._redArg")]
pub fn inst_monad_ref_of_monad_lift_of_monad_functor(
    monad_lift: lean_obj::Obj,
    monad_map: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    let get_ref = app_e1(&monad_lift, field(&r, 0));
    dict([get_ref, p_ref_lam_1(field(&r, 1), monad_map).into_obj()])
}

/// `instMonadRefOfMonadLiftOfMonadFunctor`'s inner step (`_redArg._lam_0 withRef ref x`, untyped):
/// `withRef ref x`.
#[lean_obj::lean_export("Lean.instMonadRefOfMonadLiftOfMonadFunctor._redArg._lam_0", erased = [2])]
pub fn inst_monad_ref_lam_0(
    with_ref: lean_obj::Obj,
    stx: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&with_ref).apply3(erased(), stx, x)
}

/// `instMonadRefOfMonadLiftOfMonadFunctor`'s `withRef` (`_redArg._lam_1 withRef monadMap ref x`,
/// untyped): `monadMap (withRef ref) x`.
#[lean_obj::lean_export("Lean.instMonadRefOfMonadLiftOfMonadFunctor._redArg._lam_1", erased = [2])]
pub fn inst_monad_ref_lam_1(
    with_ref: lean_obj::Obj,
    monad_map: lean_obj::Obj,
    stx: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let k = p_ref_lam_0(with_ref, stx).into_obj();
    lean_obj::closure::Closure::cast_ref(&monad_map).apply3(erased(), k, x)
}

/// `ReaderT.instApplicativeOfMonad._redArg` (untyped).
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg")]
pub fn reader_t_inst_applicative_of_monad_red_arg(monad: lean_obj::Obj) -> lean_obj::Obj {
    reader_applicative(&monad)
}

/// `ReaderT.instMonad._redArg` (untyped).
#[lean_obj::lean_export("ReaderT.instMonad._redArg")]
pub fn reader_t_inst_monad_red_arg(monad: lean_obj::Obj) -> lean_obj::Obj {
    reader_monad(monad)
}

/// `ReaderT.instMonad` (`[Monad m] : Monad (ReaderT ρ m)`): its applicative and `ReaderT.bind`.
#[lean_obj::lean_export("ReaderT.instMonad", erased = [0, 1])]
pub fn reader_t_inst_monad(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_types::init::prelude::Monad<lean_obj::Obj> {
    Value::from_obj(reader_monad(monad.into_obj()))
}

/// `instMonadQuotationOfMonadFunctorOfMonadLift` (`[MonadFunctor m n] [MonadLift m n]
/// [MonadQuotation m] : MonadQuotation n`).
#[lean_obj::lean_export("Lean.instMonadQuotationOfMonadFunctorOfMonadLift", erased = [0, 1])]
pub fn inst_monad_quotation_of_monad_functor_of_monad_lift(
    monad_map: lean_types::init::prelude::MonadFunctor<lean_obj::Obj>,
    monad_lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    quot: lean_types::init::prelude::MonadQuotation<lean_obj::Obj>,
) -> lean_types::init::prelude::MonadQuotation<lean_obj::Obj> {
    Value::from_obj(monad_quotation(
        monad_map.into_obj(),
        monad_lift.into_obj(),
        quot.into_obj(),
    ))
}

/// `instMonadQuotationOfMonadFunctorOfMonadLift._redArg` (untyped).
#[lean_obj::lean_export("Lean.instMonadQuotationOfMonadFunctorOfMonadLift._redArg")]
pub fn inst_monad_quotation_of_monad_functor_of_monad_lift_red_arg(
    monad_map: lean_obj::Obj,
    monad_lift: lean_obj::Obj,
    quot: lean_obj::Obj,
) -> lean_obj::Obj {
    monad_quotation(monad_map, monad_lift, quot)
}

lean_obj::import! {
    pap fn p_reader_bind_lam_0(f: lean_obj::Obj, r: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___redArg___lam__0___boxed" / 3;
}

/// `ReaderT.pure a := fun _ => pure a` (`[Monad m]`).
#[lean_obj::lean_export("ReaderT.pure", erased = [0, 1, 3], boxed)]
pub fn reader_t_pure(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    a: lean_obj::Obj,
    _r: &lean_obj::Obj,
) -> lean_obj::Obj {
    reader_t_pure_red_arg(monad.into_obj(), a)
}

/// `ReaderT.pure._redArg monad a` (untyped).
#[lean_obj::lean_export("ReaderT.pure._redArg")]
pub fn reader_t_pure_red_arg(monad: lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    app_e1(&field(&field(&monad, 0), 1), a)
}

/// `ReaderT.bind x f := fun r => x r >>= fun a => f a r` (`[Monad m]`).
#[lean_obj::lean_export("ReaderT.bind", erased = [0, 1, 3, 4], boxed)]
pub fn reader_t_bind(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    x: lean_obj::Obj,
    f: lean_obj::Obj,
    r: &lean_obj::Obj,
) -> lean_obj::Obj {
    reader_t_bind_red_arg(monad.into_obj(), x, f, r)
}

/// `ReaderT.bind._redArg monad x f r` (untyped).
#[lean_obj::lean_export("ReaderT.bind._redArg", boxed)]
pub fn reader_t_bind_red_arg(
    monad: lean_obj::Obj,
    x: lean_obj::Obj,
    f: lean_obj::Obj,
    r: &lean_obj::Obj,
) -> lean_obj::Obj {
    let k = p_reader_bind_lam_0(f, r.clone()).into_obj();
    let xr = lean_obj::closure::Closure::cast_ref(&x).apply1(r.clone());
    lean_obj::closure::Closure::cast_ref(&field(&monad, 1)).apply(vec![erased(), erased(), xr, k])
}

/// `ReaderT.bind`'s continuation (`_redArg._lam_0 f r a`, untyped): `f a r`.
#[lean_obj::lean_export("ReaderT.bind._redArg._lam_0", boxed)]
pub fn reader_t_bind_lam_0(f: lean_obj::Obj, r: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&f).apply2(a, r.clone())
}

/// `EStateM.Result.ok a s`, untyped.
fn estate_ok_obj(a: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [a, s], 0).finish()
}

/// `x s`, split: `Ok((a, s))` for `.ok a s`, `Err(r)` (the result itself) for `.error e s`.
fn estate_run(
    x: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> Result<(lean_obj::Obj, lean_obj::Obj), lean_obj::Obj> {
    let r = lean_obj::closure::Closure::cast_ref(x).apply1(s);
    let c = r.ctor().expect("an EStateM.Result");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// `EStateM.pure a s := .ok a s` (untyped).
#[lean_obj::lean_export("EStateM.pure", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn e_state_m_pure(a: lean_obj::Obj, s: lean_obj::Obj) -> EStateResult3 {
    Value::from_obj(estate_ok_obj(a, s))
}

/// An `EStateM.Result` over untyped values.
type EStateResult3 = lean_types::init::prelude::Result<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>;

/// `EStateM.map f x s` (untyped): `.ok (f a) s'` when `x s` is `.ok a s'`, else its error.
#[lean_obj::lean_export("EStateM.map", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn e_state_m_map(f: lean_obj::Obj, x: lean_obj::Obj, s: lean_obj::Obj) -> EStateResult3 {
    Value::from_obj(match estate_run(&x, s) {
        Ok((a, s)) => estate_ok_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(a), s),
        Err(r) => r,
    })
}

/// `EStateM.seqRight x y s` (untyped): `y () s'` when `x s` is `.ok _ s'`, else its error.
#[lean_obj::lean_export("EStateM.seqRight", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn e_state_m_seq_right(x: lean_obj::Obj, y: lean_obj::Obj, s: lean_obj::Obj) -> EStateResult3 {
    Value::from_obj(match estate_run(&x, s) {
        Ok((_, s)) => lean_obj::closure::Closure::cast_ref(&y).apply2(lean_obj::Obj::boxed(0), s),
        Err(r) => r,
    })
}

/// `EStateM.bind x f s` (untyped): `f a s'` when `x s` is `.ok a s'`, else its error.
#[lean_obj::lean_export("EStateM.bind", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn e_state_m_bind(x: lean_obj::Obj, f: lean_obj::Obj, s: lean_obj::Obj) -> EStateResult3 {
    Value::from_obj(match estate_run(&x, s) {
        Ok((a, s)) => lean_obj::closure::Closure::cast_ref(&f).apply2(a, s),
        Err(r) => r,
    })
}

// ---- spec 002 FR28: the prelude functions slean's Rust calls (until now through forwarders) ----

/// `id a`.
#[lean_obj::lean_export("id", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn id(a: &lean_obj::Obj) -> lean_obj::Obj {
    a.clone()
}

/// `Function.const β a b`: `a`.
#[lean_obj::lean_export("Function.const", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn function_const(a: &lean_obj::Obj, _b: &lean_obj::Obj) -> lean_obj::Obj {
    a.clone()
}

/// `Function.comp f g x`: `f (g x)`.
#[lean_obj::lean_export("Function.comp", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn function_comp(f: lean_obj::Obj, g: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    let gx = Closure::cast_ref(&g).apply1(x);
    Closure::cast_ref(&f).apply1(gx)
}

/// `EStateM.get s`: `Result.ok s s`.
#[lean_obj::lean_export("EStateM.get", erased = [0, 1], red_arg(x2))]
pub fn estate_m_get(s: lean_obj::Obj) -> EStateResult<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj> {
    EStateResult::ok(s.clone(), s)
}

/// `ReaderT.read r`: `pure r` in the base monad.
#[lean_obj::lean_export("ReaderT.read", erased = [0, 1], boxed, red_arg(x2, x3 borrowed), red_arg_boxed)]
pub fn reader_t_read(monad: Monad<lean_obj::Obj>, r: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    let pure = monad.to_applicative().to_pure().pure().clone();
    Closure::cast_ref(&pure).apply2(lean_obj::Obj::boxed(0), r.clone())
}

/// `liftM x` (`monadLift`): the `MonadLiftT` instance (its one field, `monadLift`) applied.
#[lean_obj::lean_export("liftM", erased = [0, 1, 3], red_arg(x2, x4))]
pub fn lift_m(
    inst: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    Closure::cast_ref(inst.as_obj()).apply2(lean_obj::Obj::boxed(0), x)
}

/// `instMonadLiftT m`: `⟨fun x => x⟩`.
#[lean_obj::lean_export("instMonadLiftT", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_lift_t() -> lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj> {
    use lean_obj::closure::Closure;
    let lift = Closure::from_fn(2, |mut a| a.pop().expect("x"));
    lean_types::init::prelude::MonadLiftT::from_obj(lift.into_obj())
}

/// `modify f`: `modifyGet fun s => (PUnit.unit, f s)`.
#[lean_obj::lean_export("modify", erased = [0, 1], red_arg(x2, x3))]
pub fn modify(
    inst: lean_types::init::prelude::MonadState<lean_obj::Obj>,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::MonadStateApi as _;
    use lean_types::{Prod, ProdApi as _};
    let k = Closure::from_fn_with(vec![f], 1, |c, mut a| {
        let fs = Closure::cast_ref(&c[0]).apply1(a.pop().expect("s"));
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(lean_obj::Obj::boxed(0), fs).into_obj()
    });
    Closure::cast_ref(inst.modify_get()).apply2(lean_obj::Obj::boxed(0), k.into_obj())
}

/// `List.map f as`.
#[lean_obj::lean_export("List.map", erased = [0, 1], red_arg(x2, x3))]
pub fn list_map(f: lean_obj::Obj, xs: List<lean_obj::Obj>) -> List<lean_obj::Obj> {
    use lean_obj::closure::Closure;
    let f = Closure::cast_ref(&f);
    List::from_vec(xs.iter().map(|x| f.apply1(x.clone())).collect())
}

/// `Option.map f o`.
#[lean_obj::lean_export("Option.map", erased = [0, 1], red_arg(x2, x3))]
pub fn option_map(f: lean_obj::Obj, o: LOption<lean_obj::Obj>) -> LOption<lean_obj::Obj> {
    use lean_obj::closure::Closure;
    match o.get() {
        Some(a) => LOption::some(Closure::cast_ref(&f).apply1(a.clone())),
        None => LOption::none(),
    }
}

/// `Bool.decEq a b`.
#[lean_obj::lean_export("Bool.decEq", boxed)]
pub fn bool_dec_eq(a: bool, b: bool) -> bool {
    a == b
}

/// `instDecidableEqString a b` (`String.decEq`).
#[lean_obj::lean_export("instDecidableEqString", boxed)]
pub fn inst_decidable_eq_string(a: &LString, b: &LString) -> bool {
    a.as_bytes() == b.as_bytes()
}

/// `instDecidableEqRaw a b`: `String.Pos.Raw`'s equality, of the byte indices.
#[lean_obj::lean_export("instDecidableEqRaw", boxed)]
pub fn inst_decidable_eq_raw(a: &PosRaw, b: &PosRaw) -> bool {
    a.byte_idx() == b.byte_idx()
}

/// `Lean.Macro.withFreshMacroScope x`: `x` run with the state's `macroScope` as the context's
/// `currMacroScope`, the state's then incremented.
#[lean_obj::lean_export("Lean.Macro.withFreshMacroScope", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn macro_with_fresh_macro_scope(
    x: lean_obj::Obj,
    ctx: &MacroContext,
    st: MacroState,
) -> EStateResult<MacroException, MacroState, lean_obj::Obj> {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::StateApi as _;
    let fresh = st.macro_scope().clone();
    let st = st.with_macro_scope(fresh.add(&Nat::small(1)));
    let ctx = ctx.clone().with_curr_macro_scope(fresh);
    EStateResult::from_obj(Closure::cast_ref(&x).apply2(ctx.into_obj(), st.into_obj()))
}

/// `instMaxUInt32`'s `max` (`_lam_0`): `if x ≤ y then y else x`.
#[lean_obj::lean_export("instMaxUInt32._lam_0", boxed)]
pub fn inst_max_uint32_lam(x: u32, y: u32) -> u32 {
    if x <= y { y } else { x }
}

/// `instMinUInt32`'s `min` (`_lam_0`): `if x ≤ y then x else y`.
#[lean_obj::lean_export("instMinUInt32._lam_0", boxed)]
pub fn inst_min_uint32_lam(x: u32, y: u32) -> u32 {
    if x <= y { x } else { y }
}

// ---- The lambdas of Init.Prelude's instances (`EStateM.instMonad`, `ReaderT`'s
// `Applicative`/`Functor`/`MonadExceptOf`/`MonadFunctor`/`MonadLift`, `instBEqOfDecidableEq`,
// `MonadLiftT`, `MonadStateOf`), `Lean.Macro.throwError(At)`'s reduced forms, as their compiled
// dictionaries call them (spec 002 FR28). ----

use crate::core_data::init::control::plumbing as pb;

/// An `EStateM.Result` taken apart: `Ok((a, s))` or `Err` (the error result itself).
fn estate_split(r: lean_obj::Obj) -> Result<(lean_obj::Obj, lean_obj::Obj), lean_obj::Obj> {
    let c = r.ctor().expect("an EStateM.Result");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// `EStateM.instMonad`'s `mapConst a x s` (`_redArg._lam_0`): `x s` with its value replaced by
/// `a`.
#[lean_obj::lean_export("EStateM.instMonad._redArg._lam_0", erased = [0, 1])]
pub fn estate_monad_lam_0(a: lean_obj::Obj, x: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    match estate_split(pb::ap1(&x, s)) {
        Ok((_, s)) => estate_ok(a, s),
        Err(r) => r,
    }
}

/// `EStateM.instMonad`'s `seq f x s` (`_redArg._lam_1`): `g a` of `f s = ok g s'` and
/// `x () s' = ok a s''`.
#[lean_obj::lean_export("EStateM.instMonad._redArg._lam_1", erased = [0, 1])]
pub fn estate_monad_lam_1(f: lean_obj::Obj, x: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    match estate_split(pb::ap1(&f, s)) {
        Err(r) => r,
        Ok((g, s)) => match estate_split(pb::ap2(&x, pb::e(), s)) {
            Err(r) => r,
            Ok((a, s)) => estate_ok(pb::ap1(&g, a), s),
        },
    }
}

/// `EStateM.instMonad`'s `seqLeft x y s` (`_redArg._lam_2`): `x s`'s value after `y () s'`.
#[lean_obj::lean_export("EStateM.instMonad._redArg._lam_2", erased = [0, 1])]
pub fn estate_monad_lam_2(x: lean_obj::Obj, y: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    match estate_split(pb::ap1(&x, s)) {
        Err(r) => r,
        Ok((a, s)) => match estate_split(pb::ap2(&y, pb::e(), s)) {
            Err(r) => r,
            Ok((_, s)) => estate_ok(a, s),
        },
    }
}

/// `Lean.Macro.throwError._redArg msg ctx s`: `error (Exception.error ctx.ref msg) s`.
#[lean_obj::lean_export("Lean.Macro.throwError._redArg", boxed)]
pub fn macro_throw_error_red_arg(
    msg: lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let r#ref = pb::field(ctx, 5);
    let ex = lean_obj::Obj::new_ctor(0, [r#ref, msg], 0).finish();
    lean_obj::Obj::new_ctor(1, [ex, s], 0).finish()
}

/// `Lean.Macro.throwErrorAt._redArg ref msg ctx s`: `throwError msg` under
/// `withRef ref` (`replaceRef ref ctx.ref`).
#[lean_obj::lean_export("Lean.Macro.throwErrorAt._redArg", boxed)]
pub fn macro_throw_error_at_red_arg(
    r#ref: &lean_obj::Obj,
    msg: lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let old = pb::field(ctx, 5);
    let new_ref = replace_ref(Syntax::cast_ref(r#ref), Syntax::cast_ref(&old));
    let ex = lean_obj::Obj::new_ctor(0, [new_ref.into_obj(), msg], 0).finish();
    lean_obj::Obj::new_ctor(1, [ex, s], 0).finish()
}

/// `ReaderT`'s applicative: `b () r` (`instApplicativeOfMonad._redArg._lam_0`).
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg._lam_0")]
pub fn reader_app_lam_0(b: lean_obj::Obj, r: lean_obj::Obj, _u: lean_obj::Obj) -> lean_obj::Obj {
    pb::ap2(&b, pb::e(), r)
}

/// `seqRight a b r` (`_redArg._lam_1`): the base `a r *> fun _ => b () r`.
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg._lam_1", erased = [1, 2])]
pub fn reader_app_lam_1(
    seq_right: lean_obj::Obj,
    a: lean_obj::Obj,
    b: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    let k = pb::pap(vec![b, r.clone()], 1, |c, mut u| {
        reader_app_lam_0(c[0].clone(), c[1].clone(), u.pop().expect("u"))
    });
    pb::ap4(&seq_right, pb::e(), pb::e(), pb::ap1(&a, r), k)
}

/// `x () r` (`_redArg._lam_2`).
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg._lam_2")]
pub fn reader_app_lam_2(x: lean_obj::Obj, r: lean_obj::Obj, _u: lean_obj::Obj) -> lean_obj::Obj {
    pb::ap2(&x, pb::e(), r)
}

/// `seqLeft a b r` (`_redArg._lam_3`): the base `a r <* fun _ => b () r`.
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg._lam_3", erased = [1, 2])]
pub fn reader_app_lam_3(
    seq_left: lean_obj::Obj,
    a: lean_obj::Obj,
    b: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    let k = pb::pap(vec![b, r.clone()], 1, |c, mut u| {
        reader_app_lam_0(c[0].clone(), c[1].clone(), u.pop().expect("u"))
    });
    pb::ap4(&seq_left, pb::e(), pb::e(), pb::ap1(&a, r), k)
}

/// `seq f x r` (`_redArg._lam_4`): the base `f r <*> fun _ => x () r`.
#[lean_obj::lean_export("ReaderT.instApplicativeOfMonad._redArg._lam_4", erased = [1, 2])]
pub fn reader_app_lam_4(
    seq: lean_obj::Obj,
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    let k = pb::pap(vec![x, r.clone()], 1, |c, mut u| {
        reader_app_lam_2(c[0].clone(), c[1].clone(), u.pop().expect("u"))
    });
    pb::ap4(&seq, pb::e(), pb::e(), pb::ap1(&f, r), k)
}

/// `ReaderT`'s functor: `map f x r` (`instFunctorOfMonad._redArg._lam_0`): `f <$> x r`.
#[lean_obj::lean_export("ReaderT.instFunctorOfMonad._redArg._lam_0", erased = [1, 2])]
pub fn reader_functor_lam_0(
    functor: lean_obj::Obj,
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap4(&pb::field(&functor, 0), pb::e(), pb::e(), f, pb::ap1(&x, r))
}

/// `mapConst a x r` (`_redArg._lam_1`): `Functor.mapConst a (x r)`.
#[lean_obj::lean_export("ReaderT.instFunctorOfMonad._redArg._lam_1", erased = [1, 2])]
pub fn reader_functor_lam_1(
    functor: lean_obj::Obj,
    a: lean_obj::Obj,
    x: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap4(&pb::field(&functor, 1), pb::e(), pb::e(), a, pb::ap1(&x, r))
}

/// `ReaderT`'s `throw e r` (`instMonadExceptOf._redArg._lam_0`): the base `throw e`.
#[lean_obj::lean_export("ReaderT.instMonadExceptOf._redArg._lam_0", erased = [1], boxed)]
pub fn reader_except_lam_0(
    exc: lean_obj::Obj,
    err: lean_obj::Obj,
    _r: &lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&pb::field(&exc, 0), pb::e(), err)
}

/// `tryCatch`'s handler (`_redArg._lam_1`): `c e r`.
#[lean_obj::lean_export("ReaderT.instMonadExceptOf._redArg._lam_1")]
pub fn reader_except_lam_1(
    c: lean_obj::Obj,
    r: lean_obj::Obj,
    err: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&c, err, r)
}

/// `tryCatch x c r` (`_redArg._lam_2`): `tryCatchThe ε (x r) (fun e => c e r)`.
#[lean_obj::lean_export("ReaderT.instMonadExceptOf._redArg._lam_2", erased = [1])]
pub fn reader_except_lam_2(
    exc: lean_obj::Obj,
    x: lean_obj::Obj,
    c: lean_obj::Obj,
    r: lean_obj::Obj,
) -> lean_obj::Obj {
    let h = pb::pap(vec![c, r.clone()], 1, |cs, mut a| {
        reader_except_lam_1(cs[0].clone(), cs[1].clone(), a.pop().expect("e"))
    });
    pb::ap3(&pb::field(&exc, 1), pb::e(), pb::ap1(&x, r), h)
}

/// `ReaderT`'s `monadMap f x ctx` (`instMonadFunctor._redArg._lam_0`): `f (x ctx)`.
#[lean_obj::lean_export("ReaderT.instMonadFunctor._redArg._lam_0", erased = [0])]
pub fn reader_monad_functor_lam_0(
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&f, pb::e(), pb::ap1(&x, ctx))
}

/// `ReaderT`'s `monadLift x _` (`instMonadLift._redArg._lam_0`): `x`.
#[lean_obj::lean_export("ReaderT.instMonadLift._redArg._lam_0", erased = [0], boxed)]
pub fn reader_monad_lift_lam_0(x: &lean_obj::Obj, _r: &lean_obj::Obj) -> lean_obj::Obj {
    x.clone()
}

/// `instBEqOfDecidableEq`'s `beq a b` (`_redArg._lam_0`): `decide (a = b)`.
#[lean_obj::lean_export("instBEqOfDecidableEq._redArg._lam_0", boxed)]
pub fn beq_of_decidable_eq_lam_0(dec: lean_obj::Obj, a: lean_obj::Obj, b: lean_obj::Obj) -> u8 {
    pb::ap2(&dec, a, b).unbox().unwrap_or(0) as u8
}

/// `instMonadLiftT m`'s `monadLift x` (`_redArg._lam_0`): `x`.
#[lean_obj::lean_export("instMonadLiftT._redArg._lam_0", erased = [0], boxed)]
pub fn monad_lift_t_lam_0(x: &lean_obj::Obj) -> lean_obj::Obj {
    x.clone()
}

/// `instMonadLiftTOfMonadLift`'s `monadLift x` (`_redArg._lam_0`): `MonadLift.monadLift
/// (monadLift x)`.
#[lean_obj::lean_export("instMonadLiftTOfMonadLift._redArg._lam_0", erased = [2])]
pub fn monad_lift_t_of_monad_lift_lam_0(
    lift_t: lean_obj::Obj,
    lift: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&lift, pb::e(), pb::ap2(&lift_t, pb::e(), x))
}

/// `instMonadStateOfMonadStateOf`'s `modifyGet f` (`_redArg._lam_0`): `MonadStateOf.modifyGet f`.
#[lean_obj::lean_export("instMonadStateOfMonadStateOf._redArg._lam_0", erased = [1])]
pub fn monad_state_of_monad_state_of_lam_0(
    modify_get: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&modify_get, pb::e(), f)
}

/// `instance [MonadStateOf σ m] : MonadState σ m` (`_redArg`): its `get` and `set`, `modifyGet`
/// through `lam_0`.
#[lean_obj::lean_export("instMonadStateOfMonadStateOf._redArg")]
pub fn monad_state_of_monad_state_of_red_arg(inst: lean_obj::Obj) -> lean_obj::Obj {
    let (get, set, modify_get) = (
        pb::field(&inst, 0),
        pb::field(&inst, 1),
        pb::field(&inst, 2),
    );
    let mg = pb::pap(vec![modify_get], 2, |c, mut a| {
        monad_state_of_monad_state_of_lam_0(c[0].clone(), a.pop().expect("f"))
    });
    lean_obj::Obj::new_ctor(0, [get, set, mg], 0).finish()
}

/// `instMonadStateOfOfMonadLift`'s `set s` (`_redArg._lam_0`): `monadLift (set s)`.
#[lean_obj::lean_export("instMonadStateOfOfMonadLift._redArg._lam_0")]
pub fn monad_state_of_of_monad_lift_lam_0(
    set: lean_obj::Obj,
    lift: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&lift, pb::e(), pb::ap1(&set, s))
}

/// `instMonadStateOfOfMonadLift`'s `modifyGet f` (`_redArg._lam_1`): `monadLift (modifyGet f)`.
#[lean_obj::lean_export("instMonadStateOfOfMonadLift._redArg._lam_1", erased = [2])]
pub fn monad_state_of_of_monad_lift_lam_1(
    modify_get: lean_obj::Obj,
    lift: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    pb::ap2(&lift, pb::e(), pb::ap2(&modify_get, pb::e(), f))
}

/// `instance [MonadLift m n] [MonadStateOf σ m] : MonadStateOf σ n` (`_redArg`): `get`, `set`
/// and `modifyGet` lifted.
#[lean_obj::lean_export("instMonadStateOfOfMonadLift._redArg")]
pub fn monad_state_of_of_monad_lift_red_arg(
    lift: lean_obj::Obj,
    inst: lean_obj::Obj,
) -> lean_obj::Obj {
    let (get, set, modify_get) = (
        pb::field(&inst, 0),
        pb::field(&inst, 1),
        pb::field(&inst, 2),
    );
    let s = pb::pap(vec![set, lift.clone()], 1, |c, mut a| {
        monad_state_of_of_monad_lift_lam_0(c[0].clone(), c[1].clone(), a.pop().expect("s"))
    });
    let mg = pb::pap(vec![modify_get, lift.clone()], 2, |c, mut a| {
        monad_state_of_of_monad_lift_lam_1(c[0].clone(), c[1].clone(), a.pop().expect("f"))
    });
    let g = pb::ap2(&lift, pb::e(), get);
    lean_obj::Obj::new_ctor(0, [g, s, mg], 0).finish()
}

/// `Array.mkArray0` (`_redArg`): `#[]` (`emptyWithCapacity 0`).
#[lean_obj::lean_export("Array.mkArray0._redArg", world, boxed)]
pub fn array_mk_array0_red_arg() -> lean_obj::Obj {
    lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![]).into_obj()
}

/// `instance [Add α] : HAdd α α α := ⟨fun a b => Add.add a b⟩` (`instHAdd._redArg._lam_0`).
#[lean_obj::lean_export("instHAdd._redArg._lam_0")]
pub fn inst_hadd_lam(add: lean_obj::Obj, a: lean_obj::Obj, b: lean_obj::Obj) -> lean_obj::Obj {
    crate::core_data::init::control::plumbing::ap2(&add, a, b)
}

/// `instance [NatPow α] : Pow α Nat := ⟨fun a n => NatPow.pow a n⟩` (`instPowNat._redArg._lam_0`).
#[lean_obj::lean_export("instPowNat._redArg._lam_0")]
pub fn inst_pow_nat_lam(pow: lean_obj::Obj, a: lean_obj::Obj, n: lean_obj::Obj) -> lean_obj::Obj {
    crate::core_data::init::control::plumbing::ap2(&pow, a, n)
}

/// `instance [Mul α] : SMul α α := ⟨fun x y => x * y⟩` (`instSMulOfMul._redArg._lam_0`).
#[lean_obj::lean_export("instSMulOfMul._redArg._lam_0")]
pub fn inst_smul_of_mul_lam(
    mul: lean_obj::Obj,
    x: lean_obj::Obj,
    y: lean_obj::Obj,
) -> lean_obj::Obj {
    crate::core_data::init::control::plumbing::ap2(&mul, x, y)
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_lean_nat_pow(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_nat_pow";
        fn f_lean_system_platform_nbits(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_system_platform_nbits";
        pap fn p_l_estatem_bind_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_bind" / 7;
        pap fn p_l_estatem_instmonad_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__0" / 5;
        pap fn p_l_estatem_instmonad_redarg_lam_1_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__1" / 5;
        pap fn p_l_estatem_instmonad_redarg_lam_2_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__2" / 5;
        pap fn p_l_estatem_map_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_map" / 7;
        pap fn p_l_estatem_pure_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_pure" / 5;
        pap fn p_l_estatem_seqright_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_seqRight" / 7;
        pap fn p_l_instmaxuint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxUInt32___lam__0___boxed" / 2;
        pap fn p_l_instminnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinNat___lam__0___boxed" / 2;
        pap fn p_l_instminuint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinUInt32___lam__0___boxed" / 2;
        pap fn p_l_lean_macro_instinhabitedmethods_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instInhabitedMethods_default___lam__0___boxed" / 3;
        pap fn p_l_lean_macro_instinhabitedmethods_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instInhabitedMethods_default___lam__1___boxed" / 2;
        pap fn p_l_lean_macro_instinhabitedmethods_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instInhabitedMethods_default___lam__2___boxed" / 3;
        pap fn p_l_lean_macro_instinhabitedmethods_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instInhabitedMethods_default___lam__3___boxed" / 3;
        pap fn p_l_lean_macro_instinhabitedmethods_default_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instInhabitedMethods_default___lam__4___boxed" / 3;
        pap fn p_l_lean_macro_instmonadquotationmacrom_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instMonadQuotationMacroM___lam__0___boxed" / 2;
        pap fn p_l_lean_macro_instmonadquotationmacrom_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instMonadQuotationMacroM___lam__1___boxed" / 2;
        pap fn p_l_lean_macro_instmonadrefmacrom_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instMonadRefMacroM___lam__0___boxed" / 3;
        pap fn p_l_lean_macro_instmonadrefmacrom_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_instMonadRefMacroM___lam__1___boxed" / 5;
        pap fn p_l_lean_macro_withfreshmacroscope_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Macro_withFreshMacroScope___boxed" / 4;
        pap fn p_l_lean_name_append_0() -> lean_obj::closure::Closure = "l_Lean_Name_append" / 2;
        pap fn p_l_lean_name_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_beq___boxed" / 2;
        pap fn p_l_lean_name_hash_override_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_hash___override___boxed" / 1;
        pap fn p_l_lean_prettyprinter_instmonadquotationunexpandm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_instMonadQuotationUnexpandM___lam__0___boxed" / 5;
        pap fn p_l_lean_prettyprinter_instmonadquotationunexpandm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_instMonadQuotationUnexpandM___lam__1___boxed" / 4;
        pap fn p_l_nat_add_boxed_0() -> lean_obj::closure::Closure = "l_Nat_add___boxed" / 2;
        pap fn p_l_nat_div_boxed_0() -> lean_obj::closure::Closure = "l_Nat_div___boxed" / 2;
        pap fn p_l_nat_mod_boxed_0() -> lean_obj::closure::Closure = "l_Nat_mod___boxed" / 2;
        pap fn p_l_nat_mul_boxed_0() -> lean_obj::closure::Closure = "l_Nat_mul___boxed" / 2;
        pap fn p_l_nat_pow_boxed_0() -> lean_obj::closure::Closure = "l_Nat_pow___boxed" / 2;
        pap fn p_l_nat_sub_boxed_0() -> lean_obj::closure::Closure = "l_Nat_sub___boxed" / 2;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_pure_boxed_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_pure___boxed" / 6;
        pap fn p_l_readert_read_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
        pap fn p_l_string_hash_boxed_0() -> lean_obj::closure::Closure = "l_String_hash___boxed" / 1;
    }
    lean_obj::lean_const! { pub(crate) c_l_estatem_instmonad_redarg_closed_9 "EStateM.instMonad._redArg._closed_9" = {
        let x_1 = obj(p_l_estatem_bind_2(boxed(0), boxed(0)));
        let v197_x_1 = obj(p_l_estatem_seqright_2(boxed(0), boxed(0)));
        let v197_x_2 = obj(p_l_estatem_instmonad_redarg_lam_2_0());
        let v197_x_3 = obj(p_l_estatem_instmonad_redarg_lam_1_0());
        let v197_x_4 = obj(p_l_estatem_pure_2(boxed(0), boxed(0)));
        let v194_x_1 = obj(p_l_estatem_instmonad_redarg_lam_0_0());
        let v194_x_2 = obj(p_l_estatem_map_2(boxed(0), boxed(0)));
        let v197_x_5 = ctor(0, [v194_x_2.clone(), v194_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v197_x_5.clone(), v197_x_4.clone(), v197_x_3.clone(), v197_x_2.clone(), v197_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddNat", module = "Init.Prelude")] pub c_l_instaddnat "instAddNat" = { obj(p_l_nat_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableString", module = "Init.Prelude")] pub c_l_insthashablestring "instHashableString" = { obj(p_l_string_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedNat", module = "Init.Prelude")] pub c_l_instinhabitednat "instInhabitedNat" = { nat(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedNonemptyType", module = "Init.Prelude")] pub c_l_instinhabitednonemptytype "instInhabitedNonemptyType" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedRaw", module = "Init.Prelude")] pub c_l_instinhabitedraw "instInhabitedRaw" = { nat(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedRaw_1", module = "Init.Prelude")] pub c_l_instinhabitedraw_1 "instInhabitedRaw_1" = {
        let v398_x_1 = nat(0);
        let v398_x_2 = c_l_instinhabitedraw_1_closed_0();
        ctor(0, [v398_x_2.clone(), v398_x_1.clone(), v398_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_instinhabitedraw_1_closed_0 "instInhabitedRaw_1._closed_0" = { s("") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedSort", module = "Init.Prelude")] pub c_l_instinhabitedsort "instInhabitedSort" = { boxed(0) } }
    /// `instInhabitedUInt16`
    #[lean_obj::lean_export("instInhabitedUInt16", module = "Init.Prelude")]
    pub fn c_l_instinhabiteduint16() -> u16 {
        0u16
    }
    /// `instInhabitedUInt32`
    #[lean_obj::lean_export("instInhabitedUInt32", module = "Init.Prelude")]
    pub fn c_l_instinhabiteduint32() -> u32 {
        0u32
    }
    /// `instInhabitedUInt64`
    #[lean_obj::lean_export("instInhabitedUInt64", module = "Init.Prelude")]
    pub fn c_l_instinhabiteduint64() -> u64 {
        0u64
    }
    /// `instInhabitedUInt8`
    #[lean_obj::lean_export("instInhabitedUInt8", module = "Init.Prelude")]
    pub fn c_l_instinhabiteduint8() -> u8 {
        0u8
    }
    /// `instInhabitedUSize`
    #[lean_obj::lean_export("instInhabitedUSize", module = "Init.Prelude")]
    pub fn c_l_instinhabitedusize() -> usize {
        let v400_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v400_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as usize
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLENat", module = "Init.Prelude")] pub c_l_instlenat "instLENat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEUInt32", module = "Init.Prelude")] pub c_l_instleuint32 "instLEUInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEUInt8", module = "Init.Prelude")] pub c_l_instleuint8 "instLEUInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTNat", module = "Init.Prelude")] pub c_l_instltnat "instLTNat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTUInt32", module = "Init.Prelude")] pub c_l_instltuint32 "instLTUInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTUInt8", module = "Init.Prelude")] pub c_l_instltuint8 "instLTUInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxUInt32", module = "Init.Prelude")] pub c_l_instmaxuint32 "instMaxUInt32" = { obj(p_l_instmaxuint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinNat", module = "Init.Prelude")] pub c_l_instminnat "instMinNat" = { obj(p_l_instminnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinUInt32", module = "Init.Prelude")] pub c_l_instminuint32 "instMinUInt32" = { obj(p_l_instminuint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulNat", module = "Init.Prelude")] pub c_l_instmulnat "instMulNat" = { obj(p_l_nat_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNatPowNat", module = "Init.Prelude")] pub c_l_instnatpownat "instNatPowNat" = { obj(p_l_nat_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubNat", module = "Init.Prelude")] pub c_l_instsubnat "instSubNat" = { obj(p_l_nat_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.defaultMaxRecDepth", module = "Init.Prelude")] pub c_l_lean_defaultmaxrecdepth "Lean.defaultMaxRecDepth" = { nat(512) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instAppendName", module = "Init.Prelude")] pub c_l_lean_instappendname "Lean.instAppendName" = { obj(p_l_lean_name_append_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableName", module = "Init.Prelude")] pub c_l_lean_insthashablename "Lean.instHashableName" = { obj(p_l_lean_name_hash_override_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedMacroScopesView", module = "Init.Prelude")] pub c_l_lean_instinhabitedmacroscopesview "Lean.instInhabitedMacroScopesView" = {
        let v1287_x_1 = boxed(0);
        let v1287_x_2 = boxed(0);
        ctor(0, [v1287_x_2.clone(), v1287_x_2.clone(), v1287_x_2.clone(), v1287_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedParserDescr", module = "Init.Prelude")] pub c_l_lean_instinhabitedparserdescr "Lean.instInhabitedParserDescr" = { let v1288_x_1 = c_l_instinhabitedraw_1_closed_0(); ctor(5, [v1288_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedSourceInfo", module = "Init.Prelude")] pub c_l_lean_instinhabitedsourceinfo "Lean.instInhabitedSourceInfo" = { boxed(2) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.instInhabitedMethods", module = "Init.Prelude")] pub c_l_lean_macro_instinhabitedmethods "Lean.Macro.instInhabitedMethods" = { c_l_lean_macro_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.instInhabitedMethods.default", module = "Init.Prelude")] pub c_l_lean_macro_instinhabitedmethods_default "Lean.Macro.instInhabitedMethods.default" = {
        let v1301_x_1 = obj(p_l_lean_macro_instinhabitedmethods_default_lam_4_boxed_0());
        let v1301_x_2 = obj(p_l_lean_macro_instinhabitedmethods_default_lam_3_boxed_0());
        let v1301_x_3 = obj(p_l_lean_macro_instinhabitedmethods_default_lam_2_boxed_0());
        let v1301_x_4 = obj(p_l_lean_macro_instinhabitedmethods_default_lam_1_boxed_0());
        let v1301_x_5 = obj(p_l_lean_macro_instinhabitedmethods_default_lam_0_boxed_0());
        ctor(0, [v1301_x_5.clone(), v1301_x_4.clone(), v1301_x_3.clone(), v1301_x_2.clone(), v1301_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.instInhabitedMethodsRef", module = "Init.Prelude")] pub c_l_lean_macro_instinhabitedmethodsref "Lean.Macro.instInhabitedMethodsRef" = { c_l_lean_macro_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.instMonadQuotationMacroM", module = "Init.Prelude")] pub c_l_lean_macro_instmonadquotationmacrom "Lean.Macro.instMonadQuotationMacroM" = {
        let v1305_x_1 = obj(p_l_lean_macro_withfreshmacroscope_boxed_0());
        let v1305_x_2 = obj(p_l_lean_macro_instmonadquotationmacrom_lam_1_boxed_0());
        let v1305_x_3 = obj(p_l_lean_macro_instmonadquotationmacrom_lam_0_boxed_0());
        let v1305_x_4 = c_l_lean_macro_instmonadrefmacrom();
        ctor(0, [v1305_x_4.clone(), v1305_x_3.clone(), v1305_x_2.clone(), v1305_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.instMonadRefMacroM", module = "Init.Prelude")] pub c_l_lean_macro_instmonadrefmacrom "Lean.Macro.instMonadRefMacroM" = {
        let v1310_x_1 = obj(p_l_lean_macro_instmonadrefmacrom_lam_1_boxed_0());
        let v1309_x_1 = obj(p_l_lean_macro_instmonadrefmacrom_lam_0_boxed_0());
        let v1308_x_1 = c_l_estatem_instmonad_redarg_closed_9();
        let v1309_x_2 = obj(p_l_readert_read_boxed_3(boxed(0), boxed(0), v1308_x_1.clone()));
        let v1309_x_3 = c_l_estatem_instmonad_redarg_closed_9();
        let v1310_x_2 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v1309_x_3.clone(), boxed(0), boxed(0), v1309_x_2.clone(), v1309_x_1.clone()));
        ctor(0, [v1310_x_2.clone(), v1310_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Macro.MethodsRefPointed", module = "Init.Prelude")] pub c_l_lean_macro_methodsrefpointed "Lean.Macro.MethodsRefPointed" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.anonymous._override", module = "Init.Prelude")] pub c_l_lean_name_anonymous_override "Lean.Name.anonymous._override" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instBEq", module = "Init.Prelude")] pub c_l_lean_name_instbeq "Lean.Name.instBEq" = { obj(p_l_lean_name_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.instMonadQuotationUnexpandM", module = "Init.Prelude")] pub c_l_lean_prettyprinter_instmonadquotationunexpandm "Lean.PrettyPrinter.instMonadQuotationUnexpandM" = {
        let v5143_x_1 = obj(p_l_lean_prettyprinter_instmonadquotationunexpandm_lam_1_boxed_0());
        let v5141_x_1 = s("_fakeMod");
        let v5142_x_1 = f_l_lean_name_mkstr1(v5141_x_1.clone());
        let v5142_x_2 = c_l_estatem_instmonad_redarg_closed_9();
        let v5143_x_2 = obj(p_l_readert_pure_boxed_5(boxed(0), boxed(0), v5142_x_2.clone(), boxed(0), v5142_x_1.clone()));
        let v5139_x_1 = nat(0);
        let v5139_x_2 = c_l_estatem_instmonad_redarg_closed_9();
        let v5143_x_3 = obj(p_l_readert_pure_boxed_5(boxed(0), boxed(0), v5139_x_2.clone(), boxed(0), v5139_x_1.clone()));
        let v5138_x_1 = obj(p_l_lean_prettyprinter_instmonadquotationunexpandm_lam_0_boxed_0());
        let v5137_x_1 = c_l_estatem_instmonad_redarg_closed_9();
        let v5138_x_2 = obj(p_l_readert_read_boxed_3(boxed(0), boxed(0), v5137_x_1.clone()));
        let v5143_x_4 = ctor(0, [v5138_x_2.clone(), v5138_x_1.clone()], 0).finish();
        ctor(0, [v5143_x_4.clone(), v5143_x_3.clone(), v5143_x_2.clone(), v5143_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.reservedMacroScope", module = "Init.Prelude")] pub c_l_lean_reservedmacroscope "Lean.reservedMacroScope" = { nat(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instDiv", module = "Init.Prelude")] pub c_l_nat_instdiv "Nat.instDiv" = { obj(p_l_nat_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instMod", module = "Init.Prelude")] pub c_l_nat_instmod "Nat.instMod" = { obj(p_l_nat_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt16.size", module = "Init.Prelude")] pub c_l_uint16_size "UInt16.size" = { nat(65536) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt32.size", module = "Init.Prelude")] pub c_l_uint32_size "UInt32.size" = { nat(4294967296) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt64.size", module = "Init.Prelude")] pub c_l_uint64_size "UInt64.size" = { obj(lean_obj::Nat::from_limbs(&[0, 1])) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt8.size", module = "Init.Prelude")] pub c_l_uint8_size "UInt8.size" = { nat(256) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Unit.unit", module = "Init.Prelude")] pub c_l_unit_unit "Unit.unit" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("USize.size", module = "Init.Prelude")] pub c_l_usize_size "USize.size" = {
        let v8052_x_1 = boxed(0);
        let v8258_x_1 = f_lean_system_platform_nbits(v8052_x_1.clone());
        let v8258_x_2 = nat(2);
        f_lean_nat_pow(&v8258_x_2, &v8258_x_1)
    } }
}
