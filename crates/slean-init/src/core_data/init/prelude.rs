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
    choice_kind, CHOICE_KIND = "choice";
    /// `Lean.nullKind`.
    null_kind, NULL_KIND = "null";
    /// `Lean.groupKind`.
    group_kind, GROUP_KIND = "group";
    /// `Lean.identKind`.
    ident_kind, IDENT_KIND = "ident";
    /// `Lean.strLitKind`.
    str_lit_kind, STR_LIT_KIND = "str";
    /// `Lean.charLitKind`.
    char_lit_kind, CHAR_LIT_KIND = "char";
    /// `Lean.numLitKind`.
    num_lit_kind, NUM_LIT_KIND = "num";
    /// `Lean.hexnumKind`.
    hexnum_kind, HEXNUM_KIND = "hexnum";
    /// `Lean.scientificLitKind`.
    scientific_lit_kind, SCIENTIFIC_LIT_KIND = "scientific";
    /// `Lean.nameLitKind`.
    name_lit_kind, NAME_LIT_KIND = "name";
    /// `Lean.fieldIdxKind`.
    field_idx_kind, FIELD_IDX_KIND = "fieldIdx";
    /// `Lean.hygieneInfoKind`.
    hygiene_info_kind, HYGIENE_INFO_KIND = "hygieneInfo";
    /// `Lean.interpolatedStrLitKind`.
    interpolated_str_lit_kind, INTERPOLATED_STR_LIT_KIND = "interpolatedStrLitKind";
    /// `Lean.interpolatedStrKind`.
    interpolated_str_kind, INTERPOLATED_STR_KIND = "interpolatedStrKind";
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
pub fn max_rec_depth_error_message() -> LString {
    MAX_REC_DEPTH_ERROR_MESSAGE.get().clone()
}

/// `Lean.firstFrontendMacroScope`: `reservedMacroScope + 1`, with `reservedMacroScope := 0`.
pub fn first_frontend_macro_scope() -> Nat {
    Nat::small(1)
}

/// `System.Platform.numBits`: the word size (`getNumBits ()`, `lean_system_platform_nbits`).
pub fn system_platform_num_bits() -> Nat {
    Nat::small(usize::BITS as usize)
}

// ----- Numbers and characters -----

/// `instDecidableEqNat`.
pub fn inst_decidable_eq_nat(a: &Nat, b: &Nat) -> bool {
    a == b
}

/// `BitVec.ofNat n i`: `i` modulo `2 ^ n` (a `BitVec` is its `Fin`, a `Fin` its value).
pub fn bit_vec_of_nat(n: &Nat, i: &Nat) -> BitVec {
    let m = Nat::small(2).pow(n);
    BitVec::mk(Fin::mk(i.modulo(&m)))
}

/// `Char.ofNat n`: the character `n` when it is a Unicode scalar value, else `'\0'`.
pub fn char_of_nat(n: &Nat) -> char {
    n.to_u64()
        .and_then(|v| u32::try_from(v).ok())
        .and_then(char::from_u32)
        .unwrap_or('\0')
}

/// `Char.utf8Size c`: the length of `c`'s UTF-8 encoding.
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
pub fn substring_raw_bsize(s: &SubstringRaw) -> Nat {
    s.stop_pos().byte_idx().sub(s.start_pos().byte_idx())
}

/// `String.toRawSubstring s`: all of `s`.
pub fn string_to_raw_substring(s: LString) -> SubstringRaw {
    let end = PosRaw::mk(Nat::small(s.as_bytes().len()));
    SubstringRaw::mk(s, PosRaw::mk(Nat::small(0)), end)
}

/// `String.toRawSubstring'`: `String.toRawSubstring`, not inlined.
pub fn string_to_raw_substring_prime(s: LString) -> SubstringRaw {
    string_to_raw_substring(s)
}

// ----- Names -----

/// `Lean.Name.mkStr` (`@[export lean_name_mk_string]`).
pub fn name_mk_str(p: Name, s: LString) -> Name {
    Name::str(p, s)
}

/// `Lean.Name.mkNum` (`@[export lean_name_mk_numeral]`).
pub fn name_mk_num(p: Name, v: Nat) -> Name {
    Name::num(p, v)
}

/// `Lean.Name.mkSimple s`: `.str .anonymous s`.
pub fn name_mk_simple(s: LString) -> Name {
    Name::str(Name::anonymous(), s)
}

/// `Lean.Name.mkStr1`.
pub fn name_mk_str1(s1: LString) -> Name {
    Name::str(Name::anonymous(), s1)
}

/// `Lean.Name.mkStr2`.
pub fn name_mk_str2(s1: LString, s2: LString) -> Name {
    Name::str(name_mk_str1(s1), s2)
}

/// `Lean.Name.mkStr3`.
pub fn name_mk_str3(s1: LString, s2: LString, s3: LString) -> Name {
    Name::str(name_mk_str2(s1, s2), s3)
}

/// `Lean.Name.mkStr4`.
pub fn name_mk_str4(s1: LString, s2: LString, s3: LString, s4: LString) -> Name {
    Name::str(name_mk_str3(s1, s2, s3), s4)
}

/// `Lean.Name.mkStr5`.
pub fn name_mk_str5(s1: LString, s2: LString, s3: LString, s4: LString, s5: LString) -> Name {
    Name::str(name_mk_str4(s1, s2, s3, s4), s5)
}

/// `Lean.Name.mkStr6`.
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
pub fn name_append_core(n: &Name, m: Name) -> Name {
    match m.view() {
        NameView::Str { pre, str } => Name::str(name_append_core(n, pre.clone()), str.clone()),
        NameView::Num { pre, i } => Name::num(name_append_core(n, pre.clone()), i.clone()),
        _ => n.clone(),
    }
}

/// `Lean.Name.hasMacroScopes`: whether the last string component is `_hyg`.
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
pub fn extract_macro_scopes(n: Name) -> MacroScopesView {
    if name_has_macro_scopes(&n) {
        extract_macro_scopes_aux(&n)
    } else {
        MacroScopesView::mk(n, Name::anonymous(), Name::anonymous(), List::nil())
    }
}

/// `Lean.MacroScopesView.review`: the name a view stands for.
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
pub fn syntax_node1(info: SourceInfo, kind: Name, a1: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1]))
}

/// `Lean.Syntax.node2`.
pub fn syntax_node2(info: SourceInfo, kind: Name, a1: Syntax, a2: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2]))
}

/// `Lean.Syntax.node3`.
pub fn syntax_node3(info: SourceInfo, kind: Name, a1: Syntax, a2: Syntax, a3: Syntax) -> Syntax {
    Syntax::node(info, kind, LArray::from_vec(vec![a1, a2, a3]))
}

/// `Lean.Syntax.node4`.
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
pub fn mk_node(k: Name, args: LArray<Syntax>) -> TSyntax {
    TSyntax::mk(Syntax::node(SourceInfo::none(), k, args))
}

/// `Lean.mkNullNode args`.
pub fn mk_null_node(args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), null_kind(), args)
}

/// `Lean.Syntax.getKind`: a node's kind, and the pseudo kinds of the other syntax.
pub fn syntax_get_kind(stx: Syntax) -> Name {
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Atom { val, .. } => name_mk_simple(val.clone()),
        SyntaxView::Ident { .. } => ident_kind(),
        _ => MISSING_KIND.get().clone(),
    }
}

/// `Lean.Syntax.setKind`.
pub fn syntax_set_kind(stx: Syntax, k: Name) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, args, .. } => Syntax::node(info.clone(), k, args.clone()),
        _ => stx,
    }
}

/// `Lean.Syntax.isOfKind`.
pub fn syntax_is_of_kind(stx: Syntax, k: &Name) -> bool {
    syntax_get_kind(stx) == *k
}

/// `Lean.Syntax.getArg stx i`: the `i`th argument of a node, else `missing`.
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
pub fn syntax_get_args(stx: &Syntax) -> LArray<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.clone(),
        _ => LArray::new(),
    }
}

/// `Lean.Syntax.getNumArgs`.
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
pub fn syntax_get_optional_q(stx: &Syntax) -> LOption<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if *kind == *NULL_KIND.get() && args.len() == 1 => {
            LOption::some(args.as_slice()[0].clone())
        }
        _ => LOption::none(),
    }
}

/// `Lean.Syntax.isMissing`.
pub fn syntax_is_missing(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Missing)
}

/// `Lean.Syntax.isIdent`.
pub fn syntax_is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `Lean.Syntax.getId`: an identifier's name, else `anonymous`.
pub fn syntax_get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    }
}

/// `Lean.Syntax.getInfo?`.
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
pub fn syntax_get_head_info(stx: &Syntax) -> SourceInfo {
    syntax_get_head_info_q(stx)
        .get()
        .cloned()
        .unwrap_or_else(SourceInfo::none)
}

/// `Lean.Syntax.getPos? stx canonicalOnly`.
pub fn syntax_get_pos_q(stx: &Syntax, canonical_only: bool) -> LOption<PosRaw> {
    source_info_get_pos_q(&syntax_get_head_info(stx), canonical_only)
}

/// `Lean.Syntax.getTailPos? stx canonicalOnly`: the end of the last token, or of the last node
/// that has one.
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
pub fn mk_atom(val: LString) -> Syntax {
    Syntax::atom(SourceInfo::none(), val)
}

/// `Lean.mkAtomFrom src val canonical`.
pub fn mk_atom_from(src: &Syntax, val: LString, canonical: bool) -> Syntax {
    Syntax::atom(source_info_from_ref(src, canonical), val)
}

/// `Lean.replaceRef ref oldRef`: `ref` when it has a position, else `oldRef`.
pub fn replace_ref(r: &Syntax, old_ref: &Syntax) -> Syntax {
    if syntax_get_pos_q(r, false).get().is_some() {
        r.clone()
    } else {
        old_ref.clone()
    }
}

/// `Lean.Syntax.matchesNull stx n`: a null node with `n` arguments.
pub fn syntax_matches_null(stx: Syntax, n: &Nat) -> bool {
    syntax_is_node_of(stx, NULL_KIND.get(), n)
}

/// `Lean.Syntax.matchesIdent stx id`: an identifier for `id`, macro scopes ignored.
pub fn syntax_matches_ident(stx: &Syntax, id: &Name) -> bool {
    syntax_is_ident(stx)
        && name_erase_macro_scopes(&syntax_get_id(stx)) == name_erase_macro_scopes(id)
}

// ----- Instances -----

/// `Lean.instInhabitedName`: `⟨Name.anonymous⟩`.
pub fn inst_inhabited_name() -> Inhabited<Name> {
    Inhabited::mk(Name::anonymous())
}

/// `Lean.instInhabitedSyntax`: `⟨Syntax.missing⟩`.
pub fn inst_inhabited_syntax() -> Inhabited<Syntax> {
    Inhabited::mk(Syntax::missing())
}

/// `panic msg`: `panicCore msg` (`lean_panic_fn`), the instance's default its value.
pub fn panic(inst: &Inhabited<lean_obj::Obj>, msg: LString) -> lean_obj::Obj {
    lean_obj::lean_h::panic_fn_borrowed(inst.as_obj(), msg)
}

static BYTE_ARRAY_EMPTY: LeanLazy<lean_types::ByteArray> =
    LeanLazy::new(|| lean_types::ByteArray::from_obj(lean_obj::LByteArray::new().into_obj()));

/// `ByteArray.empty`: `ByteArray.emptyWithCapacity 0`.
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
pub fn macro_throw_unsupported(
    _ctx: &MacroContext,
    s: MacroState,
) -> EStateResult<MacroException, MacroState, lean_obj::Obj> {
    EStateResult::error(MacroException::unsupported_syntax(), s)
}

/// `instInhabitedOfMonad`: `default := pure default`.
pub fn inst_inhabited_of_monad(
    inst: Monad<lean_obj::Obj>,
    inst_a: Inhabited<lean_obj::Obj>,
) -> Inhabited<lean_obj::Obj> {
    Inhabited::from_obj(monad_pure(&inst, inst_a.into_obj()))
}

/// `List.lengthTRAux as n`: `n` plus the length of `as`.
pub fn list_length_tr_aux(as_: &List<lean_obj::Obj>, n: Nat) -> Nat {
    n.add(&Nat::from_u64(as_.iter().count() as u64))
}

// ----- Compiled lambdas of Init.Prelude's instances (untyped, as compiled lambdas are) -----

/// `ok a s` of `MacroM`/`EStateM`.
fn estate_ok(a: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    EStateResult::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(a, s).into_obj()
}

/// `Macro.instInhabitedMethods.default`'s `expandMacro? _ := pure none` (`_lam_0`).
pub fn macro_default_expand_macro_q_lam(
    _stx: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(lean_types::Option::<lean_obj::Obj>::none().into_obj(), s)
}

/// Its `getCurrNamespace := pure .anonymous` (`_lam_1`).
pub fn macro_default_get_curr_namespace_lam(
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(Name::anonymous().into_obj(), s)
}

/// Its `hasDecl _ := pure false` (`_lam_2`).
pub fn macro_default_has_decl_lam(
    _n: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(lean_types::Boxed::new(false).into_obj(), s)
}

/// Its `resolveNamespace _ := pure []` (`_lam_3`).
pub fn macro_default_resolve_lam(
    _n: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(List::<lean_obj::Obj>::nil().into_obj(), s)
}

/// Its `resolveGlobalName _ := pure []` (`_lam_4`).
pub fn macro_default_resolve_global_name_lam(
    n: &lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    macro_default_resolve_lam(n, ctx, s)
}

/// `Macro.instMonadQuotationMacroM`'s `getCurrMacroScope` (`_lam_0`): the context's scope.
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
pub fn macro_get_ref_lam(
    ctx: &lean_obj::Obj,
    _unit: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    estate_ok(MacroContext::cast_ref(ctx).r#ref().clone().into_obj(), s)
}

/// Its `withRef ref x` (`_lam_1`): `x` under the context with `ref` (already replaced).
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
pub fn unexpand_with_fresh_macro_scope_lam(
    x: lean_obj::Obj,
    r: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&x).apply2(r.clone(), s)
}

/// Its `withRef ref x` (`_lam_0`): `x` under the new reference.
pub fn unexpand_with_ref_lam(
    r: lean_obj::Obj,
    x: lean_obj::Obj,
    _old: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(&x).apply2(r, s)
}

/// `instMinNat`'s `min` (`_lam_0`).
pub fn inst_min_nat_lam(a: &lean_obj::Obj, b: &lean_obj::Obj) -> lean_obj::Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lean.SourceInfo.getTrailing? info`: an original's trailing whitespace.
pub fn source_info_get_trailing_q(info: &SourceInfo) -> LOption<SubstringRaw> {
    match info.view() {
        SourceInfoView::Original { trailing, .. } => LOption::some(trailing.clone()),
        _ => LOption::none(),
    }
}

/// `withTheReader ρ f x`: the instance's `withReader f x` (a `MonadWithReaderOf` is its function).
pub fn with_the_reader(
    inst: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>,
    f: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply3(lean_obj::Obj::boxed(0), f, x)
}

/// `getHeadInfo?.loop args i` (private): the first head information of `args[i:]`.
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
