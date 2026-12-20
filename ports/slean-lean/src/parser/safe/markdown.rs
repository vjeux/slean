//! Port of Lean v4.37.0's `src/Lean/DocString/Markdown.lean` (Copyright Lean FRO, LLC, Apache
//! 2.0): the string helpers (escaping, code fences, line prefixes and joins) and the renderer
//! ([`render`]: `MarkdownM`, the inline/block/part renderers generic over the extension instances,
//! the custom-element renderer registry, `findSimpleDocString?`). `runMarkdown`, the
//! `mk*MdRenderer` wrappers and the `ElabInline`/`ElabBlock` instance globals stay compiled.

#![forbid(unsafe_code)]

/// `trimEndSpaces s`.
pub fn trim_end_spaces(s: &str) -> String {
    s.trim_end_matches(' ').to_owned()
}

/// `prefixLines p lines`.
pub fn prefix_lines(p: &str, lines: &[String]) -> Vec<String> {
    let p_trim = trim_end_spaces(p);
    lines
        .iter()
        .map(|l| {
            if l.is_empty() {
                p_trim.clone()
            } else {
                format!("{p}{l}")
            }
        })
        .collect()
}

/// `prefixListLines head rest lines`.
pub fn prefix_list_lines(head: &str, rest: &str, lines: &[String]) -> Vec<String> {
    let (head_trim, rest_trim) = (trim_end_spaces(head), trim_end_spaces(rest));
    lines
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let (p, p_trim) = if i == 0 {
                (head, &head_trim)
            } else {
                (rest, &rest_trim)
            };
            if l.is_empty() {
                p_trim.clone()
            } else {
                format!("{p}{l}")
            }
        })
        .collect()
}

/// `joinBlocks blocks`: non-empty blocks separated by an empty line.
pub fn join_blocks(blocks: &[Vec<String>]) -> Vec<String> {
    let mut acc: Vec<String> = Vec::new();
    for b in blocks {
        if b.is_empty() {
            continue;
        }
        if acc.is_empty() {
            acc = b.clone();
        } else {
            acc.push(String::new());
            acc.extend(b.iter().cloned());
        }
    }
    acc
}

/// `glueInlineBoundary l r`: a zero-width space between two backticks.
pub fn glue_inline_boundary(l: &str, r: &str) -> String {
    if l.ends_with('`') && r.starts_with('`') {
        format!("{l}\u{200b}{r}")
    } else {
        format!("{l}{r}")
    }
}

/// `joinInlines parts`: the last line of each part glued to the first of the next.
pub fn join_inlines(parts: &[Vec<String>]) -> Vec<String> {
    let mut acc: Vec<String> = Vec::new();
    for next in parts {
        if next.is_empty() {
            continue;
        }
        if acc.is_empty() {
            acc = next.clone();
        } else {
            let last = acc.len() - 1;
            acc[last] = glue_inline_boundary(&acc[last], &next[0]);
            acc.extend(next[1..].iter().cloned());
        }
    }
    acc
}

/// `midLineSpecial c next?`.
pub fn mid_line_special(c: char, next: Option<char>) -> bool {
    match c {
        '!' => next == Some('['),
        _ => "*_`<[]{}()#".contains(c),
    }
}

/// `markerPrefixSpecial prev? c next?`.
pub fn marker_prefix_special(prev: Option<char>, c: char, next: Option<char>) -> bool {
    let ends_marker = next == Some(' ') || next.is_none();
    match c {
        '>' => true,
        '-' | '+' => ends_marker,
        '.' => prev.is_some_and(|p| p.is_ascii_digit()) && ends_marker,
        _ => mid_line_special(c, next),
    }
}

/// `escape s`: Markdown's special characters escaped (line-start markers in the leading run).
pub fn escape(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    let mut prev: Option<char> = None;
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if marker_prefix_special(prev, c, next) {
            out.push('\\');
        }
        out.push(c);
        prev = Some(c);
        i += 1;
        if !(c.is_ascii_digit() || "> -+. \t".contains(c)) {
            break;
        }
    }
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if mid_line_special(c, next) {
            out.push('\\');
        }
        out.push(c);
        i += 1;
    }
    out
}

/// `longestBacktickRun str`.
pub fn longest_backtick_run(s: &str) -> usize {
    let (mut longest, mut current) = (0, 0);
    for c in s.chars() {
        if c == '`' {
            current += 1;
        } else {
            longest = longest.max(current);
            current = 0;
        }
    }
    longest.max(current)
}

/// `fenceFor atLeast str`.
pub fn fence_for(at_least: usize, s: &str) -> String {
    "`".repeat(at_least.max(longest_backtick_run(s)) + 1)
}

/// `quoteCode str`.
pub fn quote_code(s: &str) -> String {
    let ticks = fence_for(0, s);
    let body = if s.starts_with('`') || s.ends_with('`') {
        format!(" {s} ")
    } else {
        s.to_owned()
    };
    format!("{ticks}{body}{ticks}")
}

/// `splitNewlines str`.
pub fn split_newlines(s: &str) -> Vec<String> {
    s.split('\n').map(str::to_owned).collect()
}

/// `codeBlockLines str`: a fenced code block.
pub fn code_block_lines(s: &str) -> Vec<String> {
    let fence = fence_for(2, s);
    let mut body = split_newlines(s);
    if body.last().is_some_and(|l| l.is_empty()) {
        body.pop();
    }
    let mut v = vec![fence.clone()];
    v.extend(body);
    v.push(fence);
    v
}

/// Port entries of `Lean.DocString.Markdown`, with abi-gen's signatures.
pub mod entries {
    /// `mdRendererHeartbeats`: each element renderer's fresh heartbeat budget, 200000.
    #[lean_obj::lean_export("Lean.Doc.mdRendererHeartbeats", module = "Lean.DocString.Markdown")]
    pub fn md_renderer_heartbeats() -> lean_obj::Nat {
        lean_obj::Nat::small(200000)
    }

    use lean_obj::{LArray, LString, Nat};

    fn strings(a: &LArray<LString>) -> Vec<String> {
        a.iter().map(|s| s.as_str().to_owned()).collect()
    }

    fn larray(v: Vec<String>) -> LArray<LString> {
        LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
    }

    /// `trimEndSpaces`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trimEndSpaces")]
    pub fn trim_end_spaces(s: LString) -> LString {
        LString::new(&super::trim_end_spaces(s.as_str()))
    }
    /// `prefixLines`.
    #[lean_obj::lean_export("Lean.Doc.prefixLines")]
    pub fn prefix_lines(p: LString, lines: LArray<LString>) -> LArray<LString> {
        larray(super::prefix_lines(p.as_str(), &strings(&lines)))
    }
    /// `prefixListLines`.
    #[lean_obj::lean_export("Lean.Doc.prefixListLines")]
    pub fn prefix_list_lines(
        head: LString,
        rest: LString,
        lines: LArray<LString>,
    ) -> LArray<LString> {
        larray(super::prefix_list_lines(
            head.as_str(),
            rest.as_str(),
            &strings(&lines),
        ))
    }
    /// `joinBlocks`.
    #[lean_obj::lean_export("Lean.Doc.joinBlocks", boxed)]
    pub fn join_blocks(blocks: &LArray<LArray<LString>>) -> LArray<LString> {
        let v: Vec<Vec<String>> = blocks.iter().map(strings).collect();
        larray(super::join_blocks(&v))
    }
    /// `glueInlineBoundary`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.glueInlineBoundary",
        boxed
    )]
    pub fn glue_inline_boundary(l: LString, r: &LString) -> LString {
        LString::new(&super::glue_inline_boundary(l.as_str(), r.as_str()))
    }
    /// `joinInlines`.
    #[lean_obj::lean_export("Lean.Doc.joinInlines", boxed)]
    pub fn join_inlines(parts: &LArray<LArray<LString>>) -> LArray<LString> {
        let v: Vec<Vec<String>> = parts.iter().map(strings).collect();
        larray(super::join_inlines(&v))
    }
    /// `escape`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.escape", boxed)]
    pub fn escape(s: &LString) -> LString {
        LString::new(&super::escape(s.as_str()))
    }
    /// `longestBacktickRun`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.longestBacktickRun",
        boxed
    )]
    pub fn longest_backtick_run(s: &LString) -> Nat {
        Nat::small(super::longest_backtick_run(s.as_str()))
    }
    /// `fenceFor`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.fenceFor", boxed)]
    pub fn fence_for(at_least: Nat, s: &LString) -> LString {
        LString::new(&super::fence_for(
            at_least.to_small().unwrap_or(usize::MAX),
            s.as_str(),
        ))
    }
    /// `quoteCode`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.quoteCode")]
    pub fn quote_code(s: LString) -> LString {
        LString::new(&super::quote_code(s.as_str()))
    }
    /// `splitNewlines`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.splitNewlines")]
    pub fn split_newlines(s: LString) -> LArray<LString> {
        larray(super::split_newlines(s.as_str()))
    }
    /// `codeBlockLines`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.codeBlockLines")]
    pub fn code_block_lines(s: LString) -> LArray<LString> {
        larray(super::code_block_lines(s.as_str()))
    }
}

// ---------------------------------------------------------------------------------------------
// Whitespace around inline trees, renderer registries

use lean_obj::{LArray, LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::doc_string::types::{Inline, InlineApi, InlineView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::TreeMapExt as _;

type Inl = Inline<Obj>;

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

fn concat_items(i: &Inl) -> Option<Vec<Inl>> {
    match i.view() {
        InlineView::Concat { content } => Some(content.iter().cloned().collect()),
        _ => None,
    }
}

/// `Inline.empty`.
fn empty() -> Inl {
    Inline::concat(LArray::new())
}

/// `x ++ y` on inlines (`instance : Append (Inline i)`).
pub fn inline_append(x: Inl, y: Inl) -> Inl {
    match (concat_items(&x), concat_items(&y)) {
        (Some(xs), _) if xs.is_empty() => y,
        (_, Some(ys)) if ys.is_empty() => x,
        (Some(mut xs), Some(ys)) => {
            xs.extend(ys);
            Inline::concat(LArray::from_vec(xs))
        }
        (Some(mut xs), None) => {
            xs.push(y);
            Inline::concat(LArray::from_vec(xs))
        }
        (None, Some(ys)) => {
            let mut v = vec![x];
            v.extend(ys);
            Inline::concat(LArray::from_vec(v))
        }
        (None, None) => Inline::concat(LArray::from_vec(vec![x, y])),
    }
}

/// `trimLeft.go`: the leading whitespace of a list of inlines, and the rest.
pub fn trim_left_go(items: &[Inl]) -> (String, Inl) {
    let Some((head, more)) = items.split_first() else {
        return (String::new(), empty());
    };
    match head.view() {
        InlineView::Text { string } => {
            let s = string.as_str();
            if s.chars().all(is_ws) {
                let (pre, post) = trim_left_go(more);
                (format!("{s}{pre}"), post)
            } else {
                let cut = s.find(|c: char| !is_ws(c)).unwrap_or(s.len());
                let rest = Inline::concat(LArray::from_vec(more.to_vec()));
                (
                    s[..cut].to_owned(),
                    inline_append(Inline::text(LString::new(&s[cut..])), rest),
                )
            }
        }
        InlineView::Concat { content } => {
            let mut v: Vec<Inl> = content.iter().cloned().collect();
            v.extend(more.iter().cloned());
            trim_left_go(&v)
        }
        _ => (
            String::new(),
            inline_append(
                head.clone(),
                Inline::concat(LArray::from_vec(more.to_vec())),
            ),
        ),
    }
}

/// `trimLeft inline`.
pub fn trim_left(inline: Inl) -> (String, Inl) {
    trim_left_go(&[inline])
}

/// `trimRight.go`: the trailing whitespace of an array of inlines, and the rest.
pub fn trim_right_go(mut xs: Vec<Inl>) -> (Inl, String) {
    let Some(last) = xs.last().cloned() else {
        return (empty(), String::new());
    };
    match last.view() {
        InlineView::Text { string } => {
            let s = string.as_str();
            xs.pop();
            if s.chars().all(is_ws) {
                let (pre, post) = trim_right_go(xs);
                (pre, format!("{post}{s}"))
            } else {
                let cut = s
                    .rfind(|c: char| !is_ws(c))
                    .map(|i| i + s[i..].chars().next().map_or(1, char::len_utf8))
                    .unwrap_or(0);
                xs.push(Inline::text(LString::new(&s[..cut])));
                (Inline::concat(LArray::from_vec(xs)), s[cut..].to_owned())
            }
        }
        InlineView::Concat { content } => {
            xs.pop();
            xs.extend(content.iter().cloned());
            trim_right_go(xs)
        }
        _ => (Inline::concat(LArray::from_vec(xs)), String::new()),
    }
}

/// `trimRight inline`.
pub fn trim_right(inline: Inl) -> (Inl, String) {
    trim_right_go(vec![inline])
}

/// `foldEntries init es`: every `(tag, renderer)` pair inserted in order.
pub fn fold_entries(
    init: TreeMap<Name, Name>,
    es: &LArray<LArray<lean_types::Prod<Name, Name>>>,
) -> TreeMap<Name, Name> {
    use lean_types::ProdApi;
    es.iter().fold(init, |m, arr| {
        arr.iter().fold(m, |m, p| {
            m.insert(
                slean_rt::containers::name::quick_cmp,
                p.fst().clone(),
                p.snd().clone(),
            )
        })
    })
}

/// Port entries of the whitespace and registry helpers, with abi-gen's signatures.
pub mod entries2 {
    use super::*;
    use lean_types::prelude::*;
    use lean_types::{Prod, ProdApi};

    /// `midLineSpecial`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.midLineSpecial", boxed)]
    pub fn mid_line_special(c: char, next: &lean_types::Option<lean_types::Boxed<u32>>) -> bool {
        super::mid_line_special(c, opt_char(next))
    }
    /// `markerPrefixSpecial`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.markerPrefixSpecial",
        boxed
    )]
    pub fn marker_prefix_special(
        prev: &lean_types::Option<lean_types::Boxed<u32>>,
        c: char,
        next: &lean_types::Option<lean_types::Boxed<u32>>,
    ) -> bool {
        super::marker_prefix_special(opt_char(prev), c, opt_char(next))
    }
    fn opt_char(o: &lean_types::Option<lean_types::Boxed<u32>>) -> Option<char> {
        use lean_types::BoxedApi;
        o.get().and_then(|b| char::from_u32(b.get()))
    }
    /// `trimLeft.go`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trimLeft.go", erased = [0], red_arg(x1))]
    pub fn trim_left_go(items: lean_types::List<Inl>) -> Prod<LString, Inl> {
        let v: Vec<Inl> = items.iter().cloned().collect();
        let (s, i) = super::trim_left_go(&v);
        Prod::new(LString::new(&s), i)
    }
    /// `trimLeft`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trimLeft", erased = [0], red_arg(x1))]
    pub fn trim_left(inline: Inl) -> Prod<LString, Inl> {
        let (s, i) = super::trim_left(inline);
        Prod::new(LString::new(&s), i)
    }
    /// `trimRight.go`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trimRight.go", erased = [0], red_arg(x1))]
    pub fn trim_right_go(xs: LArray<Inl>) -> Prod<Inl, LString> {
        let (i, s) = super::trim_right_go(xs.iter().cloned().collect());
        Prod::new(i, LString::new(&s))
    }
    /// `trimRight`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trimRight", erased = [0], red_arg(x1))]
    pub fn trim_right(inline: Inl) -> Prod<Inl, LString> {
        let (i, s) = super::trim_right(inline);
        Prod::new(i, LString::new(&s))
    }
    /// `trim`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.trim", erased = [0], red_arg(x1))]
    pub fn trim(inline: Inl) -> Prod<LString, Prod<Inl, LString>> {
        let (pre, more) = super::trim_left(inline);
        let (mid, post) = super::trim_right(more);
        Prod::new(LString::new(&pre), Prod::new(mid, LString::new(&post)))
    }
    /// `foldEntries`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.foldEntries", boxed)]
    pub fn fold_entries(init: Obj, es: &LArray<LArray<Prod<Name, Name>>>) -> Obj {
        super::fold_entries(TreeMap::from_obj(init), es).into_obj()
    }
    #[allow(dead_code)]
    fn _p(p: &Prod<Name, Name>) -> &Name {
        p.fst()
    }
}

// ---------------------------------------------------------------------------------------------
// The renderer

/// The renderer: `MarkdownM`'s footnotes and run, the inline/block/part renderers (generic over
/// the `MarkdownInline`/`MarkdownBlock` instances, whose `other` nodes the instance renders with
/// the renderer passed back as a closure), and the custom-element renderers' budget and fallback.
pub mod render {
    use lean_obj::closure::{Closure, MonadFamily};
    use lean_obj::monad::MonadHandle as _;
    use lean_obj::monad::StateLayer;
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::Option as LOption;
    use lean_types::Prod;
    use lean_types::init::prelude::Name;
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::core_m::RecordedDepsApi as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::doc_string::markdown::{
        InlineCtx, InlineCtxApi, MarkdownBlock, MarkdownBlockApi as _, MarkdownInline,
        MarkdownInlineApi as _, State, StateApi,
    };
    use lean_types::lean::doc_string::markdown::{
        MdRendererState, MdRendererStateApi as _, ToMarkdown,
    };
    use lean_types::lean::doc_string::types::{
        Block, BlockView, DescItemApi as _, Inline, InlineApi as _, InlineView, ListItemApi as _,
        MathMode, Part, PartApi as _,
    };
    use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
    use lean_types::lean::exception::Exception;
    use lean_types::monad::{CoreM, MarkdownM};
    use lean_types::prelude::*;

    type Res<T> = Result<T, Exception>;
    type Lines = LArray<LString>;
    type Inl = Inline<Obj>;
    type Blk = Block<Obj, Obj>;

    /// `MarkdownM` as a closure monad.
    pub struct MarkdownFamily;
    impl MonadFamily for MarkdownFamily {
        type Handle<'a> = MarkdownM<'a>;
    }

    fn strings(a: &Lines) -> Vec<String> {
        a.iter().map(|s| s.as_str().to_owned()).collect()
    }

    fn lines(v: Vec<String>) -> Lines {
        LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
    }

    fn one(s: String) -> Vec<String> {
        vec![s]
    }

    fn join_inlines(parts: &[Vec<String>]) -> Vec<String> {
        super::join_inlines(parts)
    }

    fn join_blocks(blocks: &[Vec<String>]) -> Vec<String> {
        super::join_blocks(blocks)
    }

    /// `MarkdownM.addFootnote name body`.
    pub fn add_footnote(m: &mut MarkdownM<'_>, name: LString, body: LString) {
        // `State` is represented by its only field, taken by value: the push reuses the array.
        m.state().update(|s| {
            let footnotes: LArray<Prod<LString, LString>> = ::lean_obj::retype(s);
            State::mk(footnotes.push(Prod::new(name, body)))
        });
    }

    /// The export of `MarkdownM.addFootnote`.
    #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.MarkdownM.addFootnote", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn entry_add_footnote(m: &mut MarkdownM<'_>, name: LString, body: LString) -> Res<Obj> {
        add_footnote(m, name, body);
        Ok(Obj::boxed(0))
    }

    /// Runs the `MarkdownM` action `act` (a closure) on `m`.
    fn run_action(m: &mut MarkdownM<'_>, act: &Obj, args: Vec<Obj>) -> Res<Obj> {
        Closure::cast_ref(act)
            .call(m, args)
            .map_err(Exception::from_obj)
    }

    /// `MarkdownM.run' act`: the lines joined, then the footnotes collected while rendering.
    #[lean_obj::lean_export("Lean.Doc.MarkdownM.run'", boxed)]
    pub fn run_prime(m: &mut CoreM<'_>, act: Obj) -> Res<LString> {
        let (r, st) = StateLayer::run(
            State::mk(LArray::from_vec(Vec::new())),
            m.reborrow(),
            |md| {
                let mut md = md.reborrow();
                run_action(&mut md, &act, Vec::new())
            },
        );
        let main = strings(&Lines::from_obj(r?)).join("\n");
        if st.footnotes().is_empty() {
            return Ok(LString::new(&main));
        }
        let foots: Vec<String> = st
            .footnotes()
            .iter()
            .map(|p| format!("[^{}]:{}", p.fst().as_str(), p.snd().as_str()))
            .collect();
        Ok(LString::new(&format!("{main}\n\n{}", foots.join("\n\n"))))
    }

    mod core_io {
        lean_obj::import! {
            /// `Lean.Core.CoreM.toIO x ctx s` (Lean.CoreM's): `x` run with the current heartbeats as
            /// the context's initial ones, an exception as a user error.
            pub fn core_m_to_io(x: lean_obj::Obj, ctx: lean_types::lean::core_m::Context, s: lean_types::lean::core_m::State) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "l_Lean_Core_CoreM_toIO___redArg";
        }
    }

    /// `runMarkdown env act options currNamespace openDecls cancelTk?`: the `CoreM` action `act`
    /// run against `env` under a minimal context (`fileName := "<docstring>"`, `fileMap :=
    /// default`) through `CoreM.toIO'`.
    #[lean_obj::lean_export("Lean.Doc.runMarkdown", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5, x6, void), red_arg_boxed)]
    pub fn run_markdown(
        env: LeanEnvironment,
        act: Obj,
        options: lean_types::lean::data::options::Options,
        curr_namespace: Name,
        open_decls: lean_types::List<lean_types::lean::data::open_decl::OpenDecl>,
        cancel_tk_q: LOption<lean_types::init::system::cancel_token::CancelToken>,
    ) -> Result<Obj, IoError> {
        use lean_types::lean::core_m::{Cache, DeclNameGenerator};
        use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
        use slean_rt::containers::{HashSetExt as _, PersistentHashMapExt as _};
        let cold = lean_types::lean::core_m::Cold::mk(
            LString::new("<docstring>"),
            crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP
                .get()
                .default()
                .clone(),
            options.clone(),
            Nat::small(1000),
            curr_namespace,
            open_decls,
            Nat::small(0),
            crate::env::core_m::get_max_heartbeats(&options),
            Name::anonymous(),
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .clone(),
            cancel_tk_q,
            lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty(),
        );
        let _flags = crate::core::rt::imports::option_flags_of_options(&options);
        let ctx = lean_types::lean::core_m::Context::mk(
            cold,
            Nat::small(0),
            lean_types::init::prelude::Syntax::missing(),
            crate::env::core_m::option_flags_of_options(&options),
            false,
            lean_types::lean::core_m::DeprecationCheck::All,
            false,
        );
        let recorded_deps = lean_types::lean::core_m::RecordedDeps::mk(
            LArray::new(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            LArray::new(),
            Nat::small(0),
            Nat::small(0),
            Nat::small(0),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
        )
        .into_obj();
        let s = lean_types::lean::core_m::State::mk(
            env,
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .add(&Nat::small(1)),
            lean_types::init::meta_types::NameGenerator::mk(
                Name::str(Name::anonymous(), LString::new("_uniq")),
                Nat::small(1),
            ),
            DeclNameGenerator::mk(Name::anonymous(), Nat::small(1), lean_types::List::nil()),
            lean_types::lean::util::trace::TraceState::mk(
                0,
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ),
            Cache::mk(PersistentHashMap::empty(), PersistentHashMap::empty()),
            lean_obj::Value::from_obj(recorded_deps),
            crate::lean_globals::lean::message::EMPTY.get().clone(),
            lean_types::lean::elab::info_tree::types::InfoState::mk(
                true,
                PersistentHashMap::empty(),
                PersistentHashMap::empty(),
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ),
            LArray::new(),
        );
        let r = core_io::core_m_to_io(act, ctx, s)?;
        Ok(Prod::<Obj, Obj>::cast_ref(&r).fst().clone())
    }

    /// `inlineMarkdown ctx` as the closure an instance's `toMarkdown` gets.
    fn inline_go(inst: &MarkdownInline<Obj>, ctx: &InlineCtx) -> Obj {
        Closure::from_monadic_fn_with::<MarkdownFamily>(
            vec![inst.clone().into_obj(), ctx.clone().into_obj()],
            1,
            |m, caps, mut args| {
                let inst = MarkdownInline::<Obj>::cast_ref(&caps[0]);
                let ctx = InlineCtx::cast_ref(&caps[1]).clone();
                let x = Inl::from_obj(args.remove(0));
                inline_markdown(m, inst, ctx, &x)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            },
        )
        .into_obj()
    }

    /// `blockMarkdown` as the closure an instance's `toMarkdown` gets.
    fn block_go(inst_i: &MarkdownInline<Obj>, inst_b: &MarkdownBlock<Obj, Obj>) -> Obj {
        Closure::from_monadic_fn_with::<MarkdownFamily>(
            vec![inst_i.clone().into_obj(), inst_b.clone().into_obj()],
            1,
            |m, caps, mut args| {
                let inst_i = MarkdownInline::<Obj>::cast_ref(&caps[0]);
                let inst_b = MarkdownBlock::<Obj, Obj>::cast_ref(&caps[1]);
                let b = Blk::from_obj(args.remove(0));
                block_markdown(m, inst_i, inst_b, &b)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            },
        )
        .into_obj()
    }

    fn concat(xs: &LArray<Inl>) -> Inl {
        Inl::concat(xs.clone())
    }

    /// `inlineMarkdown ctx inline` (private): the inline's lines, `ctx` the delimiters already
    /// open around it.
    pub fn inline_markdown(
        m: &mut MarkdownM<'_>,
        inst: &MarkdownInline<Obj>,
        ctx: InlineCtx,
        inline: &Inl,
    ) -> Res<Lines> {
        let map =
            |m: &mut MarkdownM<'_>, xs: &LArray<Inl>, ctx: &InlineCtx| -> Res<Vec<Vec<String>>> {
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    parts.push(strings(&inline_markdown(m, inst, ctx.clone(), x)?));
                }
                Ok(parts)
            };
        Ok(match inline.view() {
            InlineView::Text { string } => lines(one(super::escape(string.as_str()))),
            InlineView::Linebreak { .. } => lines(vec![String::new(), String::new()]),
            InlineView::Emph { content } => {
                let (pre, rest) = super::trim_left(concat(content));
                let (mid, post) = super::trim_right(rest);
                let inner = inline_markdown(m, inst, ctx.clone().with_in_emph(true), &mid)?;
                let mut pieces: Vec<Vec<String>> = Vec::new();
                if !pre.is_empty() {
                    pieces.push(one(pre));
                }
                if !ctx.in_emph() {
                    pieces.push(one("*".to_owned()));
                }
                pieces.push(strings(&inner));
                if !ctx.in_emph() {
                    pieces.push(one("*".to_owned()));
                }
                if !post.is_empty() {
                    pieces.push(one(post));
                }
                lines(join_inlines(&pieces))
            }
            InlineView::Bold { content } => {
                let (pre, rest) = super::trim_left(concat(content));
                let (mid, post) = super::trim_right(rest);
                let inner = inline_markdown(m, inst, ctx.clone().with_in_bold(true), &mid)?;
                let mut pieces: Vec<Vec<String>> = Vec::new();
                if !pre.is_empty() {
                    pieces.push(one(pre));
                }
                if !ctx.in_bold() {
                    pieces.push(one("**".to_owned()));
                }
                pieces.push(strings(&inner));
                if !ctx.in_bold() {
                    pieces.push(one("**".to_owned()));
                }
                if !post.is_empty() {
                    pieces.push(one(post));
                }
                lines(join_inlines(&pieces))
            }
            InlineView::Concat { content } => lines(join_inlines(&map(m, content, &ctx)?)),
            InlineView::Link { content, url } => {
                if ctx.in_link() {
                    lines(join_inlines(&map(m, content, &ctx)?))
                } else {
                    let inner =
                        inline_markdown(m, inst, ctx.clone().with_in_link(true), &concat(content))?;
                    lines(join_inlines(&[
                        one("[".to_owned()),
                        strings(&inner),
                        one(format!("]({})", url.as_str())),
                    ]))
                }
            }
            InlineView::Image { alt, url } => lines(one(format!(
                "![{}]({})",
                super::escape(alt.as_str()),
                url.as_str()
            ))),
            InlineView::Footnote { name, content } => {
                let parts = map(m, content, &ctx)?;
                let body = join_inlines(&parts).join("\n");
                add_footnote(m, name.clone(), LString::new(&body));
                lines(one(format!("[^{}]", name.as_str())))
            }
            InlineView::Code { string } => lines(one(super::quote_code(string.as_str()))),
            InlineView::Math { mode, string } => match mode {
                MathMode::Display => lines(one(format!("$${}$$", string.as_str()))),
                _ => lines(one(format!("${}$", string.as_str()))),
            },
            InlineView::Other { container, content } => {
                let go = inline_go(inst, &ctx);
                let r = run_action(
                    m,
                    inst.to_markdown(),
                    vec![go, container.clone(), content.clone().into_obj()],
                )?;
                Lines::from_obj(r)
            }
            InlineView::_Phantom(..) => unreachable!(),
        })
    }

    /// `blockMarkdown block` (private).
    pub fn block_markdown(
        m: &mut MarkdownM<'_>,
        inst_i: &MarkdownInline<Obj>,
        inst_b: &MarkdownBlock<Obj, Obj>,
        block: &Blk,
    ) -> Res<Lines> {
        let top = || InlineCtx::mk(false, false, false);
        let map = |m: &mut MarkdownM<'_>, bs: &LArray<Blk>| -> Res<Vec<Vec<String>>> {
            let mut parts = Vec::with_capacity(bs.len());
            for b in bs.iter() {
                parts.push(strings(&block_markdown(m, inst_i, inst_b, b)?));
            }
            Ok(parts)
        };
        Ok(match block.view() {
            BlockView::Para { contents } => inline_markdown(m, inst_i, top(), &concat(contents))?,
            BlockView::Concat { content } => lines(join_blocks(&map(m, content)?)),
            BlockView::Blockquote { items } => {
                lines(super::prefix_lines("> ", &join_blocks(&map(m, items)?)))
            }
            BlockView::Ul { items } => {
                let mut rendered = Vec::with_capacity(items.len());
                for item in items.iter() {
                    let inner = map(m, item.contents())?;
                    rendered.push(super::prefix_list_lines("* ", "  ", &join_blocks(&inner)));
                }
                lines(join_blocks(&rendered))
            }
            BlockView::Ol { start, items } => {
                let mut out: Vec<Vec<String>> = Vec::new();
                // `max 1 start.toNat`
                let mut n: Nat = {
                    let s = start.to_nat();
                    if s < Nat::small(1) { Nat::small(1) } else { s }
                };
                for item in items.iter() {
                    let head = format!("{n}. ");
                    let cont = " ".repeat(head.len());
                    let inner = map(m, item.contents())?;
                    out.push(super::prefix_list_lines(&head, &cont, &join_blocks(&inner)));
                    n = n.add(&Nat::small(1));
                }
                lines(join_blocks(&out))
            }
            BlockView::Dl { items } => {
                let mut rendered = Vec::with_capacity(items.len());
                for item in items.iter() {
                    let term = inline_markdown(m, inst_i, top(), &Inl::bold(item.term().clone()))?;
                    let desc = map(m, item.desc())?;
                    let term_with_colon = join_inlines(&[strings(&term), one(":".to_owned())]);
                    let body = if item.desc().len() <= 1 {
                        let mut v = term_with_colon;
                        v.extend(join_blocks(&desc));
                        v
                    } else {
                        let mut all = vec![term_with_colon];
                        all.extend(desc);
                        join_blocks(&all)
                    };
                    rendered.push(super::prefix_list_lines("* ", "  ", &body));
                }
                lines(join_blocks(&rendered))
            }
            BlockView::Code { content } => lines(super::code_block_lines(content.as_str())),
            BlockView::Other { container, content } => {
                let go_i = inline_go(inst_i, &top());
                let go_b = block_go(inst_i, inst_b);
                let r = run_action(
                    m,
                    inst_b.to_markdown(),
                    vec![go_i, go_b, container.clone(), content.clone().into_obj()],
                )?;
                Lines::from_obj(r)
            }
            BlockView::_Phantom(..) => unreachable!(),
        })
    }

    /// `partMarkdown level part`: the part's heading at `level` (`#` for 0), its content and its
    /// subparts one level down.
    pub fn part_markdown(
        m: &mut MarkdownM<'_>,
        inst_i: &MarkdownInline<Obj>,
        inst_b: &MarkdownBlock<Obj, Obj>,
        level: &Nat,
        part: &Part<Obj, Obj, Obj>,
    ) -> Res<Lines> {
        let mut title_parts = Vec::with_capacity(part.title().len());
        for t in part.title().iter() {
            title_parts.push(strings(&inline_markdown(
                m,
                inst_i,
                InlineCtx::mk(false, false, false),
                t,
            )?));
        }
        let hashes = level.to_small().map_or(usize::MAX, |l| l.saturating_add(1));
        let header = format!("{} ", "#".repeat(hashes));
        let mut title = vec![one(header)];
        title.extend(title_parts);
        let title_line = join_inlines(&title);
        let mut content = Vec::with_capacity(part.content().len());
        for b in part.content().iter() {
            content.push(strings(&block_markdown(m, inst_i, inst_b, b)?));
        }
        let next = level.add(&Nat::small(1));
        let mut subs = Vec::with_capacity(part.sub_parts().len());
        for p in part.sub_parts().iter() {
            subs.push(strings(&part_markdown(m, inst_i, inst_b, &next, p)?));
        }
        let mut all = vec![title_line];
        all.extend(content);
        all.extend(subs);
        Ok(lines(join_blocks(&all)))
    }

    /// The `mdRendererHeartbeats` budget.
    const MD_RENDERER_HEARTBEATS: u64 = 200000;

    /// `withMdRendererBudget x`: `x` with a fresh `mdRendererHeartbeats` budget.
    pub fn with_md_renderer_budget(m: &mut MarkdownM<'_>, x: &Obj) -> Res<Obj> {
        let now = lean_types::externs::init::system::io::get_num_heartbeats();
        let ctx = m.inner().ctx().clone();
        let cold = ctx
            .to_cold()
            .clone()
            .with_max_heartbeats(Nat::from_u64(MD_RENDERER_HEARTBEATS))
            .with_init_heartbeats(now);
        let ctx = ctx.with_to_cold(cold);
        let mut md = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
        run_action(&mut md, x, Vec::new())
    }

    /// The export of `withMdRendererBudget`.
    #[lean_obj::lean_export("Lean.Doc.withMdRendererBudget", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn entry_with_md_renderer_budget(m: &mut MarkdownM<'_>, x: Obj) -> Res<Obj> {
        with_md_renderer_budget(m, &x)
    }

    /// `withRendererFallback fallback act`: `act` under the budget; when it fails (an error or a
    /// runtime limit, not an interrupt) the state is restored and `fallback` renders instead.
    #[lean_obj::lean_export("Lean.Doc.withRendererFallback", boxed)]
    pub fn with_renderer_fallback(m: &mut MarkdownM<'_>, fallback: Obj, act: Obj) -> Res<Lines> {
        let saved = m.get_state();
        match with_md_renderer_budget(m, &act) {
            Ok(r) => Ok(Lines::from_obj(r)),
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex) {
                    return Err(ex);
                }
                m.state().set(saved);
                Ok(Lines::from_obj(run_action(m, &fallback, Vec::new())?))
            }
        }
    }
    /// The export of `partMarkdown` (and of its `_redArg`).
    #[lean_obj::lean_export("Lean.Doc.partMarkdown", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5 borrowed, x6, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn entry_part_markdown(
        m: &mut MarkdownM<'_>,
        inst_i: MarkdownInline<Obj>,
        inst_b: MarkdownBlock<Obj, Obj>,
        level: &Nat,
        part: Part<Obj, Obj, Obj>,
    ) -> Res<Lines> {
        part_markdown(m, &inst_i, &inst_b, level, &part)
    }

    /// `instToMarkdownInlineOfMarkdownInline`: `toMarkdown := inlineMarkdown {}`.
    #[lean_obj::lean_export("Lean.Doc.instToMarkdownInlineOfMarkdownInline", erased = [0], red_arg(x1))]
    pub fn inst_to_markdown_inline(inst: MarkdownInline<Obj>) -> ToMarkdown<Inl> {
        ToMarkdown::from_obj(inline_go(&inst, &InlineCtx::mk(false, false, false)))
    }

    /// `instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock`: `toMarkdown := blockMarkdown`.
    #[lean_obj::lean_export("Lean.Doc.instToMarkdownBlockOfMarkdownInlineOfMarkdownBlock", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_to_markdown_block(
        inst_i: MarkdownInline<Obj>,
        inst_b: MarkdownBlock<Obj, Obj>,
    ) -> ToMarkdown<Blk> {
        ToMarkdown::from_obj(block_go(&inst_i, &inst_b))
    }

    /// `instToMarkdownPartOfMarkdownInlineOfMarkdownBlock`: `toMarkdown part := partMarkdown 0
    /// part`.
    #[lean_obj::lean_export("Lean.Doc.instToMarkdownPartOfMarkdownInlineOfMarkdownBlock", erased = [0, 1, 2], red_arg(x3, x4))]
    pub fn inst_to_markdown_part(
        inst_i: MarkdownInline<Obj>,
        inst_b: MarkdownBlock<Obj, Obj>,
    ) -> ToMarkdown<Part<Obj, Obj, Obj>> {
        ToMarkdown::from_obj(
            Closure::from_monadic_fn_with::<MarkdownFamily>(
                vec![inst_i.into_obj(), inst_b.into_obj()],
                1,
                |m, caps, mut args| {
                    let inst_i = MarkdownInline::<Obj>::cast_ref(&caps[0]);
                    let inst_b = MarkdownBlock::<Obj, Obj>::cast_ref(&caps[1]);
                    let part = Part::<Obj, Obj, Obj>::from_obj(args.remove(0));
                    part_markdown(m, inst_i, inst_b, &Nat::small(0), &part)
                        .map(|r| r.into_obj())
                        .map_err(|e| e.into_obj())
                },
            )
            .into_obj(),
        )
    }

    /// The renderer registered for `ty` in `ext` (the current module's, else an imported one's),
    /// evaluated; else the builtin one in `builtins`.
    fn renderer_for(
        m: &mut CoreM<'_>,
        ext: &PersistentEnvExtension<Prod<Name, Name>, Prod<Name, Name>, MdRendererState>,
        builtins: &Obj,
        ty: &Name,
    ) -> Res<LOption<Obj>> {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        use lean_types::lean_std::data::tree_map::basic::TreeMap;
        use slean_rt::containers::TreeMapExt as _;
        use slean_rt::containers::name::quick_cmp;
        let env = m.with_state(|s| s.env().clone());
        let am = ext.to_env_extension().async_mode().clone();
        let s = crate::env::typed::persistent_ext_get_state(
            crate::lean_globals::lean::doc_string::markdown::INST_INHABITED_MD_RENDERER_STATE
                .get()
                .clone(),
            ext,
            env.clone(),
            &am,
            Name::anonymous(),
            false,
        );
        let find = |map: &Obj| {
            TreeMap::<Name, Name>::cast_ref(map)
                .get(quick_cmp, ty)
                .cloned()
        };
        match find(s.current()).or_else(|| find(s.imported())) {
            Some(d) => Ok(LOption::some(eval_const(m, &d)?)),
            None => {
                let r = lean_obj::monad::LeanRef::<Obj>::new(builtins.clone())
                    .expect("a builtin renderer table")
                    .get();
                Ok(
                    match TreeMap::<Name, Obj>::cast_ref(&r).get(quick_cmp, ty) {
                        Some(f) => LOption::some(f.clone()),
                        None => LOption::none(),
                    },
                )
            }
        }
    }

    /// `evalConst α d` in `CoreM` (Lean/MonadEnv.lean): slean-core's shared port.
    fn eval_const(m: &mut CoreM<'_>, d: &Name) -> Res<Obj> {
        crate::core::rt::monad_env::eval_const(m, d, true)
    }

    /// `inlineRendererForUnsafe type` (private).
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.inlineRendererForUnsafe",
        boxed
    )]
    pub fn inline_renderer_for_unsafe(m: &mut CoreM<'_>, ty: &Name) -> Res<LOption<Obj>> {
        renderer_for(
            m,
            crate::lean_globals::lean::doc_string::markdown::DOC_INLINE_MD_EXT.get(),
            crate::lean_globals::lean::doc_string::markdown::BUILTIN_INLINE_MD_RENDERERS.get(),
            ty,
        )
    }

    /// `blockRendererForUnsafe typeName` (private).
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.blockRendererForUnsafe",
        boxed
    )]
    pub fn block_renderer_for_unsafe(m: &mut CoreM<'_>, ty: &Name) -> Res<LOption<Obj>> {
        renderer_for(
            m,
            crate::lean_globals::lean::doc_string::markdown::DOC_BLOCK_MD_EXT.get(),
            crate::lean_globals::lean::doc_string::markdown::BUILTIN_BLOCK_MD_RENDERERS.get(),
            ty,
        )
    }

    /// `builtins.modify (·.insert type r)`.
    fn add_builtin(builtins: &Obj, ty: Name, r: Obj) {
        use lean_types::lean_std::data::tree_map::basic::TreeMap;
        use slean_rt::containers::TreeMapExt as _;
        lean_obj::monad::LeanRef::<Obj>::new(builtins.clone())
            .expect("a builtin renderer table")
            .modify(|t| {
                TreeMap::<Name, Obj>::from_obj(t)
                    .insert(slean_rt::containers::name::quick_cmp, ty, r)
                    .into_obj()
            });
    }

    /// `addBuiltinInlineMdRenderer type r`.
    #[lean_obj::lean_export("Lean.Doc.addBuiltinInlineMdRenderer", io, boxed, types(ret = "()"))]
    pub fn add_builtin_inline_md_renderer(ty: Name, r: Obj) -> Result<Obj, IoError> {
        add_builtin(
            crate::lean_globals::lean::doc_string::markdown::BUILTIN_INLINE_MD_RENDERERS.get(),
            ty,
            r,
        );
        Ok(Obj::boxed(0))
    }

    /// `addBuiltinBlockMdRenderer type r`.
    #[lean_obj::lean_export("Lean.Doc.addBuiltinBlockMdRenderer", io, boxed, types(ret = "()"))]
    pub fn add_builtin_block_md_renderer(ty: Name, r: Obj) -> Result<Obj, IoError> {
        add_builtin(
            crate::lean_globals::lean::doc_string::markdown::BUILTIN_BLOCK_MD_RENDERERS.get(),
            ty,
            r,
        );
        Ok(Obj::boxed(0))
    }

    /// `findSimpleDocString? env declName includeBuiltin options currNamespace openDecls
    /// cancelTk?`: the declaration's docstring, a Verso one rendered as Markdown (in a minimal
    /// `CoreM` over `env`, through `runMarkdown`).
    #[lean_obj::lean_export("Lean.findSimpleDocString?", io, boxed)]
    pub fn find_simple_doc_string_q(
        env: LeanEnvironment,
        decl_name: Name,
        include_builtin: bool,
        options: lean_types::lean::data::options::Options,
        curr_namespace: Name,
        open_decls: lean_types::List<lean_types::lean::data::open_decl::OpenDecl>,
        cancel_tk: LOption<lean_types::init::system::cancel_token::CancelToken>,
    ) -> Result<LOption<LString>, IoError> {
        use lean_types::init::core::SumView;
        let r = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
            env.clone(),
            decl_name,
            include_builtin,
        )?;
        let Some(doc) = r.get().cloned() else {
            return Ok(LOption::none());
        };
        match doc.view() {
            SumView::Inl { val } => Ok(LOption::some(val.clone())),
            SumView::Inr { val } => {
                // `Doc.ToMarkdown.toMarkdown verso`, then `MarkdownM.run'` of it in `CoreM`.
                let act = Closure::cast_ref(
                    crate::lean_globals::lean::doc_string::markdown::INST_TO_MARKDOWN_VERSO_DOC_STRING
                        .get()
                        .as_obj(),
                )
                .apply1(val.clone().into_obj());
                let core_act = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                    vec![act],
                    0,
                    |m, caps, _| {
                        run_prime(m, caps[0].clone())
                            .map(|s| s.into_obj())
                            .map_err(|e| e.into_obj())
                    },
                );
                let s = crate::parser::safe::markdown::render::run_markdown(
                    env,
                    core_act.into_obj(),
                    options,
                    curr_namespace,
                    open_decls,
                    cancel_tk,
                )?;
                Ok(LOption::some(LString::from_obj(s)))
            }
            SumView::_Phantom(..) => unreachable!(),
        }
    }
}

/// `mkInlineMdRenderer α f` / `mkBlockMdRenderer α f` (Lean/DocString/Markdown.lean): a typed
/// renderer as a renderer of `Dynamic` custom elements; an element of another type renders its
/// fallback content.
pub mod renderer_entries {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, LString, Obj, Value};
    use lean_types::OptionApi as _;
    use lean_types::init::dynamic::TypeName;
    use lean_types::lean::doc_string::extension::{ElabBlock, ElabInline};
    use lean_types::lean::doc_string::types::{Block, Inline};
    use lean_types::lean::exception::Exception;
    use lean_types::monad::MarkdownM;

    type R<T> = Result<T, Exception>;

    /// `val.get? α`.
    fn dynamic_get(val: &Obj, inst: &TypeName<Obj>) -> Option<Obj> {
        slean_init::system::init::dynamic::get_q_impl(val, inst)
            .get()
            .cloned()
    }

    fn call(m: &mut MarkdownM<'_>, f: &Obj, args: Vec<Obj>) -> R<LArray<LString>> {
        Closure::cast_ref(f)
            .call(m, args)
            .map(LArray::<LString>::from_obj)
            .map_err(Exception::from_obj)
    }

    /// `fun go val content => match val.get? α with | some x => f go x content
    ///   | none => return joinInlines (← content.mapM go)`.
    #[lean_obj::lean_export("Lean.Doc.mkInlineMdRenderer", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_inline_md_renderer(
        m: &mut MarkdownM<'_>,
        inst: &TypeName<Obj>,
        f: Obj,
        go: Obj,
        val: &Obj,
        content: LArray<Inline<ElabInline>>,
    ) -> R<LArray<LString>> {
        if let Some(x) = dynamic_get(val, inst) {
            return call(m, &f, vec![go, x, content.into_obj()]);
        }
        let mut parts = Vec::with_capacity(content.len());
        for c in content.iter() {
            parts.push(call(m, &go, vec![c.clone().into_obj()])?);
        }
        Ok(super::entries::join_inlines(&LArray::from_vec(parts)))
    }

    /// `fun goI goB val content => match val.get? α with | some x => f goI goB x content
    ///   | none => return joinBlocks (← content.mapM goB)`.
    #[lean_obj::lean_export("Lean.Doc.mkBlockMdRenderer", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5 borrowed, x6, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn mk_block_md_renderer(
        m: &mut MarkdownM<'_>,
        inst: &TypeName<Obj>,
        f: Obj,
        go_i: Obj,
        go_b: Obj,
        val: &Obj,
        content: LArray<Block<ElabInline, ElabBlock>>,
    ) -> R<LArray<LString>> {
        if let Some(x) = dynamic_get(val, inst) {
            return call(m, &f, vec![go_i, go_b, x, content.into_obj()]);
        }
        let mut parts = Vec::with_capacity(content.len());
        for c in content.iter() {
            parts.push(call(m, &go_b, vec![c.clone().into_obj()])?);
        }
        Ok(super::entries::join_blocks(&LArray::from_vec(parts)))
    }
}

/// The lambdas of Lean/DocString/Markdown.lean's instances (`MarkdownInline Empty`, `MarkdownInline
/// ElabInline`, `MarkdownBlock ElabInline ElabBlock`, `ToMarkdown VersoDocString`, `ToMarkdown
/// VersoModuleDocs.Snippet`), which their generated instance constants close over. The monad
/// dictionaries the compiled lambdas capture are `MarkdownM`'s own and go unused here.
pub mod instance_entries {
    use super::render::{
        MarkdownFamily, block_markdown, block_renderer_for_unsafe, inline_renderer_for_unsafe,
        part_markdown, with_renderer_fallback,
    };
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::OptionApi as _;
    use lean_types::lean::doc_string::markdown::{MarkdownBlock, MarkdownInline};
    use lean_types::lean::doc_string::types::{Block, Part};
    use lean_types::lean::exception::Exception;
    use lean_types::monad::MarkdownM;

    type Res<T> = Result<T, Exception>;
    type Lines = LArray<LString>;

    mod imports {
        lean_obj::import! {
            /// `Dynamic.typeName` (private implementation).
            pub fn dynamic_type_name(val: &lean_obj::Obj) -> lean_types::init::prelude::Name =
                "l___private_Init_Dynamic_0__Dynamic_typeNameImpl";
            /// lean.h's `lean_internal_panic_unreachable` (it does not return).
            pub fn internal_panic_unreachable() -> lean_obj::Obj = "lean_internal_panic_unreachable";
        }
    }

    fn call(m: &mut MarkdownM<'_>, f: &Obj, args: Vec<Obj>) -> Res<Lines> {
        Closure::cast_ref(f)
            .call(m, args)
            .map(Lines::from_obj)
            .map_err(Exception::from_obj)
    }

    /// `content.mapM go`.
    fn map_go(m: &mut MarkdownM<'_>, go: &Obj, content: &LArray<Obj>) -> Res<LArray<Lines>> {
        let mut parts = Vec::with_capacity(content.len());
        for c in content.iter() {
            parts.push(call(m, go, vec![c.clone()])?);
        }
        Ok(LArray::from_vec(parts))
    }

    /// `instance : MarkdownInline Empty`'s `toMarkdown := nofun` (`_lam_0`): unreachable.
    #[lean_obj::lean_export("Lean.Doc.instMarkdownInlineEmpty._lam_0", world, boxed)]
    pub fn inst_markdown_inline_empty_lam_0(
        _go: &Obj,
        _e: u8,
        _content: &Obj,
        _sref: &Obj,
        _cctx: &Obj,
        _csref: &Obj,
    ) -> Obj {
        imports::internal_panic_unreachable()
    }

    /// `MarkdownInline ElabInline`'s `fallback`'s tail (`_lam_0`): `return joinInlines lines`.
    #[lean_obj::lean_export(
        "Lean.Doc.instMarkdownInlineElabInline._lam_0",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_markdown_inline_elab_inline_lam_0(_m: &mut MarkdownM<'_>, lines: &Obj) -> Res<Obj> {
        Ok(super::entries::join_inlines(LArray::<Lines>::cast_ref(lines)).into_obj())
    }

    /// `MarkdownBlock ElabInline ElabBlock`'s `fallback`'s tail (`_lam_0`): `return joinBlocks
    /// lines`.
    #[lean_obj::lean_export(
        "Lean.Doc.instMarkdownBlockElabInlineElabBlock._lam_0",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_markdown_block_elab_inline_elab_block_lam_0(
        _m: &mut MarkdownM<'_>,
        lines: &Obj,
    ) -> Res<Obj> {
        Ok(super::entries::join_blocks(LArray::<Lines>::cast_ref(lines)).into_obj())
    }

    /// `instance : MarkdownInline ElabInline`'s `toMarkdown go container content` (`_lam_1`): a
    /// custom element rendered by the renderer registered for its type (under
    /// `withRendererFallback`), else, and for a deferred element, `joinInlines (← content.mapM go)`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Doc.instMarkdownInlineElabInline._lam_1",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_markdown_inline_elab_inline_lam_1(
        m: &mut MarkdownM<'_>,
        _monad: Obj,
        _bind: Obj,
        _f: Obj,
        go: Obj,
        container: Obj,
        content: Obj,
    ) -> Res<Obj> {
        let content = LArray::<Obj>::from_obj(content);
        if container.tag() == Some(0) {
            // `.custom val`
            let val = container
                .ctor()
                .expect("ElabInline.custom")
                .field(0)
                .clone();
            let ty = imports::dynamic_type_name(&val);
            if let Some(r) = inline_renderer_for_unsafe(m.inner_mut(), &ty)?
                .get()
                .cloned()
            {
                let (go2, content2) = (go.clone(), content.clone());
                let fallback = Closure::from_monadic_fn_local::<MarkdownFamily>(0, move |m, _| {
                    map_go(m, &go2, &content2)
                        .map(|ls| super::entries::join_inlines(&ls).into_obj())
                        .map_err(Exception::into_obj)
                });
                let act = Closure::cast_ref(&r).apply3(go, val, content.into_obj());
                return with_renderer_fallback(m, fallback.into_obj(), act).map(Value::into_obj);
            }
        }
        let lines = map_go(m, &go, &content)?;
        Ok(super::entries::join_inlines(&lines).into_obj())
    }

    /// `instance : MarkdownBlock ElabInline ElabBlock`'s `toMarkdown goI goB container content`
    /// (`_lam_1`): a custom block rendered by the renderer registered for its type (under
    /// `withRendererFallback`), else, and for a deferred block, `joinBlocks (← content.mapM goB)`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Doc.instMarkdownBlockElabInlineElabBlock._lam_1",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_markdown_block_elab_inline_elab_block_lam_1(
        m: &mut MarkdownM<'_>,
        _monad: Obj,
        _bind: Obj,
        _f: Obj,
        go_i: Obj,
        go_b: Obj,
        container: Obj,
        content: Obj,
    ) -> Res<Obj> {
        let content = LArray::<Obj>::from_obj(content);
        if container.tag() == Some(0) {
            // `.custom val`
            let val = container.ctor().expect("ElabBlock.custom").field(0).clone();
            let ty = imports::dynamic_type_name(&val);
            if let Some(r) = block_renderer_for_unsafe(m.inner_mut(), &ty)?
                .get()
                .cloned()
            {
                let (go2, content2) = (go_b.clone(), content.clone());
                let fallback = Closure::from_monadic_fn_local::<MarkdownFamily>(0, move |m, _| {
                    map_go(m, &go2, &content2)
                        .map(|ls| super::entries::join_blocks(&ls).into_obj())
                        .map_err(Exception::into_obj)
                });
                let act = Closure::cast_ref(&r).apply4(go_i, go_b, val, content.into_obj());
                return with_renderer_fallback(m, fallback.into_obj(), act).map(Value::into_obj);
            }
        }
        let lines = map_go(m, &go_b, &content)?;
        Ok(super::entries::join_blocks(&lines).into_obj())
    }

    /// `joinBlocks (← blocks.mapM toMarkdown ++ ← parts)`, the blocks by `blockMarkdown`.
    fn blocks_then(
        m: &mut MarkdownM<'_>,
        inst_i: &MarkdownInline<Obj>,
        inst_b: &MarkdownBlock<Obj, Obj>,
        blocks: &LArray<Obj>,
        parts: impl FnOnce(&mut MarkdownM<'_>) -> Res<Vec<Lines>>,
    ) -> Res<Lines> {
        let mut all: Vec<Lines> = Vec::with_capacity(blocks.len());
        for b in blocks.iter() {
            all.push(block_markdown(
                m,
                inst_i,
                inst_b,
                Block::<Obj, Obj>::cast_ref(b),
            )?);
        }
        all.extend(parts(m)?);
        Ok(super::entries::join_blocks(&LArray::from_vec(all)))
    }

    /// `instance : ToMarkdown VersoDocString`'s part renderer (`_lam_0`): `partMarkdown 0 part`.
    #[lean_obj::lean_export(
        "Lean.Doc.instToMarkdownVersoDocString._lam_0",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_to_markdown_verso_doc_string_lam_0(
        m: &mut MarkdownM<'_>,
        inst_i: Obj,
        inst_b: Obj,
        part: Obj,
    ) -> Res<Obj> {
        part_markdown(
            m,
            MarkdownInline::<Obj>::cast_ref(&inst_i),
            MarkdownBlock::<Obj, Obj>::cast_ref(&inst_b),
            &Nat::small(0),
            Part::<Obj, Obj, Obj>::cast_ref(&part),
        )
        .map(Value::into_obj)
    }

    /// `instance : ToMarkdown VersoDocString`'s `toMarkdown { text, subsections }` (`_lam_1`):
    /// `joinBlocks (← text.mapM toMarkdown ++ ← subsections.mapM toMarkdown)`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Doc.instToMarkdownVersoDocString._lam_1",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_to_markdown_verso_doc_string_lam_1(
        m: &mut MarkdownM<'_>,
        inst_i: Obj,
        inst_b: Obj,
        _monad: Obj,
        f: Obj,
        x: Obj,
    ) -> Res<Obj> {
        let fields = x.ctor().expect("a VersoDocString");
        let text = LArray::<Obj>::from_obj(fields.field(0).clone());
        let subsections = LArray::<Obj>::from_obj(fields.field(1).clone());
        blocks_then(
            m,
            MarkdownInline::<Obj>::cast_ref(&inst_i),
            MarkdownBlock::<Obj, Obj>::cast_ref(&inst_b),
            &text,
            |m| {
                let mut parts = Vec::with_capacity(subsections.len());
                for p in subsections.iter() {
                    parts.push(call(m, &f, vec![p.clone()])?);
                }
                Ok(parts)
            },
        )
        .map(Value::into_obj)
    }

    /// `instance : ToMarkdown VersoModuleDocs.Snippet`'s section renderer (`_lam_0`):
    /// `fun (level, _, part) => partMarkdown level part`.
    #[lean_obj::lean_export(
        "Lean.Doc.instToMarkdownSnippet._lam_0",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_to_markdown_snippet_lam_0(
        m: &mut MarkdownM<'_>,
        inst_i: Obj,
        inst_b: Obj,
        x: Obj,
    ) -> Res<Obj> {
        let p = x.ctor().expect("a Prod");
        let level = Nat::from_obj(p.field(0).clone());
        let rest = p.field(1).ctor().expect("a Prod");
        part_markdown(
            m,
            MarkdownInline::<Obj>::cast_ref(&inst_i),
            MarkdownBlock::<Obj, Obj>::cast_ref(&inst_b),
            &level,
            Part::<Obj, Obj, Obj>::cast_ref(rest.field(1)),
        )
        .map(Value::into_obj)
    }

    /// `instance : ToMarkdown VersoModuleDocs.Snippet`'s `toMarkdown { text, sections, .. }`
    /// (`_lam_1`): `joinBlocks (← text.mapM toMarkdown ++ ← sections.mapM fun (level, _, part) =>
    /// partMarkdown level part)`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Doc.instToMarkdownSnippet._lam_1",
        via = "Lean.Doc.MarkdownM",
        boxed
    )]
    pub fn inst_to_markdown_snippet_lam_1(
        m: &mut MarkdownM<'_>,
        inst_i: Obj,
        inst_b: Obj,
        _monad: Obj,
        f: Obj,
        x: Obj,
    ) -> Res<Obj> {
        let fields = x.ctor().expect("a Snippet");
        let text = LArray::<Obj>::from_obj(fields.field(0).clone());
        let sections = LArray::<Obj>::from_obj(fields.field(1).clone());
        blocks_then(
            m,
            MarkdownInline::<Obj>::cast_ref(&inst_i),
            MarkdownBlock::<Obj, Obj>::cast_ref(&inst_b),
            &text,
            |m| {
                let mut parts = Vec::with_capacity(sections.len());
                for s in sections.iter() {
                    parts.push(call(m, &f, vec![s.clone()])?);
                }
                Ok(parts)
            },
        )
        .map(Value::into_obj)
    }
}

/// Startup code of `src/Lean/DocString/Markdown.lean`: the `docInlineMdExt` and `docBlockMdExt`
/// registrations (`registerPersistentEnvExtension` with the descriptor the compiled code builds:
/// both share one set of lambdas, `asyncMode := .mainOnly`) and the builtin renderer refs.
pub mod startup {
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;

    type IoError = lean_types::init::system::io_error::Error;

    lean_obj::import! {
        fn register_persistent_env_extension_red_arg(descr: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> =
            "l_Lean_registerPersistentEnvExtensionUnsafe___redArg"(descr);
        pap fn export_entries() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed" / 1;
        pap fn stats() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed" / 1;
        pap fn export_entries_ex() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed" / 2;
        pap fn add_entry() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2_" / 2;
        pap fn add_imported(empty: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed" / 4;
        pap fn mk_initial(dflt: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_DocString_Markdown_0__Lean_Doc_initFn___lam__5_00___x40_Lean_DocString_Markdown_92810654____hygCtx___hyg_2____boxed" / 2;
    }

    /// `s.current.toArray` (`exportEntriesFn`, `_lam_0`): the current module's entries in order.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_0._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        boxed
    )]
    pub fn md_ext_lam_0(s: &Obj) -> Obj {
        let current = s.ctor().expect("an MdRendererState").field(1).clone();
        let entries =
            slean_rt::containers::tree_map::raw::foldl(&current, Vec::new(), |mut acc, k, v| {
                acc.push(Obj::new_ctor(0, [k.clone(), v.clone()], 0).finish());
                acc
            });
        LArray::from_vec(entries).into_obj()
    }

    /// `statsFn` (`_lam_1`): the default, `Format.nil`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_1._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        boxed
    )]
    pub fn md_ext_lam_1(_s: &Obj) -> Obj {
        Obj::boxed(0)
    }

    /// `exportEntriesFnEx` (`_lam_2`): the default, `exportEntriesFn`'s entries at every level.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_2._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        boxed
    )]
    pub fn md_ext_lam_2(_env: &Obj, s: &Obj) -> Obj {
        let e = md_ext_lam_0(s);
        Obj::new_ctor(0, [e.clone(), e.clone(), e], 0).finish()
    }

    /// `addEntryFn` (`_lam_3`): `fun s (tag, w) => { s with current := s.current.insert tag w }`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_3._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2"
    )]
    pub fn md_ext_lam_3(s: Obj, entry: Obj) -> Obj {
        let p = entry.ctor().expect("a Prod");
        let (tag, w) = (Name::from_obj(p.field(0).clone()), p.field(1).clone());
        let f = s.ctor().expect("an MdRendererState");
        let imported = f.field(0).clone();
        let current =
            crate::data::data::name_map::basic::name_map_insert(f.field(1).clone(), tag, w);
        Obj::new_ctor(0, [imported, current.into_obj()], 0).finish()
    }

    /// `addImportedFn` (`_lam_4`): `fun es => return { imported := foldEntries {} es }` (`empty` is
    /// the empty `NameMap` it closes over, also the state's `current`).
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_4._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        world,
        boxed
    )]
    pub fn md_ext_lam_4(empty: Obj, es: &Obj, _ctx: &Obj) -> Obj {
        let imported = super::fold_entries(
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::from_obj(
                empty.clone(),
            ),
            LArray::<LArray<lean_types::Prod<Name, Name>>>::cast_ref(es),
        );
        lean_obj::closure::est_out(Ok(
            Obj::new_ctor(0, [imported.into_obj(), empty], 0).finish()
        ))
    }

    /// `mkInitial` (`_lam_5`): `pure {}` (the default state it closes over).
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._lam_5._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        world,
        boxed
    )]
    pub fn md_ext_lam_5(dflt: Obj) -> Obj {
        lean_obj::closure::est_out(Ok(dflt))
    }

    fn register(name: &[&str]) -> Result<Obj, IoError> {
        use lean_types::lean::environment::{
            AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
            PersistentEnvExtensionDescrApi as _,
        };
        use lean_types::{Option as LOption, OptionApi as _};
        let empty = slean_rt::containers::tree_map::raw::empty();
        let dflt = Obj::new_ctor(0, [empty.clone(), empty.clone()], 0).finish();
        let core =
            lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
                crate::core::rt::names::name(name),
                mk_initial(dflt).into_obj(),
                add_imported(empty).into_obj(),
                add_entry().into_obj(),
                export_entries_ex().into_obj(),
                stats().into_obj(),
                AsyncMode::main_only(),
                LOption::none(),
                false,
                false,
            );
        let descr =
            PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries().into_obj());
        register_persistent_env_extension_red_arg(
            lean_obj::Shared::new(descr).into_inner().into_obj(),
        )
    }

    /// `builtin_initialize docInlineMdExt ← registerPersistentEnvExtension { … }`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._@.Lean.DocString.Markdown.92810654._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_doc_inline_md_ext() -> Result<Obj, IoError> {
        register(&["Lean", "Doc", "docInlineMdExt"])
    }

    /// `builtin_initialize docBlockMdExt ← registerPersistentEnvExtension { … }`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._@.Lean.DocString.Markdown.1277071390._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_doc_block_md_ext() -> Result<Obj, IoError> {
        register(&["Lean", "Doc", "docBlockMdExt"])
    }

    fn empty_ref() -> Obj {
        let empty = slean_rt::containers::tree_map::raw::empty();
        lean_obj::monad::LeanRef::<Obj>::alloc(empty)
            .as_obj()
            .clone()
    }

    /// `builtin_initialize builtinInlineMdRenderers : IO.Ref (NameMap InlineMdRenderer) ← IO.mkRef
    /// {}`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._@.Lean.DocString.Markdown.2917630591._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_builtin_inline_md_renderers() -> Result<Obj, IoError> {
        Ok(empty_ref())
    }

    /// `builtin_initialize builtinBlockMdRenderers : IO.Ref (NameMap BlockMdRenderer) ← IO.mkRef
    /// {}`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Markdown.0.Lean.Doc.initFn._@.Lean.DocString.Markdown.2639420957._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_builtin_block_md_renderers() -> Result<Obj, IoError> {
        Ok(empty_ref())
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_doc_instmarkdownblockelabinlineelabblock_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__0___boxed" / 5;
        pap fn p_l_lean_doc_instmarkdownblockelabinlineelabblock_lam_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instMarkdownBlockElabInlineElabBlock___lam__1___boxed" / 11;
        pap fn p_l_lean_doc_instmarkdowninlineelabinline_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Doc_instMarkdownInlineElabInline___lam__0___boxed" / 5;
        pap fn p_l_lean_doc_instmarkdowninlineelabinline_lam_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instMarkdownInlineElabInline___lam__1___boxed" / 10;
        pap fn p_l_lean_doc_instmarkdowninlineempty_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Doc_instMarkdownInlineEmpty___lam__0___boxed" / 7;
        pap fn p_l_lean_doc_insttomarkdownsnippet_lam_0_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instToMarkdownSnippet___lam__0___boxed" / 7;
        pap fn p_l_lean_doc_insttomarkdownsnippet_lam_1_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instToMarkdownSnippet___lam__1___boxed" / 9;
        pap fn p_l_lean_doc_insttomarkdownversodocstring_lam_0_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instToMarkdownVersoDocString___lam__0___boxed" / 7;
        pap fn p_l_lean_doc_insttomarkdownversodocstring_lam_1_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instToMarkdownVersoDocString___lam__1___boxed" / 9;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instMarkdownBlockElabInlineElabBlock", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_instmarkdownblockelabinlineelabblock "Lean.Doc.instMarkdownBlockElabInlineElabBlock" = {
        let x_1 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_doc_instmarkdownblockelabinlineelabblock_lam_0_boxed_0());
        let x_8 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_2();
        let x_9 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_3();
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_11 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_12 = ctor(0, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_15 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_16 = ctor(0, [x_12.clone(), x_8.clone(), x_15.clone(), x_14.clone(), x_13.clone()], 0).finish();
        let x_17 = ctor(0, [x_16.clone(), x_9.clone()], 0).finish();
        let x_18 = f_l_statereft_x27_instmonad_redarg(x_17.clone());
        obj(p_l_lean_doc_instmarkdownblockelabinlineelabblock_lam_1_boxed_3(x_18.clone(), x_17.clone(), x_7.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instMarkdownInlineElabInline", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_instmarkdowninlineelabinline "Lean.Doc.instMarkdownInlineElabInline" = {
        let x_1 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_doc_instmarkdowninlineelabinline_lam_0_boxed_0());
        let x_8 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_2();
        let x_9 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_3();
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_11 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_12 = ctor(0, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_15 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_16 = ctor(0, [x_12.clone(), x_8.clone(), x_15.clone(), x_14.clone(), x_13.clone()], 0).finish();
        let x_17 = ctor(0, [x_16.clone(), x_9.clone()], 0).finish();
        let x_18 = f_l_statereft_x27_instmonad_redarg(x_17.clone());
        obj(p_l_lean_doc_instmarkdowninlineelabinline_lam_1_boxed_3(x_18.clone(), x_17.clone(), x_7.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instMarkdownInlineEmpty", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_instmarkdowninlineempty "Lean.Doc.instMarkdownInlineEmpty" = { obj(p_l_lean_doc_instmarkdowninlineempty_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instToMarkdownSnippet", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_insttomarkdownsnippet "Lean.Doc.instToMarkdownSnippet" = {
        let x_1 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_2();
        let x_8 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = c_l_lean_doc_instmarkdowninlineelabinline();
        let x_19 = c_l_lean_doc_instmarkdownblockelabinlineelabblock();
        let v185_x_1 = c_l_lean_doc_instmarkdownblockelabinlineelabblock();
        let v185_x_2 = c_l_lean_doc_instmarkdowninlineelabinline();
        let x_20 = obj(p_l_lean_doc_insttomarkdownsnippet_lam_0_boxed_2(v185_x_2.clone(), v185_x_1.clone()));
        obj(p_l_lean_doc_insttomarkdownsnippet_lam_1_boxed_4(x_18.clone(), x_19.clone(), x_17.clone(), x_20.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instToMarkdownVersoDocString", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_insttomarkdownversodocstring "Lean.Doc.instToMarkdownVersoDocString" = {
        let x_1 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_2();
        let x_8 = c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = c_l_lean_doc_instmarkdowninlineelabinline();
        let x_19 = c_l_lean_doc_instmarkdownblockelabinlineelabblock();
        let v186_x_1 = c_l_lean_doc_instmarkdownblockelabinlineelabblock();
        let v186_x_2 = c_l_lean_doc_instmarkdowninlineelabinline();
        let x_20 = obj(p_l_lean_doc_insttomarkdownversodocstring_lam_0_boxed_2(v186_x_2.clone(), v186_x_1.clone()));
        obj(p_l_lean_doc_insttomarkdownversodocstring_lam_1_boxed_4(x_18.clone(), x_19.clone(), x_17.clone(), x_20.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.partMarkdown._redArg._closed_0._boxed_const_1", module = "Lean.DocString.Markdown")] pub c_l_lean_doc_partmarkdown_redarg_closed_0_boxed_const_1 "Lean.Doc.partMarkdown._redArg._closed_0._boxed_const_1" = { let x_1 = 35u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_1 "_private.Lean.DocString.Markdown.0.Lean.Doc.inlineMarkdown._redArg._closed_1" = {
        let x_1 = f_l_instmonadeio_redarg();
        f_l_statereft_x27_instmonad_redarg(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_2 "_private.Lean.DocString.Markdown.0.Lean.Doc.inlineMarkdown._redArg._closed_2" = {
        obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_docstring_markdown_0_lean_doc_inlinemarkdown_redarg_closed_3 "_private.Lean.DocString.Markdown.0.Lean.Doc.inlineMarkdown._redArg._closed_3" = {
        obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.markerPrefixSpecial._closed_0._boxed_const_1", module = "Lean.DocString.Markdown")] pub c_l_private_lean_docstring_markdown_0_lean_doc_markerprefixspecial_closed_0_boxed_const_1 "_private.Lean.DocString.Markdown.0.Lean.Doc.markerPrefixSpecial._closed_0._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Markdown.0.Lean.Doc.midLineSpecial._closed_2._boxed_const_1", module = "Lean.DocString.Markdown")] pub c_l_private_lean_docstring_markdown_0_lean_doc_midlinespecial_closed_2_boxed_const_1 "_private.Lean.DocString.Markdown.0.Lean.Doc.midLineSpecial._closed_2._boxed_const_1" = {
        let x_1 = 91u32;
        boxed(x_1 as usize)
    } }
}
